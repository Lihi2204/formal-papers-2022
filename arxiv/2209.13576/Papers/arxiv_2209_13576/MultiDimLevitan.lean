module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Papers.arxiv_2209_13576.Defs

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Multi-Dimensional Levitan $N$-Almost Periodic Functions and Bogolyubov's Property `(S)`

Equivalences, vector-space structure, and multi-dimensional Bogolyubov theory for Subsection 2.2 of
B. Chaouchi, M. Kostić, and D. Velinov (`arXiv:2209.13576v1`).

## Main declarations

- `IsStronglyLevitanNAlmostPeriodic.isLevitanNAlmostPeriodic`,
  `isStronglyLevitanNAlmostPeriodic_fin_one_iff`: strong Levitan $N$-almost periodicity implies
  Levitan $N$-almost periodicity in every dimension and coincides with it in dimension $1$.
- `isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic`, `bengeder_prop`:
  equivalence of Marchenko's Levitan $N$-almost periodicity of type $1$ and strong Levitan
  $N$-almost periodicity, together with implication to Levitan $N$-almost periodicity.
- `levitanNAlmostPeriodicType1Submodule`, `stronglyLevitanNAlmostPeriodicSubmodule`,
  `levitanNAlmostPeriodicSubmodule`: $\mathbb{C}$-vector subspaces of multi-dimensional Levitan
  $N$-almost periodic functions.
- `BogolyubovStatementS`, `bogolyubovStatementS_holds`, `isLevitanNAlmostPeriodic_iff_type1`,
  `isLevitanNAlmostPeriodic_iff_isStronglyLevitanNAlmostPeriodic`: higher-dimensional Bogolyubov
  property `(S)` in all dimensions $n \in \mathbb{N}$ and mutual equivalence `(i) ↔ (ii) ↔ (iii)`.
- `no_single_frequency_bohr_subset_intLattice_nhd`,
  `no_single_frequency_modTwoPi_subset_intLattice_nhd`: single-frequency ($k = 1$) hyperplane
  obstruction on $\mathbb{Z}^n + B_\delta(0)$ for $n \ge 2$ and $\delta < 1/4$.

## Source correspondence

- `main.tex` lines 547–616:
  - Line 562: `IsStronglyLevitanNAlmostPeriodic.isLevitanNAlmostPeriodic`,
    `isStronglyLevitanNAlmostPeriodic_fin_one_iff`.
  - Lines 575–588:
    `isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic`, `bengeder_prop`.
  - Lines 590–591: `IsLevitanNAlmostPeriodicType1.add`, `IsLevitanNAlmostPeriodicType1.smul`,
    `levitanNAlmostPeriodicType1Submodule`, `stronglyLevitanNAlmostPeriodicSubmodule`.
  - Lines 592–605 (Statement `(S)` and `(iii) ⇒ (i)`): `BogolyubovStatementS`,
    `bogolyubovStatementS_holds`, `isLevitanNAlmostPeriodic_iff_type1`,
    `levitanNAlmostPeriodicSubmodule`.
  - Lines 607–611: `no_single_frequency_bohr_subset_intLattice_nhd`,
    `no_single_frequency_modTwoPi_subset_intLattice_nhd`.

## Formalization Notes

In `main.tex` lines 607–611, the authors argue against Statement `(S)` for
$A = \mathbb{Z}^n$ ($n \ge 2$) and $\delta \in (0, 1/4)$ by restricting to a single frequency
($k = 1$). While no single-frequency Bohr set is contained in $\mathbb{Z}^n + B_\delta(0)$
(`no_single_frequency_bohr_subset_intLattice_nhd`), Statement `(S)` existentially quantifies over
finite frequency sets $\{\omega_1, \dots, \omega_k\}$ and holds for every $n \in \mathbb{N}$
(`bogolyubovStatementS_holds`), yielding the full equivalence `(i) ↔ (ii) ↔ (iii)`
(`isLevitanNAlmostPeriodic_iff_type1`). See `README.md#formalization-notes` and
`Papers/arxiv_2209_13576/Errata.lean`.
-/

public section

namespace Papers.arxiv_2209_13576

open Filter Metric Set Topology
open scoped Pointwise

/-! ### 1. Internal Euclidean and Enumeration Helpers -/

section Helpers

private def euclidOne (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ s
private lemma euclidOne_apply (s : ℝ) (j : Fin 1) : euclidOne s j = s := rfl
private lemma euclidOne_zero_eq (x : EuclideanSpace ℝ (Fin 1)) : euclidOne (x 0) = x := by
  ext j; rw [Subsingleton.elim j 0]; rfl
private lemma euclidOne_add (a b : ℝ) : euclidOne (a + b) = euclidOne a + euclidOne b := by
  ext j; rfl
private lemma euclidOne_sub (a b : ℝ) : euclidOne (a - b) = euclidOne a - euclidOne b := by
  ext j; rfl
private lemma inner_euclidOne_left (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (euclidOne a) x = a * x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [euclidOne, mul_comm]
private lemma inner_euclidOne_right (ω : EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    inner ℝ ω (euclidOne s) = ω 0 * s := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [euclidOne, mul_comm]
private lemma image_proj_preimage_euclidOne (S : Set ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) '' {x | x 0 ∈ S} = S := by
  ext s; simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hxs⟩ ↦ hxs ▸ hx, fun hs ↦ ⟨euclidOne s, hs, rfl⟩⟩
private lemma isRelativelyDenseEuclid_preimage_proj {S : Set ℝ} (hS : IsRelativelyDense S) :
    AlmostPeriodic.IsRelativelyDenseEuclid {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ S} := by
  rw [AlmostPeriodic.isRelativelyDenseEuclid_fin_one_iff, image_proj_preimage_euclidOne]; exact hS

private lemma norm_euclid_le_of_coord_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ j, |x j| ≤ δ / ((n : ℝ) + 1)) : ‖x‖ ≤ δ := by
  have hsum : ‖x‖ ≤ ∑ j : Fin n, ‖x j‖ := by
    conv_lhs => rw [show x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) by
      ext i; simp [Pi.single_apply]]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j, mul_one]
  calc ‖x‖ ≤ ∑ j : Fin n, ‖x j‖ := hsum
    _ ≤ ∑ _ : Fin n, δ / ((n : ℝ) + 1) :=
        Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using hx j
    _ ≤ δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith

private lemma exists_shift_radius_almostPeriodSet {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {F : EuclideanSpace ℝ (Fin n) → Y} (hcont : Continuous F) (N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {α ζ : EuclideanSpace ℝ (Fin n)},
      α ∈ almostPeriodSet F (ε / 2) (N + 1) → ‖ζ‖ ≤ δ → α + ζ ∈ almostPeriodSet F ε N := by
  have huc : UniformContinuousOn F (closedBall (0 : EuclideanSpace ℝ (Fin n)) (N + 1)) :=
    (isCompact_closedBall 0 (N + 1)).uniformContinuousOn_of_continuous hcont.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ₀, hδ₀, hball⟩
  refine ⟨min (δ₀ / 2) 1, lt_min (half_pos hδ₀) zero_lt_one, fun {α ζ} hα hζ ↦ ?_⟩
  rw [mem_almostPeriodSet_iff] at hα ⊢; intro t ht
  have hζ_le_one : ‖ζ‖ ≤ 1 := hζ.trans (min_le_right _ _)
  have hζ_lt : ‖ζ‖ < δ₀ := (hζ.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
  have ht_ball : t ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (N + 1) :=
    mem_closedBall_zero_iff.mpr (by linarith)
  have htζ_norm : ‖t + ζ‖ ≤ N + 1 := (norm_add_le t ζ).trans (by linarith)
  have h1 : ‖F ((t + ζ) + α) - F (t + ζ)‖ ≤ ε / 2 := hα (t + ζ) htζ_norm
  have h2 : ‖F (t + ζ) - F t‖ ≤ ε / 2 := by
    have hd : dist (t + ζ) t < δ₀ := by simpa [dist_eq_norm] using hζ_lt
    exact (dist_eq_norm (F (t + ζ)) (F t) ▸
      hball (t + ζ) (mem_closedBall_zero_iff.mpr htζ_norm) t ht_ball hd).le
  rw [show t + (α + ζ) = (t + ζ) + α by abel]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F (t + ζ)) _).trans (by linarith)

private lemma isLevitanNAlmostPeriodicType1_of_finset_family {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] {F : EuclideanSpace ℝ (Fin n) → Y} (hcont : Continuous F)
    (hFam : ∀ m : ℕ, ∃ (Ω : Fin n → Finset ℝ) (ρ : ℝ), 0 < ρ ∧
      ∀ τ : EuclideanSpace ℝ (Fin n),
        (∀ j, ∀ ξ ∈ Ω j, ∃ q : ℤ, |ξ * τ j - 2 * Real.pi * (q : ℝ)| ≤ ρ) →
        τ ∈ almostPeriodSet F (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)) :
    IsLevitanNAlmostPeriodicType1 F := by
  classical
  choose Ω ρ hρ hΩ using hFam
  let L : ℕ → Fin n → List ℝ := fun m j ↦ (Ω m j).toList
  let freqs : Fin n → ℕ → ℝ := fun j l ↦ ((L (Nat.unpair l).1 j)[(Nat.unpair l).2]?).getD 0
  rw [isLevitanNAlmostPeriodicType1_iff]; refine ⟨hcont, freqs, fun N hN ε hε ↦ ?_⟩
  let m : ℕ := max ⌈N⌉₊ ⌈1 / ε⌉₊
  let M : ℕ := Finset.univ.sup fun j : Fin n ↦ (L m j).length
  let k : ℕ := Nat.pair m (M + 1) + 1
  refine ⟨k, Nat.succ_pos _, ρ m, hρ m, fun τ hτ ↦ ?_⟩
  have hmem_m : τ ∈ almostPeriodSet F (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) := by
    refine hΩ m τ fun j ξ hξ ↦ ?_
    have hξL : ξ ∈ L m j := Finset.mem_toList.mpr hξ
    rcases List.mem_iff_getElem.mp hξL with ⟨idx, hidx, hget⟩
    have hidx_le : (L m j).length ≤ M :=
      Finset.le_sup (f := fun i : Fin n ↦ (L m i).length) (Finset.mem_univ j)
    have hl_lt : Nat.pair m idx < k := Nat.lt_succ_of_lt
      (Nat.pair_lt_pair_right m (lt_of_lt_of_le hidx (Nat.le_succ_of_le hidx_le)))
    have hfreq_eq : freqs j (Nat.pair m idx) = ξ := by simp [freqs, Nat.unpair_pair, hidx, hget]
    simpa [hfreq_eq] using hτ j (Nat.pair m idx) hl_lt
  refine almostPeriodSet_mono F ?_ ?_ hmem_m
  · have hmε : 1 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have h1 : 1 ≤ ε * (1 / ε) := by rw [mul_one_div_cancel hε.ne']
    nlinarith
  · linarith [hN, (Nat.le_ceil N).trans (Nat.cast_le.mpr (le_max_left ⌈N⌉₊ ⌈1 / ε⌉₊))]

end Helpers

/-! ### 2. Implication `(ii) ⇒ (iii)`, One-Dimensional Equivalence, and Type-`1` Equivalence -/

section Type1AndStrongEquiv
variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] {F : EuclideanSpace ℝ (Fin n) → Y}

/-- Every strongly Levitan `N`-almost periodic function on `ℝ^n` is Levitan `N`-almost periodic. -/
theorem IsStronglyLevitanNAlmostPeriodic.isLevitanNAlmostPeriodic
    (hF : IsStronglyLevitanNAlmostPeriodic F) : IsLevitanNAlmostPeriodic F := by
  rcases isStronglyLevitanNAlmostPeriodic_iff.mp hF with ⟨hpre, E, hE⟩
  rw [isLevitanNAlmostPeriodic_iff]
  refine ⟨hpre, fun ε N ↦ {τ | ∀ j, τ j ∈ E j ε N}, fun N hN ε hε ↦ ?_⟩
  rcases hE N hN ε hε with ⟨hdense, hsub, η, hη, hpm⟩
  exact ⟨isRelativelyDenseEuclid_pi hdense, hsub, η, hη, fun a ha b hb ↦
    ⟨fun j ↦ (hpm j (a j) (ha j) (b j) (hb j)).1,
     fun j ↦ (hpm j (a j) (ha j) (b j) (hb j)).2⟩⟩

/-- In dimension `1`, strong Levitan `N`-almost periodicity and Levitan `N`-almost periodicity
coincide. -/
theorem isStronglyLevitanNAlmostPeriodic_fin_one_iff {F : EuclideanSpace ℝ (Fin 1) → Y} :
    IsStronglyLevitanNAlmostPeriodic F ↔ IsLevitanNAlmostPeriodic F := by
  refine ⟨IsStronglyLevitanNAlmostPeriodic.isLevitanNAlmostPeriodic, fun hF ↦ ?_⟩
  rcases isLevitanNAlmostPeriodic_iff.mp hF with ⟨hpre, E, hE⟩
  rw [isStronglyLevitanNAlmostPeriodic_iff]
  refine ⟨hpre, fun _ ε N ↦ {s : ℝ | euclidOne s ∈ E ε N}, fun N hN ε hε ↦ ?_⟩
  rcases hE N hN ε hε with ⟨hdense, hsub, η, hη, hpm⟩
  have himg : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) '' E ε N =
      {s : ℝ | euclidOne s ∈ E ε N} := by
    ext s; simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hxs⟩ ↦ hxs ▸ (euclidOne_zero_eq x).symm ▸ hx,
      fun hs ↦ ⟨euclidOne s, hs, rfl⟩⟩
  have hdense₁ : IsRelativelyDense {s : ℝ | euclidOne s ∈ E ε N} :=
    himg ▸ (AlmostPeriodic.isRelativelyDenseEuclid_fin_one_iff (E ε N)).mp hdense
  refine ⟨fun _ ↦ hdense₁, fun τ hτ ↦ hsub ((euclidOne_zero_eq τ) ▸ hτ 0), η, hη,
    fun _ a ha b hb ↦ ?_⟩
  simp only [mem_ofPred_eq] at ha hb ⊢; rw [euclidOne_add, euclidOne_sub]
  exact hpm (euclidOne a) ha (euclidOne b) hb

/-- Every Levitan `N`-almost periodic function of type `1` on `ℝ^n` is strongly Levitan
`N`-almost periodic. -/
theorem IsLevitanNAlmostPeriodicType1.isStronglyLevitanNAlmostPeriodic
    (hF : IsLevitanNAlmostPeriodicType1 F) : IsStronglyLevitanNAlmostPeriodic F := by
  classical
  rcases isLevitanNAlmostPeriodicType1_iff.mp hF with ⟨hcont, freqs, hfreqs⟩
  let k₀ : ℝ → ℝ → ℕ := fun ε N ↦ if h : 0 < N ∧ 0 < ε then (hfreqs N h.1 ε h.2).choose else 1
  let δ₀ : ℝ → ℝ → ℝ := fun ε N ↦
    if h : 0 < N ∧ 0 < ε then (hfreqs N h.1 ε h.2).choose_spec.2.choose else 1
  let k' : ℝ → ℝ → ℕ := fun ε N ↦ max (k₀ ε N) (⌈1 / ε⌉₊ + 1)
  let δ' : ℝ → ℝ → ℝ := fun ε N ↦ min (δ₀ ε N) ε
  let E : Fin n → ℝ → ℝ → Set ℝ := fun j ε N ↦
    {s : ℝ | ∀ l < k' ε N, ∃ m : ℤ, |freqs j l * s - 2 * Real.pi * (m : ℝ)| ≤ δ' ε N}
  have hmain : ∀ N : ℝ, 0 < N → ∀ ε : ℝ, 0 < ε →
      (∀ j, IsRelativelyDense (E j ε N)) ∧ {τ | ∀ j, τ j ∈ E j ε N} ⊆ almostPeriodSet F ε N ∧
        ∃ η : ℝ, 0 < η ∧ ∀ j, ∀ a ∈ E j η N, ∀ b ∈ E j η N,
          a + b ∈ E j ε N ∧ a - b ∈ E j ε N := fun N hN ε hε ↦ by
    have hNε : 0 < N ∧ 0 < ε := ⟨hN, hε⟩
    have hspec := (hfreqs N hN ε hε).choose_spec.2.choose_spec
    have hδ₀_pos : 0 < δ₀ ε N := by simpa [δ₀, hNε] using hspec.1
    have hδ'_pos : 0 < δ' ε N := lt_min hδ₀_pos hε
    have hdense : ∀ j : Fin n, IsRelativelyDense (E j ε N) := fun j ↦ by
      let Ω : Finset (EuclideanSpace ℝ (Fin 1)) :=
        (Finset.range (k' ε N)).image fun l ↦ euclidOne (freqs j l)
      refine ((AlmostPeriodic.isRelativelyDenseEuclid_fin_one_iff _).mp
        (AlmostPeriodic.isRelativelyDenseEuclid_bohrNeighborhoodModTwoPi Ω hδ'_pos)).mono ?_
      rintro _ ⟨x, hx, rfl⟩ l hl
      have hω : euclidOne (freqs j l) ∈ Ω := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hl)
      rcases AlmostPeriodic.mem_bohrNeighborhoodModTwoPi_iff.mp hx _ hω with ⟨m, hm⟩
      exact ⟨m, by rwa [inner_euclidOne_left] at hm⟩
    have hsub : {τ | ∀ j, τ j ∈ E j ε N} ⊆ almostPeriodSet F ε N := fun τ hτ ↦ by
      have hτ₀ : ∀ j, ∀ l < (hfreqs N hN ε hε).choose,
          ∃ m : ℤ, |freqs j l * τ j - 2 * Real.pi * (m : ℝ)| ≤ δ₀ ε N := fun j l hl ↦ by
        have hl' : l < k' ε N := lt_of_lt_of_le (by simpa [k₀, hNε] using hl) (le_max_left _ _)
        rcases hτ j l hl' with ⟨m, hm⟩; exact ⟨m, hm.trans (min_le_left _ _)⟩
      exact hspec.2 τ (by simpa [δ₀, hNε] using hτ₀)
    have hk'_pos : (0 : ℝ) < (k' ε N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) (le_max_right (k₀ ε N) (⌈1 / ε⌉₊ + 1))
    let η : ℝ := min (1 / (k' ε N : ℝ)) (δ' ε N / 2)
    have hη_pos : 0 < η := lt_min (one_div_pos.mpr hk'_pos) (half_pos hδ'_pos)
    refine ⟨hdense, hsub, η, hη_pos, fun j a ha b hb ↦ ?_⟩
    have hk_le : k' ε N ≤ k' η N := by
      have hk_div : (k' ε N : ℝ) ≤ 1 / η := by
        rw [le_div_iff₀ hη_pos]
        have := mul_le_mul_of_nonneg_left (min_le_left _ _ : η ≤ 1 / (k' ε N : ℝ)) hk'_pos.le
        rwa [mul_one_div_cancel hk'_pos.ne'] at this
      exact (Nat.le_succ_of_le (Nat.cast_le.mp (hk_div.trans (Nat.le_ceil (1 / η))))).trans
        (le_max_right _ _)
    have hδ_le : δ' η N ≤ δ' ε N / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · rcases ha l (lt_of_lt_of_le hl hk_le) with ⟨m₁, hm₁⟩
      rcases hb l (lt_of_lt_of_le hl hk_le) with ⟨m₂, hm₂⟩
      refine ⟨m₁ + m₂, ?_⟩
      rw [show freqs j l * (a + b) - 2 * Real.pi * ((m₁ + m₂ : ℤ) : ℝ) =
        (freqs j l * a - 2 * Real.pi * (m₁ : ℝ)) + (freqs j l * b - 2 * Real.pi * (m₂ : ℝ)) by
          push_cast; ring]
      exact (abs_add_le _ _).trans (by linarith [hm₁.trans hδ_le, hm₂.trans hδ_le])
    · rcases ha l (lt_of_lt_of_le hl hk_le) with ⟨m₁, hm₁⟩
      rcases hb l (lt_of_lt_of_le hl hk_le) with ⟨m₂, hm₂⟩
      refine ⟨m₁ - m₂, ?_⟩
      rw [show freqs j l * (a - b) - 2 * Real.pi * ((m₁ - m₂ : ℤ) : ℝ) =
        (freqs j l * a - 2 * Real.pi * (m₁ : ℝ)) - (freqs j l * b - 2 * Real.pi * (m₂ : ℝ)) by
          push_cast; ring]
      exact (abs_sub _ _).trans (by linarith [hm₁.trans hδ_le, hm₂.trans hδ_le])
  rw [isStronglyLevitanNAlmostPeriodic_iff]
  refine ⟨isLevitanPreAlmostPeriodic_iff.mpr ⟨hcont, fun N hN ε hε ↦ ?_⟩, E, hmain⟩
  rcases hmain N hN ε hε with ⟨hdense, hsub, _⟩
  exact (isRelativelyDenseEuclid_pi hdense).mono hsub

/-- Every strongly Levitan `N`-almost periodic function on `ℝ^n` is Levitan `N`-almost periodic
of type `1`. -/
theorem IsStronglyLevitanNAlmostPeriodic.isLevitanNAlmostPeriodicType1
    (hF : IsStronglyLevitanNAlmostPeriodic F) : IsLevitanNAlmostPeriodicType1 F := by
  classical
  rcases isStronglyLevitanNAlmostPeriodic_iff.mp hF with ⟨hpre, E, hE⟩
  have hcont : Continuous F := (isLevitanPreAlmostPeriodic_iff.mp hpre).1
  refine isLevitanNAlmostPeriodicType1_of_finset_family hcont fun m ↦ ?_
  set Nm : ℝ := (m : ℝ) + 1; set εm : ℝ := 1 / ((m : ℝ) + 1)
  have hNm1 : 0 < Nm + 1 := by positivity
  have hεm : 0 < εm := by positivity
  rcases exists_shift_radius_almostPeriodSet hcont Nm hεm with ⟨δm, hδm_pos, hshift⟩
  rcases hE (Nm + 1) hNm1 (εm / 2) (half_pos hεm) with ⟨_, hsub_m, η₁, hη₁, hpm₁⟩
  rcases hE (Nm + 1) hNm1 η₁ hη₁ with ⟨_, _, η₂, hη₂, hpm₂⟩
  rcases hE (Nm + 1) hNm1 η₂ hη₂ with ⟨hdense₂, _, _⟩
  let rm : ℝ := δm / ((n : ℝ) + 1)
  have hrm_pos : 0 < rm := div_pos hδm_pos (by positivity)
  have hcoord : ∀ j : Fin n, ∃ (Ωj : Finset ℝ) (ρj : ℝ), 0 < ρj ∧
      ∀ s : ℝ, (∀ ξ ∈ Ωj, ∃ q : ℤ, |ξ * s - 2 * Real.pi * (q : ℝ)| ≤ ρj) →
        ∃ a ∈ E j (εm / 2) (Nm + 1), ∃ z : ℝ, |z| ≤ rm ∧ s = a + z := fun j ↦ by
    have hAj : AlmostPeriodic.IsRelativelyDenseEuclid
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ E j η₂ (Nm + 1)} :=
      isRelativelyDenseEuclid_preimage_proj (hdense₂ j)
    rcases AlmostPeriodic.bogolyubov_euclidean hAj hrm_pos with ⟨Ω₁, θ, hθ, hbog⟩
    rcases AlmostPeriodic.bohrNeighborhoodModTwoPi_subset_bohrNeighborhood Ω₁ hθ with
      ⟨ρj, hρj_pos, hmod_sub⟩
    refine ⟨Ω₁.image (fun ω ↦ ω 0), ρj, hρj_pos, fun s hs ↦ ?_⟩
    have hmem_mod : euclidOne s ∈ AlmostPeriodic.bohrNeighborhoodModTwoPi Ω₁ ρj := by
      rw [AlmostPeriodic.mem_bohrNeighborhoodModTwoPi_iff]; intro ω hω
      rcases hs (ω 0) (Finset.mem_image_of_mem _ hω) with ⟨q, hq⟩
      exact ⟨q, by rwa [inner_euclidOne_right]⟩
    rcases hbog (euclidOne s) (hmod_sub hmem_mod) with
      ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, z, hz, heq⟩
    have ha : (u₁ 0 - u₂ 0) + (u₃ 0 - u₄ 0) ∈ E j (εm / 2) (Nm + 1) :=
      (hpm₁ j _ ((hpm₂ j (u₁ 0) hu₁ (u₂ 0) hu₂).2) _ ((hpm₂ j (u₃ 0) hu₃ (u₄ 0) hu₄).2)).1
    have hz_le : |z 0| ≤ rm := by
      have hzb : ‖z‖ ≤ rm := by simpa [mem_closedBall_zero_iff] using hz
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z 0).trans hzb
    have hs_eq : s = ((u₁ 0 - u₂ 0) + (u₃ 0 - u₄ 0)) + z 0 := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      simp only [euclidOne_apply, PiLp.add_apply, PiLp.sub_apply] at h0; linarith
    exact ⟨(u₁ 0 - u₂ 0) + (u₃ 0 - u₄ 0), ha, z 0, hz_le, hs_eq⟩
  choose Ωj ρj hρj_pos hdecomp using hcoord
  let ρ : ℝ := 1 / (1 + ∑ j : Fin n, 1 / ρj j)
  have hρ_pos : 0 < ρ := one_div_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ ↦ (one_div_pos.mpr (hρj_pos j)).le))
  refine ⟨Ωj, ρ, hρ_pos, fun τ hτ ↦ ?_⟩
  have hρ_le : ∀ j : Fin n, ρ ≤ ρj j := fun j ↦ by
    have hle : 1 / ρj j ≤ 1 + ∑ i : Fin n, 1 / ρj i := by
      linarith [Finset.single_le_sum (f := fun i : Fin n ↦ 1 / ρj i)
        (fun i _ ↦ (one_div_pos.mpr (hρj_pos i)).le) (Finset.mem_univ j)]
    simpa [ρ] using one_div_le_one_div_of_le (one_div_pos.mpr (hρj_pos j)) hle
  choose a ha z hz hτ_eq using fun j : Fin n ↦ hdecomp j (τ j) fun ξ hξ ↦
    let ⟨q, hq⟩ := hτ j ξ hξ; ⟨q, hq.trans (hρ_le j)⟩
  let α : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  let ζ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
  have hsum_eq : α + ζ = τ := by ext j; exact (hτ_eq j).symm
  exact hsum_eq ▸ hshift (hsub_m fun j ↦ ha j) (norm_euclid_le_of_coord_le hδm_pos.le hz)

/-- Marchenko's Levitan `N`-almost periodicity of type `1` is equivalent to strong Levitan
`N`-almost periodicity in every dimension. -/
theorem isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic :
    IsLevitanNAlmostPeriodicType1 F ↔ IsStronglyLevitanNAlmostPeriodic F :=
  ⟨IsLevitanNAlmostPeriodicType1.isStronglyLevitanNAlmostPeriodic,
   IsStronglyLevitanNAlmostPeriodic.isLevitanNAlmostPeriodicType1⟩

/-- Equivalence of Levitan `N`-almost periodicity of type `1` and strong Levitan `N`-almost
periodicity, together with implication to Levitan `N`-almost periodicity. -/
theorem bengeder_prop :
    (IsLevitanNAlmostPeriodicType1 F ↔ IsStronglyLevitanNAlmostPeriodic F) ∧
      (IsStronglyLevitanNAlmostPeriodic F → IsLevitanNAlmostPeriodic F) :=
  ⟨isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic,
   IsStronglyLevitanNAlmostPeriodic.isLevitanNAlmostPeriodic⟩

end Type1AndStrongEquiv

/-! ### 3. Vector Space Structure of Type-`1` and Strongly Levitan `N`-Almost Periodic Functions -/

section AlgebraicClosure
variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] {F G : EuclideanSpace ℝ (Fin n) → Y}

/-- Constant functions on `ℝ^n` are Levitan `N`-almost periodic of type `1`. -/
theorem isLevitanNAlmostPeriodicType1_const (y₀ : Y) :
    IsLevitanNAlmostPeriodicType1 (fun _ : EuclideanSpace ℝ (Fin n) ↦ y₀) := by
  rw [isLevitanNAlmostPeriodicType1_iff]
  refine ⟨continuous_const, fun _ _ ↦ 0, fun _ _ ε hε ↦ ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩⟩
  intro _ _; rw [mem_almostPeriodSet_iff]; intro _ _; simpa using hε.le
/-- The zero function on `ℝ^n` is Levitan `N`-almost periodic of type `1`. -/
@[simp] theorem isLevitanNAlmostPeriodicType1_zero :
    IsLevitanNAlmostPeriodicType1 (0 : EuclideanSpace ℝ (Fin n) → Y) :=
  isLevitanNAlmostPeriodicType1_const 0
/-- Levitan `N`-almost periodicity of type `1` is closed under pointwise addition. -/
theorem IsLevitanNAlmostPeriodicType1.add (hF : IsLevitanNAlmostPeriodicType1 F)
    (hG : IsLevitanNAlmostPeriodicType1 G) : IsLevitanNAlmostPeriodicType1 (F + G) := by
  rcases isLevitanNAlmostPeriodicType1_iff.mp hF with ⟨hcontF, freqsF, hF'⟩
  rcases isLevitanNAlmostPeriodicType1_iff.mp hG with ⟨hcontG, freqsG, hG'⟩
  rw [isLevitanNAlmostPeriodicType1_iff]
  let freqs : Fin n → ℕ → ℝ :=
    fun j l ↦ if l % 2 = 0 then freqsF j (l / 2) else freqsG j (l / 2)
  refine ⟨hcontF.add hcontG, freqs, fun N hN ε hε ↦ ?_⟩
  rcases hF' N hN (ε / 2) (half_pos hε) with ⟨k₁, hk₁, δ₁, hδ₁, hτ₁⟩
  rcases hG' N hN (ε / 2) (half_pos hε) with ⟨k₂, _, δ₂, hδ₂, hτ₂⟩
  refine ⟨2 * max k₁ k₂, by omega, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ ↦ ?_⟩
  have hFτ : τ ∈ almostPeriodSet F (ε / 2) N := hτ₁ τ fun j l hl ↦ by
    have hl' : 2 * l < 2 * max k₁ k₂ := by
      have : l < max k₁ k₂ := lt_of_lt_of_le hl (le_max_left _ _); omega
    rcases hτ j (2 * l) hl' with ⟨m, hm⟩
    have hmod : (2 * l) % 2 = 0 := by omega
    have hdiv : (2 * l) / 2 = l := by omega
    have hfeq : freqs j (2 * l) = freqsF j l := by simp [freqs, hmod, hdiv]
    exact ⟨m, (hfeq ▸ hm).trans (min_le_left _ _)⟩
  have hGτ : τ ∈ almostPeriodSet G (ε / 2) N := hτ₂ τ fun j l hl ↦ by
    have hl' : 2 * l + 1 < 2 * max k₁ k₂ := by
      have : l < max k₁ k₂ := lt_of_lt_of_le hl (le_max_right _ _); omega
    rcases hτ j (2 * l + 1) hl' with ⟨m, hm⟩
    have hmod : (2 * l + 1) % 2 = 1 := by omega
    have hdiv : (2 * l + 1) / 2 = l := by omega
    have hfeq : freqs j (2 * l + 1) = freqsG j l := by simp [freqs, hmod, hdiv]
    exact ⟨m, (hfeq ▸ hm).trans (min_le_right _ _)⟩
  rw [mem_almostPeriodSet_iff] at hFτ hGτ ⊢; intro t ht
  rw [show (F + G) (t + τ) - (F + G) t = (F (t + τ) - F t) + (G (t + τ) - G t) by
    simp only [Pi.add_apply]; abel]
  exact (norm_add_le _ _).trans (by linarith [hFτ t ht, hGτ t ht])
/-- Levitan `N`-almost periodicity of type `1` is closed under pointwise negation. -/
theorem IsLevitanNAlmostPeriodicType1.neg (hF : IsLevitanNAlmostPeriodicType1 F) :
    IsLevitanNAlmostPeriodicType1 (-F) := by
  rcases isLevitanNAlmostPeriodicType1_iff.mp hF with ⟨hcont, freqs, hF'⟩
  rw [isLevitanNAlmostPeriodicType1_iff]; refine ⟨hcont.neg, freqs, fun N hN ε hε ↦ ?_⟩
  rcases hF' N hN ε hε with ⟨k, hk, δ, hδ, hτ⟩
  refine ⟨k, hk, δ, hδ, fun τ hmod ↦ mem_almostPeriodSet_iff.mpr fun t ht ↦ ?_⟩
  rw [show (-F) (t + τ) - (-F) t = -(F (t + τ) - F t) by simp only [Pi.neg_apply]; abel, norm_neg]
  exact mem_almostPeriodSet_iff.mp (hτ τ hmod) t ht
/-- Levitan `N`-almost periodicity of type `1` is closed under pointwise subtraction. -/
theorem IsLevitanNAlmostPeriodicType1.sub (hF : IsLevitanNAlmostPeriodicType1 F)
    (hG : IsLevitanNAlmostPeriodicType1 G) : IsLevitanNAlmostPeriodicType1 (F - G) :=
  sub_eq_add_neg F G ▸ hF.add hG.neg
/-- Levitan `N`-almost periodicity of type `1` is closed under scalar multiplication. -/
theorem IsLevitanNAlmostPeriodicType1.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 Y]
    (c : 𝕜) (hF : IsLevitanNAlmostPeriodicType1 F) :
    IsLevitanNAlmostPeriodicType1 (c • F) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rcases isLevitanNAlmostPeriodicType1_iff.mp hF with ⟨hcont, freqs, hF'⟩
    rw [isLevitanNAlmostPeriodicType1_iff]
    refine ⟨continuous_const.smul hcont, freqs, fun N hN ε hε ↦ ?_⟩
    rcases hF' N hN (ε / ‖c‖) (div_pos hε hc_pos) with ⟨k, hk, δ, hδ, hτ⟩
    refine ⟨k, hk, δ, hδ, fun τ hmod ↦ mem_almostPeriodSet_iff.mpr fun t ht ↦ ?_⟩
    rw [show (c • F) (t + τ) - (c • F) t = c • (F (t + τ) - F t) by simp [smul_sub], norm_smul]
    exact (mul_le_mul_of_nonneg_left (mem_almostPeriodSet_iff.mp (hτ τ hmod) t ht)
      hc_pos.le).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

end AlgebraicClosure

/-- The `ℂ`-vector subspace of Levitan `N`-almost periodic functions of type `1` on `ℝ^n`. -/
def levitanNAlmostPeriodicType1Submodule (n : ℕ) (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] : Submodule ℂ (EuclideanSpace ℝ (Fin n) → Y) where
  carrier := {F | IsLevitanNAlmostPeriodicType1 F}
  zero_mem' := isLevitanNAlmostPeriodicType1_zero
  add_mem' hF hG := hF.add hG
  smul_mem' c _ hF := hF.smul c
/-- Membership in `levitanNAlmostPeriodicType1Submodule`. -/
@[simp] theorem mem_levitanNAlmostPeriodicType1Submodule_iff {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {F : EuclideanSpace ℝ (Fin n) → Y} :
    F ∈ levitanNAlmostPeriodicType1Submodule n Y ↔ IsLevitanNAlmostPeriodicType1 F := by rfl
/-- The `ℂ`-vector subspace of strongly Levitan `N`-almost periodic functions on `ℝ^n`. -/
def stronglyLevitanNAlmostPeriodicSubmodule (n : ℕ) (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] : Submodule ℂ (EuclideanSpace ℝ (Fin n) → Y) where
  carrier := {F | IsStronglyLevitanNAlmostPeriodic F}
  zero_mem' := isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic.mp
    isLevitanNAlmostPeriodicType1_zero
  add_mem' hF hG := isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic.mp
    ((isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic.mpr hF).add
      (isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic.mpr hG))
  smul_mem' c _ hF := isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic.mp
    ((isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic.mpr hF).smul c)
/-- Membership in `stronglyLevitanNAlmostPeriodicSubmodule`. -/
@[simp] theorem mem_stronglyLevitanNAlmostPeriodicSubmodule_iff {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {F : EuclideanSpace ℝ (Fin n) → Y} :
    F ∈ stronglyLevitanNAlmostPeriodicSubmodule n Y ↔ IsStronglyLevitanNAlmostPeriodic F := by rfl

/-! ### 4. Higher-Dimensional Bogolyubov Property `(S)`, Full Equivalence `(iii) ↔ (i)`, and
Single-Frequency Obstruction -/

/-- Higher-dimensional Bogolyubov property `(S)` on `ℝ^n`: for every relatively dense set
`A ⊆ ℝ^n` and every `δ > 0`, there exist `η > 0` and a finite frequency set `Ω ⊆ ℝ^n` such that
`{τ ∈ ℝ^n | ∀ ω ∈ Ω, ‖exp(i ⟨ω, τ⟩) - 1‖ < η} ⊆ A - A + A - A + closedBall 0 δ`. -/
def BogolyubovStatementS (n : ℕ) : Prop :=
  ∀ A : Set (EuclideanSpace ℝ (Fin n)), AlmostPeriodic.IsRelativelyDenseEuclid A →
    ∀ δ : ℝ, 0 < δ → ∃ (η : ℝ) (Ω : Finset (EuclideanSpace ℝ (Fin n))), 0 < η ∧
      {τ : EuclideanSpace ℝ (Fin n) |
        ∀ ω ∈ Ω, ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η} ⊆
        A - A + A - A + closedBall 0 δ
/-- Definitional equality for `BogolyubovStatementS`. -/
theorem bogolyubovStatementS_def (n : ℕ) :
    BogolyubovStatementS n =
      (∀ A : Set (EuclideanSpace ℝ (Fin n)), AlmostPeriodic.IsRelativelyDenseEuclid A →
        ∀ δ : ℝ, 0 < δ → ∃ (η : ℝ) (Ω : Finset (EuclideanSpace ℝ (Fin n))), 0 < η ∧
          {τ : EuclideanSpace ℝ (Fin n) |
            ∀ ω ∈ Ω, ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η} ⊆
            A - A + A - A + closedBall 0 δ) := by rfl
/-- Characterization of `BogolyubovStatementS`. -/
theorem bogolyubovStatementS_iff {n : ℕ} :
    BogolyubovStatementS n ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), AlmostPeriodic.IsRelativelyDenseEuclid A →
        ∀ δ : ℝ, 0 < δ → ∃ (η : ℝ) (Ω : Finset (EuclideanSpace ℝ (Fin n))), 0 < η ∧
          {τ : EuclideanSpace ℝ (Fin n) |
            ∀ ω ∈ Ω, ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η} ⊆
            A - A + A - A + closedBall 0 δ := by rfl
/-- Characterization of `BogolyubovStatementS` in terms of `AlmostPeriodic.bohrNeighborhood`. -/
theorem bogolyubovStatementS_iff_bohrNeighborhood {n : ℕ} :
    BogolyubovStatementS n ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), AlmostPeriodic.IsRelativelyDenseEuclid A →
        ∀ δ : ℝ, 0 < δ → ∃ (Ω : Finset (EuclideanSpace ℝ (Fin n))) (η : ℝ), 0 < η ∧
          AlmostPeriodic.bohrNeighborhood Ω η ⊆ A - A + A - A + closedBall 0 δ := by
  rw [bogolyubovStatementS_iff]
  refine forall_congr' fun A ↦ imp_congr_right fun _ ↦ forall_congr' fun δ ↦ imp_congr_right
    fun _ ↦ ⟨fun ⟨η, Ω, hη, hsub⟩ ↦ ⟨Ω, η, hη, ?_⟩, fun ⟨Ω, η, hη, hsub⟩ ↦ ⟨η, Ω, hη, ?_⟩⟩
  · rwa [AlmostPeriodic.bohrNeighborhood_def]
  · rwa [← AlmostPeriodic.bohrNeighborhood_def]
/-- Unpacked elementwise characterization of `BogolyubovStatementS`. -/
theorem bogolyubovStatementS_iff_exists {n : ℕ} :
    BogolyubovStatementS n ↔
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), AlmostPeriodic.IsRelativelyDenseEuclid A →
        ∀ δ : ℝ, 0 < δ → ∃ (η : ℝ) (Ω : Finset (EuclideanSpace ℝ (Fin n))), 0 < η ∧
          ∀ τ : EuclideanSpace ℝ (Fin n),
            (∀ ω ∈ Ω, ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η) →
            ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A,
              ∃ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) δ, τ = a₁ - a₂ + a₃ - a₄ + z := by
  rw [bogolyubovStatementS_iff]
  refine forall_congr' fun A ↦ imp_congr_right fun _ ↦ forall_congr' fun δ ↦ imp_congr_right
    fun _ ↦ exists_congr fun η ↦ exists_congr fun Ω ↦ and_congr_right fun _ ↦
      ⟨fun hsub τ hτ ↦ ?_, fun hex τ hτ ↦ ?_⟩
  · rcases Set.mem_add.mp (hsub hτ) with ⟨u, hu, z, hz, huz⟩
    rcases Set.mem_sub.mp hu with ⟨v, hv, a₄, ha₄, hva₄⟩
    rcases Set.mem_add.mp hv with ⟨w, hw, a₃, ha₃, hwa₃⟩
    rcases Set.mem_sub.mp hw with ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩
    exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, z, hz, by rw [← huz, ← hva₄, ← hwa₃, ← ha₁₂]⟩
  · rcases hex τ hτ with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, z, hz, rfl⟩
    exact Set.add_mem_add
      (Set.sub_mem_sub (Set.add_mem_add (Set.sub_mem_sub ha₁ ha₂) ha₃) ha₄) hz
/-- Higher-dimensional Bogolyubov property `(S)` holds in every dimension `n : ℕ`. -/
theorem bogolyubovStatementS_holds (n : ℕ) : BogolyubovStatementS n := by
  rw [bogolyubovStatementS_iff_exists]; intro A hA δ hδ
  rcases AlmostPeriodic.bogolyubov_euclidean hA hδ with ⟨Ω, η, hη, hbog⟩
  exact ⟨η, Ω, hη, fun τ hτ ↦ hbog τ (AlmostPeriodic.mem_bohrNeighborhood_iff.mpr hτ)⟩

section FullEquivalence
variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] {F G : EuclideanSpace ℝ (Fin n) → Y}

/-- Every Levitan `N`-almost periodic function on `ℝ^n` is Levitan `N`-almost periodic
of type `1`. -/
theorem IsLevitanNAlmostPeriodic.isLevitanNAlmostPeriodicType1
    (hF : IsLevitanNAlmostPeriodic F) : IsLevitanNAlmostPeriodicType1 F := by
  classical
  rcases isLevitanNAlmostPeriodic_iff.mp hF with ⟨hpre, E, hE⟩
  have hcont : Continuous F := (isLevitanPreAlmostPeriodic_iff.mp hpre).1
  refine isLevitanNAlmostPeriodicType1_of_finset_family hcont fun m ↦ ?_
  set Nm : ℝ := (m : ℝ) + 1; set εm : ℝ := 1 / ((m : ℝ) + 1)
  have hNm1 : 0 < Nm + 1 := by positivity
  have hεm : 0 < εm := by positivity
  rcases exists_shift_radius_almostPeriodSet hcont Nm hεm with ⟨δm, hδm_pos, hshift⟩
  rcases hE (Nm + 1) hNm1 (εm / 2) (half_pos hεm) with ⟨_, hsub_m, η₁, hη₁, hpm₁⟩
  rcases hE (Nm + 1) hNm1 η₁ hη₁ with ⟨_, _, η₂, hη₂, hpm₂⟩
  rcases hE (Nm + 1) hNm1 η₂ hη₂ with ⟨hdense₂, _, _⟩
  rcases (bogolyubovStatementS_iff_exists.mp (bogolyubovStatementS_holds n))
    (E η₂ (Nm + 1)) hdense₂ δm hδm_pos with ⟨θ, Ω, hθ, hbog⟩
  rcases AlmostPeriodic.bohrNeighborhoodModTwoPi_subset_bohrNeighborhood Ω hθ with
    ⟨δ', hδ'_pos, hmod_sub⟩
  let ρ : ℝ := δ' / ((n : ℝ) + 1)
  have hρ_pos : 0 < ρ := div_pos hδ'_pos (by positivity)
  refine ⟨fun j ↦ Ω.image (fun ω ↦ ω j), ρ, hρ_pos, fun τ hτ ↦ ?_⟩
  have hτ_mod : τ ∈ AlmostPeriodic.bohrNeighborhoodModTwoPi Ω δ' := by
    rw [AlmostPeriodic.mem_bohrNeighborhoodModTwoPi_iff]; intro ω hω
    choose q hq using fun j : Fin n ↦ hτ j (ω j) (Finset.mem_image_of_mem _ hω)
    refine ⟨∑ j : Fin n, q j, ?_⟩
    rw [show inner ℝ ω τ - 2 * Real.pi * ((∑ j : Fin n, q j : ℤ) : ℝ) =
        ∑ j : Fin n, (ω j * τ j - 2 * Real.pi * (q j : ℝ)) by
      rw [PiLp.inner_apply, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hq j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [ρ]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    nlinarith [hδ'_pos.le]
  rcases hbog τ (AlmostPeriodic.mem_bohrNeighborhood_iff.mp (hmod_sub hτ_mod)) with
    ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, ζ, hζ, rfl⟩
  have hα_E : a₁ - a₂ + a₃ - a₄ ∈ E (εm / 2) (Nm + 1) := by
    rw [show a₁ - a₂ + a₃ - a₄ = (a₁ - a₂) + (a₃ - a₄) by abel]
    exact (hpm₁ _ ((hpm₂ a₁ ha₁ a₂ ha₂).2) _ ((hpm₂ a₃ ha₃ a₄ ha₄).2)).1
  exact hshift (hsub_m hα_E) (by simpa [mem_closedBall_zero_iff] using hζ)

/-- Mutual equivalence of multi-dimensional Levitan `N`-almost periodicity and Marchenko's Levitan
`N`-almost periodicity of type `1`. -/
theorem isLevitanNAlmostPeriodic_iff_type1 :
    IsLevitanNAlmostPeriodic F ↔ IsLevitanNAlmostPeriodicType1 F :=
  ⟨IsLevitanNAlmostPeriodic.isLevitanNAlmostPeriodicType1,
   fun h ↦ h.isStronglyLevitanNAlmostPeriodic.isLevitanNAlmostPeriodic⟩
/-- Mutual equivalence of multi-dimensional Levitan `N`-almost periodicity and strong Levitan
`N`-almost periodicity in every dimension. -/
theorem isLevitanNAlmostPeriodic_iff_isStronglyLevitanNAlmostPeriodic :
    IsLevitanNAlmostPeriodic F ↔ IsStronglyLevitanNAlmostPeriodic F :=
  isLevitanNAlmostPeriodic_iff_type1.trans
    isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic
/-- Constant functions on `ℝ^n` are Levitan `N`-almost periodic. -/
theorem isLevitanNAlmostPeriodic_const (y₀ : Y) :
    IsLevitanNAlmostPeriodic (fun _ : EuclideanSpace ℝ (Fin n) ↦ y₀) :=
  isLevitanNAlmostPeriodic_iff_type1.mpr (isLevitanNAlmostPeriodicType1_const y₀)
/-- The zero function on `ℝ^n` is Levitan `N`-almost periodic. -/
@[simp] theorem isLevitanNAlmostPeriodic_zero :
    IsLevitanNAlmostPeriodic (0 : EuclideanSpace ℝ (Fin n) → Y) :=
  isLevitanNAlmostPeriodic_const 0
/-- Multi-dimensional Levitan `N`-almost periodicity is closed under pointwise addition. -/
theorem IsLevitanNAlmostPeriodic.add (hF : IsLevitanNAlmostPeriodic F)
    (hG : IsLevitanNAlmostPeriodic G) : IsLevitanNAlmostPeriodic (F + G) :=
  isLevitanNAlmostPeriodic_iff_type1.mpr
    ((isLevitanNAlmostPeriodic_iff_type1.mp hF).add (isLevitanNAlmostPeriodic_iff_type1.mp hG))
/-- Multi-dimensional Levitan `N`-almost periodicity is closed under pointwise negation. -/
theorem IsLevitanNAlmostPeriodic.neg (hF : IsLevitanNAlmostPeriodic F) :
    IsLevitanNAlmostPeriodic (-F) :=
  isLevitanNAlmostPeriodic_iff_type1.mpr (isLevitanNAlmostPeriodic_iff_type1.mp hF).neg
/-- Multi-dimensional Levitan `N`-almost periodicity is closed under pointwise subtraction. -/
theorem IsLevitanNAlmostPeriodic.sub (hF : IsLevitanNAlmostPeriodic F)
    (hG : IsLevitanNAlmostPeriodic G) : IsLevitanNAlmostPeriodic (F - G) :=
  sub_eq_add_neg F G ▸ hF.add hG.neg
/-- Multi-dimensional Levitan `N`-almost periodicity is closed under scalar multiplication. -/
theorem IsLevitanNAlmostPeriodic.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 Y]
    (c : 𝕜) (hF : IsLevitanNAlmostPeriodic F) : IsLevitanNAlmostPeriodic (c • F) :=
  isLevitanNAlmostPeriodic_iff_type1.mpr ((isLevitanNAlmostPeriodic_iff_type1.mp hF).smul c)

end FullEquivalence

/-- The `ℂ`-vector subspace of Levitan `N`-almost periodic functions on `ℝ^n`. -/
def levitanNAlmostPeriodicSubmodule (n : ℕ) (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] : Submodule ℂ (EuclideanSpace ℝ (Fin n) → Y) where
  carrier := {F | IsLevitanNAlmostPeriodic F}
  zero_mem' := isLevitanNAlmostPeriodic_zero
  add_mem' hF hG := hF.add hG
  smul_mem' c _ hF := hF.smul c
/-- Membership in `levitanNAlmostPeriodicSubmodule`. -/
@[simp] theorem mem_levitanNAlmostPeriodicSubmodule_iff {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {F : EuclideanSpace ℝ (Fin n) → Y} :
    F ∈ levitanNAlmostPeriodicSubmodule n Y ↔ IsLevitanNAlmostPeriodic F := by rfl

/-! ### 5. Single-Frequency (`k = 1`) Hyperplane Obstruction on `ℤ^n + closedBall 0 δ` -/

section HyperplaneObstruction

private lemma exists_orthogonal_coord_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (ω : EuclideanSpace ℝ (Fin n)) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (j₀ : Fin n), inner ℝ ω v = 0 ∧ v j₀ ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congr_arg Fin.val h)
  by_cases hω₀ : ω i₀ = 0
  · refine ⟨EuclideanSpace.single i₀ (1 : ℝ), i₀, ?_, ?_⟩
    · simp [EuclideanSpace.inner_single_right, hω₀]
    · simp [i₀]
  · refine ⟨ω i₁ • EuclideanSpace.single i₀ (1 : ℝ) -
        ω i₀ • EuclideanSpace.single i₁ (1 : ℝ), i₁, ?_, ?_⟩
    · simp only [inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real]; ring
    · simp [hne.symm, hω₀]

/-- For `n ≥ 2` and `δ < 1 / 4`, no single-frequency (`k = 1`) chordal Bohr set in `ℝ^n` of
positive radius `η > 0` is contained in `ℤ^n + closedBall 0 δ`. -/
theorem no_single_frequency_bohr_subset_intLattice_nhd {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ : δ < 1 / 4) (ω : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η) :
    ¬ ({τ : EuclideanSpace ℝ (Fin n) |
        ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η} ⊆
      {m : EuclideanSpace ℝ (Fin n) | ∀ j, ∃ z : ℤ, m j = z} + closedBall 0 δ) := by
  rcases exists_orthogonal_coord_ne_zero hn ω with ⟨v, j₀, horth, hvj₀⟩
  let τ : EuclideanSpace ℝ (Fin n) := (2 * v j₀)⁻¹ • v
  intro hsub
  have hτ_mem : τ ∈ {x : EuclideanSpace ℝ (Fin n) |
      ‖Complex.exp (Complex.I * (inner ℝ ω x : ℂ)) - 1‖ < η} := by
    simp [τ, inner_smul_right, horth, hη]
  rcases Set.mem_add.mp (hsub hτ_mem) with ⟨m, hm, u, hu, hmu⟩
  rcases hm j₀ with ⟨z, hz⟩
  have hτj₀ : τ j₀ = 1 / 2 := by change (2 * v j₀)⁻¹ * v j₀ = 1 / 2; field_simp [hvj₀]
  have huj₀_eq : u j₀ = 1 / 2 - (z : ℝ) := by
    have hcoord := congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x j₀) hmu
    simp only [PiLp.add_apply, hz, hτj₀] at hcoord; linarith
  have huj₀_le : |u j₀| ≤ δ := by
    have hub : ‖u‖ ≤ δ := by simpa [mem_closedBall_zero_iff] using hu
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u j₀).trans hub
  have h1 : |1 / 2 - (z : ℝ)| < 1 / 4 := (huj₀_eq ▸ huj₀_le).trans_lt hδ
  have hlo : (1 : ℤ) < 4 * z :=
    (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [(abs_lt.mp h1).2])
  have hhi : 4 * z < (3 : ℤ) :=
    (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [(abs_lt.mp h1).1])
  omega

/-- For `n ≥ 2` and `δ < 1 / 4`, no single-frequency (`k = 1`) modulo-`2π` Bohr strip in `ℝ^n` of
positive width `η₀ > 0` is contained in `ℤ^n + closedBall 0 δ`. -/
theorem no_single_frequency_modTwoPi_subset_intLattice_nhd {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ : δ < 1 / 4) (ω : EuclideanSpace ℝ (Fin n)) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ¬ ({τ : EuclideanSpace ℝ (Fin n) |
        ∃ m : ℤ, |inner ℝ ω τ - 2 * Real.pi * (m : ℝ)| ≤ η₀} ⊆
      {m : EuclideanSpace ℝ (Fin n) | ∀ j, ∃ z : ℤ, m j = z} + closedBall 0 δ) := by
  rcases AlmostPeriodic.bohrNeighborhood_subset_bohrNeighborhoodModTwoPi {ω} hη₀ with
    ⟨η, hη, hsub_bohr⟩
  intro hsub
  refine no_single_frequency_bohr_subset_intLattice_nhd hn hδ ω hη fun τ hτ ↦ hsub ?_
  have hmem : τ ∈ AlmostPeriodic.bohrNeighborhood {ω} η := by
    rw [AlmostPeriodic.mem_bohrNeighborhood_iff]; intro ξ hξ; rwa [Finset.mem_singleton.mp hξ]
  exact AlmostPeriodic.mem_bohrNeighborhoodModTwoPi_iff.mp (hsub_bohr hmem) ω
    (Finset.mem_singleton_self ω)

end HyperplaneObstruction

end Papers.arxiv_2209_13576
