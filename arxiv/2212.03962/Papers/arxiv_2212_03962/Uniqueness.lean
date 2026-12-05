module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erin George, Yotam Yaniv, Deanna Needell, "Multi-Randomized Kaczmarz for Latent Class
Regression", arXiv:2212.03962v1 (2022-12-07), https://arxiv.org/abs/2212.03962. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_03962.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Structural Consequences of Uniqueness up to Relabeling

Develops the linear-algebraic and geometric consequences of Assumption 1 (`IsUniqueUpToRelabeling`)
for consistent multi-class linear systems in positive ambient dimension `0 < d`:

- Pairwise distinctness of the class solutions `x_star i ≠ x_star j` for `i ≠ j`
  (`pairwise_ne_of_isUniqueUpToRelabeling`).
- Nonemptiness of the row set `0 < m` (`nonempty_rows_of_isUniqueUpToRelabeling`).
- Pure class-`i` row subsets `pureClassRows` (rows belonging solely to class `i`), pairwise
  disjointness, full-rank spanning property (`span_pureClassRows_eq_top`), and nonemptiness
  (`pureClassRows_nonempty`).
- Exact separation threshold `ε_sep > 0` (`exists_mrk_sep_threshold`): whenever
  `mrkSqError x_star x < ε_sep`, `mrkSelectMin` always chooses a true class containing the sampled
  row, and on every pure class-`i` row `mrkSelectMin` selects `i` deterministically.
- Zero residual characterization of `mrkMinStepNorm`: `mrkMinStepNorm M b x = 0` holds iff `x`
  relabels `x_star` (`exists_perm_of_mrkMinStepNorm_eq_zero`), implying positive minimum on compact
  non-basin subsets.
- A concrete non-degenerate two-class overdetermined witness in `ℝ^2` (`6 × 2` matrix,
  `exists_nondegenerate_mrk_system`).

## Main declarations

- `Papers.arxiv_2212_03962.pureClassRows`
- `Papers.arxiv_2212_03962.pairwise_ne_of_isUniqueUpToRelabeling`
- `Papers.arxiv_2212_03962.nonempty_rows_of_isUniqueUpToRelabeling`
- `Papers.arxiv_2212_03962.span_pureClassRows_eq_top`
- `Papers.arxiv_2212_03962.exists_mrk_sep_threshold`
- `Papers.arxiv_2212_03962.exists_perm_of_mrkMinStepNorm_eq_zero`
- `Papers.arxiv_2212_03962.exists_nondegenerate_mrk_system`

## Source correspondence

- `AsilomarArxivVersion.tex`:
  - Section 2 (Assumption 1, `asm:unique`, consequences): `pairwise_ne_of_isUniqueUpToRelabeling`,
    `span_pureClassRows_eq_top`.
  - Section 3.1 (Proof of Theorem 1, `thm:cond_exp_conv`, lines 161–175):
    `exists_mrk_sep_threshold`.
  - Section 3.2 (Proof of Theorem 2, `thm:almost_sure`, line 263):
    `exists_perm_of_mrkMinStepNorm_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2212_03962

open scoped InnerProductSpace

section UniquenessConsequences

variable {n d m : ℕ}

private lemma inner_toLp_left_uniq (a : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 a, v⟫_ℝ = a ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma exists_vector_norm_gt (hd : 0 < d) (x_star : MRKState n d) :
    ∃ z : EuclideanSpace ℝ (Fin d), ∀ k : Fin (n + 1), ‖x_star k‖ < ‖z‖ := by
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 1) ↦ ‖x_star k‖
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨(R + 1) • e₀, fun k ↦ ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖x_star k‖)
    (Finset.mem_univ (0 : Fin (n + 1))))
  have hnorm : ‖(R + 1) • e₀‖ = R + 1 := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by linarith)]
  rw [hnorm]
  have hk : ‖x_star k‖ ≤ R := Finset.le_sup' (fun j ↦ ‖x_star j‖) (Finset.mem_univ k)
  linarith

/-- Under `IsConsistentMultiSystem` and `IsUniqueUpToRelabeling` in positive dimension `0 < d`,
distinct class indices must have distinct solution vectors: `x_star i ≠ x_star j` whenever
`i ≠ j`. -/
theorem pairwise_ne_of_isUniqueUpToRelabeling (hd : 0 < d) {M : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {x_star : MRKState n d} (hcons : IsConsistentMultiSystem M b x_star)
    (huniq : IsUniqueUpToRelabeling M b x_star) {i j : Fin (n + 1)} (hij : i ≠ j) :
    x_star i ≠ x_star j := by
  intro heq
  obtain ⟨z, hz⟩ := exists_vector_norm_gt hd x_star
  let y : MRKState n d := Function.update x_star j z
  have hy_cons : IsConsistentMultiSystem M b y := fun ℓ ↦ by
    obtain ⟨k, hk⟩ := hcons ℓ
    by_cases hkj : k = j
    · refine ⟨i, ?_⟩
      dsimp only [y]
      rw [isInClass_iff, Function.update_of_ne hij]
      rw [isInClass_iff] at hk
      rwa [heq, ← hkj]
    · refine ⟨k, ?_⟩
      dsimp only [y]
      rw [isInClass_iff, Function.update_of_ne hkj]
      exact (isInClass_iff M b x_star ℓ k).mp hk
  obtain ⟨σ, hσ⟩ := huniq.exists_eq_comp hy_cons
  have hyj : y j = z := Function.update_self j z x_star
  have hyj' : y j = x_star (σ j) := congrFun hσ j
  have hlt := hz (σ j)
  rw [← hyj, hyj'] at hlt
  exact lt_irrefl _ hlt

/-- Under `IsUniqueUpToRelabeling` in positive dimension `0 < d`, the combined system has at least
one row (`0 < m`). -/
theorem nonempty_rows_of_isUniqueUpToRelabeling (hd : 0 < d) {M : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {x_star : MRKState n d} (huniq : IsUniqueUpToRelabeling M b x_star) :
    0 < m := by
  by_contra hm0
  have hm : m = 0 := Nat.eq_zero_of_not_pos hm0
  subst hm
  obtain ⟨z, hz⟩ := exists_vector_norm_gt hd x_star
  let y : MRKState n d := fun _ ↦ z
  have hy_cons : IsConsistentMultiSystem M b y := fun ℓ ↦ Fin.elim0 ℓ
  obtain ⟨σ, hσ⟩ := huniq.exists_eq_comp hy_cons
  have h0 : z = x_star (σ 0) := congrFun hσ 0
  have hlt := hz (σ 0)
  rw [← h0] at hlt
  exact lt_irrefl _ hlt

/-- The subset of rows belonging solely to class `i`: rows `ℓ` satisfying
`IsInClass M b x_star ℓ i` and `¬ IsInClass M b x_star ℓ j` for all `j ≠ i`. -/
noncomputable def pureClassRows (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x_star : MRKState n d) (i : Fin (n + 1)) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun ℓ ↦ IsInClass M b x_star ℓ i ∧ ∀ j ≠ i, ¬ IsInClass M b x_star ℓ j)
    (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_pureClassRows {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x_star : MRKState n d} {i : Fin (n + 1)} {ℓ : Fin m} :
    ℓ ∈ pureClassRows M b x_star i ↔
      IsInClass M b x_star ℓ i ∧ ∀ j ≠ i, ¬ IsInClass M b x_star ℓ j := by
  classical
  simp [pureClassRows]

/-- Pure class-`i` row subsets are pairwise disjoint across distinct classes `i ≠ j`. -/
theorem pureClassRows_disjoint (M : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x_star : MRKState n d) {i j : Fin (n + 1)} (hij : i ≠ j) :
    Disjoint (pureClassRows M b x_star i) (pureClassRows M b x_star j) := by
  rw [Finset.disjoint_left]
  intro ℓ hi hj
  rw [mem_pureClassRows] at hi hj
  exact hi.2 j hij.symm hj.1

/-- Under `IsConsistentMultiSystem` and `IsUniqueUpToRelabeling`, for every class `i`, the rows
solely in class `i` (`pureClassRows M b x_star i`) span `EuclideanSpace ℝ (Fin d)`. -/
theorem span_pureClassRows_eq_top {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x_star : MRKState n d} (hcons : IsConsistentMultiSystem M b x_star)
    (huniq : IsUniqueUpToRelabeling M b x_star) (i : Fin (n + 1)) :
    Submodule.span ℝ ((fun ℓ ↦ WithLp.toLp 2 (M ℓ)) ''
      ((pureClassRows M b x_star i : Finset (Fin m)) : Set (Fin m))) = ⊤ := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun ℓ ↦ WithLp.toLp 2 (M ℓ)) ''
      ((pureClassRows M b x_star i : Finset (Fin m)) : Set (Fin m)))
  change S = ⊤
  by_contra hne
  have hex_u : ∃ u : EuclideanSpace ℝ (Fin d), u ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun u _ ↦ hall u)
  obtain ⟨u, hu⟩ := hex_u
  let v : EuclideanSpace ℝ (Fin d) := u - S.starProjection u
  have hv_ne : v ≠ 0 := fun h0 ↦ hu (sub_eq_zero.mp h0 ▸ S.starProjection_apply_mem u)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_orth : v ∈ Sᗮ := S.sub_starProjection_mem_orthogonal u
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 1) ↦ ‖x_star k‖
  let t : ℝ := (R + ‖x_star i‖ + 1) / ‖v‖
  have ht_pos : 0 < t := by
    have hR : 0 ≤ R := (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖x_star k‖)
      (Finset.mem_univ (0 : Fin (n + 1))))
    exact div_pos (by positivity) hv_pos
  let z : EuclideanSpace ℝ (Fin d) := x_star i + t • v
  have hz_norm : ∀ k : Fin (n + 1), ‖x_star k‖ < ‖z‖ := fun k ↦ by
    have htv : ‖t • v‖ = R + ‖x_star i‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      field_simp [hv_pos.ne']
    have htri : ‖t • v‖ - ‖x_star i‖ ≤ ‖z‖ := by
      have := norm_sub_le (x_star i + t • v) (x_star i)
      simpa [z] using this
    have hk : ‖x_star k‖ ≤ R := Finset.le_sup' (fun j ↦ ‖x_star j‖) (Finset.mem_univ k)
    linarith
  let y : MRKState n d := Function.update x_star i z
  have hy_cons : IsConsistentMultiSystem M b y := fun ℓ ↦ by
    by_cases hpure : ℓ ∈ pureClassRows M b x_star i
    · refine ⟨i, ?_⟩
      dsimp only [y]
      rw [isInClass_iff, Function.update_self]
      have horth : M ℓ ⬝ᵥ v.ofLp = 0 := by
        rw [← inner_toLp_left_uniq, real_inner_comm]
        exact (Submodule.mem_orthogonal' _ _).mp hv_orth _
          (Submodule.subset_span ⟨ℓ, Finset.mem_coe.mpr hpure, rfl⟩)
      have hℓi : M ℓ ⬝ᵥ (x_star i).ofLp = b ℓ :=
        (isInClass_iff M b x_star ℓ i).mp (mem_pureClassRows.mp hpure).1
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, horth,
        mul_zero, add_zero, hℓi]
    · have hex_other : ∃ j : Fin (n + 1), j ≠ i ∧ IsInClass M b x_star ℓ j := by
        obtain ⟨k, hk⟩ := hcons ℓ
        by_cases hki : k = i
        · subst hki
          by_contra hnone
          push Not at hnone
          exact hpure (mem_pureClassRows.mpr ⟨hk, hnone⟩)
        · exact ⟨k, hki, hk⟩
      obtain ⟨j, hji, hj⟩ := hex_other
      exact ⟨j, by dsimp only [y]; rw [isInClass_iff, Function.update_of_ne hji]; exact hj⟩
  obtain ⟨σ, hσ⟩ := huniq.exists_eq_comp hy_cons
  have hyi : y i = z := Function.update_self i z x_star
  have hyi' : y i = x_star (σ i) := congrFun hσ i
  have hlt := hz_norm (σ i)
  rw [← hyi, hyi'] at hlt
  exact lt_irrefl _ hlt

/-- Under `IsConsistentMultiSystem` and `IsUniqueUpToRelabeling` in positive dimension `0 < d`,
every class `i` has at least one pure row in `pureClassRows M b x_star i`. -/
theorem pureClassRows_nonempty (hd : 0 < d) {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x_star : MRKState n d} (hcons : IsConsistentMultiSystem M b x_star)
    (huniq : IsUniqueUpToRelabeling M b x_star) (i : Fin (n + 1)) :
    (pureClassRows M b x_star i).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hspan := span_pureClassRows_eq_top hcons huniq i
  rw [hemp, Finset.coe_empty, Set.image_empty, Submodule.span_empty] at hspan
  have htop : (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ∈
      (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    rw [hspan]; exact Submodule.mem_top
  rw [Submodule.mem_bot] at htop
  have h1 : (1 : ℝ) = 0 := by
    have := congr_fun (congr_arg WithLp.ofLp htop) ⟨0, hd⟩
    simp at this
  exact one_ne_zero h1

/-- **Separation threshold**: for any consistent multi-class system `(M, b)` with nonzero rows,
there exists `ε_sep > 0` such that whenever `mrkSqError x_star x < ε_sep`:
1. for every row `ℓ`, the selected class `mrkSelectMin M b x ℓ` genuinely contains `ℓ`; and
2. for every pure class-`i` row `ℓ ∈ pureClassRows M b x_star i`, `mrkSelectMin M b x ℓ = i`. -/
theorem exists_mrk_sep_threshold {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) {b : Fin m → ℝ} {x_star : MRKState n d}
    (hcons : IsConsistentMultiSystem M b x_star) :
    ∃ ε_sep : ℝ, 0 < ε_sep ∧
      ∀ x : MRKState n d, mrkSqError x_star x < ε_sep →
        (∀ ℓ : Fin m, IsInClass M b x_star ℓ (mrkSelectMin M b x ℓ)) ∧
        (∀ i : Fin (n + 1), ∀ ℓ ∈ pureClassRows M b x_star i,
          mrkSelectMin M b x ℓ = i) := by
  classical
  let pairs : Finset (Fin m × Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p ↦ IsInClass M b x_star p.1 p.2.1 ∧ ¬ IsInClass M b x_star p.1 p.2.2
  let gap : Fin m × Fin (n + 1) × Fin (n + 1) → ℝ := fun p ↦
    |M p.1 ⬝ᵥ (x_star p.2.1).ofLp - M p.1 ⬝ᵥ (x_star p.2.2).ofLp| / ‖WithLp.toLp 2 (M p.1)‖
  have hgap_pos : ∀ p ∈ pairs, 0 < gap p := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    have hp_in := (isInClass_iff M b x_star p.1 p.2.1).mp hp.2.1
    have hp_out : M p.1 ⬝ᵥ (x_star p.2.2).ofLp ≠ b p.1 := by
      simpa [isInClass_iff] using hp.2.2
    have hdiff_ne : M p.1 ⬝ᵥ (x_star p.2.1).ofLp - M p.1 ⬝ᵥ (x_star p.2.2).ofLp ≠ 0 := by
      rw [hp_in]; exact sub_ne_zero.mpr (Ne.symm hp_out)
    have hnorm_pos : 0 < ‖WithLp.toLp 2 (M p.1)‖ := norm_pos_iff.mpr fun h0 ↦
      hM p.1 (funext fun j ↦ congr_fun (congr_arg WithLp.ofLp h0) j)
    exact div_pos (abs_pos.mpr hdiff_ne) hnorm_pos
  let g_min : ℝ := if hp : pairs.Nonempty then pairs.inf' hp gap else 1
  have hg_pos : 0 < g_min := by
    dsimp only [g_min]; split_ifs with hp
    · rw [Finset.lt_inf'_iff]; exact fun p hpm ↦ hgap_pos p hpm
    · exact one_pos
  let ε_sep : ℝ := g_min ^ 2 / 2
  refine ⟨ε_sep, by positivity, fun x hx ↦ ?_⟩
  have hclass_all : ∀ ℓ : Fin m, IsInClass M b x_star ℓ (mrkSelectMin M b x ℓ) := by
    intro ℓ
    by_contra hnot
    obtain ⟨i, hi⟩ := hcons ℓ
    let j : Fin (n + 1) := mrkSelectMin M b x ℓ
    have hij : i ≠ j := fun heq ↦ hnot (by dsimp only [j] at heq; rw [← heq]; exact hi)
    have hpair_mem : (ℓ, i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hnot⟩
    have hp_ne : pairs.Nonempty := ⟨(ℓ, i, j), hpair_mem⟩
    have hg_le : g_min ≤ gap (ℓ, i, j) := by
      dsimp only [g_min]; rw [dite_eq_left hp_ne]
      exact Finset.inf'_le _ hpair_mem
    have hsum_sq : ‖x i - x_star i‖ ^ 2 + ‖x j - x_star j‖ ^ 2 ≤ mrkSqError x_star x := by
      rw [mrkSqError_def]
      calc ‖x i - x_star i‖ ^ 2 + ‖x j - x_star j‖ ^ 2
          = ∑ k ∈ ({i, j} : Finset (Fin (n + 1))), ‖x k - x_star k‖ ^ 2 := by
              rw [Finset.sum_pair hij]
        _ ≤ ∑ k : Fin (n + 1), ‖x k - x_star k‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _
    have hnorm_sum_sq : (‖x i - x_star i‖ + ‖x j - x_star j‖) ^ 2 < g_min ^ 2 := by
      have hsq2 : (‖x i - x_star i‖ + ‖x j - x_star j‖) ^ 2 ≤
          2 * (‖x i - x_star i‖ ^ 2 + ‖x j - x_star j‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x i - x_star i‖ - ‖x j - x_star j‖)]
      have hlt2 : 2 * mrkSqError x_star x < g_min ^ 2 := by
        dsimp only [ε_sep] at hx; linarith
      linarith
    have hnorm_sum : ‖x i - x_star i‖ + ‖x j - x_star j‖ < g_min :=
      (sq_lt_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hg_pos.le).mp hnorm_sum_sq
    have hres_i : mrkResidual M b x ℓ i ≤ ‖x i - x_star i‖ := mrkResidual_le_norm_sub hi
    have hnorm_pos : 0 < ‖WithLp.toLp 2 (M ℓ)‖ := norm_pos_iff.mpr fun h0 ↦
      hM ℓ (funext fun k ↦ congr_fun (congr_arg WithLp.ofLp h0) k)
    have hres_j : gap (ℓ, i, j) - ‖x j - x_star j‖ ≤ mrkResidual M b x ℓ j := by
      have htri_num :
          |M ℓ ⬝ᵥ (x_star i).ofLp - M ℓ ⬝ᵥ (x_star j).ofLp| ≤
            |M ℓ ⬝ᵥ (x j).ofLp - b ℓ| + |M ℓ ⬝ᵥ (x j - x_star j).ofLp| := by
        have hid : M ℓ ⬝ᵥ (x_star i).ofLp - M ℓ ⬝ᵥ (x_star j).ofLp =
            -(M ℓ ⬝ᵥ (x j).ofLp - b ℓ) + M ℓ ⬝ᵥ (x j - x_star j).ofLp := by
          rw [(isInClass_iff M b x_star ℓ i).mp hi, WithLp.ofLp_sub, dotProduct_sub]; ring
        rw [hid]
        calc |-(M ℓ ⬝ᵥ (x j).ofLp - b ℓ) + M ℓ ⬝ᵥ (x j - x_star j).ofLp|
            ≤ |-(M ℓ ⬝ᵥ (x j).ofLp - b ℓ)| + |M ℓ ⬝ᵥ (x j - x_star j).ofLp| := abs_add_le _ _
          _ = |M ℓ ⬝ᵥ (x j).ofLp - b ℓ| + |M ℓ ⬝ᵥ (x j - x_star j).ofLp| := by rw [abs_neg]
      have hdiv : gap (ℓ, i, j) ≤
          mrkResidual M b x ℓ j + |M ℓ ⬝ᵥ (x j - x_star j).ofLp| / ‖WithLp.toLp 2 (M ℓ)‖ := by
        dsimp only [gap]
        rw [mrkResidual_def, ← add_div]
        exact div_le_div_of_nonneg_right htri_num hnorm_pos.le
      have hcs : |M ℓ ⬝ᵥ (x j - x_star j).ofLp| / ‖WithLp.toLp 2 (M ℓ)‖ ≤ ‖x j - x_star j‖ := by
        rw [← inner_toLp_left_uniq, div_le_iff₀ hnorm_pos]
        exact (abs_real_inner_le_norm (WithLp.toLp 2 (M ℓ)) (x j - x_star j)).trans_eq
          (mul_comm _ _)
      linarith
    have hlt_res : mrkResidual M b x ℓ i < mrkResidual M b x ℓ j := by linarith
    have hle_res : mrkResidual M b x ℓ j ≤ mrkResidual M b x ℓ i :=
      mrkResidual_mrkSelectMin_le M b x ℓ i
    exact not_lt_of_ge hle_res hlt_res
  refine ⟨hclass_all, fun i ℓ hℓ ↦ ?_⟩
  have hmem := mem_pureClassRows.mp hℓ
  by_contra hne
  exact hmem.2 (mrkSelectMin M b x ℓ) hne (hclass_all ℓ)

/-- Under `IsUniqueUpToRelabeling` (`0 < m` and nonzero rows), `mrkMinStepNorm M b x = 0` holds
only if `x = x_star ∘ σ` for some permutation `σ : Equiv.Perm (Fin (n + 1))`. -/
theorem exists_perm_of_mrkMinStepNorm_eq_zero (hm : 0 < m) {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) {b : Fin m → ℝ} {x_star : MRKState n d}
    (huniq : IsUniqueUpToRelabeling M b x_star) {x : MRKState n d}
    (hx : mrkMinStepNorm M b x = 0) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), x = x_star ∘ σ := by
  have hy_cons : IsConsistentMultiSystem M b x := fun ℓ ↦ by
    rw [mrkMinStepNorm_of_pos hm] at hx
    have hsup_le : (Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin (n + 1) ↦ mrkResidual M b x ℓ i) ≤ 0 := by
      have := Finset.le_sup' (f := fun ℓ' : Fin m ↦ Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin (n + 1) ↦ mrkResidual M b x ℓ' i) (Finset.mem_univ ℓ)
      linarith
    have hmin_eq : (Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin (n + 1) ↦ mrkResidual M b x ℓ i) = 0 :=
      le_antisymm hsup_le ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ mrkResidual_nonneg M b x ℓ i)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin (n + 1) ↦ mrkResidual M b x ℓ i)
    have hres0 : mrkResidual M b x ℓ i = 0 := by linarith
    have hnorm_pos : 0 < ‖WithLp.toLp 2 (M ℓ)‖ := norm_pos_iff.mpr fun h0 ↦
      hM ℓ (funext fun k ↦ congr_fun (congr_arg WithLp.ofLp h0) k)
    rw [mrkResidual_def, div_eq_zero_iff, abs_eq_zero] at hres0
    rcases hres0 with heq | hzero
    · exact ⟨i, by rw [isInClass_iff]; exact sub_eq_zero.mp heq⟩
    · exact absurd hzero hnorm_pos.ne'
  exact huniq.exists_eq_comp hy_cons

end UniquenessConsequences

/-! ### 2. Concrete Non-Degenerate Two-Class Witness -/

section Witness

/-- Concrete non-degenerate two-class overdetermined system in `ℝ^2` (`n = 1, d = 2, m = 6`)
with uniform row sampling `D` satisfying all standing assumptions (`0 < d`, `∀ ℓ, M ℓ ≠ 0`,
`∀ ℓ, 0 < D ℓ`, `IsConsistentMultiSystem`, `IsUniqueUpToRelabeling`, pairwise distinctness, and
full-rank pure class subsets). -/
theorem exists_nondegenerate_mrk_system :
    ∃ (M : Matrix (Fin 6) (Fin 2) ℝ) (b : Fin 6 → ℝ) (D : PMF (Fin 6)) (x_star : MRKState 1 2),
      (∀ ℓ : Fin 6, M ℓ ≠ 0) ∧ (∀ ℓ : Fin 6, 0 < D ℓ) ∧
        IsConsistentMultiSystem M b x_star ∧ IsUniqueUpToRelabeling M b x_star ∧
        x_star 0 ≠ x_star 1 := by
  let M : Matrix (Fin 6) (Fin 2) ℝ := Matrix.of fun ℓ j ↦
    match ℓ, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 1
    | 2, 0 => 1 | 2, 1 => 2
    | 3, 0 => 1 | 3, 1 => 0
    | 4, 0 => 0 | 4, 1 => 1
    | 5, 0 => 2 | 5, 1 => 1
  let b : Fin 6 → ℝ := fun ℓ ↦
    match ℓ with
    | 0 => 1 | 1 => 0 | 2 => 1
    | 3 => 0 | 4 => 1 | 5 => 1
  let D : PMF (Fin 6) := PMF.ofFintype (fun _ ↦ (6 : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j ↦ match j with | 0 => 1 | 1 => 0)
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j ↦ match j with | 0 => 0 | 1 => 1)
  let x_star : MRKState 1 2 := fun i ↦ match i with | 0 => x₀ | 1 => x₁
  have hM : ∀ ℓ : Fin 6, M ℓ ≠ 0 := fun ℓ h0 ↦ by
    have h00 := congr_fun h0 0
    have h01 := congr_fun h0 1
    fin_cases ℓ <;>
      (dsimp only at h00 h01; solve | norm_num [M] at h00 | norm_num [M] at h01)
  have hD : ∀ ℓ : Fin 6, 0 < D ℓ := fun ℓ ↦ by simp [D]
  have hcons : IsConsistentMultiSystem M b x_star := fun ℓ ↦ by
    fin_cases ℓ <;> dsimp only <;>
      solve
        | (refine ⟨0, ?_⟩; simp [isInClass_iff, M, b, x_star, x₀, dotProduct, Fin.sum_univ_two])
        | (refine ⟨1, ?_⟩; simp [isInClass_iff, M, b, x_star, x₁, dotProduct, Fin.sum_univ_two])
  have hne : x_star 0 ≠ x_star 1 := fun h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [x_star, x₀, x₁] at this
  have huniq : IsUniqueUpToRelabeling M b x_star := by
    intro y hy
    have h0_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
        ((M 0 ⬝ᵥ z.ofLp = b 0 ∧ M 1 ⬝ᵥ z.ofLp = b 1) ∨
         (M 0 ⬝ᵥ z.ofLp = b 0 ∧ M 2 ⬝ᵥ z.ofLp = b 2) ∨
         (M 1 ⬝ᵥ z.ofLp = b 1 ∧ M 2 ⬝ᵥ z.ofLp = b 2)) → z = x₀ := fun z hz ↦ by
      apply WithLp.ofLp_injective 2
      ext j
      rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        simp [M, b, dotProduct, Fin.sum_univ_two] at ha hb <;>
        fin_cases j <;> simp [x₀] <;> linarith
    have h1_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
        ((M 3 ⬝ᵥ z.ofLp = b 3 ∧ M 4 ⬝ᵥ z.ofLp = b 4) ∨
         (M 3 ⬝ᵥ z.ofLp = b 3 ∧ M 5 ⬝ᵥ z.ofLp = b 5) ∨
         (M 4 ⬝ᵥ z.ofLp = b 4 ∧ M 5 ⬝ᵥ z.ofLp = b 5)) → z = x₁ := fun z hz ↦ by
      apply WithLp.ofLp_injective 2
      ext j
      rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        simp [M, b, dotProduct, Fin.sum_univ_two] at ha hb <;>
        fin_cases j <;> simp [x₁] <;> linarith
    have hx₀_hit : y 0 = x₀ ∨ y 1 = x₀ := by
      obtain ⟨i₀, hi₀⟩ := hy 0
      obtain ⟨i₁, hi₁⟩ := hy 1
      obtain ⟨i₂, hi₂⟩ := hy 2
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂
      · exact Or.inl (h0_eq _ (Or.inl ⟨hi₀, hi₁⟩))
      · exact Or.inl (h0_eq _ (Or.inl ⟨hi₀, hi₁⟩))
      · exact Or.inl (h0_eq _ (Or.inr (Or.inl ⟨hi₀, hi₂⟩)))
      · exact Or.inr (h0_eq _ (Or.inr (Or.inr ⟨hi₁, hi₂⟩)))
      · exact Or.inl (h0_eq _ (Or.inr (Or.inr ⟨hi₁, hi₂⟩)))
      · exact Or.inr (h0_eq _ (Or.inr (Or.inl ⟨hi₀, hi₂⟩)))
      · exact Or.inr (h0_eq _ (Or.inl ⟨hi₀, hi₁⟩))
      · exact Or.inr (h0_eq _ (Or.inl ⟨hi₀, hi₁⟩))
    have hx₁_hit : y 0 = x₁ ∨ y 1 = x₁ := by
      obtain ⟨i₃, hi₃⟩ := hy 3
      obtain ⟨i₄, hi₄⟩ := hy 4
      obtain ⟨i₅, hi₅⟩ := hy 5
      fin_cases i₃ <;> fin_cases i₄ <;> fin_cases i₅
      · exact Or.inl (h1_eq _ (Or.inl ⟨hi₃, hi₄⟩))
      · exact Or.inl (h1_eq _ (Or.inl ⟨hi₃, hi₄⟩))
      · exact Or.inl (h1_eq _ (Or.inr (Or.inl ⟨hi₃, hi₅⟩)))
      · exact Or.inr (h1_eq _ (Or.inr (Or.inr ⟨hi₄, hi₅⟩)))
      · exact Or.inl (h1_eq _ (Or.inr (Or.inr ⟨hi₄, hi₅⟩)))
      · exact Or.inr (h1_eq _ (Or.inr (Or.inl ⟨hi₃, hi₅⟩)))
      · exact Or.inr (h1_eq _ (Or.inl ⟨hi₃, hi₄⟩))
      · exact Or.inr (h1_eq _ (Or.inl ⟨hi₃, hi₄⟩))
    rcases hx₀_hit with hy0 | hy1 <;> rcases hx₁_hit with hy0' | hy1'
    · exact absurd (hy0.symm.trans hy0') hne
    · refine ⟨Equiv.refl _, fun i ↦ ?_⟩
      fin_cases i <;> simp [x_star, hy0, hy1']
    · refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
      fin_cases i <;> simp [x_star, hy1, hy0']
    · exact absurd (hy1.symm.trans hy1') hne
  exact ⟨M, b, D, x_star, hM, hD, hcons, huniq, hne⟩

end Witness

end Papers.arxiv_2212_03962
