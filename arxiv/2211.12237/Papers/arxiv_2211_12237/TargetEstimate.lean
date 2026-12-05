module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kritzer, Onyekachi Osisiogu, "On a
   reduced digit-by-digit component-by-component construction of lattice point sets",
   arXiv:2211.12237, https://arxiv.org/abs/2211.12237v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12237.TruncationError
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DyadicTrigBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Target Sum Estimate for Reduced CBC-DBD Construction (`arXiv:2211.12237`, Subsect. 3.1–3.2)

Formalization of Subsection 3.1 and the first part of Subsection 3.2 (Theorem 1) of Peter Kritzer
and Onyekachi Osisiogu, *"On a reduced digit-by-digit component-by-component construction of lattice
point sets"* (`arXiv:2211.12237`, `v1`, 2022-11-22), using standard Lean axioms.

## Main declarations

- Preliminary lemmas: `lemma_expr_target_function`,
  `lemma_diff_prod`.
- Block-sum target functions: `targetBlockSumH`, `targetBlockSumH_def`,
  `sum_range_blocks_eq_sum_filter_not_dvd`, `targetBlockSumH_eq_sum_filter_not_dvd`,
  `totalTargetH`, `totalTargetH_def`, `totalTargetH_zero`, `totalTargetH_eq_sum_lt`,
  `totalTargetH_effectiveDim_eq`.
- Main target estimate (`\label{thm:T_target_CBCDBD}`, Theorem 1): `thm_T_target_CBCDBD`,
  `thm_T_target_CBCDBD_effectiveDim`.

## Source correspondence

- `arXiv:2211.12237` `\label{lemma:expr_target_function}` and `\label{eq:def-b-dnint}` (Lemma 1):
  `lemma_expr_target_function` (using `QMC.logSinHarmonicCoeff` and `Real.distInt`).
- `arXiv:2211.12237` `\label{lemma:diff_prod}` and `\label{eq:diff_prod}` (Lemma 2):
  `lemma_diff_prod`.
- `arXiv:2211.12237` `\label{thm:T_target_CBCDBD}` (Theorem 1): `thm_T_target_CBCDBD` and
  `thm_T_target_CBCDBD_effectiveDim`, which generalize the printed statement from `3 < m` to
  `2 ≤ m` and omit the vacuous `{1, ..., N - 1}^d` upper bound on coordinates `j ≥ d*` where
  `2 ^ w_j ≥ N`.
- `arXiv:2211.12237` `\label{H_qty}` (Subsection 3.2): `totalTargetH` and `totalTargetH_eq_sum_lt`.

## Formalization Notes

- In Theorem 1 (`\label{thm:T_target_CBCDBD}`, line 662 of `Manuscript_Kritzer_Osisiogu.tex`),
  the printed statement writes `z = (Y_1 z_1, ..., Y_d z_d) ∈ {1, ..., N - 1}^d` with
  `Y_j = 2^{w_j}` and all `z_j` odd. Whenever `d > d*` (`w_j ≥ m` for `j > d*`), any positive odd
  `z_j` gives `Y_j z_j ≥ 2^m = N`, which cannot lie in `{1, ..., N - 1}`. Because the proof depends
  only on oddness of `z_j` and reduction indices `w_j < m`, `thm_T_target_CBCDBD` omits the
  contradictory `{1, ..., N - 1}^d` membership hypothesis.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_12237

/-! ### 1. Preliminary Lemmas -/

/-- **Lemma 1**: truncated
complex-exponential Fourier expansion of `log ((sin (π x)) ^ 2)⁻¹` on `(0, 1)` with uniform
remainder bound `|τ| ≤ 1`, expressed both with `b(0) = 1 / log 4` split out and via
`QMC.logSinHarmonicCoeff`. -/
theorem lemma_expr_target_function {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    ∃ τ : ℝ, |τ| ≤ 1 ∧
      (Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ : ℂ) =
        (Real.log 4 : ℂ) +
          (∑ ℓ ∈ (Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1)).erase 0,
            Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) /
              Complex.ofReal |(ℓ : ℝ)|) +
          (τ / ((N : ℝ) * Real.distInt x) : ℂ) ∧
      (Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ : ℂ) =
        (∑ ℓ ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1),
          Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) /
            Complex.ofReal (QMC.logSinHarmonicCoeff ℓ)) +
          (τ / ((N : ℝ) * Real.distInt x) : ℂ) := by
  obtain ⟨τ, hτ, heq⟩ := QMC.exists_log_inv_sin_sq_eq_sum_cexp_erase_zero hN hx
  refine ⟨τ, hτ, heq, ?_⟩
  rw [QMC.sum_Icc_cexp_div_logSinHarmonicCoeff hN x]
  exact heq

/-- **Lemma 2**: perturbation identity for a
finite product `∏ j ∈ u, u_val j` when `u_val j = v_val j + r_val j`, `|u_val j| ≤ u_bar j`,
and `1 ≤ u_bar j`. -/
theorem lemma_diff_prod {d : ℕ} (u : Finset (Fin d)) {u_val v_val u_bar r_val : Fin d → ℝ}
    (hu_eq : ∀ j ∈ u, u_val j = v_val j + r_val j)
    (hu_le : ∀ j ∈ u, |u_val j| ≤ u_bar j)
    (hu_one : ∀ j ∈ u, 1 ≤ u_bar j) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧
      ∏ j ∈ u, u_val j =
        (∏ j ∈ u, v_val j) +
          θ * (∏ j ∈ u, (u_bar j + |r_val j|)) * ∑ j ∈ u, |r_val j| :=
  QMC.exists_prod_eq_prod_add_perturbation u hu_eq hu_le hu_one

/-! ### 2. Block-Sum Target Functions `H_{N, u, w}` and `H_{s, N, γ, w}` -/

/-- Block-sum target term `H_{N, u, w}` for a subset
`u : Finset (Fin d)`, using `wmax = u.sup (fun j ↦ w j.1)`. -/
noncomputable def targetBlockSumH (m : ℕ) (w : ℕ → ℕ) {d : ℕ} (z : Fin d → ℤ)
    (u : Finset (Fin d)) : ℝ :=
  let wmax := u.sup (fun j ↦ w j.1)
  ∑ t ∈ Finset.range (2 ^ wmax),
    ∑ k ∈ Finset.Icc (t * 2 ^ (m - wmax) + 1) ((t + 1) * 2 ^ (m - wmax) - 1),
      ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j : ℝ) * (k : ℝ) /
        (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹

lemma targetBlockSumH_def (m : ℕ) (w : ℕ → ℕ) {d : ℕ} (z : Fin d → ℤ)
    (u : Finset (Fin d)) :
    targetBlockSumH m w z u =
      ∑ t ∈ Finset.range (2 ^ u.sup (fun j ↦ w j.1)),
        ∑ k ∈ Finset.Icc (t * 2 ^ (m - u.sup (fun j ↦ w j.1)) + 1)
            ((t + 1) * 2 ^ (m - u.sup (fun j ↦ w j.1)) - 1),
          ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j : ℝ) * (k : ℝ) /
            (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹ :=
  rfl

/-- Partition identity equating a sum over dyadic blocks
`t ∈ range (2 ^ wmax)`, `k ∈ Icc (t * 2^(m - wmax) + 1) ((t + 1) * 2^(m - wmax) - 1)` to a
filtered sum over `{k < 2 ^ m | ¬ (2 ^ (m - wmax) ∣ k)}` whenever `wmax ≤ m`. -/
theorem sum_range_blocks_eq_sum_filter_not_dvd {M : Type*} [AddCommMonoid M]
    {m wmax : ℕ} (hw : wmax ≤ m) (f : ℕ → M) :
    (∑ t ∈ Finset.range (2 ^ wmax),
      ∑ k ∈ Finset.Icc (t * 2 ^ (m - wmax) + 1) ((t + 1) * 2 ^ (m - wmax) - 1), f k) =
      ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - wmax) ∣ k)), f k := by
  set B : ℕ := 2 ^ (m - wmax)
  have hB_pos : 0 < B := Nat.two_pow_pos (m - wmax)
  have hpow_mul : 2 ^ wmax * B = 2 ^ m := by
    dsimp only [B]
    rw [← pow_add, Nat.add_sub_cancel' hw]
  have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ wmax) : Set ℕ)
      (fun t ↦ Finset.Icc (t * B + 1) ((t + 1) * B - 1)) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_Icc] at hk₁ hk₂
    have h₁ : t₁ * B < (t₂ + 1) * B := by omega
    have h₂ : t₂ * B < (t₁ + 1) * B := by omega
    have ht1 : t₁ < t₂ + 1 := Nat.lt_of_mul_lt_mul_right h₁
    have ht2 : t₂ < t₁ + 1 := Nat.lt_of_mul_lt_mul_right h₂
    omega
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨t, ht, hlo, hhi⟩
    have hmul : (t + 1) * B ≤ 2 ^ wmax * B := Nat.mul_le_mul_right B (by omega)
    have hk_lt : k < 2 ^ m := lt_of_le_of_lt hhi (by
      have : 0 < (t + 1) * B := Nat.mul_pos (Nat.succ_pos t) hB_pos
      omega)
    have hnot_dvd : ¬ (B ∣ k) := by
      rintro ⟨q, rfl⟩
      have h1 : B * t < B * q := by linarith [mul_comm t B]
      have h2 : B * q < B * (t + 1) := by
        have htB : B * (t + 1) = (t + 1) * B := mul_comm B (t + 1)
        omega
      have hq1 := Nat.lt_of_mul_lt_mul_left h1
      have hq2 := Nat.lt_of_mul_lt_mul_left h2
      omega
    exact ⟨hk_lt, hnot_dvd⟩
  · rintro ⟨hk_lt, hndvd⟩
    refine ⟨k / B, ?_, ?_, ?_⟩
    · exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow_mul]; exact hk_lt)
    · have hmod_pos : 0 < k % B := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      have hdiv := Nat.div_add_mod k B
      rw [mul_comm (k / B) B]
      omega
    · have hmod_lt : k % B < B := Nat.mod_lt k hB_pos
      have hdiv := Nat.div_add_mod k B
      have hmul : (k / B + 1) * B = k / B * B + B := by ring
      rw [hmul, mul_comm (k / B) B]
      omega

/-- Filtered sum representation of `targetBlockSumH` when `∀ j ∈ u, w j.1 < m`. -/
theorem targetBlockSumH_eq_sum_filter_not_dvd {m : ℕ} (w : ℕ → ℕ) {d : ℕ} (z : Fin d → ℤ)
    {u : Finset (Fin d)} (hu : ∀ j ∈ u, w j.1 ≤ m) :
    targetBlockSumH m w z u =
      ∑ k ∈ (Finset.range (2 ^ m)).filter
          (fun k ↦ ¬ (2 ^ (m - u.sup (fun j ↦ w j.1)) ∣ k)),
        ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j : ℝ) * (k : ℝ) /
          (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹ := by
  have hwmax : u.sup (fun j ↦ w j.1) ≤ m := Finset.sup_le fun j hj ↦ hu j hj
  rw [targetBlockSumH_def, sum_range_blocks_eq_sum_filter_not_dvd hwmax]

/-- Total target sum `H_{s, N, γ, w}(z) := ∑_{∅ ≠ u ⊆ [s]} γ_u H_{N, u, w}(z)`
(Subsection 3.2, before `\label{avg_sum}`). -/
noncomputable def totalTargetH (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) (z : ℕ → ℤ) : ℝ :=
  ∑ u ∈ (Finset.univ : Finset (Fin s)).powerset.erase ∅,
    productWeight γ u * targetBlockSumH m w (fun j : Fin s ↦ z j.1) u

lemma totalTargetH_def (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) (z : ℕ → ℤ) :
    totalTargetH m γ w s z =
      ∑ u ∈ (Finset.univ : Finset (Fin s)).powerset.erase ∅,
        productWeight γ u * targetBlockSumH m w (fun j : Fin s ↦ z j.1) u :=
  rfl

@[simp]
lemma totalTargetH_zero (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (z : ℕ → ℤ) :
    totalTargetH m γ w 0 z = 0 := by
  simp [totalTargetH_def]

private lemma sup_eq_max'_of_monotone {d : ℕ} {w : ℕ → ℕ} (hw : Monotone w)
    {u : Finset (Fin d)} (hu : u.Nonempty) :
    u.sup (fun j ↦ w j.1) = w (u.max' hu).1 :=
  le_antisymm (Finset.sup_le fun j hj ↦ hw (Finset.le_max' u j hj))
    (Finset.le_sup (f := fun j ↦ w j.1) (Finset.max'_mem u hu))

/-- Coordinatewise rearrangement of `totalTargetH m γ w s z` by largest
coordinate `r < s`. -/
theorem totalTargetH_eq_sum_lt (m : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ} (hw : Monotone w)
    {s : ℕ} (hs : ∀ j < s, w j < m) (z : ℕ → ℤ) :
    totalTargetH m γ w s z =
      ∑ r ∈ Finset.range s,
        ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w r) ∣ k)),
          ∑ u ∈ ((Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅).filter
              (fun u ↦ ⟨r, Nat.lt_succ_self r⟩ ∈ u),
            productWeight γ u *
              ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹ := by
  rw [totalTargetH_def]
  let S := (Finset.univ : Finset (Fin s)).powerset.erase ∅
  have hmaps : ∀ u ∈ S,
      (if hu : u.Nonempty then (u.max' hu).1 else 0) ∈ Finset.range s := by
    intro u hu
    have hu_ne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hu)
    simp only [hu_ne, ↓reduceDIte]
    exact Finset.mem_range.mpr (u.max' hu_ne).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hreidx :
      ∑ u ∈ S.filter (fun u ↦ (if hu : u.Nonempty then (u.max' hu).1 else 0) = r),
          productWeight γ u * targetBlockSumH m w (fun j : Fin s ↦ z j.1) u =
        ∑ u ∈ ((Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅).filter
            (fun u ↦ ⟨r, Nat.lt_succ_self r⟩ ∈ u),
          productWeight γ u *
            ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w r) ∣ k)),
              ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹ := by
    let mapEmb : Finset (Fin (r + 1)) → Finset (Fin s) :=
      fun u ↦ u.map (Fin.castLEEmb (by omega : r + 1 ≤ s))
    refine (Finset.sum_bij (fun u _ ↦ mapEmb u) ?_ ?_ ?_ ?_).symm
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_erase] at hu
      rcases hu with ⟨⟨hu_ne, _⟩, hr_mem⟩
      have hmap_ne : (mapEmb u).Nonempty := ⟨⟨r, hr⟩, Finset.mem_map.mpr
        ⟨⟨r, Nat.lt_succ_self r⟩, hr_mem, by ext; rfl⟩⟩
      have hmax : (mapEmb u).max' hmap_ne = ⟨r, hr⟩ := by
        refine le_antisymm (Finset.max'_le _ hmap_ne ⟨r, hr⟩ fun j hj ↦ ?_)
          (Finset.le_max' _ _ (Finset.mem_map.mpr
            ⟨⟨r, Nat.lt_succ_self r⟩, hr_mem, by ext; rfl⟩))
        rw [Finset.mem_map] at hj
        rcases hj with ⟨j', _, rfl⟩
        exact Nat.le_of_lt_succ j'.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨hmap_ne.ne_empty, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
      simp only [hmap_ne, ↓reduceDIte, hmax]
    · intro u₁ _ u₂ _ heq
      exact Finset.map_injective (Fin.castLEEmb (by omega : r + 1 ≤ s)) heq
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_erase] at hu
      rcases hu with ⟨⟨hu_ne, _⟩, hmax_eq⟩
      have hne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu_ne
      simp only [hne, ↓reduceDIte] at hmax_eq
      have hsub : ∀ j ∈ u, j.1 < r + 1 := fun j hj ↦ by
        have := Fin.le_def.mp (Finset.le_max' u j hj)
        omega
      let u' : Finset (Fin (r + 1)) := u.attach.image fun j ↦ ⟨j.1.1, hsub j.1 j.2⟩
      have hr_u' : ⟨r, Nat.lt_succ_self r⟩ ∈ u' := by
        have hmem_max := Finset.max'_mem u hne
        refine Finset.mem_image.mpr ⟨⟨u.max' hne, hmem_max⟩, Finset.mem_attach u _, ?_⟩
        ext; exact hmax_eq
      have hu'_ne : u' ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨_, hr_u'⟩
      refine ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨hu'_ne, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, hr_u'⟩, ?_⟩
      ext ⟨j, hj⟩
      simp only [mapEmb, u', Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
        Fin.castLEEmb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, hja⟩
        have hja' : a.1 = j := congrArg Fin.val hja
        exact (Fin.ext hja' : a = ⟨j, hj⟩) ▸ ha
      · intro hj_u
        exact ⟨⟨j, hsub ⟨j, hj⟩ hj_u⟩, ⟨⟨⟨j, hj⟩, hj_u⟩, rfl⟩, by ext; rfl⟩
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_erase] at hu
      rcases hu with ⟨⟨hu_ne, _⟩, hr_mem⟩
      have hmap_ne : (mapEmb u).Nonempty := ⟨⟨r, hr⟩, Finset.mem_map.mpr
        ⟨⟨r, Nat.lt_succ_self r⟩, hr_mem, by ext; rfl⟩⟩
      have hmax : (mapEmb u).max' hmap_ne = ⟨r, hr⟩ := by
        refine le_antisymm (Finset.max'_le _ hmap_ne ⟨r, hr⟩ fun j hj ↦ ?_)
          (Finset.le_max' _ _ (Finset.mem_map.mpr
            ⟨⟨r, Nat.lt_succ_self r⟩, hr_mem, by ext; rfl⟩))
        rw [Finset.mem_map] at hj
        rcases hj with ⟨j', _, rfl⟩
        exact Nat.le_of_lt_succ j'.2
      have hsup : (mapEmb u).sup (fun j ↦ w j.1) = w r := by
        rw [sup_eq_max'_of_monotone hw hmap_ne, hmax]
      have hlt_m : ∀ j ∈ mapEmb u, w j.1 ≤ m := fun j _ ↦ (hs j.1 j.2).le
      rw [targetBlockSumH_eq_sum_filter_not_dvd w (fun j : Fin s ↦ z j.1) hlt_m, hsup]
      have hpw : productWeight γ (mapEmb u) = productWeight γ u := by
        rw [productWeight_def, productWeight_def, Finset.prod_map]; rfl
      rw [hpw]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.prod_map]; rfl
  rw [hreidx]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Equivalence between `totalTargetH m γ w (effectiveDim d m w)` and the `targetBlockSumH` sum
over subsets `u ⊆ Fin d` with `∀ j ∈ u, w j.1 < m` when `w` is monotone. -/
theorem totalTargetH_effectiveDim_eq (d m : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ} (hw : Monotone w)
    (z : ℕ → ℤ) :
    totalTargetH m γ w (effectiveDim d m w) z =
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        productWeight γ u * targetBlockSumH m w (fun j : Fin d ↦ z j.1) u := by
  rw [totalTargetH_def]
  let d' := effectiveDim d m w
  have hd' : d' ≤ d := effectiveDim_le d m w
  let mapEmb : Finset (Fin d') → Finset (Fin d) :=
    fun u ↦ u.map (Fin.castLEEmb hd')
  refine Finset.sum_bij (fun u _ ↦ mapEmb u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_erase] at hu
    have hu_ne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu.1
    rcases hu_ne with ⟨j₀, hj₀⟩
    have hmap_ne : (mapEmb u).Nonempty := ⟨Fin.castLE hd' j₀, Finset.mem_map.mpr
      ⟨j₀, hj₀, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hmap_ne.ne_empty, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, fun j hj ↦ ?_⟩
    rw [Finset.mem_map] at hj
    rcases hj with ⟨j', _, rfl⟩
    exact (lt_effectiveDim_iff hw ⟨j'.1, lt_of_lt_of_le j'.2 hd'⟩).mp j'.2
  · intro u₁ _ u₂ _ heq
    exact Finset.map_injective (Fin.castLEEmb hd') heq
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_erase] at hu
    rcases hu with ⟨⟨hu_ne, _⟩, hlt⟩
    have hlt' : ∀ j ∈ u, j.1 < d' := fun j hj ↦ (lt_effectiveDim_iff hw j).mpr (hlt j hj)
    let u' : Finset (Fin d') := u.attach.image fun j ↦ ⟨j.1.1, hlt' j.1 j.2⟩
    rcases Finset.nonempty_iff_ne_empty.mpr hu_ne with ⟨j₀, hj₀⟩
    have hu'_ne : u' ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨⟨j₀.1, hlt' j₀ hj₀⟩,
      Finset.mem_image.mpr ⟨⟨j₀, hj₀⟩, Finset.mem_attach u _, rfl⟩⟩
    refine ⟨u', Finset.mem_erase.mpr ⟨hu'_ne, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
    ext ⟨j, hj⟩
    simp only [mapEmb, u', Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
      Fin.castLEEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, hja⟩
      have hja' : a.1 = j := congrArg Fin.val hja
      exact (Fin.ext hja' : a = ⟨j, hj⟩) ▸ ha
    · intro hj_u
      exact ⟨⟨j, hlt' ⟨j, hj⟩ hj_u⟩, ⟨⟨⟨j, hj⟩, hj_u⟩, rfl⟩, by ext; rfl⟩
  · intro u _
    have hpw : productWeight γ (mapEmb u) = productWeight γ u := by
      rw [productWeight_def, productWeight_def, Finset.prod_map]; rfl
    have hsup : (mapEmb u).sup (fun j ↦ w j.1) = u.sup (fun j ↦ w j.1) := by
      rw [Finset.sup_map]; rfl
    rw [hpw, targetBlockSumH_def, targetBlockSumH_def, hsup]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_map]; rfl

/-! ### 3. Proof of Theorem 1 -/

private lemma two_mul_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 2 * (k + 1) = 2 * k + 2 := by ring
      _ ≤ 2 ^ k + 2 ^ k := add_le_add ih h2k
      _ = 2 ^ (k + 1) := by ring

private lemma two_le_two_mul_log_two_pow {m : ℕ} (hm : 2 ≤ m) :
    2 ≤ 2 * Real.log (2 ^ m : ℝ) := by
  have hlog2 := Real.log_two_gt_d9
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.log_pow]
  nlinarith

private lemma isCoprime_two_pow_of_odd {z : ℤ} (hz : Odd z) (r : ℕ) :
    IsCoprime z ((2 ^ r : ℕ) : ℤ) := by
  rcases hz with ⟨t, rfl⟩
  have hcop2 : IsCoprime (2 * t + 1) 2 := ⟨1, -t, by ring⟩
  simpa using hcop2.pow_right (n := r)

private lemma truncCoordBoxNonzero_abs_sum_eq (m w_j : ℕ) :
    ∑ ℓ ∈ truncCoordBoxNonzero m w_j, (1 / |(ℓ : ℝ)|) =
      2 * ∑ ℓ ∈ Finset.Icc (1 : ℕ) (2 ^ (m - w_j) - 1), (1 / (ℓ : ℝ)) := by
  set K : ℕ := 2 ^ (m - w_j) - 1
  have h1 : 1 ≤ 2 ^ (m - w_j) := Nat.one_le_two_pow
  have hset : truncCoordBoxNonzero m w_j =
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 := by
    ext ℓ
    rw [mem_truncCoordBoxNonzero, Finset.mem_erase, Finset.mem_Icc]
    have hK : (K : ℤ) = (2 ^ (m - w_j) : ℤ) - 1 := by
      dsimp only [K]; rw [Nat.cast_sub h1]; simp
    rw [hK]
  rw [hset]
  clear hset
  induction K with
  | zero => simp
  | succ k ih =>
    have hbox : (Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)).erase 0 =
        insert ((k + 1 : ℕ) : ℤ) (insert (-((k + 1 : ℕ) : ℤ))
          ((Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0)) := by
      ext ℓ; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : ((k + 1 : ℕ) : ℤ) ∉
        insert (-((k + 1 : ℕ) : ℤ)) ((Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0) := by
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; omega
    have hmem2 : (-((k + 1 : ℕ) : ℤ)) ∉ (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hbox, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_pos hpos]
    ring

private lemma prod_logSinHarmonicCoeff_sub_identity {d : ℕ} (m : ℕ) (w : ℕ → ℕ) (Z : Fin d → ℤ)
    (u : Finset (Fin d)) (hu : u.Nonempty) :
    (∑ ℓ ∈ truncProjBoxNonzero m w u,
        charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)|) ≤
      (1 / (2 ^ m : ℝ)) *
          ∑ k ∈ Finset.range (2 ^ m),
            ∏ j ∈ u, (Real.log 4 + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
              (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
                (2 ^ m : ℂ))).re / |(ℓ : ℝ)|) -
        (Real.log 4) ^ u.card := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb_pos : ∀ ℓ : ℤ, 0 < QMC.logSinHarmonicCoeff ℓ := QMC.logSinHarmonicCoeff_pos
  have hsub : truncProjBoxNonzero m w u ⊆ (truncProjBox m w u).erase 0 :=
    truncProjBoxNonzero_subset_truncProjBox_erase_zero hu
  have hle1 :
      (∑ ℓ ∈ truncProjBoxNonzero m w u,
          charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)|) ≤
        ∑ ℓ ∈ (truncProjBox m w u).erase 0,
          charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) /
            ∏ j : u, QMC.logSinHarmonicCoeff (ℓ j) := by
    calc ∑ ℓ ∈ truncProjBoxNonzero m w u,
            charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)|
        = ∑ ℓ ∈ truncProjBoxNonzero m w u,
            charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) /
              ∏ j : u, QMC.logSinHarmonicCoeff (ℓ j) := by
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hnz := (mem_truncCoordBoxNonzero_iff.mp (mem_truncProjBoxNonzero.mp hℓ j)).1
          exact (QMC.logSinHarmonicCoeff_of_ne_zero hnz).symm
      _ ≤ ∑ ℓ ∈ (truncProjBox m w u).erase 0,
            charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) /
              ∏ j : u, QMC.logSinHarmonicCoeff (ℓ j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ ↦ ?_
          exact div_nonneg (charInd_nonneg _ _) (Finset.prod_nonneg fun j _ ↦ (hb_pos _).le)
  have h0_mem : (0 : u → ℤ) ∈ truncProjBox m w u :=
    mem_truncProjBox.mpr fun j ↦ zero_mem_truncCoordBox m (w j.1)
  have h0_term :
      charInd (2 ^ m) (∑ j : u, (0 : u → ℤ) j * Z j.1) /
          ∏ j : u, QMC.logSinHarmonicCoeff ((0 : u → ℤ) j) =
        (Real.log 4) ^ u.card := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, charInd_zero,
      QMC.logSinHarmonicCoeff_zero, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    simp [one_div]
  have heq_sub :
      (∑ ℓ ∈ (truncProjBox m w u).erase 0,
          charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) /
            ∏ j : u, QMC.logSinHarmonicCoeff (ℓ j)) =
        (∑ ℓ ∈ truncProjBox m w u,
            charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) /
              ∏ j : u, QMC.logSinHarmonicCoeff (ℓ j)) -
          (Real.log 4) ^ u.card := by
    have hsplit := Finset.add_sum_erase (truncProjBox m w u)
      (fun ℓ : u → ℤ ↦ charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) /
        ∏ j : u, QMC.logSinHarmonicCoeff (ℓ j)) h0_mem
    linarith [h0_term]
  have hN : 0 < 2 ^ m := Nat.two_pow_pos m
  have hcomplex :
      ((∑ ℓ ∈ truncProjBox m w u,
          charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) /
            ∏ j : u, QMC.logSinHarmonicCoeff (ℓ j) : ℝ) : ℂ) =
        ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (2 ^ m), ∏ j ∈ u,
            ((Real.log 4 : ℂ) + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
                (2 ^ m : ℂ)) / Complex.ofReal |(ℓ : ℝ)|) := by
    have hstep1 :
        ((∑ ℓ ∈ truncProjBox m w u,
            charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) /
              ∏ j : u, QMC.logSinHarmonicCoeff (ℓ j) : ℝ) : ℂ) =
          (1 / ((2 ^ m : ℕ) : ℂ)) * ∑ k ∈ Finset.range (2 ^ m), ∏ j ∈ u,
            ∑ ℓ ∈ truncCoordBox m (w j.1),
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
                ((2 ^ m : ℕ) : ℂ)) / Complex.ofReal (QMC.logSinHarmonicCoeff ℓ) := by
      rw [Complex.ofReal_sum]
      calc ∑ ℓ ∈ truncProjBox m w u,
              ((charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) /
                ∏ j : u, QMC.logSinHarmonicCoeff (ℓ j) : ℝ) : ℂ)
          = ∑ ℓ ∈ truncProjBox m w u,
              ((1 / ((2 ^ m : ℕ) : ℂ)) * ∑ k ∈ Finset.range (2 ^ m),
                ∏ j : u, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ j : ℂ) *
                  (Z j.1 : ℂ) / ((2 ^ m : ℕ) : ℂ)) /
                  Complex.ofReal (QMC.logSinHarmonicCoeff (ℓ j))) := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [Complex.ofReal_div, charInd_eq_avg_cexp hN, Complex.ofReal_prod]
            have hsum_k :
                (∑ k ∈ Finset.range (2 ^ m),
                  Complex.exp (2 * Real.pi * Complex.I * ((∑ j : u, ℓ j * Z j.1 : ℤ) : ℂ) *
                    (k : ℂ) / ((2 ^ m : ℕ) : ℂ))) /
                    ∏ j : u, Complex.ofReal (QMC.logSinHarmonicCoeff (ℓ j)) =
                  ∑ k ∈ Finset.range (2 ^ m),
                    ∏ j : u, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ j : ℂ) *
                      (Z j.1 : ℂ) / ((2 ^ m : ℕ) : ℂ)) /
                      Complex.ofReal (QMC.logSinHarmonicCoeff (ℓ j)) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.prod_div_distrib, ← Complex.exp_sum]
              congr 1; congr 1; push_cast
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, hsum_k]
        _ = (1 / ((2 ^ m : ℕ) : ℂ)) * ∑ k ∈ Finset.range (2 ^ m),
              ∑ ℓ ∈ truncProjBox m w u,
                ∏ j : u, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ j : ℂ) *
                  (Z j.1 : ℂ) / ((2 ^ m : ℕ) : ℂ)) /
                  Complex.ofReal (QMC.logSinHarmonicCoeff (ℓ j)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = (1 / ((2 ^ m : ℕ) : ℂ)) * ∑ k ∈ Finset.range (2 ^ m), ∏ j ∈ u,
              ∑ ℓ ∈ truncCoordBox m (w j.1),
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
                  ((2 ^ m : ℕ) : ℂ)) / Complex.ofReal (QMC.logSinHarmonicCoeff ℓ) := by
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [truncProjBox_def]
            have hps := (Finset.prod_univ_sum (t := fun j : u ↦ truncCoordBox m (w j.1))
              (f := fun j ℓ ↦
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j.1 : ℂ) /
                  ((2 ^ m : ℕ) : ℂ)) / Complex.ofReal (QMC.logSinHarmonicCoeff ℓ))).symm
            rw [hps, ← Finset.prod_coe_sort u]
    rw [hstep1]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (zero_mem_truncCoordBox m (w j.1))]
    congr 1
    · simp [QMC.logSinHarmonicCoeff_zero]
    · rw [truncCoordBoxNonzero_def]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [QMC.logSinHarmonicCoeff_of_ne_zero (Finset.ne_of_mem_erase hℓ)]
  have hreal_factor (k : ℕ) (j : Fin d) :
      ((Real.log 4 : ℂ) + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
          (2 ^ m : ℂ)) / Complex.ofReal |(ℓ : ℝ)|) =
        Complex.ofReal (Real.log 4 + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
            (2 ^ m : ℂ))).re / |(ℓ : ℝ)|) := by
    let f : ℤ → ℂ := fun ℓ ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) / (2 ^ m : ℂ)) /
        Complex.ofReal |(ℓ : ℝ)|
    have hconj :
        (starRingEnd ℂ) (∑ ℓ ∈ truncCoordBoxNonzero m (w j.1), f ℓ) =
          ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1), f ℓ := by
      rw [map_sum]
      refine Finset.sum_bij (fun ℓ _ ↦ -ℓ) (fun ℓ hℓ ↦ neg_mem_truncCoordBoxNonzero hℓ)
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun ℓ hℓ ↦ ⟨-ℓ, neg_mem_truncCoordBoxNonzero hℓ, neg_neg ℓ⟩)
        fun ℓ _ ↦ ?_
      simp only [f, map_div₀, ← Complex.exp_conj, map_mul, map_pow, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, map_natCast, map_intCast, Int.cast_neg]
      congr 1
      · congr 1; ring
      · simp
    have hsum_eq :
        ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1), f ℓ =
          Complex.ofReal (∑ ℓ ∈ truncCoordBoxNonzero m (w j.1), (f ℓ).re) := by
      rw [(Complex.conj_eq_iff_re.mp hconj).symm, ← Complex.reCLM_apply, map_sum]
      simp [Complex.reCLM_apply]
    have hre_eq : ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1), (f ℓ).re =
        ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
            (2 ^ m : ℂ))).re / |(ℓ : ℝ)| := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp [f]
    rw [show (∑ ℓ ∈ truncCoordBoxNonzero m (w j.1), f ℓ) =
      Complex.ofReal (∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
          (2 ^ m : ℂ))).re / |(ℓ : ℝ)|) from hsum_eq.trans (congrArg Complex.ofReal hre_eq)]
    push_cast; rfl
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre
  have hrhs :
      (((1 / (2 ^ m : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (2 ^ m), ∏ j ∈ u,
            ((Real.log 4 : ℂ) + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
                (2 ^ m : ℂ)) / Complex.ofReal |(ℓ : ℝ)|)).re =
        (1 / (2 ^ m : ℝ)) *
          ∑ k ∈ Finset.range (2 ^ m),
            ∏ j ∈ u, (Real.log 4 + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
              (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
                (2 ^ m : ℂ))).re / |(ℓ : ℝ)|) := by
    have hprod_real : ∀ k ∈ Finset.range (2 ^ m),
        (∏ j ∈ u,
          ((Real.log 4 : ℂ) + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
              (2 ^ m : ℂ)) / Complex.ofReal |(ℓ : ℝ)|)) =
          Complex.ofReal (∏ j ∈ u, (Real.log 4 + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
              (2 ^ m : ℂ))).re / |(ℓ : ℝ)|)) := by
      intro k _
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun j _ ↦ hreal_factor k j
    rw [Finset.sum_congr rfl hprod_real, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  linarith [hle1, heq_sub, hre.trans hrhs]

private lemma not_dvd_of_le {m w₁ w₂ k : ℕ} (h : w₁ ≤ w₂) (hndvd : ¬ (2 ^ (m - w₂) ∣ k)) :
    ¬ (2 ^ (m - w₁) ∣ k) := by
  intro hdvd
  exact hndvd (dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left h m)) hdvd)

private lemma sin_sq_two_pi_mul_fract {x : ℝ} :
    (Real.sin (Real.pi * Int.fract x)) ^ 2 = (Real.sin (Real.pi * x)) ^ 2 := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  conv_rhs => rw [hx, mul_add, mul_comm Real.pi (⌊x⌋ : ℝ), Real.sin_add_int_mul_pi, mul_pow]
  rcases Int.even_or_odd ⌊x⌋ with hf | hf <;> simp [hf.neg_one_zpow]

private lemma cexp_two_pi_mul_fract {ℓ : ℤ} {x : ℝ} :
    Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * ((Int.fract x : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) := by
  have hx : ((Int.fract x : ℝ) : ℂ) = (x : ℂ) + ((-(⌊x⌋) : ℤ) : ℂ) := by
    have hr : Int.fract x = x + ((-(⌊x⌋) : ℤ) : ℝ) := by
      push_cast; linarith [Int.fract_add_floor x]
    exact_mod_cast hr
  rw [hx, mul_add, Complex.exp_add]
  have harg : 2 * Real.pi * Complex.I * (ℓ : ℂ) * ((-(⌊x⌋) : ℤ) : ℂ) =
      ((ℓ * (-(⌊x⌋)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma thm_T_target_subset_bound {d m : ℕ} (hm : 2 ≤ m) (w : ℕ → ℕ)
    {z : Fin d → ℤ} (hz : ∀ j : Fin d, Odd (z j)) {u : Finset (Fin d)} (hu_ne : u.Nonempty)
    (hu_lt : ∀ j ∈ u, w j.1 < m) :
    (∑ k ∈ Finset.range (2 ^ m),
        ∏ j ∈ u, (Real.log 4 + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) *
            (((2 ^ w j.1 : ℤ) * z j : ℤ) : ℂ) / (2 ^ m : ℂ))).re / |(ℓ : ℝ)|)) ≤
      (2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
          (1 + Real.log (2 ^ m : ℝ)) +
        targetBlockSumH m w z u := by
  let wmax : ℕ := u.sup (fun j ↦ w j.1)
  have hwmax_lt : wmax < m := (Finset.sup_lt_iff (by omega : 0 < m)).mpr hu_lt
  have hN2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlogN_pos : 0 < Real.log (2 ^ m : ℝ) := by
    have : (1 : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast (by omega : 1 < 2 ^ m)
    exact Real.log_pos this
  let g : ℕ → Fin d → ℝ := fun k j ↦
    Real.log 4 + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) *
        (z j : ℂ) / (2 ^ (m - w j.1) : ℂ))).re / |(ℓ : ℝ)|
  have hg_rewrite : ∀ (k : ℕ) (j : Fin d), w j.1 < m →
      (Real.log 4 + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) *
          (((2 ^ w j.1 : ℤ) * z j : ℤ) : ℂ) / (2 ^ m : ℂ))).re / |(ℓ : ℝ)|) =
        g k j := by
    intro k j hwj
    have hpow : (2 ^ m : ℂ) = (2 ^ w j.1 : ℂ) * (2 ^ (m - w j.1) : ℂ) := by
      have hm_eq : m = w j.1 + (m - w j.1) := by omega
      conv_lhs => rw [hm_eq, pow_add]
    have h2w : (2 ^ w j.1 : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    congr 2
    rw [hpow]
    push_cast
    field_simp [h2w]
  rw [Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j hj ↦ hg_rewrite k j (hu_lt j hj)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ m)) (fun k ↦ 2 ^ (m - wmax) ∣ k),
    add_comm]
  let P_dvd := (Finset.range (2 ^ m)).filter (fun k ↦ 2 ^ (m - wmax) ∣ k)
  let P_ndvd := (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - wmax) ∣ k))
  have hP_dvd_card : P_dvd.card = 2 ^ wmax := by
    have hbij : P_dvd = (Finset.range (2 ^ wmax)).image (fun t ↦ t * 2 ^ (m - wmax)) := by
      ext k
      simp only [P_dvd, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, t, rfl⟩
        rw [mul_comm] at hk ⊢
        have hpow_mul : 2 ^ wmax * 2 ^ (m - wmax) = 2 ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' hwmax_lt.le]
        have ht : t < 2 ^ wmax := Nat.lt_of_mul_lt_mul_right (by rwa [hpow_mul])
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        have hpow_mul : 2 ^ wmax * 2 ^ (m - wmax) = 2 ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' hwmax_lt.le]
        exact ⟨lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos _))
          hpow_mul.le, ⟨t, mul_comm _ _⟩⟩
    rw [hbij, Finset.card_image_of_injective _
      (mul_left_injective₀ (Nat.two_pow_pos (m - wmax)).ne'), Finset.card_range]
  have hSigma2_bound :
      (∑ k ∈ P_dvd, ∏ j ∈ u, g k j) ≤
        (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card := by
    have hpt (k : ℕ) : (∏ j ∈ u, g k j) ≤ (6 * Real.log (2 ^ m : ℝ)) ^ u.card := by
      have hg_le (j : Fin d) (hj : j ∈ u) :
          |g k j| ≤ 6 * Real.log (2 ^ m : ℝ) := by
        have hwj : w j.1 < m := hu_lt j hj
        have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have h1 : |g k j| ≤ Real.log 4 + ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
            |(Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) *
              (z j : ℂ) / (2 ^ (m - w j.1) : ℂ))).re / (|(ℓ : ℝ)|)| := by
          dsimp only [g]
          refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg hlog4_pos))
            (Finset.abs_sum_le_sum_abs _ _))
        have h2 : ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
              |(Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) *
                (z j : ℂ) / (2 ^ (m - w j.1) : ℂ))).re / (|(ℓ : ℝ)|)| ≤
            ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1), (1 / |(ℓ : ℝ)|) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          rw [abs_div, abs_abs, div_eq_mul_inv, one_div]
          refine mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg _)) ?_
          have hnorm1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) *
              (z j : ℂ) / (2 ^ (m - w j.1) : ℂ))‖ = 1 := by
            have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) *
                (z j : ℂ) / (2 ^ (m - w j.1) : ℂ) =
                ((2 * Real.pi * (k : ℝ) * (ℓ : ℝ) * (z j : ℝ) /
                  (2 ^ (m - w j.1) : ℝ) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          exact (Complex.abs_re_le_norm _).trans_eq hnorm1
        have h3 : ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1), (1 / |(ℓ : ℝ)|) ≤
            2 * ∑ ℓ ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1), (1 / (ℓ : ℝ)) := by
          rw [truncCoordBoxNonzero_abs_sum_eq]
          gcongr 1
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ?_)
            fun _ _ _ ↦ by positivity
          exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m (w j.1))) 1
        have h4 : Real.log 4 + 2 * ∑ ℓ ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1), (1 / (ℓ : ℝ)) ≤
            6 * Real.log (2 ^ m : ℝ) := by
          exact_mod_cast QMC.log_four_add_two_mul_sum_Icc_one_div_le_six_mul_log hN2
        linarith
      calc ∏ j ∈ u, g k j
          ≤ |∏ j ∈ u, g k j| := le_abs_self _
        _ = ∏ j ∈ u, |g k j| := Finset.abs_prod u (g k)
        _ ≤ ∏ _j ∈ u, (6 * Real.log (2 ^ m : ℝ)) := by
            gcongr with j hj
            exact hg_le j hj
        _ = (6 * Real.log (2 ^ m : ℝ)) ^ u.card := by simp
    calc ∑ k ∈ P_dvd, ∏ j ∈ u, g k j
        ≤ ∑ _k ∈ P_dvd, (6 * Real.log (2 ^ m : ℝ)) ^ u.card := Finset.sum_le_sum fun k _ ↦ hpt k
      _ = (P_dvd.card : ℝ) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card := by simp
      _ = (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card := by
          rw [hP_dvd_card]; push_cast; rfl
  let uf : ℕ → Fin d → ℝ := fun k j ↦
    Real.log ((Real.sin (Real.pi * (z j : ℝ) * (k : ℝ) / (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹
  have hdiff_bound :
      (∑ k ∈ P_ndvd, (∏ j ∈ u, g k j - ∏ j ∈ u, uf k j)) ≤
        (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card * (1 + Real.log (2 ^ m : ℝ)) := by
    have hterm_le (k : ℕ) (hk : k ∈ P_ndvd) :
        (∏ j ∈ u, g k j - ∏ j ∈ u, uf k j) ≤
          (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card *
            ∑ j ∈ u, (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
              Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) := by
      have hk_ndvd : ¬ (2 ^ (m - wmax) ∣ k) := (Finset.mem_filter.mp hk).2
      have hk_prop (j : Fin d) (hj : j ∈ u) :
          ¬ (((2 ^ (m - w j.1) : ℕ) : ℤ) ∣ z j * (k : ℤ)) := by
        have hwj_le : w j.1 ≤ wmax := Finset.le_sup (f := fun i ↦ w i.1) hj
        have hndvd_k : ¬ (2 ^ (m - w j.1) ∣ k) := not_dvd_of_le hwj_le hk_ndvd
        intro hdvd
        exact hndvd_k (Int.ofNat_dvd.mp
          ((isCoprime_two_pow_of_odd (hz j) (m - w j.1)).symm.dvd_of_dvd_mul_left hdvd))
      have hdecomp (j : Fin d) (hj : j ∈ u) :
          ∃ τ : ℝ, |τ| ≤ 1 ∧
            uf k j = g k j + τ / (((2 ^ (m - w j.1) : ℕ) : ℝ) *
              Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) := by
        have hwj : w j.1 < m := hu_lt j hj
        set M : ℕ := 2 ^ (m - w j.1)
        have hM1 : 1 ≤ M := Nat.one_le_two_pow
        set q : ℝ := ((z j : ℝ) * (k : ℝ)) / (M : ℝ)
        have hndvd_q : ¬ ((M : ℤ) ∣ z j * (k : ℤ)) := hk_prop j hj
        have hfract_ne0 : Int.fract q ≠ 0 := by
          intro h0
          have hfl : q = (⌊q⌋ : ℝ) := by linarith [Int.fract_add_floor q]
          have hM_ne : (M : ℝ) ≠ 0 := by positivity
          have hint : ((z j * (k : ℤ) : ℤ) : ℝ) = ((⌊q⌋ * (M : ℤ) : ℤ) : ℝ) := by
            push_cast
            calc (z j : ℝ) * (k : ℝ) = q * (M : ℝ) := by
                  simp only [q]
                  rw [div_mul_cancel₀ _ hM_ne]
              _ = (⌊q⌋ : ℝ) * (M : ℝ) := congrArg (· * (M : ℝ)) hfl
          have hdvd : (M : ℤ) ∣ z j * (k : ℤ) := ⟨⌊q⌋, by
            have h' : z j * (k : ℤ) = ⌊q⌋ * (M : ℤ) := Int.cast_injective hint
            rw [h', mul_comm]⟩
          exact hndvd_q hdvd
        have hx_mem : Int.fract q ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne (Int.fract_nonneg q) hfract_ne0.symm, Int.fract_lt_one q⟩
        obtain ⟨τ, hτ, hcexp, _⟩ := lemma_expr_target_function hM1 hx_mem
        refine ⟨τ, hτ, ?_⟩
        have hre := congrArg Complex.re hcexp
        have hrem_cast :
            ((τ : ℂ) / (((M : ℝ) : ℂ) * (Real.distInt (Int.fract q) : ℂ))).re =
              τ / ((M : ℝ) * Real.distInt (Int.fract q)) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
        rw [Complex.ofReal_re, Complex.add_re, Complex.add_re, Complex.ofReal_re, hrem_cast] at hre
        have hsin_eq : (Real.sin (Real.pi * Int.fract q)) ^ 2 =
            (Real.sin (Real.pi * (z j : ℝ) * (k : ℝ) / (M : ℝ))) ^ 2 := by
          rw [sin_sq_two_pi_mul_fract]
          congr 2; simp only [q]; ring
        have hdist_eq : Real.distInt (Int.fract q) = Real.distInt q := by
          have hq' : Int.fract q = q + ((-(⌊q⌋) : ℤ) : ℝ) := by
            push_cast; linarith [Int.fract_add_floor q]
          rw [hq', Real.distInt_add_intCast]
        have hsum_re_eq :
            (∑ ℓ ∈ (Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1)).erase 0,
              Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * ((Int.fract q : ℝ) : ℂ)) /
                Complex.ofReal |(ℓ : ℝ)|).re =
              ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
                (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) *
                  (z j : ℂ) / (M : ℂ))).re / |(ℓ : ℝ)| := by
          rw [← Complex.reCLM_apply, map_sum]
          have hset : (Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1)).erase 0 =
              truncCoordBoxNonzero m (w j.1) := by
            ext ℓ
            rw [Finset.mem_erase, Finset.mem_Icc, mem_truncCoordBoxNonzero]
            simp only [M, Nat.cast_pow, Nat.cast_ofNat]
          rw [hset]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Complex.reCLM_apply, cexp_two_pi_mul_fract]
          have harg : (2 * Real.pi * Complex.I * (ℓ : ℂ) * (q : ℂ)) =
              2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (z j : ℂ) / (M : ℂ) := by
            simp only [q]; push_cast; ring
          rw [harg]
          simp [Complex.div_ofReal_re]
        rw [hsin_eq, hdist_eq, hsum_re_eq] at hre
        dsimp only [uf, g]
        simp only [M, Nat.cast_pow, Nat.cast_ofNat, q] at hre ⊢
        exact hre
      choose τ hτ_le hτ_eq using hdecomp
      let r : Fin d → ℝ := fun j ↦
        if hj : j ∈ u then
          τ j hj / (((2 ^ (m - w j.1) : ℕ) : ℝ) *
            Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ)))
        else 0
      have hubar_one : ∀ j ∈ u, 1 ≤ 2 * Real.log (2 ^ m : ℝ) := fun _ _ ↦ by
        linarith [two_le_two_mul_log_two_pow hm]
      have huf_le : ∀ j ∈ u, |uf k j| ≤ 2 * Real.log (2 ^ m : ℝ) := fun j hj ↦ by
        have hM_pos : 0 < 2 ^ (m - w j.1) := Nat.two_pow_pos (m - w j.1)
        have hndvd := hk_prop j hj
        have hcast : Real.pi * (z j : ℝ) * (k : ℝ) / (2 ^ (m - w j.1) : ℝ) =
            Real.pi * ((z j * (k : ℤ) : ℤ) : ℝ) / ((2 ^ (m - w j.1) : ℕ) : ℝ) := by
          push_cast; ring
        have hlog1 : |uf k j| ≤ 2 * Real.log ((2 ^ (m - w j.1) : ℕ) : ℝ) := by
          dsimp only [uf]
          rw [hcast]
          exact_mod_cast QMC.abs_log_inv_sin_pi_div_sq_le_two_mul_log hM_pos hndvd
        have hlog2 : Real.log ((2 ^ (m - w j.1) : ℕ) : ℝ) ≤ Real.log (2 ^ m : ℝ) := by
          refine Real.log_le_log (by positivity) ?_
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m (w j.1))
        linarith
      obtain ⟨θ, hθ_le, hprod_eq⟩ := lemma_diff_prod u (u_val := uf k) (v_val := g k)
        (u_bar := fun _ ↦ 2 * Real.log (2 ^ m : ℝ)) (r_val := r)
        (fun j hj ↦ by simpa [r, hj] using hτ_eq j hj) huf_le hubar_one
      have hr_le (j : Fin d) (hj : j ∈ u) : |r j| ≤ 1 := by
        have hM_pos : 0 < 2 ^ (m - w j.1) := Nat.two_pow_pos (m - w j.1)
        have h1 : 1 ≤ ((2 ^ (m - w j.1) : ℕ) : ℝ) *
            Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ)) := by
          have hq : (((z j * (k : ℤ) : ℤ) : ℝ) / ((2 ^ (m - w j.1) : ℕ) : ℝ)) =
              ((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ) := by push_cast; rfl
          rw [← hq]
          exact QMC.one_le_mul_distInt_div_of_not_dvd hM_pos (hk_prop j hj)
        have h1' : 0 < ((2 ^ (m - w j.1) : ℕ) : ℝ) *
            Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ)) := by linarith
        dsimp only [r]
        simp only [hj, ↓reduceDIte]
        rw [abs_div, abs_of_pos h1']
        exact div_le_one_of_le₀ ((hτ_le j hj).trans h1) h1'.le
      have hprod_bar :
          (∏ j ∈ u, (2 * Real.log (2 ^ m : ℝ) + |r j|)) ≤
            (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card := by
        calc ∏ j ∈ u, (2 * Real.log (2 ^ m : ℝ) + |r j|)
            ≤ ∏ _j ∈ u, (2 * Real.log (2 ^ m : ℝ) + 1) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
              gcongr
              exact hr_le j hj
          _ = (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card := by
              rw [Finset.prod_const, add_comm]
      have hr_sum_le :
          ∑ j ∈ u, |r j| ≤
            ∑ j ∈ u, (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
              Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hM_pos : 0 < 2 ^ (m - w j.1) := Nat.two_pow_pos (m - w j.1)
        have h1 : 1 ≤ ((2 ^ (m - w j.1) : ℕ) : ℝ) *
            Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ)) := by
          have hq : (((z j * (k : ℤ) : ℤ) : ℝ) / ((2 ^ (m - w j.1) : ℕ) : ℝ)) =
              ((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ) := by push_cast; rfl
          rw [← hq]
          exact QMC.one_le_mul_distInt_div_of_not_dvd hM_pos (hk_prop j hj)
        have hden_pos : 0 < ((2 ^ (m - w j.1) : ℕ) : ℝ) *
            Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ)) := by linarith
        dsimp only [r]
        simp only [hj, ↓reduceDIte]
        rw [abs_div, abs_of_pos hden_pos, div_div]
        gcongr
        exact hτ_le j hj
      calc ∏ j ∈ u, g k j - ∏ j ∈ u, uf k j
          = (-θ) * (∏ j ∈ u, (2 * Real.log (2 ^ m : ℝ) + |r j|)) * ∑ j ∈ u, |r j| := by
            linarith [hprod_eq]
        _ ≤ 1 * (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card *
              ∑ j ∈ u, (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) := by
            have hθ' : -θ ≤ 1 := by linarith [(abs_le.mp hθ_le).1]
            have hprod_nn : 0 ≤ ∏ j ∈ u, (2 * Real.log (2 ^ m : ℝ) + |r j|) :=
              Finset.prod_nonneg fun _ _ ↦ by positivity
            have hrsum_nn : 0 ≤ ∑ j ∈ u, |r j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            calc (-θ) * (∏ j ∈ u, (2 * Real.log (2 ^ m : ℝ) + |r j|)) * ∑ j ∈ u, |r j|
                ≤ 1 * (∏ j ∈ u, (2 * Real.log (2 ^ m : ℝ) + |r j|)) * ∑ j ∈ u, |r j| := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hθ' hprod_nn) hrsum_nn
              _ ≤ 1 * (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card *
                    ∑ j ∈ u, (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                      Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) := by
                  gcongr
        _ = (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card *
              ∑ j ∈ u, (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) := by
            rw [one_mul]
    have hsum_k_j :
        ∑ j ∈ u, ∑ k ∈ P_ndvd,
            (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
              Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) ≤
          (u.card : ℝ) * (2 : ℝ) ^ wmax * 2 * (1 + Real.log (2 ^ m : ℝ)) := by
      have hj_bound (j : Fin d) (hj : j ∈ u) :
          ∑ k ∈ P_ndvd,
              (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) ≤
            (2 : ℝ) ^ wmax * (2 * (1 + Real.log (2 ^ m : ℝ))) := by
        rw [← sum_range_blocks_eq_sum_filter_not_dvd hwmax_lt.le]
        have hBM : 2 ^ (m - wmax) ∣ 2 ^ (m - w j.1) :=
          Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left (Finset.le_sup (f := fun i ↦ w i.1) hj) m)
        have hM_pos : 0 < 2 ^ (m - w j.1) := Nat.two_pow_pos (m - w j.1)
        have ht_bound (t : ℕ) :
            ∑ k ∈ Finset.Icc (t * 2 ^ (m - wmax) + 1) ((t + 1) * 2 ^ (m - wmax) - 1),
                (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                  Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) ≤
              2 * (1 + Real.log (2 ^ m : ℝ)) := by
          have hblk := QMC.korobov_recip_distInt_block_sum_le hM_pos hBM t (z j)
          have hkor := QMC.korobov_recip_distInt_sum_le (Nat.one_le_two_pow (n := m - w j.1))
            (isCoprime_two_pow_of_odd (hz j) (m - w j.1))
          have hlog_le : Real.log ((2 ^ (m - w j.1) : ℕ) : ℝ) ≤ Real.log (2 ^ m : ℝ) := by
            refine Real.log_le_log (by positivity) ?_
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m (w j.1))
          simp only [div_div]
          calc ∑ k ∈ Finset.Icc (t * 2 ^ (m - wmax) + 1) ((t + 1) * 2 ^ (m - wmax) - 1),
                  1 / (((2 ^ (m - w j.1) : ℕ) : ℝ) *
                    Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ)))
              = ∑ k ∈ Finset.Icc (t * 2 ^ (m - wmax) + 1) ((t + 1) * 2 ^ (m - wmax) - 1),
                  1 / (((2 ^ (m - w j.1) : ℕ) : ℝ) *
                    Real.distInt (((z j : ℝ) * (k : ℝ)) / ((2 ^ (m - w j.1) : ℕ) : ℝ))) := by
                  push_cast; rfl
            _ ≤ ∑ r ∈ Finset.Icc (1 : ℕ) (2 ^ (m - w j.1) - 1),
                  1 / (((2 ^ (m - w j.1) : ℕ) : ℝ) *
                    Real.distInt (((z j : ℝ) * (r : ℝ)) / ((2 ^ (m - w j.1) : ℕ) : ℝ))) := hblk
            _ ≤ 2 * (1 + Real.log ((2 ^ (m - w j.1) : ℕ) : ℝ)) := hkor
            _ ≤ 2 * (1 + Real.log (2 ^ m : ℝ)) := by gcongr
        calc ∑ t ∈ Finset.range (2 ^ wmax),
                ∑ k ∈ Finset.Icc (t * 2 ^ (m - wmax) + 1) ((t + 1) * 2 ^ (m - wmax) - 1),
                  (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                    Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ)))
            ≤ ∑ _t ∈ Finset.range (2 ^ wmax), (2 * (1 + Real.log (2 ^ m : ℝ))) :=
              Finset.sum_le_sum fun t _ ↦ ht_bound t
          _ = (2 : ℝ) ^ wmax * (2 * (1 + Real.log (2 ^ m : ℝ))) := by simp
      calc ∑ j ∈ u, ∑ k ∈ P_ndvd,
              (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ)))
          ≤ ∑ _j ∈ u, (2 : ℝ) ^ wmax * (2 * (1 + Real.log (2 ^ m : ℝ))) :=
            Finset.sum_le_sum hj_bound
        _ = (u.card : ℝ) * (2 : ℝ) ^ wmax * 2 * (1 + Real.log (2 ^ m : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_bound :
        (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card * (2 * (u.card : ℝ)) ≤
          (6 * Real.log (2 ^ m : ℝ)) ^ u.card := by
      have h2u : 2 * (u.card : ℝ) ≤ (2 : ℝ) ^ u.card := by
        exact_mod_cast two_mul_le_two_pow hu_ne.card_pos
      have h6 : 2 * (1 + 2 * Real.log (2 ^ m : ℝ)) ≤ 6 * Real.log (2 ^ m : ℝ) := by
        linarith [two_le_two_mul_log_two_pow hm]
      calc (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card * (2 * (u.card : ℝ))
          ≤ (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card * (2 : ℝ) ^ u.card := by gcongr
        _ = (2 * (1 + 2 * Real.log (2 ^ m : ℝ))) ^ u.card := by
            rw [← mul_pow, mul_comm _ 2]
        _ ≤ (6 * Real.log (2 ^ m : ℝ)) ^ u.card := by gcongr
    calc ∑ k ∈ P_ndvd, (∏ j ∈ u, g k j - ∏ j ∈ u, uf k j)
        ≤ (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card *
            ∑ j ∈ u, ∑ k ∈ P_ndvd,
              (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) := by
          calc ∑ k ∈ P_ndvd, (∏ j ∈ u, g k j - ∏ j ∈ u, uf k j)
              ≤ ∑ k ∈ P_ndvd, (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card *
                  ∑ j ∈ u, (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                    Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) :=
                Finset.sum_le_sum hterm_le
            _ = (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card *
                  ∑ j ∈ u, ∑ k ∈ P_ndvd,
                    (1 / ((2 ^ (m - w j.1) : ℕ) : ℝ) /
                      Real.distInt (((z j : ℝ) * (k : ℝ)) / (2 ^ (m - w j.1) : ℝ))) := by
                rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card *
            ((u.card : ℝ) * (2 : ℝ) ^ wmax * 2 * (1 + Real.log (2 ^ m : ℝ))) := by gcongr
      _ = ((1 + 2 * Real.log (2 ^ m : ℝ)) ^ u.card * (2 * (u.card : ℝ))) *
            (2 : ℝ) ^ wmax * (1 + Real.log (2 ^ m : ℝ)) := by ring
      _ ≤ (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
            (2 : ℝ) ^ wmax * (1 + Real.log (2 ^ m : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
            (1 + Real.log (2 ^ m : ℝ)) := by ring
  have huf_sum : (∑ k ∈ P_ndvd, ∏ j ∈ u, uf k j) = targetBlockSumH m w z u := by
    rw [targetBlockSumH_eq_sum_filter_not_dvd w z fun j hj ↦ (hu_lt j hj).le]
  have hS1_bound :
      (∑ k ∈ P_ndvd, ∏ j ∈ u, g k j) ≤
        (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card * (1 + Real.log (2 ^ m : ℝ)) +
          targetBlockSumH m w z u := by
    rw [← huf_sum]
    linarith [Finset.sum_sub_distrib (f := fun k ↦ ∏ j ∈ u, g k j)
      (g := fun k ↦ ∏ j ∈ u, uf k j) (s := P_ndvd)]
  have h1log : 1 ≤ 1 + Real.log (2 ^ m : ℝ) := by linarith
  have hcomb :
      (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card * (1 + Real.log (2 ^ m : ℝ)) +
          (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card ≤
        (2 : ℝ) ^ (wmax + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
          (1 + Real.log (2 ^ m : ℝ)) := by
    calc (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card * (1 + Real.log (2 ^ m : ℝ)) +
            (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card
        ≤ (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card * (1 + Real.log (2 ^ m : ℝ)) +
            (2 : ℝ) ^ wmax * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
              (1 + Real.log (2 ^ m : ℝ)) :=
          add_le_add le_rfl (le_mul_of_one_le_right (by positivity) h1log)
      _ = (2 : ℝ) ^ (wmax + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
            (1 + Real.log (2 ^ m : ℝ)) := by rw [pow_succ']; ring
  linarith

/-- **Theorem 1**: target upper bound for `T_γ(2 ^ m, Z, w)`
with `Z_j = 2 ^ w_j * z_j`, `2 ≤ m`, positive weights `γ`, and all `z_j` odd. -/
theorem thm_T_target_CBCDBD (d m : ℕ) (hm : 2 ≤ m) {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    (w : ℕ → ℕ) {z : Fin d → ℤ} (hz : ∀ j : Fin d, Odd (z j)) :
    truncQualityT (2 ^ m) d m γ w (fun j ↦ (2 ^ w j.1 : ℤ) * z j) ≤
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        (productWeight γ u / (2 ^ m : ℝ)) *
          ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
            (1 + Real.log (2 ^ m : ℝ)) + targetBlockSumH m w z u) -
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        productWeight γ u * (Real.log 4) ^ u.card := by
  let Z : Fin d → ℤ := fun j ↦ (2 ^ w j.1 : ℤ) * z j
  rw [truncQualityT_eq_sum_powerset_charInd, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  rw [Finset.mem_filter, Finset.mem_erase] at hu
  rcases hu with ⟨⟨hu_ne, _⟩, hu_lt⟩
  have hne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu_ne
  have hγu_nn : 0 ≤ productWeight γ u := (productWeight_pos hγ u).le
  have hsub := prod_logSinHarmonicCoeff_sub_identity m w Z u hne
  have hbd := thm_T_target_subset_bound hm w hz hne hu_lt
  have hcomb :
      (∑ ℓ ∈ truncProjBoxNonzero m w u,
          charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)|) ≤
        (1 / (2 ^ m : ℝ)) *
            ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
              (1 + Real.log (2 ^ m : ℝ)) + targetBlockSumH m w z u) -
          (Real.log 4) ^ u.card := by
    have h2m_pos : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbd h2m_pos]
  calc productWeight γ u *
        ∑ ℓ ∈ truncProjBoxNonzero m w u,
          charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)|
      ≤ productWeight γ u *
          ((1 / (2 ^ m : ℝ)) *
              ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
                (1 + Real.log (2 ^ m : ℝ)) + targetBlockSumH m w z u) -
            (Real.log 4) ^ u.card) :=
        mul_le_mul_of_nonneg_left hcomb hγu_nn
    _ = (productWeight γ u / (2 ^ m : ℝ)) *
          ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
            (1 + Real.log (2 ^ m : ℝ)) + targetBlockSumH m w z u) -
          productWeight γ u * (Real.log 4) ^ u.card := by ring

/-- Reduced-dimension form of Theorem 1 for monotone reduction
indices `w`, expressing the second sum via `totalTargetH m γ w (effectiveDim d m w)`. -/
theorem thm_T_target_CBCDBD_effectiveDim (d m : ℕ) (hm : 2 ≤ m) {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    {w : ℕ → ℕ} (hw : Monotone w) {z : ℕ → ℤ} (hz : ∀ j : Fin d, Odd (z j.1)) :
    truncQualityT (2 ^ m) d m γ w (fun j ↦ (2 ^ w j.1 : ℤ) * z j.1) ≤
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        (productWeight γ u / (2 ^ m : ℝ)) *
          ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
            (1 + Real.log (2 ^ m : ℝ))) +
        totalTargetH m γ w (effectiveDim d m w) z / (2 ^ m : ℝ) -
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        productWeight γ u * (Real.log 4) ^ u.card := by
  have h1 := thm_T_target_CBCDBD d m hm hγ w hz
  rw [totalTargetH_effectiveDim_eq d m γ hw z, Finset.sum_div]
  refine h1.trans_eq ?_
  have hsplit :
      (∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
            (fun u ↦ ∀ j ∈ u, w j.1 < m),
          (productWeight γ u / (2 ^ m : ℝ)) *
            ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
              (1 + Real.log (2 ^ m : ℝ)) + targetBlockSumH m w (fun j : Fin d ↦ z j.1) u)) =
        (∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
              (fun u ↦ ∀ j ∈ u, w j.1 < m),
            (productWeight γ u / (2 ^ m : ℝ)) *
              ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
                (1 + Real.log (2 ^ m : ℝ)))) +
          ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
              (fun u ↦ ∀ j ∈ u, w j.1 < m),
            productWeight γ u * targetBlockSumH m w (fun j : Fin d ↦ z j.1) u /
              (2 ^ m : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  rw [hsplit]

end Papers.arxiv_2211_12237
