module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Gomez, Weijun Xie, "A note on
   quadratic constraints with indicator variables: Convex hull description and perspective
   relaxation", arXiv:2209.01433, https://arxiv.org/abs/2209.01433. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01433.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Approximate Robust Counterpart

Formalizes Section 5 of Gómez and Xie (`arXiv:2209.01433`), proving the Fenchel dual identity
(Lemma 1), the closed-form and rotated-cone SOCP reformulations of the perspective approximation for
cardinality-constrained ellipsoidal uncertainty (Proposition 6), the worst-case MIO equivalence
(`\eqref{eq:mio}`), and the conservative and $5/4$-approximation guarantees. For Section 6
portfolio comparisons and the budgeted-uncertainty LP reformulation, see
`Papers/arxiv_2209_01433/Computations.lean`.

## Main declarations

- **Descending ratio sorting and top-$k$ sum duality**:
  `card_filter_lt`, `exists_antitone_perm`, `exists_isDescRatioPerm`, `largestKSum_nonneg`,
  `sum_mul_le_threshold_dual`, `threshold_dual_eq_topK`, `largestKSum_eq_sum_descRatioPerm`,
  `isLeast_threshold_dual_largestKSum`.
- **Lemma 1 (Fenchel dual)**:
  `lem_fenchel_isGreatest_of_pos`, `lem_fenchel_zero_zero`, `lem_fenchel_isLUB`.
- **Proposition 6 (Approximate robust counterpart and SOCP)**:
  `isGreatest_perspApproxInnerSet`, `isGreatest_discreteUncertaintySet`,
  `mio_constraints_iff_discreteUncertainty_witness`, `discreteUncertaintySet_eq_mio`,
  `robustSocp_fiber_ge`, `isGLB_robustSocp_fiber`, `isLeast_robustSocp_fiber_of_pos`,
  `perspApproxOuterObj`, `prop_counterpart_isGLB`, `prop_counterpart_isLeast`,
  `convex_robustSocpFeasibleSet`.
- **Conservative and $5/4$-approximation guarantees**:
  `robustOuterObj`, `robustOuterObj_eq_perspApproxOuterObj`,
  `robust_persp_conservative_and_approx`.

## Source correspondence

- `main.tex` (`arXiv:2209.01433`):
  Section 5 (Proposition 6 `prop:counterpart`, Lemma 1 `lem:fenchel`, rotated-cone SOCP
  `\eqref{eq:robustSocp}`, conservative and $5/4$-approximation bounds) and
  Section 6 (`\eqref{eq:mio}`).

## Formalization notes

None in Section 5. See `Papers/arxiv_2209_01433/Computations.lean` for the Section 6
budgeted-uncertainty LP formalization note.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_01433

open scoped InnerProductSpace BigOperators

/-! ### Descending ratio permutation, top-$k$ sum, and threshold LP duality -/

/-- Cardinality of $\{i \in \mathrm{Fin}\; n : i < k\}$ equals $\min(k, n)$. -/
lemma card_filter_lt (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = min k n := by
  have hbij :
      (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = (Finset.range (min k n)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (lt_min hi i.isLt)
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range, lt_min_iff] at hm
      exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
  rw [hbij, Finset.card_range]

/-- Every finite real tuple admits a sorting permutation making `v ∘ σ` antitone. -/
lemma exists_antitone_perm {n : ℕ} (v : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (v ∘ σ) := by
  let f : Fin n → ℝ := fun i ↦ -(v i)
  refine ⟨Tuple.sort f, ?_⟩
  intro i j hij
  have hmono : f (Tuple.sort f i) ≤ f (Tuple.sort f j) := Tuple.monotone_sort f hij
  dsimp only [f, Function.comp_apply] at hmono ⊢
  linarith

/-- Existence of a permutation sorting $(y_i / d_i)^2$ in nonincreasing order (for nonzero
$\bm{d}$). -/
theorem exists_isDescRatioPerm {n : ℕ} (d y : Euc n) (_hd : ∀ i : Fin n, d i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), IsDescRatioPerm d y σ := by
  obtain ⟨σ, hσ⟩ := exists_antitone_perm (fun i : Fin n ↦ (y i / d i) ^ 2)
  exact ⟨σ, isDescRatioPerm_iff.mpr hσ⟩

/-- Nonnegativity of the top-$k$ ratio sum `largestKSum d y k` (for nonzero $\bm{d}$). -/
theorem largestKSum_nonneg {n : ℕ} (d y : Euc n) (_hd : ∀ i : Fin n, d i ≠ 0) (k : ℕ) :
    0 ≤ largestKSum d y k := by
  rw [largestKSum_def]
  have hmem :
      ((Finset.univ.powersetCard (min k n)).image
        (fun S : Finset (Fin n) ↦ ∑ i ∈ S, (y i / d i) ^ 2)).max'
          (by
            rw [Finset.image_nonempty, Finset.powersetCard_nonempty]
            exact (Nat.min_le_right k n).trans (by simp)) ∈
      (Finset.univ.powersetCard (min k n)).image
        (fun S : Finset (Fin n) ↦ ∑ i ∈ S, (y i / d i) ^ 2) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨S, -, hS⟩
  rw [← hS]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Weak LP-dual threshold upper bound for maximizing $\sum_i z_i v_i$ over
$\bm{z} \in [0, 1]^n$ with $\sum_i z_i \le k$: for any $\gamma \ge 0$,
$\sum_i z_i v_i \le \gamma k + \sum_i \max(0, v_i - \gamma)$. -/
theorem sum_mul_le_threshold_dual {n : ℕ} (v : Fin n → ℝ) {z : Euc n} {k : ℕ} {γ : ℝ}
    (hz : z ∈ unitCube n) (hsum : ∑ i : Fin n, z i ≤ (k : ℝ)) (hγ : 0 ≤ γ) :
    ∑ i : Fin n, z i * v i ≤ γ * (k : ℝ) + ∑ i : Fin n, max 0 (v i - γ) := by
  have hdecomp : ∑ i : Fin n, z i * v i =
      γ * (∑ i : Fin n, z i) + ∑ i : Fin n, z i * (v i - γ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdecomp]
  have h1 : γ * (∑ i : Fin n, z i) ≤ γ * (k : ℝ) := mul_le_mul_of_nonneg_left hsum hγ
  have h2 : ∑ i : Fin n, z i * (v i - γ) ≤ ∑ i : Fin n, max 0 (v i - γ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hz0 : 0 ≤ z i := (mem_unitCube_iff.mp hz i).1
    have hz1 : z i ≤ 1 := (mem_unitCube_iff.mp hz i).2
    calc z i * (v i - γ)
        ≤ z i * max 0 (v i - γ) := mul_le_mul_of_nonneg_left (le_max_right _ _) hz0
      _ ≤ 1 * max 0 (v i - γ) := mul_le_mul_of_nonneg_right hz1 (le_max_left _ _)
      _ = max 0 (v i - γ) := one_mul _
  linarith

/-- Threshold dual attainment at the $(k+1)$-st largest value: if $v_i \ge 0$ and $\sigma$ sorts
$v$ in nonincreasing order, then $\gamma^* = v_{\sigma(k)}$ (for $k < n$, else $0$) is
nonnegative and attains $\gamma^* k + \sum_i \max(0, v_i - \gamma^*) = \sum_{i < k} v_{\sigma(i)}$.
-/
theorem threshold_dual_eq_topK {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i : Fin n, 0 ≤ v i)
    {σ : Equiv.Perm (Fin n)} (hσ : Antitone (v ∘ σ)) (k : ℕ) :
    let γStar : ℝ := if h : k < n then v (σ ⟨k, h⟩) else 0
    0 ≤ γStar ∧
      γStar * (k : ℝ) + ∑ i : Fin n, max 0 (v i - γStar) =
        ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < k), v (σ i) := by
  intro γStar
  have hsum_perm :
      ∑ i : Fin n, max 0 (v i - γStar) = ∑ i : Fin n, max 0 (v (σ i) - γStar) := by
    exact (Equiv.sum_comp σ fun i ↦ max 0 (v i - γStar)).symm
  rw [hsum_perm]
  by_cases hk : k < n
  · have hγStar : γStar = v (σ ⟨k, hk⟩) := dite_eq_left hk
    refine ⟨hγStar ▸ hv (σ ⟨k, hk⟩), ?_⟩
    set I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
    have hsplit :
        ∑ i : Fin n, max 0 (v (σ i) - γStar) =
          (∑ i ∈ I, max 0 (v (σ i) - γStar)) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k), max 0 (v (σ i) - γStar) := by
      simpa [I] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)
          (fun i : Fin n ↦ max 0 (v (σ i) - γStar))).symm
    have hlow :
        ∑ i ∈ I, max 0 (v (σ i) - γStar) = ∑ i ∈ I, (v (σ i) - γStar) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ ⟨k, hk⟩ := le_of_lt (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hi).2)
      have hge : γStar ≤ v (σ i) := by
        rw [hγStar]
        exact hσ hik
      exact max_eq_right (sub_nonneg.mpr hge)
    have hhigh :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k), max 0 (v (σ i) - γStar) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hki : (⟨k, hk⟩ : Fin n) ≤ i :=
        Fin.mk_le_mk.mpr (not_lt.mp (Finset.mem_filter.mp hi).2)
      have hle : v (σ i) ≤ γStar := by
        rw [hγStar]
        exact hσ hki
      exact max_eq_left (sub_nonpos.mpr hle)
    rw [hsplit, hlow, hhigh, add_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_filter_lt, min_eq_left hk.le]
    ring
  · have hγStar : γStar = 0 := dite_eq_right hk
    refine ⟨by rw [hγStar], ?_⟩
    rw [hγStar, zero_mul, zero_add]
    have hI : (Finset.univ.filter fun i : Fin n ↦ i.val < k) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_lt_of_le i.isLt (not_lt.mp hk)
    rw [hI]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_zero, max_eq_right (hv (σ i))]

/-- Exact formula for `largestKSum d y k` along any descending-ratio permutation $\sigma$
(for nonzero $\bm{d}$). -/
theorem largestKSum_eq_sum_descRatioPerm {n : ℕ} {d y : Euc n} {σ : Equiv.Perm (Fin n)}
    (_hd : ∀ i : Fin n, d i ≠ 0) (hσ : IsDescRatioPerm d y σ) (k : ℕ) :
    largestKSum d y k =
      ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < k), (y (σ i) / d (σ i)) ^ 2 := by
  let v : Fin n → ℝ := fun i ↦ (y i / d i) ^ 2
  set I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  set Sstar : Finset (Fin n) := I.image σ
  have hSstar_card : Sstar.card = min k n := by
    rw [Finset.card_image_of_injective _ σ.injective, card_filter_lt]
  have hSstar_mem : Sstar ∈ Finset.univ.powersetCard (min k n) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSstar_card⟩
  have hSstar_sum : ∑ j ∈ Sstar, v j = ∑ i ∈ I, v (σ i) :=
    Finset.sum_image fun _ _ _ _ h ↦ σ.injective h
  rw [largestKSum_def]
  apply le_antisymm
  · refine Finset.max'_le _ _ _ ?_
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨S, hS, rfl⟩
    have hScard : S.card = min k n := (Finset.mem_powersetCard.mp hS).2
    let zS : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0)
    have hzS_cube : zS ∈ unitCube n := by
      rw [mem_unitCube_iff]
      intro i
      change 0 ≤ (if i ∈ S then (1 : ℝ) else 0) ∧ (if i ∈ S then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    have hzS_sum : ∑ i : Fin n, zS i ≤ (k : ℝ) := by
      have h1 : ∑ i : Fin n, zS i = (S.card : ℝ) := by
        change ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ)
        simp
      rw [h1, hScard]
      exact_mod_cast Nat.min_le_left k n
    have hdual :=
      threshold_dual_eq_topK (v := v) (fun _ ↦ sq_nonneg _) (isDescRatioPerm_iff.mp hσ) k
    have hle := sum_mul_le_threshold_dual v hzS_cube hzS_sum hdual.1
    have hLHS : ∑ i : Fin n, zS i * v i = ∑ i ∈ S, v i := by
      change ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) * v i = ∑ i ∈ S, v i
      simp
    rw [hLHS, hdual.2] at hle
    exact hle
  · rw [← hSstar_sum]
    have hmem : ∑ j ∈ Sstar, v j ∈
        (Finset.univ.powersetCard (min k n)).image
          (fun S : Finset (Fin n) ↦ ∑ i ∈ S, (y i / d i) ^ 2) :=
      Finset.mem_image.mpr ⟨Sstar, hSstar_mem, rfl⟩
    exact Finset.le_max' _ _ hmem

/-- Exact LP-dual minimum characterization of $(1/4)\, s(\bm{y})$ (`main.tex` Proposition 6
threshold step, for nonzero $\bm{d}$). -/
theorem isLeast_threshold_dual_largestKSum {n : ℕ} (d y : Euc n)
    (hd : ∀ i : Fin n, d i ≠ 0) (k : ℕ) :
    IsLeast
      ((fun γ : ℝ ↦ γ * (k : ℝ) + ∑ i : Fin n, max 0 ((1 / 4 : ℝ) * (y i / d i) ^ 2 - γ)) ''
        Set.Ici 0)
      ((1 / 4 : ℝ) * largestKSum d y k) := by
  obtain ⟨σ, hσ⟩ := exists_isDescRatioPerm d y hd
  let v : Fin n → ℝ := fun i ↦ (1 / 4 : ℝ) * (y i / d i) ^ 2
  have hv_nonneg : ∀ i : Fin n, 0 ≤ v i := fun i ↦ by positivity
  have hv_anti : Antitone (v ∘ σ) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (isDescRatioPerm_iff.mp hσ hij) (by norm_num)
  have htopK :
      ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i.val < k), v (σ i) =
        (1 / 4 : ℝ) * largestKSum d y k := by
    rw [largestKSum_eq_sum_descRatioPerm hd hσ k, Finset.mul_sum]
  have hdual := threshold_dual_eq_topK hv_nonneg hv_anti k
  set I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  set Sstar : Finset (Fin n) := I.image σ
  refine ⟨⟨_, hdual.1, hdual.2.trans htopK⟩, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  let zStar : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ Sstar then (1 : ℝ) else 0)
  have hz_cube : zStar ∈ unitCube n := by
    rw [mem_unitCube_iff]
    intro i
    change 0 ≤ (if i ∈ Sstar then (1 : ℝ) else 0) ∧ (if i ∈ Sstar then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hz_sum : ∑ i : Fin n, zStar i ≤ (k : ℝ) := by
    have h1 : ∑ i : Fin n, zStar i = (Sstar.card : ℝ) := by
      change ∑ i : Fin n, (if i ∈ Sstar then (1 : ℝ) else 0) = (Sstar.card : ℝ)
      simp
    rw [h1, Finset.card_image_of_injective _ σ.injective, card_filter_lt]
    exact_mod_cast Nat.min_le_left k n
  have hLHS : ∑ i : Fin n, zStar i * v i = (1 / 4 : ℝ) * largestKSum d y k := by
    have h1 : ∑ i : Fin n, zStar i * v i = ∑ j ∈ Sstar, v j := by
      change ∑ i : Fin n, (if i ∈ Sstar then (1 : ℝ) else 0) * v i = ∑ j ∈ Sstar, v j
      simp
    rw [h1, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h), htopK]
  rw [← hLHS]
  exact sum_mul_le_threshold_dual v hz_cube hz_sum hγ

/-! ### Lemma 1: Fenchel dual of $x^2 / z$ -/

/-- Positive-$z$ case of Lemma 1 (Fenchel dual): for $0 < z \le 1$,
$\max_{p \in \mathbb{R}} (px - \frac{p^2}{4} z) = x^2 / z$, attained at $p^* = 2x / z$. -/
theorem lem_fenchel_isGreatest_of_pos (x : ℝ) {z : ℝ} (hz0 : 0 < z) (_hz1 : z ≤ 1) :
    IsGreatest (Set.range fun p : ℝ ↦ p * x - p ^ 2 / 4 * z) (x ^ 2 / z) := by
  have hzne : z ≠ 0 := ne_of_gt hz0
  refine ⟨⟨2 * x / z, ?_⟩, ?_⟩
  · field_simp [hzne]
    ring
  · rintro _ ⟨p, rfl⟩
    have hdiff : x ^ 2 / z - (p * x - p ^ 2 / 4 * z) = (z / 4) * (p - 2 * x / z) ^ 2 := by
      field_simp [hzne]
      ring
    have hnn : 0 ≤ (z / 4) * (p - 2 * x / z) ^ 2 := by positivity
    linarith

/-- Zero-zero case of Lemma 1 (Fenchel dual): when $x = z = 0$, the maximum is $0$. -/
theorem lem_fenchel_zero_zero :
    IsGreatest (Set.range fun p : ℝ ↦ p * (0 : ℝ) - p ^ 2 / 4 * 0) 0 := by
  refine ⟨⟨0, by norm_num⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  norm_num

/-- Lemma 1 (Fenchel dual): for all $x \in \mathbb{R}$ and $0 \le z \le 1$,
$\sup_{p \in \mathbb{R}} (px - \frac{p^2}{4} z) = x^2 / z$ in $[-\infty, +\infty]$ under the
extended division convention `extDiv`. -/
theorem lem_fenchel_isLUB (x : ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    IsLUB (Set.range fun p : ℝ ↦ ((p * x - p ^ 2 / 4 * z : ℝ) : EReal))
      (extDiv (x ^ 2) z) := by
  rcases hz0.eq_or_lt with rfl | hzpos
  · by_cases hx : x = 0
    · subst hx
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, extDiv_zero_left,
        mul_zero, sub_self, EReal.coe_zero]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨p, rfl⟩; exact le_rfl
      · intro u hu; exact hu ⟨0, rfl⟩
    · have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      rw [extDiv_of_pos_zero hx2pos]
      refine ⟨fun _ _ ↦ le_top, ?_⟩
      intro u hu
      cases u with
      | bot =>
        have h0 : ((0 : ℝ) : EReal) ≤ ⊥ := by
          simpa using hu ⟨0, rfl⟩
        exact absurd h0 (by simp)
      | top => exact le_rfl
      | coe r =>
        exfalso
        have hle := hu ⟨(r + 1) / x, rfl⟩
        have hval : (r + 1) / x * x - ((r + 1) / x) ^ 2 / 4 * 0 = r + 1 := by
          field_simp [hx]
          ring
        dsimp only at hle
        rw [hval, EReal.coe_le_coe_iff] at hle
        linarith
  · rw [extDiv_of_ne_zero _ (ne_of_gt hzpos)]
    have hgt := lem_fenchel_isGreatest_of_pos x hzpos hz1
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hgt.2 ⟨p, rfl⟩)
    · intro u hu
      rcases hgt.1 with ⟨p, hp⟩
      have hmem : ((x ^ 2 / z : ℝ) : EReal) ∈
          Set.range (fun p : ℝ ↦ ((p * x - p ^ 2 / 4 * z : ℝ) : EReal)) :=
        ⟨p, congrArg (fun r : ℝ ↦ (r : EReal)) hp⟩
      exact hu hmem

/-! ### Proposition 6: Inner maximization, MIO equivalence, and rotated-cone SOCP -/

private lemma exists_opt_discrete_witness {n : ℕ} {d y : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) :
    ∃ x z : Euc n,
      z ∈ binaryCube n ∧
      ∑ i : Fin n, (d i * x i) ^ 2 ≤ b ∧
      ∑ i : Fin n, |z i| ≤ (k : ℝ) ∧
      hadamardProd x (onesVec n - z) = 0 ∧
      (x, z) ∈ perspApproxInnerSet d b k ∧
      ⟪x, y⟫_ℝ = Real.sqrt (b * largestKSum d y k) := by
  obtain ⟨σ, hσ⟩ := exists_isDescRatioPerm d y hd
  set I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  set S : Finset (Fin n) := I.image σ
  have hS_sum : ∑ i ∈ S, (y i / d i) ^ 2 = largestKSum d y k := by
    rw [largestKSum_eq_sum_descRatioPerm hd hσ k]
    exact Finset.sum_image fun _ _ _ _ h ↦ σ.injective h
  let zStar : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0)
  have hz_bin : zStar ∈ binaryCube n := by
    rw [mem_binaryCube_iff]
    intro i
    change (if i ∈ S then (1 : ℝ) else 0) = 0 ∨ (if i ∈ S then (1 : ℝ) else 0) = 1
    split_ifs <;> simp
  have hz_card : ∑ i : Fin n, |zStar i| ≤ (k : ℝ) := by
    have h1 : ∑ i : Fin n, |zStar i| = (S.card : ℝ) := by
      have habs : ∀ i : Fin n, |zStar i| = if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
        change |(if i ∈ S then (1 : ℝ) else 0)| = _
        split_ifs <;> norm_num
      simp_rw [habs]
      simp
    rw [h1, Finset.card_image_of_injective _ σ.injective, card_filter_lt]
    exact_mod_cast Nat.min_le_left k n
  have hz_sum : ∑ i : Fin n, zStar i ≤ (k : ℝ) := by
    have heq : ∑ i : Fin n, zStar i = ∑ i : Fin n, |zStar i| :=
      Finset.sum_congr rfl fun i _ ↦ (binary_coord_props hz_bin i).2.2.1.symm
    rw [heq]
    exact hz_card
  set s : ℝ := largestKSum d y k
  have hs_nn : 0 ≤ s := largestKSum_nonneg d y hd k
  by_cases hs0 : s = 0
  · refine ⟨0, zStar, hz_bin, by simpa using hb, hz_card, by simp, ?_, ?_⟩
    · rw [mem_perspApproxInnerSet_iff]
      refine ⟨binaryCube_subset_unitCube n hz_bin, ?_, hz_sum⟩
      rw [sum_extDiv_sq_le_coe_iff (fun i ↦ (binary_coord_props hz_bin i).1)]
      exact ⟨fun i _ ↦ by simp, by simpa using hb⟩
    · simp [hs0]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    let c : ℝ := Real.sqrt (b / s)
    let xStar : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then c * (y i / (d i) ^ 2) else 0)
    have hcomp : hadamardProd xStar (onesVec n - zStar) = 0 := by
      rw [hadamardProd_eq_zero_iff]
      intro i
      rw [PiLp.sub_apply, onesVec_apply]
      change (if i ∈ S then c * (y i / (d i) ^ 2) else 0) *
        (1 - (if i ∈ S then (1 : ℝ) else 0)) = 0
      split_ifs <;> ring
    have hquad : ∑ i : Fin n, (d i * xStar i) ^ 2 = b := by
      have hterm : ∀ i : Fin n,
          (d i * xStar i) ^ 2 = if i ∈ S then (b / s) * (y i / d i) ^ 2 else 0 := by
        intro i
        change (d i * (if i ∈ S then c * (y i / (d i) ^ 2) else 0)) ^ 2 = _
        split_ifs with hi
        · have hc2 : c ^ 2 = b / s := Real.sq_sqrt (div_nonneg hb hs_nn)
          have hdi : d i ≠ 0 := hd i
          calc (d i * (c * (y i / (d i) ^ 2))) ^ 2
              = c ^ 2 * (y i / d i) ^ 2 := by field_simp [hdi]
            _ = (b / s) * (y i / d i) ^ 2 := by rw [hc2]
        · ring
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, ← Finset.mul_sum, hS_sum]
      exact div_mul_cancel₀ b hs0
    have hpersp : (xStar, zStar) ∈ perspApproxInnerSet d b k := by
      rw [mem_perspApproxInnerSet_iff]
      refine ⟨binaryCube_subset_unitCube n hz_bin, ?_, hz_sum⟩
      rw [sum_extDiv_sq_le_coe_iff (fun i ↦ (binary_coord_props hz_bin i).1)]
      refine ⟨fun i hzi ↦ ?_, ?_⟩
      · have hiS : i ∉ S := by
          intro hi
          have : zStar i = 1 := by change (if i ∈ S then (1 : ℝ) else 0) = 1; simp [hi]
          linarith
        change d i * (if i ∈ S then c * (y i / (d i) ^ 2) else 0) = 0
        simp [hiS]
      · have hterm : ∀ i : Fin n, (d i * xStar i) ^ 2 / zStar i = (d i * xStar i) ^ 2 := by
          intro i
          by_cases hi : i ∈ S
          · have hzi : zStar i = 1 := by change (if i ∈ S then (1 : ℝ) else 0) = 1; simp [hi]
            rw [hzi, div_one]
          · have hxi : xStar i = 0 := by
              change (if i ∈ S then c * (y i / (d i) ^ 2) else 0) = 0; simp [hi]
            simp [hxi]
        simp_rw [hterm]
        exact hquad.le
    have hinner : ⟪xStar, y⟫_ℝ = Real.sqrt (b * s) := by
      rw [inner_eq_sum]
      have hterm : ∀ i : Fin n,
          xStar i * y i = if i ∈ S then c * (y i / d i) ^ 2 else 0 := by
        intro i
        change (if i ∈ S then c * (y i / (d i) ^ 2) else 0) * y i = _
        split_ifs with hi
        · field_simp [hd i]
        · ring
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, ← Finset.mul_sum, hS_sum]
      calc c * s = Real.sqrt (b / s) * Real.sqrt (s ^ 2) := by
            rw [Real.sqrt_sq hs_nn]
        _ = Real.sqrt ((b / s) * s ^ 2) := (Real.sqrt_mul (div_nonneg hb hs_nn) _).symm
        _ = Real.sqrt (b * s) := by
            congr 1
            field_simp [hs0]
    exact ⟨xStar, zStar, hz_bin, hquad.le, hz_card, hcomp, hpersp, hinner⟩

/-- Inner perspective maximization value of `\eqref{eq:approximation}`: for nonzero $\bm{d}$ and
$b \ge 0$, the maximum of $\bm{x}'\bm{y}$ over `perspApproxInnerSet d b k` is attained and equals
$\sqrt{b\, s(\bm{y})}$. -/
theorem isGreatest_perspApproxInnerSet {n : ℕ} {d y : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) :
    IsGreatest ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) '' perspApproxInnerSet d b k)
      (Real.sqrt (b * largestKSum d y k)) := by
  obtain ⟨xStar, zStar, -, -, -, -, hpersp, hinner⟩ := exists_opt_discrete_witness hd hb k
  refine ⟨⟨(xStar, zStar), hpersp, hinner⟩, ?_⟩
  rintro _ ⟨⟨x, z⟩, hmem, rfl⟩
  rcases mem_perspApproxInnerSet_iff.mp hmem with ⟨hz_cube, hpersp_le, hz_sum⟩
  have hz_nn : ∀ i : Fin n, 0 ≤ z i := fun i ↦ (mem_unitCube_iff.mp hz_cube i).1
  rcases (sum_extDiv_sq_le_coe_iff hz_nn b).mp hpersp_le with ⟨hzero, hsum_le⟩
  have hinner_eq :
      ⟪x, y⟫_ℝ =
        ∑ i : Fin n, ((d i * x i) / Real.sqrt (z i)) * ((y i / d i) * Real.sqrt (z i)) := by
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hzi : z i = 0
    · have hdx : d i * x i = 0 := hzero i hzi
      have hxi : x i = 0 := (mul_eq_zero.mp hdx).resolve_left (hd i)
      simp [hxi, hzi]
    · have hsq_ne : Real.sqrt (z i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hz_nn i) (Ne.symm hzi)))
      have hdi : d i ≠ 0 := hd i
      field_simp [hdi, hsq_ne]
  have hcs :
      ⟪x, y⟫_ℝ ≤
        Real.sqrt (∑ i : Fin n, (d i * x i) ^ 2 / z i) *
          Real.sqrt (∑ i : Fin n, z i * (y i / d i) ^ 2) := by
    rw [hinner_eq]
    calc ∑ i : Fin n, ((d i * x i) / Real.sqrt (z i)) * ((y i / d i) * Real.sqrt (z i))
        ≤ ∑ i : Fin n,
            |(d i * x i) / Real.sqrt (z i)| * |(y i / d i) * Real.sqrt (z i)| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ Real.sqrt (∑ i : Fin n, |(d i * x i) / Real.sqrt (z i)| ^ 2) *
            Real.sqrt (∑ i : Fin n, |(y i / d i) * Real.sqrt (z i)| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt (∑ i : Fin n, (d i * x i) ^ 2 / z i) *
            Real.sqrt (∑ i : Fin n, z i * (y i / d i) ^ 2) := by
          congr 2
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq_abs, div_pow, Real.sq_sqrt (hz_nn i)]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq_abs, mul_pow, Real.sq_sqrt (hz_nn i), mul_comm]
  have htop_le : ∑ i : Fin n, z i * (y i / d i) ^ 2 ≤ largestKSum d y k := by
    obtain ⟨σ, hσ⟩ := exists_isDescRatioPerm d y hd
    have hdual := threshold_dual_eq_topK (v := fun i : Fin n ↦ (y i / d i) ^ 2)
      (fun _ ↦ sq_nonneg _) (isDescRatioPerm_iff.mp hσ) k
    have h1 := sum_mul_le_threshold_dual (fun i : Fin n ↦ (y i / d i) ^ 2) hz_cube hz_sum hdual.1
    rwa [hdual.2, ← largestKSum_eq_sum_descRatioPerm hd hσ k] at h1
  calc ⟪x, y⟫_ℝ
      ≤ Real.sqrt (∑ i : Fin n, (d i * x i) ^ 2 / z i) *
          Real.sqrt (∑ i : Fin n, z i * (y i / d i) ^ 2) := hcs
    _ ≤ Real.sqrt b * Real.sqrt (largestKSum d y k) := by
        gcongr
    _ = Real.sqrt (b * largestKSum d y k) := (Real.sqrt_mul hb _).symm

/-- Inner discrete maximization value over `discreteUncertaintySet aTilde d b k`: for nonzero
$\bm{d}$ and $b \ge 0$, the maximum of $\bm{a}'\bm{y}$ over $\mathcal{U}$ is attained and equals
$\tilde{\bm{a}}'\bm{y} + \sqrt{b\, s(\bm{y})}$. -/
theorem isGreatest_discreteUncertaintySet {n : ℕ} {aTilde d y : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) :
    IsGreatest ((fun a : Euc n ↦ ⟪a, y⟫_ℝ) '' discreteUncertaintySet aTilde d b k)
      (⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) := by
  obtain ⟨xStar, zStar, hz_bin, hquad, hz_card, hcomp, -, hinner⟩ :=
    exists_opt_discrete_witness hd hb k (y := y)
  have haStar_mem : aTilde + xStar ∈ discreteUncertaintySet aTilde d b k := by
    rw [mem_discreteUncertaintySet_iff]
    exact ⟨xStar, zStar, hz_bin, rfl, hquad, hz_card, hcomp⟩
  refine ⟨⟨aTilde + xStar, haStar_mem, by dsimp only; rw [inner_add_left, hinner]⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rcases mem_discreteUncertaintySet_iff.mp ha with ⟨x, z, hz_bin', rfl, hquad', hz_card', hcomp'⟩
  have hpersp_mem : (x, z) ∈ perspApproxInnerSet d b k := by
    rw [mem_perspApproxInnerSet_iff]
    refine ⟨binaryCube_subset_unitCube n hz_bin', ?_, ?_⟩
    · rw [sum_extDiv_sq_le_coe_iff (fun i ↦ (binary_coord_props hz_bin' i).1)]
      refine ⟨fun i hzi ↦ ?_, ?_⟩
      · have hxi : x i = 0 := by
          have hc := hadamardProd_eq_zero_iff.mp hcomp' i
          have hc' : x i * (1 - z i) = 0 := by simpa [onesVec_apply] using hc
          rw [hzi] at hc'
          linarith
        simp [hxi]
      · have hterm : ∀ i : Fin n, (d i * x i) ^ 2 / z i = (d i * x i) ^ 2 := by
          intro i
          rcases mem_binaryCube_iff.mp hz_bin' i with hzi0 | hzi1
          · have hxi : x i = 0 := by
              have hc := hadamardProd_eq_zero_iff.mp hcomp' i
              have hc' : x i * (1 - z i) = 0 := by simpa [onesVec_apply] using hc
              rw [hzi0] at hc'
              linarith
            simp [hxi]
          · rw [hzi1, div_one]
        simp_rw [hterm]
        exact hquad'
    · have heq : ∑ i : Fin n, z i = ∑ i : Fin n, |z i| :=
        Finset.sum_congr rfl fun i _ ↦ (binary_coord_props hz_bin' i).2.2.1.symm
      rw [heq]
      exact hz_card'
  have hle := (isGreatest_perspApproxInnerSet hd hb k (y := y)).2 ⟨(x, z), hpersp_mem, rfl⟩
  dsimp only
  rw [inner_add_left]
  linarith

/-- Witness-level equivalence between the Section 6 worst-case MIO perspective constraints and the
original discrete ellipsoidal uncertainty constraints for any binary $\bm{z} \in \{0,1\}^n$. -/
theorem mio_constraints_iff_discreteUncertainty_witness {n : ℕ} {d x z : Euc n} {b : ℝ} {k : ℕ}
    (hz : z ∈ binaryCube n) :
    ((∑ i : Fin n, extDiv ((d i * x i) ^ 2) (z i)) ≤ (b : EReal) ∧
      ∑ i : Fin n, z i ≤ (k : ℝ) ∧ hadamardProd x (onesVec n - z) = 0) ↔
    (∑ i : Fin n, (d i * x i) ^ 2 ≤ b ∧ ∑ i : Fin n, |z i| ≤ (k : ℝ) ∧
      hadamardProd x (onesVec n - z) = 0) := by
  have hz_nn : ∀ i : Fin n, 0 ≤ z i := fun i ↦ (binary_coord_props hz i).1
  have habs_sum : ∑ i : Fin n, |z i| = ∑ i : Fin n, z i :=
    Finset.sum_congr rfl fun i _ ↦ (binary_coord_props hz i).2.2.1
  rw [sum_extDiv_sq_le_coe_iff hz_nn b, habs_sum]
  constructor
  · rintro ⟨⟨-, hsum⟩, hkz, hcomp⟩
    have hterm : ∀ i : Fin n, (d i * x i) ^ 2 / z i = (d i * x i) ^ 2 := by
      intro i
      rcases mem_binaryCube_iff.mp hz i with hzi0 | hzi1
      · have hxi : x i = 0 := by
          have hc : x i * (1 - z i) = 0 := by
            simpa [onesVec_apply] using hadamardProd_eq_zero_iff.mp hcomp i
          rw [hzi0] at hc
          linarith
        simp [hxi]
      · rw [hzi1, div_one]
    refine ⟨?_, hkz, hcomp⟩
    have hsum_eq : ∑ i : Fin n, (d i * x i) ^ 2 / z i = ∑ i : Fin n, (d i * x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [← hsum_eq]
    exact hsum
  · rintro ⟨hsum, hkz, hcomp⟩
    have hzero : ∀ i : Fin n, z i = 0 → d i * x i = 0 := by
      intro i hzi0
      have hxi : x i = 0 := by
        have hc : x i * (1 - z i) = 0 := by
          simpa [onesVec_apply] using hadamardProd_eq_zero_iff.mp hcomp i
        rw [hzi0] at hc
        linarith
      simp [hxi]
    have hterm : ∀ i : Fin n, (d i * x i) ^ 2 / z i = (d i * x i) ^ 2 := by
      intro i
      rcases mem_binaryCube_iff.mp hz i with hzi0 | hzi1
      · simp [hzero i hzi0]
      · rw [hzi1, div_one]
    refine ⟨⟨hzero, ?_⟩, hkz, hcomp⟩
    simp_rw [hterm]
    exact hsum

/-- Set-level equivalence between `discreteUncertaintySet` and the worst-case MIO feasible region
of Section 6 (`\eqref{eq:mio}`). -/
theorem discreteUncertaintySet_eq_mio {n : ℕ} (aTilde d : Euc n) (b : ℝ) (k : ℕ) :
    discreteUncertaintySet aTilde d b k =
      {a : Euc n | ∃ x z : Euc n, z ∈ binaryCube n ∧ a = aTilde + x ∧
        (∑ i : Fin n, extDiv ((d i * x i) ^ 2) (z i)) ≤ (b : EReal) ∧
        ∑ i : Fin n, z i ≤ (k : ℝ) ∧ hadamardProd x (onesVec n - z) = 0} := by
  ext a
  rw [mem_discreteUncertaintySet_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, z, hz, ha, hquad, hkz, hcomp⟩
    obtain ⟨hmio1, hmio2, hmio3⟩ :=
      (mio_constraints_iff_discreteUncertainty_witness hz).mpr ⟨hquad, hkz, hcomp⟩
    exact ⟨x, z, hz, ha, hmio1, hmio2, hmio3⟩
  · rintro ⟨x, z, hz, ha, hmio1, hmio2, hmio3⟩
    obtain ⟨hquad, hkz, hcomp⟩ :=
      (mio_constraints_iff_discreteUncertainty_witness hz).mp ⟨hmio1, hmio2, hmio3⟩
    exact ⟨x, z, hz, ha, hquad, hkz, hcomp⟩

/-- Weak duality / fiber lower bound for the rotated-cone SOCP of Proposition 6: any feasible
$(\bm{y}, \bm{t}, \lambda, \mu)$ satisfies
$\tilde{\bm{a}}'\bm{y} + \sqrt{b\, s(\bm{y})} \le \mathrm{robustSocpObj}(\bm{y}, \bm{t}, \lambda,
\mu)$. -/
theorem robustSocp_fiber_ge {n : ℕ} {aTilde d y t : Euc n} {b lam mu : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) (ht : ∀ i : Fin n, 0 ≤ t i)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hcone : ∀ i : Fin n, (y i / d i) ^ 2 ≤ 4 * (t i + mu) * lam) :
    ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k) ≤
      robustSocpObj aTilde b k (y, t, lam, mu) := by
  rw [robustSocpObj_apply]
  suffices h : Real.sqrt (b * largestKSum d y k) ≤
      lam * b + mu * (k : ℝ) + ∑ i : Fin n, t i by linarith
  have hsum_t_nn : 0 ≤ ∑ i : Fin n, t i := Finset.sum_nonneg fun i _ ↦ ht i
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hy0 : ∀ i : Fin n, (y i / d i) ^ 2 = 0 := fun i ↦ by
      have hi := hcone i
      simp only [mul_zero] at hi
      exact le_antisymm hi (sq_nonneg _)
    have hs0 : largestKSum d y k = 0 := by
      obtain ⟨σ, hσ⟩ := exists_isDescRatioPerm d y hd
      rw [largestKSum_eq_sum_descRatioPerm hd hσ k]
      exact Finset.sum_eq_zero fun i _ ↦ hy0 (σ i)
    rw [hs0, mul_zero, Real.sqrt_zero, zero_mul, zero_add]
    exact add_nonneg (mul_nonneg hmu (Nat.cast_nonneg k)) hsum_t_nn
  · set γ : ℝ := lam * mu
    have hγ_nn : 0 ≤ γ := mul_nonneg hlam_pos.le hmu
    have hterm : ∀ i : Fin n, max 0 ((1 / 4 : ℝ) * (y i / d i) ^ 2 - γ) ≤ lam * t i := by
      intro i
      refine max_le (mul_nonneg hlam_pos.le (ht i)) ?_
      have hi := hcone i
      dsimp only [γ]
      linarith
    have hdual_lb :
        (1 / 4 : ℝ) * largestKSum d y k ≤
          γ * (k : ℝ) + ∑ i : Fin n, max 0 ((1 / 4 : ℝ) * (y i / d i) ^ 2 - γ) :=
      (isLeast_threshold_dual_largestKSum d y hd k).2 ⟨γ, hγ_nn, rfl⟩
    have hlamB : (1 / 4 : ℝ) * largestKSum d y k ≤ lam * (mu * (k : ℝ) + ∑ i : Fin n, t i) := by
      calc (1 / 4 : ℝ) * largestKSum d y k
          ≤ γ * (k : ℝ) + ∑ i : Fin n, max 0 ((1 / 4 : ℝ) * (y i / d i) ^ 2 - γ) := hdual_lb
        _ ≤ γ * (k : ℝ) + ∑ i : Fin n, lam * t i :=
            add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hterm i)
        _ = lam * (mu * (k : ℝ) + ∑ i : Fin n, t i) := by
            rw [← Finset.mul_sum]
            dsimp only [γ]
            ring
    set A : ℝ := lam * b
    set B : ℝ := mu * (k : ℝ) + ∑ i : Fin n, t i
    have hA_nn : 0 ≤ A := mul_nonneg hlam_pos.le hb
    have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg hmu (Nat.cast_nonneg k)) hsum_t_nn
    have hsq : b * largestKSum d y k ≤ (A + B) ^ 2 := by
      have h1 : b * largestKSum d y k ≤ 4 * (A * B) := by
        have hmul := mul_le_mul_of_nonneg_left hlamB hb
        have hAB : A * B = b * (lam * B) := by dsimp only [A, B]; ring
        linarith
      nlinarith [sq_nonneg (A - B)]
    calc Real.sqrt (b * largestKSum d y k)
        ≤ Real.sqrt ((A + B) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = A + B := Real.sqrt_sq (add_nonneg hA_nn hB_nn)
      _ = lam * b + mu * (k : ℝ) + ∑ i : Fin n, t i := by dsimp only [A, B]; ring

private lemma exists_socp_fiber_of_lam_pos {n : ℕ} (aTilde d y : Euc n) (b : ℝ) (k : ℕ)
    (hd : ∀ i : Fin n, d i ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (t : Euc n) (mu : ℝ),
      (y, t, lam, mu) ∈ robustSocpFeasibleSet Set.univ d ∧
      robustSocpObj aTilde b k (y, t, lam, mu) =
        ⟪aTilde, y⟫_ℝ + lam * b + ((1 / 4 : ℝ) * largestKSum d y k) / lam := by
  obtain ⟨σ, hσ⟩ := exists_isDescRatioPerm d y hd
  let v : Fin n → ℝ := fun i ↦ (1 / 4 : ℝ) * (y i / d i) ^ 2
  have hv_nn : ∀ i : Fin n, 0 ≤ v i := fun _ ↦ by positivity
  have hv_anti : Antitone (v ∘ σ) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (isDescRatioPerm_iff.mp hσ hij) (by norm_num)
  have hdual := threshold_dual_eq_topK hv_nn hv_anti k
  set γStar : ℝ := if h : k < n then v (σ ⟨k, h⟩) else 0
  have hγ_nn : 0 ≤ γStar := hdual.1
  have htopK :
      γStar * (k : ℝ) + ∑ i : Fin n, max 0 (v i - γStar) =
        (1 / 4 : ℝ) * largestKSum d y k := by
    rw [hdual.2, largestKSum_eq_sum_descRatioPerm hd hσ k, Finset.mul_sum]
  let mu : ℝ := γStar / lam
  let t : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ max 0 (v i - γStar) / lam)
  refine ⟨t, mu, ?_, ?_⟩
  · rw [mem_robustSocpFeasibleSet_iff]
    refine ⟨Set.mem_univ _, fun i ↦ div_nonneg (le_max_left _ _) hlam.le, hlam.le,
      div_nonneg hγ_nn hlam.le, fun i ↦ ?_⟩
    have ht_i : t i = max 0 (v i - γStar) / lam := rfl
    rw [ht_i]
    have hmul : 4 * (max 0 (v i - γStar) / lam + γStar / lam) * lam =
        4 * (max 0 (v i - γStar) + γStar) := by
      field_simp [ne_of_gt hlam]
    rw [hmul]
    have hmax : v i - γStar ≤ max 0 (v i - γStar) := le_max_right _ _
    dsimp only [v] at hmax
    linarith
  · rw [robustSocpObj_apply]
    have hsum_t : ∑ i : Fin n, t i = (∑ i : Fin n, max 0 (v i - γStar)) / lam := by
      change ∑ i : Fin n, max 0 (v i - γStar) / lam = _
      rw [← Finset.sum_div]
    rw [hsum_t]
    have hcomb :
        mu * (k : ℝ) + (∑ i : Fin n, max 0 (v i - γStar)) / lam =
          (γStar * (k : ℝ) + ∑ i : Fin n, max 0 (v i - γStar)) / lam := by
      dsimp only [mu]
      ring
    rw [add_assoc (⟪aTilde, y⟫_ℝ + lam * b) (mu * (k : ℝ)), hcomb, htopK]

/-- Fixed-$\bm{y}$ infimum equivalence for the rotated-cone SOCP of Proposition 6 for all $b \ge 0$
and $k \in \mathbb{N}$. -/
theorem isGLB_robustSocp_fiber {n : ℕ} {aTilde d y : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) :
    IsGLB
      ((fun q ↦ robustSocpObj aTilde b k q) ''
        {q ∈ robustSocpFeasibleSet Set.univ d | q.1 = y})
      (⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨y', t, lam, mu⟩, ⟨hfeas, rfl⟩, rfl⟩
    rcases mem_robustSocpFeasibleSet_iff.mp hfeas with ⟨-, ht, hlam, hmu, hcone⟩
    exact robustSocp_fiber_ge hd hb k ht hlam hmu hcone
  · intro m hm
    by_contra hlt
    push Not at hlt
    set ε : ℝ := m - (⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k))
    have hε : 0 < ε := sub_pos.mpr hlt
    set s : ℝ := largestKSum d y k
    have hs_nn : 0 ≤ s := largestKSum_nonneg d y hd k
    rcases hb.eq_or_lt with rfl | hb_pos
    · have hlam_pos : 0 < (s + 1) / ε := div_pos (by linarith) hε
      obtain ⟨t, mu, hfeas, hobj⟩ := exists_socp_fiber_of_lam_pos aTilde d y 0 k hd hlam_pos
      have hm_le : m ≤ robustSocpObj aTilde 0 k (y, t, (s + 1) / ε, mu) :=
        hm ⟨(y, t, (s + 1) / ε, mu), ⟨hfeas, rfl⟩, rfl⟩
      rw [hobj, mul_zero, add_zero] at hm_le
      have hsmall : ((1 / 4 : ℝ) * s) / ((s + 1) / ε) < ε := by
        rw [div_lt_iff₀ hlam_pos]
        have h1 : ε * ((s + 1) / ε) = s + 1 := mul_div_cancel₀ _ (ne_of_gt hε)
        linarith
      have hroot : Real.sqrt (0 * s) = 0 := by simp
      dsimp only [ε] at hsmall
      linarith [hroot]
    · rcases hs_nn.eq_or_lt with hs0 | hs_pos
      · have hs0' : s = 0 := hs0.symm
        have hlam_pos : 0 < ε / (2 * b) := div_pos hε (by linarith)
        obtain ⟨t, mu, hfeas, hobj⟩ := exists_socp_fiber_of_lam_pos aTilde d y b k hd hlam_pos
        have hm_le : m ≤ robustSocpObj aTilde b k (y, t, ε / (2 * b), mu) :=
          hm ⟨(y, t, ε / (2 * b), mu), ⟨hfeas, rfl⟩, rfl⟩
        rw [hobj] at hm_le
        have hval : (ε / (2 * b)) * b + ((1 / 4 : ℝ) * s) / (ε / (2 * b)) = ε / 2 := by
          rw [hs0']
          field_simp [ne_of_gt hb_pos]
          ring
        have hroot : Real.sqrt (b * s) = 0 := by simp [hs0']
        dsimp only [ε] at hval hε
        linarith [hroot, hval, hm_le]
      · set lamStar : ℝ := Real.sqrt (s / (4 * b))
        have hlam_pos : 0 < lamStar := Real.sqrt_pos.mpr (div_pos hs_pos (by linarith))
        obtain ⟨t, mu, hfeas, hobj⟩ := exists_socp_fiber_of_lam_pos aTilde d y b k hd hlam_pos
        have hm_le : m ≤ robustSocpObj aTilde b k (y, t, lamStar, mu) :=
          hm ⟨(y, t, lamStar, mu), ⟨hfeas, rfl⟩, rfl⟩
        rw [hobj] at hm_le
        have hopt : lamStar * b + ((1 / 4 : ℝ) * s) / lamStar = Real.sqrt (b * s) := by
          have hlam2 : lamStar ^ 2 = s / (4 * b) :=
            Real.sq_sqrt (div_nonneg hs_nn (by linarith))
          have h1 : lamStar * b = Real.sqrt (b * s) / 2 := by
            have hsq_eq : (lamStar * b) ^ 2 = (Real.sqrt (b * s) / 2) ^ 2 := by
              rw [mul_pow, hlam2, div_pow, Real.sq_sqrt (mul_nonneg hb_pos.le hs_nn)]
              field_simp [ne_of_gt hb_pos]
              ring
            have hnn1 : 0 ≤ lamStar * b := by positivity
            have hnn2 : 0 ≤ Real.sqrt (b * s) / 2 := by positivity
            nlinarith
          have h2 : ((1 / 4 : ℝ) * s) / lamStar = lamStar * b := by
            field_simp [ne_of_gt hlam_pos, ne_of_gt hb_pos]
            have : lamStar ^ 2 * (4 * b) = s := by
              rw [hlam2]; exact div_mul_cancel₀ s (by linarith)
            nlinarith
          linarith
        linarith

/-- Fixed-$\bm{y}$ minimum attainment for the rotated-cone SOCP of Proposition 6 when $b > 0$ and
either $k > 0$ or $\bm{y} = 0$. -/
theorem isLeast_robustSocp_fiber_of_pos {n : ℕ} {aTilde d y : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 < b) {k : ℕ} (hk : 0 < k ∨ y = 0) :
    IsLeast
      ((fun q ↦ robustSocpObj aTilde b k q) ''
        {q ∈ robustSocpFeasibleSet Set.univ d | q.1 = y})
      (⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) := by
  refine ⟨?_, (isGLB_robustSocp_fiber hd hb.le k).1⟩
  set s : ℝ := largestKSum d y k
  have hs_nn : 0 ≤ s := largestKSum_nonneg d y hd k
  by_cases hy0 : y = 0
  · subst hy0
    have hs0 : s = 0 := by
      obtain ⟨σ, hσ⟩ := exists_isDescRatioPerm d (0 : Euc n) hd
      dsimp only [s]
      rw [largestKSum_eq_sum_descRatioPerm hd hσ k]
      simp
    refine ⟨(0, 0, 0, 0), ⟨?_, rfl⟩, ?_⟩
    · rw [mem_robustSocpFeasibleSet_iff]
      exact ⟨Set.mem_univ _, fun _ ↦ le_rfl, le_rfl, le_rfl, fun _ ↦ by simp⟩
    · dsimp only
      rw [robustSocpObj_apply]
      simp [hs0]
  · have hk_pos : 0 < k := hk.resolve_right hy0
    have hs_pos : 0 < s := by
      have hex : ∃ i : Fin n, y i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hy0 (by ext i; exact hall i)
      rcases hex with ⟨i0, hi0⟩
      obtain ⟨σ, hσ⟩ := exists_isDescRatioPerm d y hd
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
        subst h; exact Fin.elim0 i0
      let j0 : Fin n := ⟨0, hn_pos⟩
      have hj0_mem : j0 ∈ Finset.univ.filter fun i : Fin n ↦ i.val < k := by
        simp [j0, hk_pos]
      have hge : (y i0 / d i0) ^ 2 ≤ (y (σ j0) / d (σ j0)) ^ 2 := by
        have hle : j0 ≤ σ.symm i0 := Fin.mk_le_mk.mpr (Nat.zero_le _)
        have hanti := isDescRatioPerm_iff.mp hσ hle
        simpa using hanti
      have hpos0 : 0 < (y i0 / d i0) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hi0 (hd i0))
      have hsum_ge : (y (σ j0) / d (σ j0)) ^ 2 ≤ s := by
        dsimp only [s]
        rw [largestKSum_eq_sum_descRatioPerm hd hσ k]
        exact Finset.single_le_sum (f := fun i : Fin n ↦ (y (σ i) / d (σ i)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hj0_mem
      linarith
    set lamStar : ℝ := Real.sqrt (s / (4 * b))
    have hlam_pos : 0 < lamStar := Real.sqrt_pos.mpr (div_pos hs_pos (by linarith))
    obtain ⟨t, mu, hfeas, hobj⟩ := exists_socp_fiber_of_lam_pos aTilde d y b k hd hlam_pos
    refine ⟨(y, t, lamStar, mu), ⟨hfeas, rfl⟩, ?_⟩
    dsimp only
    rw [hobj]
    have hlam2 : lamStar ^ 2 = s / (4 * b) := Real.sq_sqrt (div_nonneg hs_nn (by linarith))
    have h1 : lamStar * b = Real.sqrt (b * s) / 2 := by
      have hsq_eq : (lamStar * b) ^ 2 = (Real.sqrt (b * s) / 2) ^ 2 := by
        rw [mul_pow, hlam2, div_pow, Real.sq_sqrt (mul_nonneg hb.le hs_nn)]
        field_simp [ne_of_gt hb]
        ring
      have hnn1 : 0 ≤ lamStar * b := by positivity
      have hnn2 : 0 ≤ Real.sqrt (b * s) / 2 := by positivity
      nlinarith
    have h2 : ((1 / 4 : ℝ) * s) / lamStar = lamStar * b := by
      field_simp [ne_of_gt hlam_pos, ne_of_gt hb]
      have : lamStar ^ 2 * (4 * b) = s := by
        rw [hlam2]; exact div_mul_cancel₀ s (by linarith)
      nlinarith
    linarith

/-- Outer objective of the perspective approximation `\eqref{eq:approximation}`:
$\tilde{\bm{a}}'\bm{y} + \sup_{(\bm{x}, \bm{z}) \in \mathrm{perspApproxInnerSet}} \bm{x}'\bm{y}$.
-/
noncomputable def perspApproxOuterObj {n : ℕ} (aTilde d : Euc n) (b : ℝ) (k : ℕ)
    (y : Euc n) : ℝ :=
  ⟪aTilde, y⟫_ℝ + sSup ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) '' perspApproxInnerSet d b k)

lemma perspApproxOuterObj_def {n : ℕ} (aTilde d : Euc n) (b : ℝ) (k : ℕ) (y : Euc n) :
    perspApproxOuterObj aTilde d b k y =
      ⟪aTilde, y⟫_ℝ +
        sSup ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) '' perspApproxInnerSet d b k) := by rfl

/-- Closed-form evaluation of `perspApproxOuterObj` for nonzero $\bm{d}$ and $b \ge 0$. -/
@[simp]
theorem perspApproxOuterObj_eq {n : ℕ} {aTilde d : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) (y : Euc n) :
    perspApproxOuterObj aTilde d b k y = ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k) := by
  rw [perspApproxOuterObj_def, (isGreatest_perspApproxInnerSet hd hb k).csSup_eq]

private lemma lowerBounds_closedForm_eq_robustSocp {n : ℕ} (Y : Set (Euc n))
    {aTilde d : Euc n} {b : ℝ} (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) :
    lowerBounds ((fun y : Euc n ↦ ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) '' Y) =
      lowerBounds (robustSocpObj aTilde b k '' robustSocpFeasibleSet Y d) := by
  ext m
  constructor
  · intro hm
    rintro _ ⟨⟨y, t, lam, mu⟩, hfeas, rfl⟩
    rcases mem_robustSocpFeasibleSet_iff.mp hfeas with ⟨hyY, ht, hlam, hmu, hcone⟩
    exact (hm ⟨y, hyY, rfl⟩).trans (robustSocp_fiber_ge hd hb k ht hlam hmu hcone)
  · intro hm
    rintro _ ⟨y, hyY, rfl⟩
    refine (isGLB_robustSocp_fiber hd hb k).2 ?_
    rintro _ ⟨⟨y', t, lam, mu⟩, ⟨hfeas, rfl⟩, rfl⟩
    rcases mem_robustSocpFeasibleSet_iff.mp hfeas with ⟨-, ht, hlam, hmu, hcone⟩
    exact hm ⟨(y', t, lam, mu),
      mem_robustSocpFeasibleSet_iff.mpr ⟨hyY, ht, hlam, hmu, hcone⟩, rfl⟩

/-- Proposition 6 (infimum equivalence): for any $Y \subseteq \mathbb{R}^n$, nonzero $\bm{d}$,
$b \ge 0$, and $k \in \mathbb{N}$, the perspective approximation `\eqref{eq:approximation}`, the
closed-form top-$k$ objective $\tilde{\bm{a}}'\bm{y} + \sqrt{b\, s(\bm{y})}$, and the rotated-cone
SOCP `\eqref{eq:robustSocp}` have the same greatest lower bound. -/
theorem prop_counterpart_isGLB {n : ℕ} (Y : Set (Euc n)) {aTilde d : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) (ξ : ℝ) :
    (IsGLB (perspApproxOuterObj aTilde d b k '' Y) ξ ↔
      IsGLB ((fun y ↦ ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) '' Y) ξ) ∧
    (IsGLB ((fun y ↦ ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) '' Y) ξ ↔
      IsGLB (robustSocpObj aTilde b k '' robustSocpFeasibleSet Y d) ξ) := by
  have himg : perspApproxOuterObj aTilde d b k '' Y =
      (fun y ↦ ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) '' Y :=
    Set.image_congr fun y _ ↦ perspApproxOuterObj_eq hd hb k y
  refine ⟨by rw [himg], ?_⟩
  change IsGreatest (lowerBounds _) ξ ↔ IsGreatest (lowerBounds _) ξ
  rw [lowerBounds_closedForm_eq_robustSocp Y hd hb k]

/-- Proposition 6 (minimum attainment equivalence): for any $Y \subseteq \mathbb{R}^n$, nonzero
$\bm{d}$, $b > 0$, and $k > 0$, the perspective approximation `\eqref{eq:approximation}`, the
closed-form top-$k$ problem, and the rotated-cone SOCP `\eqref{eq:robustSocp}` have identical
attained minima. -/
theorem prop_counterpart_isLeast {n : ℕ} (Y : Set (Euc n)) {aTilde d : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 < b) {k : ℕ} (hk : 0 < k) (ξ : ℝ) :
    (IsLeast (perspApproxOuterObj aTilde d b k '' Y) ξ ↔
      IsLeast ((fun y ↦ ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) '' Y) ξ) ∧
    (IsLeast ((fun y ↦ ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) '' Y) ξ ↔
      IsLeast (robustSocpObj aTilde b k '' robustSocpFeasibleSet Y d) ξ) := by
  have himg : perspApproxOuterObj aTilde d b k '' Y =
      (fun y ↦ ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) '' Y :=
    Set.image_congr fun y _ ↦ perspApproxOuterObj_eq hd hb.le k y
  have hlb := lowerBounds_closedForm_eq_robustSocp Y (aTilde := aTilde) hd hb.le k
  refine ⟨by rw [himg], ?_⟩
  constructor
  · rintro ⟨⟨y, hyY, rfl⟩, hmin⟩
    obtain ⟨⟨y', t, lam, mu⟩, ⟨hfeas, rfl⟩, hobj⟩ :=
      (isLeast_robustSocp_fiber_of_pos hd hb (Or.inl hk) (aTilde := aTilde) (y := y)).1
    rcases mem_robustSocpFeasibleSet_iff.mp hfeas with ⟨-, ht, hlam, hmu, hcone⟩
    refine ⟨⟨(y', t, lam, mu),
      mem_robustSocpFeasibleSet_iff.mpr ⟨hyY, ht, hlam, hmu, hcone⟩, hobj⟩, ?_⟩
    rw [← hlb]
    exact hmin
  · rintro ⟨⟨⟨y, t, lam, mu⟩, hfeas, rfl⟩, hmin⟩
    rcases mem_robustSocpFeasibleSet_iff.mp hfeas with ⟨hyY, ht, hlam, hmu, hcone⟩
    have hmin_cf : robustSocpObj aTilde b k (y, t, lam, mu) ∈
        lowerBounds ((fun y ↦ ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k)) '' Y) := by
      rw [hlb]
      exact hmin
    have hle1 : robustSocpObj aTilde b k (y, t, lam, mu) ≤
        ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k) :=
      hmin_cf ⟨y, hyY, rfl⟩
    have hle2 : ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k) ≤
        robustSocpObj aTilde b k (y, t, lam, mu) :=
      robustSocp_fiber_ge hd hb.le k ht hlam hmu hcone
    exact ⟨⟨y, hyY, le_antisymm hle2 hle1⟩, hmin_cf⟩

/-- Convexity of the rotated-cone SOCP feasible set `robustSocpFeasibleSet Y d` whenever $Y$ is
convex and $\bm{d}$ is nonzero. -/
theorem convex_robustSocpFeasibleSet {n : ℕ} {Y : Set (Euc n)} (hY : Convex ℝ Y) (d : Euc n)
    (_hd : ∀ i : Fin n, d i ≠ 0) :
    Convex ℝ (robustSocpFeasibleSet Y d) := by
  rintro ⟨y₁, t₁, lam₁, mu₁⟩ h₁ ⟨y₂, t₂, lam₂, mu₂⟩ h₂ a b ha hb hab
  rcases mem_robustSocpFeasibleSet_iff.mp h₁ with ⟨hy₁, ht₁, hlam₁, hmu₁, hcone₁⟩
  rcases mem_robustSocpFeasibleSet_iff.mp h₂ with ⟨hy₂, ht₂, hlam₂, hmu₂, hcone₂⟩
  change (a • y₁ + b • y₂, a • t₁ + b • t₂, a * lam₁ + b * lam₂, a * mu₁ + b * mu₂) ∈
    robustSocpFeasibleSet Y d
  rw [mem_robustSocpFeasibleSet_iff]
  refine ⟨hY hy₁ hy₂ ha hb hab,
    fun i ↦ add_nonneg (mul_nonneg ha (ht₁ i)) (mul_nonneg hb (ht₂ i)),
    add_nonneg (mul_nonneg ha hlam₁) (mul_nonneg hb hlam₂),
    add_nonneg (mul_nonneg ha hmu₁) (mul_nonneg hb hmu₂), fun i ↦ ?_⟩
  set u₁ : ℝ := y₁ i / d i
  set u₂ : ℝ := y₂ i / d i
  set A₁ : ℝ := t₁ i + mu₁
  set A₂ : ℝ := t₂ i + mu₂
  have hA₁ : 0 ≤ A₁ := add_nonneg (ht₁ i) hmu₁
  have hA₂ : 0 ≤ A₂ := add_nonneg (ht₂ i) hmu₂
  have hcoord : ((a • y₁ + b • y₂) i / d i) = a * u₁ + b * u₂ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁, u₂]
    ring
  have hA_comb : (a • t₁ + b • t₂) i + (a * mu₁ + b * mu₂) = a * A₁ + b * A₂ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A₁, A₂]
    ring
  rw [hcoord, hA_comb]
  set M : ℝ := 2 * (A₁ * lam₂ + A₂ * lam₁)
  have hM_nn : 0 ≤ M := by positivity
  have hcross_sq : (u₁ * u₂) ^ 2 ≤ M ^ 2 := by
    have h1 : (u₁ * u₂) ^ 2 ≤ (4 * A₁ * lam₁) * (4 * A₂ * lam₂) := by
      rw [mul_pow]
      exact mul_le_mul (hcone₁ i) (hcone₂ i) (sq_nonneg u₂) (by positivity)
    have h2 : (4 * A₁ * lam₁) * (4 * A₂ * lam₂) ≤ M ^ 2 := by
      dsimp only [M]
      nlinarith [sq_nonneg (A₁ * lam₂ - A₂ * lam₁)]
    exact h1.trans h2
  have hcross : u₁ * u₂ ≤ M := by
    nlinarith
  have hdiff :
      4 * (a * A₁ + b * A₂) * (a * lam₁ + b * lam₂) - (a * u₁ + b * u₂) ^ 2 =
        a ^ 2 * (4 * A₁ * lam₁ - u₁ ^ 2) + b ^ 2 * (4 * A₂ * lam₂ - u₂ ^ 2) +
          2 * a * b * (M - u₁ * u₂) := by
    dsimp only [M]
    ring
  have hterm1 : 0 ≤ a ^ 2 * (4 * A₁ * lam₁ - u₁ ^ 2) :=
    mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (hcone₁ i))
  have hterm2 : 0 ≤ b ^ 2 * (4 * A₂ * lam₂ - u₂ ^ 2) :=
    mul_nonneg (sq_nonneg b) (sub_nonneg.mpr (hcone₂ i))
  have hterm3 : 0 ≤ 2 * a * b * (M - u₁ * u₂) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hcross)
  linarith

/-! ### Conservative approximation and $5/4$-approximation guarantee -/

/-- Worst-case outer objective of the original robust problem `\eqref{eq:robust}` over
`discreteUncertaintySet aTilde d b k`:
$\sup_{\bm{a} \in \mathcal{U}} \bm{a}'\bm{y}$. -/
noncomputable def robustOuterObj {n : ℕ} (aTilde d : Euc n) (b : ℝ) (k : ℕ) (y : Euc n) : ℝ :=
  sSup ((fun a : Euc n ↦ ⟪a, y⟫_ℝ) '' discreteUncertaintySet aTilde d b k)

lemma robustOuterObj_def {n : ℕ} (aTilde d : Euc n) (b : ℝ) (k : ℕ) (y : Euc n) :
    robustOuterObj aTilde d b k y =
      sSup ((fun a : Euc n ↦ ⟪a, y⟫_ℝ) '' discreteUncertaintySet aTilde d b k) := by rfl

/-- Closed-form evaluation of `robustOuterObj` for nonzero $\bm{d}$ and $b \ge 0$. -/
@[simp]
theorem robustOuterObj_eq {n : ℕ} {aTilde d : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) (y : Euc n) :
    robustOuterObj aTilde d b k y = ⟪aTilde, y⟫_ℝ + Real.sqrt (b * largestKSum d y k) := by
  rw [robustOuterObj_def, (isGreatest_discreteUncertaintySet hd hb k).csSup_eq]

/-- Exact equality between `robustOuterObj` and `perspApproxOuterObj` for the
cardinality-constrained ellipsoidal uncertainty set `\eqref{eq:uncertaintySet}`. -/
theorem robustOuterObj_eq_perspApproxOuterObj {n : ℕ} {aTilde d : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) (y : Euc n) :
    robustOuterObj aTilde d b k y = perspApproxOuterObj aTilde d b k y := by
  rw [robustOuterObj_eq hd hb k y, perspApproxOuterObj_eq hd hb k y]

/-- Conservative and $5/4$-approximation guarantee for `\eqref{eq:approximation}` relative to
`\eqref{eq:robust}`:
1. For every $\bm{y}$, `robustOuterObj` is bounded above by (and in fact equals)
   `perspApproxOuterObj`, and the inner perspective maximization value is at most $(5/4)$ times the
   inner discrete maximization value.
2. Whenever $\tilde{\bm{a}}'\bm{y} \ge 0$ for all $\bm{y} \in Y$, any optimal solution
   $\bm{y}^* \in Y$ of `perspApproxOuterObj` satisfies both conservativeness and the $5/4$
   approximation bound against every $\bm{y} \in Y$. -/
theorem robust_persp_conservative_and_approx {n : ℕ} {Y : Set (Euc n)} {aTilde d : Euc n} {b : ℝ}
    (hd : ∀ i : Fin n, d i ≠ 0) (hb : 0 ≤ b) (k : ℕ) :
    (∀ y : Euc n,
      robustOuterObj aTilde d b k y ≤ perspApproxOuterObj aTilde d b k y ∧
        sSup ((fun p : Euc n × Euc n ↦ ⟪p.1, y⟫_ℝ) '' perspApproxInnerSet d b k) ≤
          (5 / 4 : ℝ) *
            (robustOuterObj aTilde d b k y - ⟪aTilde, y⟫_ℝ)) ∧
    ((∀ y ∈ Y, 0 ≤ ⟪aTilde, y⟫_ℝ) →
      ∀ {yStar : Euc n}, yStar ∈ Y →
        IsLeast (perspApproxOuterObj aTilde d b k '' Y) (perspApproxOuterObj aTilde d b k yStar) →
        ∀ y ∈ Y,
          robustOuterObj aTilde d b k yStar ≤ perspApproxOuterObj aTilde d b k yStar ∧
            perspApproxOuterObj aTilde d b k yStar ≤
              (5 / 4 : ℝ) * robustOuterObj aTilde d b k y) := by
  refine ⟨fun y ↦ ?_, fun haNonneg yStar _ hopt y hyY ↦ ?_⟩
  · have hrt_nn : 0 ≤ Real.sqrt (b * largestKSum d y k) := Real.sqrt_nonneg _
    rw [robustOuterObj_eq hd hb k y, perspApproxOuterObj_eq hd hb k y,
      (isGreatest_perspApproxInnerSet hd hb k).csSup_eq]
    exact ⟨le_rfl, by linarith⟩
  · have hle_opt : perspApproxOuterObj aTilde d b k yStar ≤ perspApproxOuterObj aTilde d b k y :=
      hopt.2 ⟨y, hyY, rfl⟩
    have hrob_nn : 0 ≤ robustOuterObj aTilde d b k y := by
      rw [robustOuterObj_eq hd hb k y]
      exact add_nonneg (haNonneg y hyY) (Real.sqrt_nonneg _)
    refine ⟨(robustOuterObj_eq_perspApproxOuterObj hd hb k yStar).le, ?_⟩
    rw [← robustOuterObj_eq_perspApproxOuterObj hd hb k y] at hle_opt
    linarith

end Papers.arxiv_2209_01433
