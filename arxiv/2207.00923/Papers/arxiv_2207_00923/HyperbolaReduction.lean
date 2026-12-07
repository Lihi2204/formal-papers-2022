module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On fractional sums of the
   divisor functions", arXiv:2207.00923, https://arxiv.org/abs/2207.00923, DOI:
   https://doi.org/10.1142/S1793042123500665. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2207_00923/README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.Monomial.VaalerSawtooth
public import Papers.arxiv_2207_00923.Defs

import Mathlib.Analysis.PSeries

/-!
# Section 2 Hyperbola Split, Floor-Level Grouping, and Dyadic Sawtooth Reduction

This module formalizes the Section 2 hyperbola decomposition of Wei Zhang, *On fractional sums of
the divisor functions*, `arXiv:2207.00923v2`: splitting $S_{\tau_k}(x) = S_{\tau_k, 1} +
S_{\tau_k, 2}$ at cutoff $N$, regrouping $S_{f, 2}$ by floor fibers, expressing the remainder via
`CircleMethod.sawtooth`, and decomposing the sawtooth sum into dyadic shells $(D, 2D]$ with
$N \le D \le x / N$.

## Main declarations

- `Papers.arxiv_2207_00923.fractionalSumLower`, `Papers.arxiv_2207_00923.fractionalSumUpper`,
  `Papers.arxiv_2207_00923.fractionalSum_eq_lower_add_upper`: hyperbola cutoff split.
- `Papers.arxiv_2207_00923.sum_Ioc_natFloor_div_eq_sum_fibers`,
  `Papers.arxiv_2207_00923.natFloor_div_sub_natFloor_div_succ_eq`: exact floor-fiber grouping
  and sawtooth difference identities.
- `Papers.arxiv_2207_00923.exists_abs_fractionalSumLower_divisorCount_le`,
  `Papers.arxiv_2207_00923.exists_abs_fractionalSum_divisorCount_sub_le_sawtooth`,
  `Papers.arxiv_2207_00923.abs_sum_Ioc_le_sum_dyadic_shells`,
  `Papers.arxiv_2207_00923.dyadicShellScale_mem_Icc`: master sawtooth reduction
  and dyadic shell decomposition.

## Source correspondence

`main.tex` (`arXiv:2207.00923v2`), Section 2 (lines 254--298,
equations (2.1)--(2.3)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00923

private lemma sum_Icc_succ_eq_sum_range {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℕ → M) :
    ∑ d ∈ Finset.Icc 1 K, g d = ∑ j ∈ Finset.range K, g (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

section HyperbolaFibers

/-- Lower hyperbola piece $S_{f, 1}(x, N) = \sum_{1 \le n \le N} f(\lfloor x / n \rfloor)$
(Section 2). -/
noncomputable def fractionalSumLower {R : Type*} [AddCommMonoid R] (f : ℕ → R) (x N : ℝ) : R :=
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f ⌊x / (n : ℝ)⌋₊

/-- Definitional unfolding of `fractionalSumLower`. -/
theorem fractionalSumLower_def {R : Type*} [AddCommMonoid R] (f : ℕ → R) (x N : ℝ) :
    fractionalSumLower f x N = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f ⌊x / (n : ℝ)⌋₊ := by rfl

/-- Upper hyperbola piece $S_{f, 2}(x, N) = \sum_{N < n \le x} f(\lfloor x / n \rfloor)$
(Section 2). -/
noncomputable def fractionalSumUpper {R : Type*} [AddCommMonoid R] (f : ℕ → R) (x N : ℝ) : R :=
  ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊

/-- Definitional unfolding of `fractionalSumUpper`. -/
theorem fractionalSumUpper_def {R : Type*} [AddCommMonoid R] (f : ℕ → R) (x N : ℝ) :
    fractionalSumUpper f x N = ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊ := by rfl

/-- Exact decomposition $S_f(x) = S_{f, 1}(x, N) + S_{f, 2}(x, N)$ for $N \le x$. -/
theorem fractionalSum_eq_lower_add_upper {R : Type*} [AddCommMonoid R] (f : ℕ → R) {x N : ℝ}
    (hNx : N ≤ x) :
    fractionalSum f x = fractionalSumLower f x N + fractionalSumUpper f x N := by
  rw [fractionalSum_def, fractionalSumLower_def, fractionalSumUpper_def]
  have hle : ⌊N⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hNx
  have hunion : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊N⌋₊ ∪ Finset.Ioc ⌊N⌋₊ ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊N⌋₊) (Finset.Ioc ⌊N⌋₊ ⌊x⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]

/-- **Exact floor-level grouping identity** (Section 2, line 285): for any $x \ge 0$, any
cutoff $M_0 \le \lfloor x \rfloor_+$, $D_0 = \lfloor x / (M_0 + 1) \rfloor_+$, and any function
$f : \mathbb{N} \to R$ into a semiring $R$,
$$\sum_{M_0 < n \le \lfloor x \rfloor_+} f(\lfloor x / n \rfloor_+) =
  \sum_{d = 1}^{D_0 - 1} f(d) \bigl(\lfloor x / d \rfloor_+ - \lfloor x / (d + 1) \rfloor_+\bigr) +
  \mathbf{1}_{D_0 \ge 1} f(D_0) \bigl(\lfloor x / D_0 \rfloor_+ - M_0\bigr).$$ -/
theorem sum_Ioc_natFloor_div_eq_sum_fibers {R : Type*} [Semiring R] (f : ℕ → R) {x : ℝ}
    (hx : 0 ≤ x) {M₀ : ℕ} (hM₀ : M₀ ≤ ⌊x⌋₊) :
    ∑ n ∈ Finset.Ioc M₀ ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊ =
      (∑ d ∈ Finset.Icc 1 (⌊x / ((M₀ + 1 : ℕ) : ℝ)⌋₊ - 1),
          f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : R)) +
        if 1 ≤ ⌊x / ((M₀ + 1 : ℕ) : ℝ)⌋₊ then
          f ⌊x / ((M₀ + 1 : ℕ) : ℝ)⌋₊ *
            ((⌊x / (⌊x / ((M₀ + 1 : ℕ) : ℝ)⌋₊ : ℝ)⌋₊ - M₀ : ℕ) : R)
        else 0 := by
  set D₀ : ℕ := ⌊x / ((M₀ + 1 : ℕ) : ℝ)⌋₊
  rcases eq_or_lt_of_le hM₀ with hM_eq | hM_lt
  · have hD0 : D₀ = 0 :=
      Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr
        (by rw [hM_eq]; simpa using Nat.lt_floor_add_one x))
    rw [hM_eq]; simp [hD0]
  · have hD0_pos : 1 ≤ D₀ :=
      Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr
        ((by exact_mod_cast hM_lt : ((M₀ + 1 : ℕ) : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx)))
    have hmaps : ∀ n ∈ Finset.Ioc M₀ ⌊x⌋₊, ⌊x / (n : ℝ)⌋₊ ∈ Finset.Icc 1 D₀ := fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact Finset.mem_Icc.mpr
        ⟨Nat.floor_pos.mpr ((one_le_div hn_pos).mpr
          ((by exact_mod_cast hn.2 : (n : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx))),
         Nat.floor_mono (div_le_div_of_nonneg_left hx (by positivity)
          (by exact_mod_cast (by omega : M₀ + 1 ≤ n)))⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hsplit_Icc : Finset.Icc 1 D₀ = insert D₀ (Finset.Icc 1 (D₀ - 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_Icc, Finset.sum_insert (by simp; omega),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hD0_pos)), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      have hfib_eq : Finset.filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = d) (Finset.Ioc M₀ ⌊x⌋₊) =
          Finset.Ioc ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ ⌊x / (d : ℝ)⌋₊ := by
        have hM_le_fl : M₀ ≤ ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ := by
          have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ x / ((M₀ + 1 : ℕ) : ℝ) :=
            (by exact_mod_cast (by omega : d + 1 ≤ D₀) : ((d + 1 : ℕ) : ℝ) ≤ D₀).trans
              (Nat.floor_le (div_nonneg hx (by positivity)))
          have hM1_le : ((M₀ + 1 : ℕ) : ℝ) ≤ x / ((d + 1 : ℕ) : ℝ) :=
            (le_div_iff₀ (by positivity)).mpr
              (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hd1_le)
          exact (Nat.le_succ M₀).trans (Nat.le_floor hM1_le)
        have hfl_le_x : ⌊x / (d : ℝ)⌋₊ ≤ ⌊x⌋₊ :=
          Nat.floor_mono (div_le_self hx (by exact_mod_cast hd.1))
        ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨fun ⟨⟨hn1, _⟩, hfd⟩ ↦
          Finset.mem_Ioc.mp ((mem_floor_fiber_iff hx (by omega) hd.1).mp hfd),
          fun ⟨hn1, hn2⟩ ↦ ⟨⟨by omega, hn2.trans hfl_le_x⟩,
            (mem_floor_fiber_iff hx (by omega) hd.1).mpr (Finset.mem_Ioc.mpr ⟨hn1, hn2⟩)⟩⟩
      have hcongr : ∑ n ∈ Finset.filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = d) (Finset.Ioc M₀ ⌊x⌋₊),
          f ⌊x / (n : ℝ)⌋₊ =
          ∑ _n ∈ Finset.filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = d) (Finset.Ioc M₀ ⌊x⌋₊), f d :=
        Finset.sum_congr rfl fun _ hn ↦ by rw [(Finset.mem_filter.mp hn).2]
      rw [hcongr, hfib_eq, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
        (Nat.cast_commute _ (f d)).eq]
    · have hfib_D0 : Finset.filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = D₀) (Finset.Ioc M₀ ⌊x⌋₊) =
          Finset.Ioc M₀ ⌊x / (D₀ : ℝ)⌋₊ := by
        have hfl_le_M0 : ⌊x / ((D₀ + 1 : ℕ) : ℝ)⌋₊ ≤ M₀ := by
          have hgt : x / ((M₀ + 1 : ℕ) : ℝ) < ((D₀ + 1 : ℕ) : ℝ) := by
            simpa [D₀] using Nat.lt_floor_add_one (x / ((M₀ + 1 : ℕ) : ℝ))
          have hlt_M1 : x / ((D₀ + 1 : ℕ) : ℝ) < ((M₀ + 1 : ℕ) : ℝ) :=
            (div_lt_iff₀ (by positivity)).mpr
              (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hgt)
          exact Nat.lt_succ_iff.mp ((Nat.floor_lt (div_nonneg hx (by positivity))).mpr hlt_M1)
        have hfl_le_x : ⌊x / (D₀ : ℝ)⌋₊ ≤ ⌊x⌋₊ :=
          Nat.floor_mono (div_le_self hx (by exact_mod_cast hD0_pos))
        ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨fun ⟨⟨hn1, _⟩, hfd⟩ ↦
          ⟨hn1, (Finset.mem_Ioc.mp ((mem_floor_fiber_iff hx (by omega) hD0_pos).mp hfd)).2⟩,
          fun ⟨hn1, hn2⟩ ↦ ⟨⟨hn1, hn2.trans hfl_le_x⟩,
            (mem_floor_fiber_iff hx (by omega) hD0_pos).mpr (Finset.mem_Ioc.mpr ⟨by omega, hn2⟩)⟩⟩
      have hcongr : ∑ n ∈ Finset.filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = D₀) (Finset.Ioc M₀ ⌊x⌋₊),
          f ⌊x / (n : ℝ)⌋₊ =
          ∑ _n ∈ Finset.filter (fun n : ℕ ↦ ⌊x / (n : ℝ)⌋₊ = D₀) (Finset.Ioc M₀ ⌊x⌋₊), f D₀ :=
        Finset.sum_congr rfl fun _ hn ↦ by rw [(Finset.mem_filter.mp hn).2]
      rw [hcongr, hfib_D0, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
        (Nat.cast_commute _ (f D₀)).eq]

/-- **Sawtooth decomposition of each floor-level fiber length** (Section 2, lines 287–289):
for $x \ge 0$ and $d \ge 1$,
$$\lfloor x / d \rfloor_+ - \lfloor x / (d + 1) \rfloor_+ =
  \frac{x}{d(d + 1)} - \psi\!\left(\frac{x}{d}\right) + \psi\!\left(\frac{x}{d + 1}\right).$$ -/
theorem natFloor_div_sub_natFloor_div_succ_eq {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ((⌊x / (d : ℝ)⌋₊ : ℝ) - (⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℝ)) =
      x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) -
        CircleMethod.sawtooth (x / (d : ℝ)) + CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [CircleMethod.natFloor_sub_natFloor_eq_sub_sawtooth (div_nonneg hx hd_pos.le)
    (div_nonneg hx hd1_pos.le)]
  have hdiff : x / (d : ℝ) - x / ((d + 1 : ℕ) : ℝ) = x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp [hd_pos.ne', hd1_pos.ne']; ring
  rw [hdiff]


end HyperbolaFibers

/-! ### 4. Section 2 Master Sawtooth Hyperbola Reduction and Dyadic Shell Decomposition -/

section MasterReduction

/-- **Lower hyperbola bound for $\tau_k$** (Section 2, lines 267–272): for every $k \in \mathbb{N}$
and $\varepsilon > 0$, there exists $C > 0$ such that for all $1 \le N \le x$,
$$|S_{\tau_k, 1}(x, N)| \le C N x^\varepsilon.$$ -/
theorem exists_abs_fractionalSumLower_divisorCount_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x N : ℝ}, 1 ≤ N → N ≤ x →
      |fractionalSumLower (fun n : ℕ ↦ (divisorCount k n : ℝ)) x N| ≤ C * N * x ^ ε := by
  obtain ⟨C, hC_pos, hC⟩ := exists_divisorCount_le_mul_rpow k hε
  refine ⟨C, hC_pos, fun {x N} hN1 hNx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hN1.trans hNx)
  rw [fractionalSumLower_def, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  calc ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (divisorCount k ⌊x / (n : ℝ)⌋₊ : ℝ)
      ≤ ∑ _n ∈ Finset.Icc 1 ⌊N⌋₊, C * x ^ ε := Finset.sum_le_sum fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
        have hfl_pos : 1 ≤ ⌊x / (n : ℝ)⌋₊ :=
          Nat.floor_pos.mpr ((one_le_div hn_pos).mpr
            (((by exact_mod_cast hn.2 : (n : ℝ) ≤ ⌊N⌋₊).trans
              (Nat.floor_le (zero_le_one.trans hN1))).trans hNx))
        have hfl_le_x : (⌊x / (n : ℝ)⌋₊ : ℝ) ≤ x :=
          (Nat.floor_le (by positivity)).trans (div_le_self hx_pos.le (by exact_mod_cast hn.1))
        exact (hC _ hfl_pos).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfl_le_x hε.le) hC_pos.le)
    _ = (⌊N⌋₊ : ℝ) * (C * x ^ ε) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ N * (C * x ^ ε) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans hN1)) (by positivity)
    _ = C * N * x ^ ε := by ring

/-- **Section 2 Master Sawtooth Reduction (equation (2.3), lines 281–295)**: for every
$k \in \mathbb{N}$ and $\eta \in (0, 1)$, there exists $C > 0$ such that for all
$x, N \in \mathbb{R}$ with $2 \le N$ and $N^2 \le x$, setting
$D_{\mathrm{top}} = \lfloor x / (\lfloor N \rfloor_+ + 1) \rfloor_+ - 1$,
$$|S_{\tau_k}(x) - C_{\tau_k} x| \le C N x^\eta +
  \Bigl|\sum_{d \in (\lfloor N \rfloor_+, D_{\mathrm{top}}]} \tau_k(d)\,\psi(x / d)\Bigr| +
  \Bigl|\sum_{d \in (\lfloor N \rfloor_+, D_{\mathrm{top}}]}
    \tau_k(d)\,\psi(x / (d + 1))\Bigr|.$$ -/
theorem exists_abs_fractionalSum_divisorCount_sub_le_sawtooth (k : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x N : ℝ}, 2 ≤ N → N ^ 2 ≤ x →
      |fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℝ)) x -
          fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℝ)) * x| ≤
        C * N * x ^ η +
          |∑ d ∈ Finset.Ioc ⌊N⌋₊ (⌊x / ((⌊N⌋₊ + 1 : ℕ) : ℝ)⌋₊ - 1),
              (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / (d : ℝ))| +
          |∑ d ∈ Finset.Ioc ⌊N⌋₊ (⌊x / ((⌊N⌋₊ + 1 : ℕ) : ℝ)⌋₊ - 1),
              (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ))| := by
  let f : ℕ → ℝ := fun n ↦ (divisorCount k n : ℝ)
  obtain ⟨B, hB_pos, hB⟩ := exists_divisorCount_le_mul_rpow k hη0
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_fractionalSumLower_divisorCount_le k hη0
  have hf_norm : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ B * (n : ℝ) ^ η := fun n hn ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact hB n hn
  have hsum_const := summable_div_mul_succ_of_le_rpow hη1 hf_norm
  refine ⟨C₁ + 5 * B + 8 * B / (1 - η), by positivity, fun {x N} hN2 hN2_le_x ↦ ?_⟩
  have hx_pos : 0 < x := by nlinarith
  have hNx : N ≤ x := by nlinarith
  set M₀ : ℕ := ⌊N⌋₊
  set D₀ : ℕ := ⌊x / ((M₀ + 1 : ℕ) : ℝ)⌋₊
  set D_top : ℕ := D₀ - 1
  have hM0_le_x : M₀ ≤ ⌊x⌋₊ := Nat.floor_mono hNx
  have hM0_R_le : (M₀ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have hM01_le_2N : ((M₀ + 1 : ℕ) : ℝ) ≤ 2 * N := by push_cast; linarith
  have hx_div_ge_half : x / (2 * N) ≤ x / ((M₀ + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hx_pos.le (by positivity) hM01_le_2N
  have h1_le_x2N : (1 : ℝ) ≤ x / (2 * N) := (one_le_div (by positivity)).mpr (by nlinarith)
  have hD0_pos : 1 ≤ D₀ := Nat.floor_pos.mpr (h1_le_x2N.trans hx_div_ge_half)
  have hD0_ge_quarter : x / (4 * N) ≤ (D₀ : ℝ) := by
    have h1 : x / (2 * N) < (D₀ : ℝ) + 1 := hx_div_ge_half.trans_lt (Nat.lt_floor_add_one _)
    have h2 : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD0_pos
    have hhalf_eq : x / (4 * N) = (x / (2 * N)) / 2 := by ring
    linarith
  have hD0_le_x : (D₀ : ℝ) ≤ x := by
    have hN_lt : N < ((M₀ + 1 : ℕ) : ℝ) := by simpa [M₀] using Nat.lt_floor_add_one N
    exact ((Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_left hx_pos.le (by linarith) hN_lt.le)).trans
      (div_le_self hx_pos.le (by linarith))
  have hlow_bound : |fractionalSumLower f x N| ≤ C₁ * N * x ^ η := hC₁ (by linarith) hNx
  have hup_eq := sum_Ioc_natFloor_div_eq_sum_fibers f hx_pos.le hM0_le_x
  simp only [D₀, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hD0_pos))] at hup_eq
  have hconst_split : fractionalConst f * x =
      (∑ d ∈ Finset.Icc 1 D_top, f d * (x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)))) +
        (∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))) * x := by
    rw [fractionalConst_def, ← hsum_const.sum_add_tsum_nat_add D_top, add_mul, Finset.sum_mul]
    congr 1
    · rw [sum_Icc_succ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hj2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show j + 1 + 1 = j + 2 by omega]; field_simp [hj1, hj2]
    · congr 1; refine tsum_congr fun m ↦ ?_
      rw [show m + D_top + 1 = D₀ + m by omega, show m + D_top + 2 = D₀ + m + 1 by omega]
  let sawDiff : ℕ → ℝ := fun d ↦
    f d * (CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ)) - CircleMethod.sawtooth (x / (d : ℝ)))
  have hmain_saw_eq :
      (∑ d ∈ Finset.Icc 1 D_top,
          f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ)) -
        (∑ d ∈ Finset.Icc 1 D_top, f d * (x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)))) =
        ∑ d ∈ Finset.Icc 1 D_top, sawDiff d := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hle_fl : ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊x / (d : ℝ)⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_left hx_pos.le (Nat.cast_pos.mpr hd.1)
        (by exact_mod_cast Nat.le_succ d))
    rw [Nat.cast_sub hle_fl, natFloor_div_sub_natFloor_div_succ_eq hx_pos.le hd.1]
    dsimp [sawDiff]; ring
  have hIcc_union : Finset.Icc 1 D_top =
      Finset.Icc 1 (min M₀ D_top) ∪ Finset.Ioc M₀ D_top := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc, le_min_iff]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 (min M₀ D_top)) (Finset.Ioc M₀ D_top) := by
    rw [Finset.disjoint_left]
    intro d h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc, le_min_iff] at h1 h2; omega
  have hsmall_saw : |∑ d ∈ Finset.Icc 1 (min M₀ D_top), sawDiff d| ≤ B * N * x ^ η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ d ∈ Finset.Icc 1 (min M₀ D_top), |sawDiff d| ≤ B * x ^ η := fun d hd ↦ by
      rw [Finset.mem_Icc, le_min_iff] at hd
      dsimp [sawDiff]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hsaw1 :
          |CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ)) -
            CircleMethod.sawtooth (x / (d : ℝ))| ≤ 1 :=
        (abs_sub _ _).trans (by
          linarith [CircleMethod.abs_sawtooth_le_half (x / ((d + 1 : ℕ) : ℝ)),
            CircleMethod.abs_sawtooth_le_half (x / (d : ℝ))])
      have hd_le_x : (d : ℝ) ≤ x :=
        ((by exact_mod_cast hd.2.1 : (d : ℝ) ≤ M₀).trans hM0_R_le).trans hNx
      have hfd : f d ≤ B * x ^ η :=
        (hB d hd.1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd_le_x hη0.le) hB_pos.le)
      exact (mul_le_mul hfd hsaw1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    calc ∑ d ∈ Finset.Icc 1 (min M₀ D_top), |sawDiff d|
        ≤ ∑ _d ∈ Finset.Icc 1 (min M₀ D_top), B * x ^ η := Finset.sum_le_sum hterm
      _ = ((min M₀ D_top : ℕ) : ℝ) * (B * x ^ η) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ N * (B * x ^ η) :=
          mul_le_mul_of_nonneg_right
            ((by exact_mod_cast min_le_left M₀ D_top : ((min M₀ D_top : ℕ) : ℝ) ≤ M₀).trans
              hM0_R_le)
            (by positivity)
      _ = B * N * x ^ η := by ring
  have hlarge_saw :
      |∑ d ∈ Finset.Ioc M₀ D_top, sawDiff d| ≤
        |∑ d ∈ Finset.Ioc M₀ D_top, f d * CircleMethod.sawtooth (x / (d : ℝ))| +
          |∑ d ∈ Finset.Ioc M₀ D_top, f d * CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ))| := by
    rw [show (∑ d ∈ Finset.Ioc M₀ D_top, sawDiff d) =
        (∑ d ∈ Finset.Ioc M₀ D_top, f d * CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ))) -
          ∑ d ∈ Finset.Ioc M₀ D_top, f d * CircleMethod.sawtooth (x / (d : ℝ)) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [sawDiff]; ring]
    exact (abs_sub _ _).trans_eq (add_comm _ _)
  have hbdy : |f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ)| ≤ 4 * B * N * x ^ η := by
    have hx_div_D0 : x / (D₀ : ℝ) ≤ 4 * N := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * N)).mp hD0_ge_quarter
      linarith
    have hsub_le : ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ) ≤ 4 * N :=
      (by exact_mod_cast Nat.sub_le ⌊x / (D₀ : ℝ)⌋₊ M₀ :
        ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ) ≤ ⌊x / (D₀ : ℝ)⌋₊).trans
        ((Nat.floor_le (by positivity)).trans hx_div_D0)
    have hfD0 : f D₀ ≤ B * x ^ η :=
      (hB D₀ hD0_pos).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hD0_le_x hη0.le) hB_pos.le)
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    calc f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ)
        ≤ (B * x ^ η) * (4 * N) := mul_le_mul hfD0 hsub_le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * B * N * x ^ η := by ring
  have htail :
      |(∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))) * x| ≤
        (8 * B / (1 - η)) * N * x ^ η := by
    have hnn : ∀ m : ℕ,
        0 ≤ f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ)) :=
      fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
    have ht1 : (∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))) ≤
        (2 * B / (1 - η)) * (D₀ : ℝ) ^ (η - 1) := by
      have hnorm_eq : (fun m : ℕ ↦
          f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))) =
          fun m : ℕ ↦ ‖f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))‖ := by
        ext m; rw [Real.norm_eq_abs, abs_of_nonneg (hnn m)]
      rw [hnorm_eq]
      exact norm_tsum_Ici_div_mul_succ_le hB_pos.le hη0.le hη1 hf_norm hD0_pos
    have hD0_rpow : (D₀ : ℝ) ^ (η - 1) ≤ 4 * x ^ (η - 1) * N ^ (1 - η) := by
      have hpow1 := Real.rpow_le_rpow_of_nonpos (by positivity) hD0_ge_quarter
        (by linarith : η - 1 ≤ 0)
      rw [Real.div_rpow hx_pos.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4),
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ N), show -(η - 1) = 1 - η by ring] at hpow1
      have h4_le : (4 : ℝ) ^ (1 - η) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 4)
      calc (D₀ : ℝ) ^ (η - 1) ≤ x ^ (η - 1) * ((4 : ℝ) ^ (1 - η) * N ^ (1 - η)) := hpow1
        _ ≤ x ^ (η - 1) * (4 * N ^ (1 - η)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h4_le (by positivity)) (by positivity)
        _ = 4 * x ^ (η - 1) * N ^ (1 - η) := by ring
    have hN_rpow_le : N ^ (1 - η) ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one N)
    have hx_rpow_mul : x ^ (η - 1) * x = x ^ η := by
      rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
    rw [abs_of_nonneg (mul_nonneg (tsum_nonneg hnn) hx_pos.le)]
    have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
    calc (∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))) * x
        ≤ ((2 * B / (1 - η)) * (D₀ : ℝ) ^ (η - 1)) * x :=
          mul_le_mul_of_nonneg_right ht1 hx_pos.le
      _ ≤ ((2 * B / (1 - η)) * (4 * x ^ (η - 1) * N ^ (1 - η))) * x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hD0_rpow (div_nonneg (by positivity) h1η_pos.le)) hx_pos.le
      _ = (8 * B / (1 - η)) * N ^ (1 - η) * (x ^ (η - 1) * x) := by ring
      _ = (8 * B / (1 - η)) * N ^ (1 - η) * x ^ η := by rw [hx_rpow_mul]
      _ ≤ (8 * B / (1 - η)) * N * x ^ η :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN_rpow_le (div_nonneg (by positivity) h1η_pos.le))
            (by positivity)
  have htotal_eq : fractionalSum f x - fractionalConst f * x =
      fractionalSumLower f x N +
        ((∑ d ∈ Finset.Icc 1 (min M₀ D_top), sawDiff d) +
          (∑ d ∈ Finset.Ioc M₀ D_top, sawDiff d) +
          f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ) -
          (∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))) * x) := by
    rw [fractionalSum_eq_lower_add_upper f hNx, fractionalSumUpper_def, hup_eq,
      hconst_split]
    have h1 : (∑ d ∈ Finset.Icc 1 D_top,
          f d * ((⌊x / (d : ℝ)⌋₊ - ⌊x / ((d + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ)) -
        (∑ d ∈ Finset.Icc 1 D_top, f d * (x / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)))) =
        (∑ d ∈ Finset.Icc 1 (min M₀ D_top), sawDiff d) +
          ∑ d ∈ Finset.Ioc M₀ D_top, sawDiff d := by
      rw [hmain_saw_eq, hIcc_union, Finset.sum_union hIcc_disj]
    linarith
  rw [htotal_eq]
  have htri1 := abs_add_le (fractionalSumLower f x N)
    ((∑ d ∈ Finset.Icc 1 (min M₀ D_top), sawDiff d) +
      (∑ d ∈ Finset.Ioc M₀ D_top, sawDiff d) +
      f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ) -
      (∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))) * x)
  have htri2 := abs_sub
    ((∑ d ∈ Finset.Icc 1 (min M₀ D_top), sawDiff d) +
      (∑ d ∈ Finset.Ioc M₀ D_top, sawDiff d) +
      f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ))
    ((∑' m : ℕ, f (D₀ + m) / (((D₀ + m : ℕ) : ℝ) * ((D₀ + m + 1 : ℕ) : ℝ))) * x)
  have htri3 := abs_add_le
    ((∑ d ∈ Finset.Icc 1 (min M₀ D_top), sawDiff d) +
      (∑ d ∈ Finset.Ioc M₀ D_top, sawDiff d))
    (f D₀ * ((⌊x / (D₀ : ℝ)⌋₊ - M₀ : ℕ) : ℝ))
  have htri4 := abs_add_le
    (∑ d ∈ Finset.Icc 1 (min M₀ D_top), sawDiff d)
    (∑ d ∈ Finset.Ioc M₀ D_top, sawDiff d)
  linarith [show C₁ * N * x ^ η + B * N * x ^ η + 4 * B * N * x ^ η +
      (8 * B / (1 - η)) * N * x ^ η =
      (C₁ + 5 * B + 8 * B / (1 - η)) * N * x ^ η by ring]

/-- **Dyadic shell decomposition of $(\lfloor N \rfloor_+, D_{\mathrm{top}}]$** (Section 2,
lines 293–297): for any $N \ge 1$, any upper integer cutoff $D_{\mathrm{top}} \in \mathbb{N}$, and
any sequence $g : \mathbb{N} \to \mathbb{R}$,
$$\Bigl|\sum_{d \in (\lfloor N \rfloor_+, D_{\mathrm{top}}]} g(d)\Bigr| \le
  \sum_{r = 0}^{\lfloor \log_2 D_{\mathrm{top}} \rfloor}
    \Bigl|\sum_{d \in (\lfloor D_r \rfloor_+, \min(D_{\mathrm{top}}, \lfloor 2 D_r \rfloor_+)]}
      g(d)\Bigr| \qquad (D_r = 2^r N).$$ -/
theorem abs_sum_Ioc_le_sum_dyadic_shells (g : ℕ → ℝ) {N : ℝ} (hN : 1 ≤ N) (D_top : ℕ) :
    |∑ d ∈ Finset.Ioc ⌊N⌋₊ D_top, g d| ≤
      ∑ r ∈ Finset.range (Nat.log 2 D_top + 1),
        |∑ d ∈ Finset.Ioc ⌊(2 : ℝ) ^ r * N⌋₊ (min D_top ⌊2 * ((2 : ℝ) ^ r * N)⌋₊), g d| := by
  let u : ℕ → ℕ := fun r ↦ min D_top ⌊(2 : ℝ) ^ r * N⌋₊
  have hu_mono : ∀ r : ℕ, u r ≤ u (r + 1) := fun r ↦ by
    refine min_le_min_left D_top (Nat.floor_mono ?_)
    rw [_root_.pow_succ']
    have : (0 : ℝ) ≤ (2 : ℝ) ^ r * N := by positivity
    linarith
  have hu0_le : ∀ m : ℕ, u 0 ≤ u m := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ihm => exact ihm.trans (hu_mono m)
  have hshell_eq : ∀ r : ℕ,
      ∑ d ∈ Finset.Ioc (u r) (u (r + 1)), g d =
        ∑ d ∈ Finset.Ioc ⌊(2 : ℝ) ^ r * N⌋₊ (min D_top ⌊2 * ((2 : ℝ) ^ r * N)⌋₊), g d := fun r ↦ by
    have h2 : u (r + 1) = min D_top ⌊2 * ((2 : ℝ) ^ r * N)⌋₊ := by
      dsimp [u]; rw [_root_.pow_succ', mul_assoc]
    rw [h2]
    rcases le_total D_top ⌊(2 : ℝ) ^ r * N⌋₊ with hle | hgt
    · have hu_r : u r = D_top := min_eq_left hle
      have hmin2 : min D_top ⌊2 * ((2 : ℝ) ^ r * N)⌋₊ = D_top := by
        refine min_eq_left (hle.trans (Nat.floor_mono ?_))
        have : (0 : ℝ) ≤ (2 : ℝ) ^ r * N := by positivity
        linarith
      rw [hu_r, hmin2, Finset.Ioc_self, Finset.Ioc_eq_empty (not_lt.mpr hle)]
    · rw [show u r = ⌊(2 : ℝ) ^ r * N⌋₊ from min_eq_right hgt]
  have hpart : ∀ K : ℕ,
      ∑ d ∈ Finset.Ioc (u 0) (u K), g d =
        ∑ r ∈ Finset.range K, ∑ d ∈ Finset.Ioc (u r) (u (r + 1)), g d := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h0_le : u 0 ≤ u K := hu0_le K
      have hK_le : u K ≤ u (K + 1) := hu_mono K
      have hunion : Finset.Ioc (u 0) (u (K + 1)) =
          Finset.Ioc (u 0) (u K) ∪ Finset.Ioc (u K) (u (K + 1)) := by
        ext d; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc (u 0) (u K)) (Finset.Ioc (u K) (u (K + 1))) := by
        rw [Finset.disjoint_left]
        intro d h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
  set K : ℕ := Nat.log 2 D_top + 1
  have huK : u K = D_top := by
    dsimp [u, K]
    refine min_eq_left (Nat.le_floor ?_)
    have hlt_pow : D_top < 2 ^ (Nat.log 2 D_top + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two D_top
    have h1 : (D_top : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 D_top + 1) := by exact_mod_cast hlt_pow.le
    exact h1.trans (le_mul_of_one_le_right (by positivity) hN)
  rcases le_total D_top ⌊N⌋₊ with hD_le | hN_le_D
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hD_le), Finset.sum_empty, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · have hu0 : u 0 = ⌊N⌋₊ := by dsimp [u]; simpa using min_eq_right hN_le_D
    have hsum_eq : ∑ d ∈ Finset.Ioc ⌊N⌋₊ D_top, g d =
        ∑ r ∈ Finset.range K,
          ∑ d ∈ Finset.Ioc ⌊(2 : ℝ) ^ r * N⌋₊ (min D_top ⌊2 * ((2 : ℝ) ^ r * N)⌋₊), g d := by
      calc ∑ d ∈ Finset.Ioc ⌊N⌋₊ D_top, g d
          = ∑ d ∈ Finset.Ioc (u 0) (u K), g d := by rw [hu0, huK]
        _ = ∑ r ∈ Finset.range K, ∑ d ∈ Finset.Ioc (u r) (u (r + 1)), g d := hpart K
        _ = _ := Finset.sum_congr rfl fun r _ ↦ hshell_eq r
    rw [hsum_eq]
    exact Finset.abs_sum_le_sum_abs _ _

/-- Scale-range property for nonempty dyadic shells in Section 2 (line 295): whenever the $r$-th
shell $(\lfloor 2^r N \rfloor_+, \min(D_{\mathrm{top}}, \lfloor 2^{r+1} N \rfloor_+)]$ is nonempty
for $D_{\mathrm{top}} = \lfloor x / (\lfloor N \rfloor_+ + 1) \rfloor_+ - 1$ ($N \ge 1$, $x \ge 0$),
its scale $D_r = 2^r N$ satisfies $N \le D_r \le x / N$. -/
theorem dyadicShellScale_mem_Icc {x N : ℝ} (hx : 0 ≤ x) (hN : 1 ≤ N) {r : ℕ}
    (hne : (Finset.Ioc ⌊(2 : ℝ) ^ r * N⌋₊
      (min (⌊x / ((⌊N⌋₊ + 1 : ℕ) : ℝ)⌋₊ - 1) ⌊2 * ((2 : ℝ) ^ r * N)⌋₊)).Nonempty) :
    (2 : ℝ) ^ r * N ∈ Set.Icc N (x / N) := by
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hlo : N ≤ (2 : ℝ) ^ r * N :=
    le_mul_of_one_le_left hN_pos.le (one_le_pow₀ (by norm_num))
  obtain ⟨d, hd⟩ := hne
  rw [Finset.mem_Ioc, le_min_iff] at hd
  have hd_ge : (2 : ℝ) ^ r * N < (d : ℝ) :=
    (Nat.lt_floor_add_one ((2 : ℝ) ^ r * N)).trans_le
      (by exact_mod_cast (by omega : ⌊(2 : ℝ) ^ r * N⌋₊ + 1 ≤ d))
  have hd_le_fl : d ≤ ⌊x / ((⌊N⌋₊ + 1 : ℕ) : ℝ)⌋₊ := hd.2.1.trans (Nat.sub_le _ 1)
  have hN_lt_M1 : N < ((⌊N⌋₊ + 1 : ℕ) : ℝ) := by simpa using Nat.lt_floor_add_one N
  have hd_le_xN : (d : ℝ) ≤ x / N :=
    ((by exact_mod_cast hd_le_fl : (d : ℝ) ≤ ⌊x / ((⌊N⌋₊ + 1 : ℕ) : ℝ)⌋₊).trans
      (Nat.floor_le (by positivity))).trans
      (div_le_div_of_nonneg_left hx hN_pos hN_lt_M1.le)
  exact ⟨hlo, hd_ge.le.trans hd_le_xN⟩

end MasterReduction

end Papers.arxiv_2207_00923
