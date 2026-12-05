module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suzanne Boyd and Alexander J. Mitchell,
"The Boundedness Locus and baby Mandelbrot sets for some generalized McMullen maps",
arXiv:2206.10102 (v3), https://arxiv.org/abs/2206.10102, DOI: 10.1142/S0218127423501079.
Original paper copyright (c) 2022-2023 Suzanne Boyd and Alexander J. Mitchell, licensed under CC
BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_10102.Defs

import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Escape-Radius Bounds, Escape Annuli, and Symmetries for Generalized McMullen Maps

This module establishes the escape-radius criteria, filled-Julia-set annulus confinements, and
dynamical and parameter-plane symmetries for the family of generalized McMullen rational maps
$$R_{n,a,c}(z) = z^n + \frac{a}{z^n} + c$$
studied by Boyd and Mitchell (`arXiv:2206.10102v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_10102.mem_escapingSet_of_norm_ge_mul`,
  `Papers.arxiv_2206_10102.filledJuliaSet_subset_annulus_of_escaping`: linear-expansion escape
  criterion and involution-derived concentric annulus confinement for `filledJuliaSet`.
- `Papers.arxiv_2206_10102.exists_nat_filledJuliaSet_subset_openDisc`: asymptotic confinement of
  `filledJuliaSet n a c` inside $\mathbb{D}(0, 1 + \varepsilon)$ for large $n$.
- `Papers.arxiv_2206_10102.mem_escapingSet_aplane`,
  `Papers.arxiv_2206_10102.filledJuliaSet_subset_closedBall_aplane`,
  `Papers.arxiv_2206_10102.filledJuliaSet_subset_openDisc_aplane`,
  `Papers.arxiv_2206_10102.filledJuliaSet_subset_annulus_aplane`: escape radius $2$ and annulus
  $\mathbb{A}(\lVert a \rVert^{1/n} / 2, 2)$ in the $a$-plane parameter regime.
- `Papers.arxiv_2206_10102.mem_escapingSet_cplane`,
  `Papers.arxiv_2206_10102.filledJuliaSet_subset_openDisc_cplane`,
  `Papers.arxiv_2206_10102.filledJuliaSet_subset_annulus_cplane`: escape radius $2$ and annulus
  $\mathbb{A}(\lVert a \rVert^{1/n} / 2, 2)$ in the $c$-plane regime $1 \le a \le 4$.
- `Papers.arxiv_2206_10102.mem_escapingSet_smallA`,
  `Papers.arxiv_2206_10102.filledJuliaSet_subset_openDisc_smallA`,
  `Papers.arxiv_2206_10102.filledJuliaSet_subset_annulus_smallA`: tighter escape radius $5/4$ and
  annulus $\mathbb{A}(\frac{4}{5} a^{1/n}, \frac{5}{4})$ for $\frac{1}{10} \le a \le 1$, $n \ge 11$.
- `Papers.arxiv_2206_10102.iterate_genMcMullen_neg`,
  `Papers.arxiv_2206_10102.iterate_genMcMullen_neg_critValMinus`,
  `Papers.arxiv_2206_10102.boundednessLocusA_neg_eq`: odd-degree antipodal symmetry
  $(z, c) \mapsto (-z, -c)$ and $a$-plane boundedness-locus invariance.
- `Papers.arxiv_2206_10102.conj_iterate_genMcMullen`,
  `Papers.arxiv_2206_10102.conj_iterate_critValPlus_of_nonneg`,
  `Papers.arxiv_2206_10102.conj_iterate_critValMinus_of_nonneg`,
  `Papers.arxiv_2206_10102.conj_iterate_critValMinus_eq_critValPlus_of_neg`,
  `Papers.arxiv_2206_10102.counterexample_conj_iterate_critValPlus_neg_a`: real-axis conjugation
  symmetry for $a \in \mathbb{R}$, critical-value preservation for $a \ge 0$, and critical-value
  swap and counterexample for $a < 0$.
- `Papers.arxiv_2206_10102.conj_mem_boundednessLocusC_iff`,
  `Papers.arxiv_2206_10102.neg_conj_mem_boundednessLocusC_iff`,
  `Papers.arxiv_2206_10102.iterate_neg_conj_critValMinus_eq`,
  `Papers.arxiv_2206_10102.critValMinus_mem_filledJuliaSet_neg_conj_iff`: real-axis and
  imaginary-axis symmetries of `boundednessLocusC` for all $a \in \mathbb{R}$, and critical-value
  reflection across the imaginary axis for $a \ge 0$ and odd $n$.

## Source correspondence

Corresponds to `Boyd_Mitchell_arxiv_June_2023.tex` (`arXiv:2206.10102v3`): Sections 3.1 (Lemmas
3.1–3.3), 3.2 (Lemmas 3.12–3.13), 4.1 (Lemmas 4.1–4.2), 4.2 (Lemmas 4.8–4.10), and 5.1 (Lemmas
5.2–5.3). For Lemma 4.9, both the $a \ge 0$ critical-value identity and the $a < 0$ critical-value
swap (with counterexample `counterexample_conj_iterate_critValPlus_neg_a`) are formalized; see
`Papers/arxiv_2206_10102/README.md` for details.
-/

public section

namespace Papers.arxiv_2206_10102

open Filter Function Metric Set
open scoped ComplexConjugate Topology

/-! ### General escape-radius and escape-annulus criteria -/

/-- Reverse triangle inequality lower bound for `‖genMcMullen n a c w‖`. -/
private theorem norm_pow_sub_le_norm_genMcMullen (n : ℕ) (a c w : ℂ) :
    ‖w‖ ^ n - (‖a‖ / ‖w‖ ^ n + ‖c‖) ≤ ‖genMcMullen n a c w‖ := by
  have heq : w ^ n = genMcMullen n a c w - (a / w ^ n + c) := by rw [genMcMullen_def]; ring
  have h1 : ‖w‖ ^ n ≤ ‖genMcMullen n a c w‖ + ‖a / w ^ n + c‖ := by
    simpa only [norm_pow] using (congr_arg Norm.norm heq).trans_le (norm_sub_le _ _)
  have h2 : ‖a / w ^ n + c‖ ≤ ‖a‖ / ‖w‖ ^ n + ‖c‖ := by
    simpa only [norm_div, norm_pow] using norm_add_le (a / w ^ n) c
  linarith

/-- Linear-expansion escape criterion: if every point of norm at least $R_0 > 0$ expands in norm by
at least a factor $\kappa > 1$ under `genMcMullen n a c`, then every point with $\lVert z \rVert \ge
R_0$ lies in `escapingSet n a c`. -/
theorem mem_escapingSet_of_norm_ge_mul {n : ℕ} {a c : ℂ} {R₀ κ : ℝ}
    (hR₀ : 0 < R₀) (hκ : 1 < κ)
    (hstep : ∀ w : ℂ, R₀ ≤ ‖w‖ → κ * ‖w‖ ≤ ‖genMcMullen n a c w‖)
    {z : ℂ} (hz : R₀ ≤ ‖z‖) : z ∈ escapingSet n a c := by
  have hκ0 : 0 ≤ κ := by linarith
  have hiter : ∀ k : ℕ, κ ^ k * R₀ ≤ ‖(genMcMullen n a c)^[k] z‖ := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [iterate_succ_apply']
      have hpow1 : 1 ≤ κ ^ k := one_le_pow₀ hκ.le
      have hw : R₀ ≤ ‖(genMcMullen n a c)^[k] z‖ := (by nlinarith : R₀ ≤ κ ^ k * R₀).trans ih
      calc
        κ ^ (k + 1) * R₀ = κ * (κ ^ k * R₀) := by rw [pow_succ']; ring
        _ ≤ κ * ‖(genMcMullen n a c)^[k] z‖ := mul_le_mul_of_nonneg_left ih hκ0
        _ ≤ ‖genMcMullen n a c ((genMcMullen n a c)^[k] z)‖ := hstep _ hw
  rw [mem_escapingSet_iff]
  exact Or.inr (tendsto_atTop_mono hiter ((tendsto_pow_atTop_atTop_of_one_lt hκ).atTop_mul_const
    hR₀))

/-- If every point of norm at least $R_0 > 0$ escapes under `genMcMullen n a c` (with $n \ne 0$ and
$a \ne 0$), then involution symmetry confines `filledJuliaSet n a c` to the open concentric annulus
$\mathbb{A}(\lVert a \rVert^{1/n} / R_0, R_0)$. -/
theorem filledJuliaSet_subset_annulus_of_escaping {n : ℕ} (hn : n ≠ 0) {a c : ℂ} (ha : a ≠ 0)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hesc : ∀ w : ℂ, R₀ ≤ ‖w‖ → w ∈ escapingSet n a c) :
    filledJuliaSet n a c ⊆ annulus (‖a‖ ^ ((1 : ℝ) / n) / R₀) R₀ := by
  intro z hz
  have hz_lt : ‖z‖ < R₀ := lt_of_not_ge fun hge ↦ (mem_filledJuliaSet_iff.mp hz) (hesc z hge)
  have hz0 : z ≠ 0 := iterate_ne_zero_of_mem_filledJuliaSet hz 0
  have hinv_mem : involution n a z ∈ filledJuliaSet n a c :=
    (involution_mem_filledJuliaSet_iff hn ha hz0).mpr hz
  have hinv_lt : ‖involution n a z‖ < R₀ :=
    lt_of_not_ge fun hge ↦ (mem_filledJuliaSet_iff.mp hinv_mem) (hesc _ hge)
  rw [norm_involution hn] at hinv_lt
  have hlo : ‖a‖ ^ ((1 : ℝ) / n) / R₀ < ‖z‖ := by
    rw [div_lt_iff₀ hR₀]
    linarith [(div_lt_iff₀ (norm_pos_iff.mpr hz0)).mp hinv_lt]
  exact mem_annulus_iff.mpr ⟨hlo, hz_lt⟩

/-! ### Asymptotic and $a$-plane escape bounds (Section 3.1) -/

/-- For any $c, a \in \mathbb{C}$ and $\varepsilon > 0$, there exists $N \ge 2$ such that for all
$n \ge N$, the filled Julia set `filledJuliaSet n a c` is contained in `openDisc 0 (1 + ε)`. -/
theorem exists_nat_filledJuliaSet_subset_openDisc (c a : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ≥ 2, ∀ n ≥ N, filledJuliaSet n a c ⊆ openDisc 0 (1 + ε) := by
  let M : ℝ := max 1 (max ‖a‖ ‖c‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have haM : ‖a‖ ≤ M := (le_max_left ‖a‖ ‖c‖).trans (le_max_right 1 _)
  have hcM : ‖c‖ ≤ M := (le_max_right ‖a‖ ‖c‖).trans (le_max_right 1 _)
  have h1ε : 1 < 1 + ε := by linarith
  obtain ⟨K, hK'⟩ :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt h1ε) (3 * M + 2)).exists
  refine ⟨max 2 (K + 1), le_max_left 2 (K + 1), fun n hn z hz ↦ ?_⟩
  have hnK : K + 1 ≤ n := (le_max_right 2 (K + 1)).trans hn
  have hesc : ∀ w : ℂ, 1 + ε ≤ ‖w‖ → 2 * ‖w‖ ≤ ‖genMcMullen n a c w‖ := by
    intro w hw
    have hw1 : 1 ≤ ‖w‖ := by linarith
    have hw0 : 0 ≤ ‖w‖ := by linarith
    have hpowK : (1 + ε) ^ K ≤ ‖w‖ ^ (n - 1) :=
      (pow_le_pow_right₀ h1ε.le (by omega)).trans (pow_le_pow_left₀ (by linarith) hw (n - 1))
    have hwn : (3 * M + 2) * ‖w‖ ≤ ‖w‖ ^ n := by
      have hexp : n - 1 + 1 = n := by omega
      calc
        (3 * M + 2) * ‖w‖ ≤ (1 + ε) ^ K * ‖w‖ := mul_le_mul_of_nonneg_right hK' hw0
        _ ≤ ‖w‖ ^ (n - 1) * ‖w‖ := mul_le_mul_of_nonneg_right hpowK hw0
        _ = ‖w‖ ^ n := by rw [← pow_succ, hexp]
    have hdiv : ‖a‖ / ‖w‖ ^ n ≤ M := (div_le_self (norm_nonneg a) (one_le_pow₀ hw1)).trans haM
    have hrem : ‖a‖ / ‖w‖ ^ n + ‖c‖ ≤ 2 * M * ‖w‖ := by
      calc
        ‖a‖ / ‖w‖ ^ n + ‖c‖ ≤ M + M := add_le_add hdiv hcM
        _ = 2 * M * 1 := by ring
        _ ≤ 2 * M * ‖w‖ := mul_le_mul_of_nonneg_left hw1 (by linarith)
    have hlow := norm_pow_sub_le_norm_genMcMullen n a c w
    have hMw : 0 ≤ M * ‖w‖ := mul_nonneg (by linarith) hw0
    linarith
  rw [mem_openDisc_iff, sub_zero]
  exact lt_of_not_ge fun hge ↦
    (mem_filledJuliaSet_iff.mp hz) (mem_escapingSet_of_norm_ge_mul (by linarith) one_lt_two hesc
      hge)

/-- In the $a$-plane parameter regime $n \ge 3$, $|c| \le 1$, and $\lVert a \rVert \le (1 - c/2)^2$,
every point with $\lVert z \rVert \ge 2$ lies in `escapingSet n a c`. -/
theorem mem_escapingSet_aplane_of_two_le {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : |c| ≤ 1)
    {a : ℂ} (ha : ‖a‖ ≤ (1 - c / 2) ^ 2) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    z ∈ escapingSet n a c := by
  refine mem_escapingSet_of_norm_ge_mul (by norm_num) one_lt_two (fun w hw ↦ ?_) hz
  have hc_bounds : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc
  have ha_94 : ‖a‖ ≤ 9 / 4 := by
    have hsq : (1 - c / 2) ^ 2 ≤ (3 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hw0 : 0 ≤ ‖w‖ := by linarith
  have hpow2 : (4 : ℝ) ≤ ‖w‖ ^ (n - 1) := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ‖w‖ ^ (n - 1) := pow_le_pow_left₀ (by norm_num) hw (n - 1)
  have hwn : 4 * ‖w‖ ≤ ‖w‖ ^ n := by
    have hexp : n - 1 + 1 = n := by omega
    calc
      4 * ‖w‖ ≤ ‖w‖ ^ (n - 1) * ‖w‖ := mul_le_mul_of_nonneg_right hpow2 hw0
      _ = ‖w‖ ^ n := by rw [← pow_succ, hexp]
  have hdiv : ‖a‖ / ‖w‖ ^ n ≤ 9 / 32 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hc_norm : ‖(c : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hc
  have hlow := norm_pow_sub_le_norm_genMcMullen n a c w
  linarith

/-- In the $a$-plane parameter regime $n \ge 3$, $|c| \le 1$, and
$c^2 / 4 \le \lVert a \rVert \le (1 - c/2)^2$, every point with $\lVert z \rVert > 2$ escapes to
infinity under `genMcMullen n a c`. -/
theorem mem_escapingSet_aplane {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : |c| ≤ 1)
    {a : ℂ} (ha : ‖a‖ ∈ Set.Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2))
    {z : ℂ} (hz : 2 < ‖z‖) : z ∈ escapingSet n a c :=
  mem_escapingSet_aplane_of_two_le hn hc ha.2 hz.le

/-- In the $a$-plane parameter regime $n \ge 3$, $|c| \le 1$, and
$c^2 / 4 \le \lVert a \rVert \le (1 - c/2)^2$, `filledJuliaSet n a c` is contained in the open disc
`openDisc 0 2`. -/
theorem filledJuliaSet_subset_openDisc_aplane {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : |c| ≤ 1)
    {a : ℂ} (ha : ‖a‖ ∈ Set.Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2)) :
    filledJuliaSet n a c ⊆ openDisc 0 2 := by
  intro z hz
  rw [mem_openDisc_iff, sub_zero]
  exact lt_of_not_ge fun hge ↦
    (mem_filledJuliaSet_iff.mp hz) (mem_escapingSet_aplane_of_two_le hn hc ha.2 hge)

/-- In the $a$-plane parameter regime $n \ge 3$, $|c| \le 1$, and
$c^2 / 4 \le \lVert a \rVert \le (1 - c/2)^2$, `filledJuliaSet n a c` is contained in the closed
disc of radius $2$ centered at the origin. -/
theorem filledJuliaSet_subset_closedBall_aplane {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : |c| ≤ 1)
    {a : ℂ} (ha : ‖a‖ ∈ Set.Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2)) :
    filledJuliaSet n a c ⊆ Metric.closedBall 0 2 := by
  have h := filledJuliaSet_subset_openDisc_aplane hn hc ha
  rw [openDisc_def] at h
  exact h.trans Metric.ball_subset_closedBall

/-- In the $a$-plane parameter regime $n \ge 3$, $|c| \le 1$, $a \ne 0$, and
$c^2 / 4 \le \lVert a \rVert \le (1 - c/2)^2$, `filledJuliaSet n a c` lies inside the open annulus
$\mathbb{A}(\lVert a \rVert^{1/n} / 2, 2)$. -/
theorem filledJuliaSet_subset_annulus_aplane {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : |c| ≤ 1)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ ∈ Set.Icc (c ^ 2 / 4) ((1 - c / 2) ^ 2)) :
    filledJuliaSet n a c ⊆ annulus (‖a‖ ^ ((1 : ℝ) / n) / 2) 2 :=
  filledJuliaSet_subset_annulus_of_escaping (by omega) ha0 (by norm_num)
    fun _ hw ↦ mem_escapingSet_aplane_of_two_le hn hc ha.2 hw

/-! ### $c$-plane and small-$a$ escape bounds (Sections 4.1 & 5.1) -/

/-- In the $c$-plane parameter regime $n \ge 5$, $1 \le a \le 4$, and $\lVert v_+ \rVert \le 2$,
every point with $\lVert z \rVert \ge 2$ lies in `escapingSet n a c`. -/
theorem mem_escapingSet_cplane_of_two_le {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : a ∈ Set.Icc 1 4)
    {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 2) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    z ∈ escapingSet n a c := by
  refine mem_escapingSet_of_norm_ge_mul (by norm_num) one_lt_two (fun w hw ↦ ?_) hz
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have ha_norm : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0]
  have hsqrt : ‖sqrtC (a : ℂ)‖ ≤ 2 := by
    rw [norm_sqrtC, ha_norm]
    calc
      Real.sqrt a ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith [ha.2])
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hc_norm : ‖c‖ ≤ 6 := by
    have hceq : c = critValPlus a c - 2 * sqrtC a := by rw [critValPlus_def]; ring
    calc
      ‖c‖ = ‖critValPlus a c - 2 * sqrtC a‖ := congr_arg Norm.norm hceq
      _ ≤ ‖critValPlus a c‖ + ‖2 * sqrtC a‖ := norm_sub_le _ _
      _ = ‖critValPlus a c‖ + 2 * ‖sqrtC a‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ 6 := by linarith
  have hw0 : 0 ≤ ‖w‖ := by linarith
  have hpow4 : (16 : ℝ) ≤ ‖w‖ ^ (n - 1) := by
    calc
      (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ‖w‖ ^ (n - 1) := pow_le_pow_left₀ (by norm_num) hw (n - 1)
  have hwn : 16 * ‖w‖ ≤ ‖w‖ ^ n := by
    have hexp : n - 1 + 1 = n := by omega
    calc
      16 * ‖w‖ ≤ ‖w‖ ^ (n - 1) * ‖w‖ := mul_le_mul_of_nonneg_right hpow4 hw0
      _ = ‖w‖ ^ n := by rw [← pow_succ, hexp]
  have hdiv : ‖(a : ℂ)‖ / ‖w‖ ^ n ≤ 1 / 8 := by
    rw [ha_norm, div_le_iff₀ (by linarith)]
    linarith [ha.2]
  have hlow := norm_pow_sub_le_norm_genMcMullen n a c w
  linarith

/-- In the $c$-plane parameter regime $n \ge 5$, $1 \le a \le 4$, and $\lVert v_+ \rVert \le 2$,
every point with $\lVert z \rVert > 2$ escapes to infinity under `genMcMullen n a c`. -/
theorem mem_escapingSet_cplane {n : ℕ} (hn : 5 ≤ n) {a : ℝ} (ha : a ∈ Set.Icc 1 4)
    {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 2) {z : ℂ} (hz : 2 < ‖z‖) :
    z ∈ escapingSet n a c :=
  mem_escapingSet_cplane_of_two_le hn ha hv hz.le

/-- In the $c$-plane parameter regime $n \ge 5$, $1 \le a \le 4$, and $\lVert v_+ \rVert \le 2$,
`filledJuliaSet n a c` is contained in `openDisc 0 2`. -/
theorem filledJuliaSet_subset_openDisc_cplane {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc 1 4) {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 2) :
    filledJuliaSet n a c ⊆ openDisc 0 2 := by
  intro z hz
  rw [mem_openDisc_iff, sub_zero]
  exact lt_of_not_ge fun hge ↦
    (mem_filledJuliaSet_iff.mp hz) (mem_escapingSet_cplane_of_two_le hn ha hv hge)

/-- In the $c$-plane parameter regime $n \ge 5$, $1 \le a \le 4$, and $\lVert v_+ \rVert \le 2$,
`filledJuliaSet n a c` lies inside the open annulus $\mathbb{A}(\lVert a \rVert^{1/n} / 2, 2)$. -/
theorem filledJuliaSet_subset_annulus_cplane {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc 1 4) {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 2) :
    filledJuliaSet n a c ⊆ annulus (‖(a : ℂ)‖ ^ ((1 : ℝ) / n) / 2) 2 := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ha.1])
  exact filledJuliaSet_subset_annulus_of_escaping (by omega) ha0 (by norm_num)
    fun _ hw ↦ mem_escapingSet_cplane_of_two_le hn ha hv hw

/-- In the small-$a$ regime $n \ge 11$, $\frac{1}{10} \le a \le 1$, and $\lVert c \rVert \le 13/4$,
every point with $\lVert z \rVert \ge 5/4$ lies in `escapingSet n a c`. -/
theorem mem_escapingSet_smallA_of_ge {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 10) 1) {c : ℂ} (hc : ‖c‖ ≤ 13 / 4)
    {z : ℂ} (hz : 5 / 4 ≤ ‖z‖) : z ∈ escapingSet n a c := by
  refine mem_escapingSet_of_norm_ge_mul (by norm_num) one_lt_two (fun w hw ↦ ?_) hz
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have ha_norm : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0]
  have hw0 : 0 ≤ ‖w‖ := by linarith
  have hpow10 : (9 : ℝ) ≤ ‖w‖ ^ (n - 1) := by
    calc
      (9 : ℝ) ≤ (5 / 4 : ℝ) ^ 10 := by norm_num
      _ ≤ (5 / 4 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ‖w‖ ^ (n - 1) := pow_le_pow_left₀ (by norm_num) hw (n - 1)
  have hwn : 9 * ‖w‖ ≤ ‖w‖ ^ n := by
    have hexp : n - 1 + 1 = n := by omega
    calc
      9 * ‖w‖ ≤ ‖w‖ ^ (n - 1) * ‖w‖ := mul_le_mul_of_nonneg_right hpow10 hw0
      _ = ‖w‖ ^ n := by rw [← pow_succ, hexp]
  have hdiv : ‖(a : ℂ)‖ / ‖w‖ ^ n ≤ 1 := by
    rw [ha_norm, div_le_iff₀ (by linarith)]
    linarith [ha.2]
  have hlow := norm_pow_sub_le_norm_genMcMullen n a c w
  linarith

/-- In the small-$a$ regime $n \ge 11$, $\frac{1}{10} \le a \le 1$, and $\lVert c \rVert \le 13/4$,
every point with $\lVert z \rVert > 5/4$ lies in `escapingSet n a c`. -/
theorem mem_escapingSet_smallA {n : ℕ} (hn : 11 ≤ n) {a : ℝ} (ha : a ∈ Set.Icc (1 / 10) 1)
    {c : ℂ} (hc : ‖c‖ ≤ 13 / 4) {z : ℂ} (hz : 5 / 4 < ‖z‖) :
    z ∈ escapingSet n a c :=
  mem_escapingSet_smallA_of_ge hn ha hc hz.le

/-- In the small-$a$ regime $n \ge 11$, $\frac{1}{10} \le a \le 1$, and $\lVert c \rVert \le 13/4$,
`filledJuliaSet n a c` is contained in `openDisc 0 (5 / 4)`. -/
theorem filledJuliaSet_subset_openDisc_smallA {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 10) 1) {c : ℂ} (hc : ‖c‖ ≤ 13 / 4) :
    filledJuliaSet n a c ⊆ openDisc 0 (5 / 4) := by
  intro z hz
  rw [mem_openDisc_iff, sub_zero]
  exact lt_of_not_ge fun hge ↦
    (mem_filledJuliaSet_iff.mp hz) (mem_escapingSet_smallA_of_ge hn ha hc hge)

/-- In the small-$a$ regime $n \ge 11$, $\frac{1}{10} \le a \le 1$, and $\lVert c \rVert \le 13/4$,
`filledJuliaSet n a c` lies inside the open annulus $\mathbb{A}(\frac{4}{5} a^{1/n}, \frac{5}{4})$.
-/
theorem filledJuliaSet_subset_annulus_smallA {n : ℕ} (hn : 11 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 10) 1) {c : ℂ} (hc : ‖c‖ ≤ 13 / 4) :
    filledJuliaSet n a c ⊆ annulus (4 / 5 * a ^ ((1 : ℝ) / n)) (5 / 4) := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hsub := filledJuliaSet_subset_annulus_of_escaping (by omega) ha0
    (by norm_num : (0 : ℝ) < 5 / 4) fun _ hw ↦ mem_escapingSet_smallA_of_ge hn ha hc hw
  have hrad : ‖(a : ℂ)‖ ^ ((1 : ℝ) / n) / (5 / 4) = 4 / 5 * a ^ ((1 : ℝ) / n) := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    ring
  rwa [hrad] at hsub

/-- When $\frac{1}{10} \le a \le 1$ and $\lVert v_+ \rVert \le 5/4$, the parameter $c$ satisfies
$\lVert c \rVert \le 13/4$. -/
theorem norm_c_le_of_norm_critValPlus_le_smallA {a : ℝ} (ha : a ∈ Set.Icc (1 / 10) 1)
    {c : ℂ} (hv : ‖critValPlus a c‖ ≤ 5 / 4) : ‖c‖ ≤ 13 / 4 := by
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hsqrt : ‖sqrtC (a : ℂ)‖ ≤ 1 := by
    rw [norm_sqrtC, Complex.norm_real, Real.norm_of_nonneg ha0]
    exact Real.sqrt_le_one.mpr ha.2
  have hceq : c = critValPlus a c - 2 * sqrtC a := by rw [critValPlus_def]; ring
  calc
    ‖c‖ = ‖critValPlus a c - 2 * sqrtC a‖ := congr_arg Norm.norm hceq
    _ ≤ ‖critValPlus a c‖ + ‖2 * sqrtC a‖ := norm_sub_le _ _
    _ = ‖critValPlus a c‖ + 2 * ‖sqrtC a‖ := by rw [norm_mul, Complex.norm_ofNat]
    _ ≤ 13 / 4 := by linarith

/-! ### Antipodal symmetry $(z, c) \mapsto (-z, -c)$ for odd degree (Section 3.2) -/

/-- For odd $n$, `genMcMullen n a (-c) (-z) = -genMcMullen n a c z`. -/
theorem genMcMullen_neg {n : ℕ} (hn : Odd n) (a c z : ℂ) :
    genMcMullen n a (-c) (-z) = -genMcMullen n a c z := by
  rw [genMcMullen_def, genMcMullen_def, hn.neg_pow, div_neg]
  ring

/-- For odd $n$, every iterate satisfies $(R_{n,a,-c})^{[m]}(-z) = -(R_{n,a,c})^{[m]}(z)$. -/
theorem iterate_genMcMullen_neg {n : ℕ} (hn : Odd n) (a c z : ℂ) (m : ℕ) :
    (genMcMullen n a (-c))^[m] (-z) = -(genMcMullen n a c)^[m] z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply, genMcMullen_neg hn, ih, ← iterate_succ_apply]

/-- For odd $n$, $-z$ lies in `escapingSet n a (-c)` if and only if $z$ lies in
`escapingSet n a c`. -/
theorem neg_mem_escapingSet_neg_c_iff {n : ℕ} (hn : Odd n) {a c z : ℂ} :
    -z ∈ escapingSet n a (-c) ↔ z ∈ escapingSet n a c := by
  simp only [mem_escapingSet_iff, iterate_genMcMullen_neg hn, neg_eq_zero, norm_neg]

/-- For odd $n$, $-z$ lies in `filledJuliaSet n a (-c)` if and only if $z$ lies in
`filledJuliaSet n a c`. -/
theorem neg_mem_filledJuliaSet_neg_c_iff {n : ℕ} (hn : Odd n) {a c z : ℂ} :
    -z ∈ filledJuliaSet n a (-c) ↔ z ∈ filledJuliaSet n a c := by
  simp only [mem_filledJuliaSet_iff, neg_mem_escapingSet_neg_c_iff hn]

/-- Negating $c$ sends `critValMinus a (-c)` to `-critValPlus a c`. -/
theorem critValMinus_neg_right (a c : ℂ) : critValMinus a (-c) = -critValPlus a c := by
  rw [critValMinus_def, critValPlus_def]; ring

/-- Negating $c$ sends `critValPlus a (-c)` to `-critValMinus a c`. -/
theorem critValPlus_neg_right (a c : ℂ) : critValPlus a (-c) = -critValMinus a c := by
  rw [critValPlus_def, critValMinus_def]; ring

/-- For odd $n$, the forward orbit of $v_-$ at parameter $-c$ is the negative of the forward orbit
of $v_+$ at parameter $c$. -/
theorem iterate_genMcMullen_neg_critValMinus {n : ℕ} (hn : Odd n) (a c : ℂ) (m : ℕ) :
    (genMcMullen n a (-c))^[m] (critValMinus a (-c)) =
      -(genMcMullen n a c)^[m] (critValPlus a c) := by
  rw [critValMinus_neg_right, iterate_genMcMullen_neg hn]

/-- For odd $n$, the forward orbit of $v_+$ at parameter $-c$ is the negative of the forward orbit
of $v_-$ at parameter $c$. -/
theorem iterate_genMcMullen_neg_critValPlus {n : ℕ} (hn : Odd n) (a c : ℂ) (m : ℕ) :
    (genMcMullen n a (-c))^[m] (critValPlus a (-c)) =
      -(genMcMullen n a c)^[m] (critValMinus a c) := by
  rw [critValPlus_neg_right, iterate_genMcMullen_neg hn]

/-- For odd $n$, `critValMinus a (-c)` lies in `filledJuliaSet n a (-c)` if and only if
`critValPlus a c` lies in `filledJuliaSet n a c`. -/
theorem critValMinus_mem_filledJuliaSet_neg_c_iff {n : ℕ} (hn : Odd n) {a c : ℂ} :
    critValMinus a (-c) ∈ filledJuliaSet n a (-c) ↔
      critValPlus a c ∈ filledJuliaSet n a c := by
  rw [critValMinus_neg_right, neg_mem_filledJuliaSet_neg_c_iff hn]

/-- For odd $n$, `critValPlus a (-c)` lies in `filledJuliaSet n a (-c)` if and only if
`critValMinus a c` lies in `filledJuliaSet n a c`. -/
theorem critValPlus_mem_filledJuliaSet_neg_c_iff {n : ℕ} (hn : Odd n) {a c : ℂ} :
    critValPlus a (-c) ∈ filledJuliaSet n a (-c) ↔
      critValMinus a c ∈ filledJuliaSet n a c := by
  rw [critValPlus_neg_right, neg_mem_filledJuliaSet_neg_c_iff hn]

/-- For odd $n$, the $a$-plane boundedness locus at $-c$ coincides with that at $c$. -/
theorem boundednessLocusA_neg_eq {n : ℕ} (hn : Odd n) (c : ℂ) :
    boundednessLocusA n (-c) = boundednessLocusA n c := by
  ext a
  simp only [mem_boundednessLocusA_iff, critValPlus_mem_filledJuliaSet_neg_c_iff hn,
    critValMinus_mem_filledJuliaSet_neg_c_iff hn, or_comm]

/-- For odd $n$, the $c$-plane boundedness locus is symmetric with respect to the origin
$c \mapsto -c$. -/
theorem neg_mem_boundednessLocusC_iff {n : ℕ} (hn : Odd n) (a : ℂ) {c : ℂ} :
    -c ∈ boundednessLocusC n a ↔ c ∈ boundednessLocusC n a := by
  simp only [mem_boundednessLocusC_iff, critValPlus_mem_filledJuliaSet_neg_c_iff hn,
    critValMinus_mem_filledJuliaSet_neg_c_iff hn, or_comm]

/-! ### Complex-conjugation and imaginary-axis symmetries for real $a$ (Section 4.2) -/

/-- For $a \in \mathbb{R}$, evaluating `genMcMullen` at conjugated parameter and argument conjugates
the output. -/
theorem genMcMullen_conj (n : ℕ) (a : ℝ) (c z : ℂ) :
    genMcMullen n a (starRingEnd ℂ c) (starRingEnd ℂ z) =
      starRingEnd ℂ (genMcMullen n a c z) := by
  simp [genMcMullen_def]

/-- For $a \in \mathbb{R}$, iterating `genMcMullen` at conjugated parameter and argument conjugates
each iterate. -/
theorem iterate_genMcMullen_conj (n : ℕ) (a : ℝ) (c z : ℂ) (m : ℕ) :
    (genMcMullen n a (starRingEnd ℂ c))^[m] (starRingEnd ℂ z) =
      starRingEnd ℂ ((genMcMullen n a c)^[m] z) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply, genMcMullen_conj, ih, ← iterate_succ_apply]

/-- For $a \in \mathbb{R}$, $\overline{(R_{n,a,\overline{c}})^{[m]}(\overline{z})} =
(R_{n,a,c})^{[m]}(z)$ for every $m \in \mathbb{N}$. -/
theorem conj_iterate_genMcMullen (n : ℕ) (a : ℝ) (c z : ℂ) (m : ℕ) :
    starRingEnd ℂ ((genMcMullen n a (starRingEnd ℂ c))^[m] (starRingEnd ℂ z)) =
      (genMcMullen n a c)^[m] z := by
  rw [iterate_genMcMullen_conj, Complex.conj_conj]

/-- For $a \in \mathbb{R}$, $\overline{z}$ lies in `escapingSet n a (conj c)` if and only if $z$
lies in `escapingSet n a c`. -/
theorem conj_mem_escapingSet_conj_c_iff {n : ℕ} (a : ℝ) {c z : ℂ} :
    starRingEnd ℂ z ∈ escapingSet n a (starRingEnd ℂ c) ↔ z ∈ escapingSet n a c := by
  simp only [mem_escapingSet_iff, iterate_genMcMullen_conj, map_eq_zero, Complex.norm_conj]

/-- For $a \in \mathbb{R}$, $\overline{z}$ lies in `filledJuliaSet n a (conj c)` if and only if $z$
lies in `filledJuliaSet n a c`. -/
theorem conj_mem_filledJuliaSet_conj_c_iff {n : ℕ} (a : ℝ) {c z : ℂ} :
    starRingEnd ℂ z ∈ filledJuliaSet n a (starRingEnd ℂ c) ↔ z ∈ filledJuliaSet n a c := by
  simp only [mem_filledJuliaSet_iff, conj_mem_escapingSet_conj_c_iff]

/-- For $a \ge 0$, `critValPlus a (conj c) = conj (critValPlus a c)`. -/
theorem critValPlus_conj_of_nonneg {a : ℝ} (ha : 0 ≤ a) (c : ℂ) :
    critValPlus a (starRingEnd ℂ c) = starRingEnd ℂ (critValPlus a c) := by
  rw [critValPlus_def, critValPlus_def, sqrtC_ofReal_nonneg ha, map_add, map_mul, map_ofNat,
    Complex.conj_ofReal]

/-- For $a \ge 0$, `critValMinus a (conj c) = conj (critValMinus a c)`. -/
theorem critValMinus_conj_of_nonneg {a : ℝ} (ha : 0 ≤ a) (c : ℂ) :
    critValMinus a (starRingEnd ℂ c) = starRingEnd ℂ (critValMinus a c) := by
  rw [critValMinus_def, critValMinus_def, sqrtC_ofReal_nonneg ha, map_sub, map_mul, map_ofNat,
    Complex.conj_ofReal]

/-- For $a < 0$, complex conjugation swaps the critical values:
`critValMinus a (conj c) = conj (critValPlus a c)`. -/
theorem critValMinus_conj_eq_conj_critValPlus_of_neg {a : ℝ} (ha : a < 0) (c : ℂ) :
    critValMinus a (starRingEnd ℂ c) = starRingEnd ℂ (critValPlus a c) := by
  rw [critValMinus_def, critValPlus_def, sqrtC_ofReal_neg ha, map_add, map_mul, map_ofNat,
     map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- For $a < 0$, complex conjugation swaps the critical values:
`critValPlus a (conj c) = conj (critValMinus a c)`. -/
theorem critValPlus_conj_eq_conj_critValMinus_of_neg {a : ℝ} (ha : a < 0) (c : ℂ) :
    critValPlus a (starRingEnd ℂ c) = starRingEnd ℂ (critValMinus a c) := by
  rw [critValPlus_def, critValMinus_def, sqrtC_ofReal_neg ha, map_sub, map_mul, map_ofNat,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- For $a \ge 0$, the conjugated forward orbit of $v_+$ at $\overline{c}$ equals the forward orbit
of $v_+$ at $c$. -/
theorem conj_iterate_critValPlus_of_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (c : ℂ) (m : ℕ) :
    starRingEnd ℂ ((genMcMullen n a (starRingEnd ℂ c))^[m]
      (critValPlus a (starRingEnd ℂ c))) =
      (genMcMullen n a c)^[m] (critValPlus a c) := by
  rw [critValPlus_conj_of_nonneg ha, conj_iterate_genMcMullen]

/-- For $a \ge 0$, the conjugated forward orbit of $v_-$ at $\overline{c}$ equals the forward orbit
of $v_-$ at $c$. -/
theorem conj_iterate_critValMinus_of_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (c : ℂ) (m : ℕ) :
    starRingEnd ℂ ((genMcMullen n a (starRingEnd ℂ c))^[m]
      (critValMinus a (starRingEnd ℂ c))) =
      (genMcMullen n a c)^[m] (critValMinus a c) := by
  rw [critValMinus_conj_of_nonneg ha, conj_iterate_genMcMullen]

/-- For $a < 0$, the conjugated forward orbit of $v_-$ at $\overline{c}$ equals the forward orbit
of $v_+$ at $c$. -/
theorem conj_iterate_critValMinus_eq_critValPlus_of_neg (n : ℕ) {a : ℝ} (ha : a < 0)
    (c : ℂ) (m : ℕ) :
    starRingEnd ℂ ((genMcMullen n a (starRingEnd ℂ c))^[m]
      (critValMinus a (starRingEnd ℂ c))) =
      (genMcMullen n a c)^[m] (critValPlus a c) := by
  rw [critValMinus_conj_eq_conj_critValPlus_of_neg ha, conj_iterate_genMcMullen]

/-- For $a < 0$, the conjugated forward orbit of $v_+$ at $\overline{c}$ equals the forward orbit
of $v_-$ at $c$. -/
theorem conj_iterate_critValPlus_eq_critValMinus_of_neg (n : ℕ) {a : ℝ} (ha : a < 0)
    (c : ℂ) (m : ℕ) :
    starRingEnd ℂ ((genMcMullen n a (starRingEnd ℂ c))^[m]
      (critValPlus a (starRingEnd ℂ c))) =
      (genMcMullen n a c)^[m] (critValMinus a c) := by
  rw [critValPlus_conj_eq_conj_critValMinus_of_neg ha, conj_iterate_genMcMullen]

/-- Explicit counterexample at $a = -1 < 0$, $n = 3$, $c = 0$, $m = 1$ showing that when $a < 0$,
$\overline{R_{n,a,\overline{c}}^m(v_+(\overline{c}))}$ need not equal $R_{n,a,c}^m(v_+(c))$. -/
theorem counterexample_conj_iterate_critValPlus_neg_a :
    let a : ℝ := -1
    (a : ℂ) ≠ 0 ∧
      starRingEnd ℂ ((genMcMullen 3 a (starRingEnd ℂ 0))^[1]
        (critValPlus a (starRingEnd ℂ 0))) ≠
        (genMcMullen 3 a 0)^[1] (critValPlus a 0) := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hsqrt : sqrtC ((-1 : ℝ) : ℂ) = Complex.I := by
    rw [sqrtC_ofReal_neg (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  have hval : genMcMullen 3 ((-1 : ℝ) : ℂ) 0 (critValPlus ((-1 : ℝ) : ℂ) 0) =
      -(65 / 8 : ℂ) * Complex.I := by
    rw [critValPlus_def, hsqrt, genMcMullen_def]
    have hpow : (0 + 2 * Complex.I) ^ 3 = -8 * Complex.I := by
      calc
        (0 + 2 * Complex.I) ^ 3 = 8 * (Complex.I ^ 2 * Complex.I) := by ring
        _ = -8 * Complex.I := by rw [Complex.I_sq]; ring
    have hdiv : ((-1 : ℝ) : ℂ) / (-8 * Complex.I) = -(1 / 8 : ℂ) * Complex.I := by
      have hne : (-8 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      rw [div_eq_iff hne]
      calc
        ((-1 : ℝ) : ℂ) = -1 := by norm_num
        _ = Complex.I ^ 2 := Complex.I_sq.symm
        _ = -(1 / 8 : ℂ) * Complex.I * (-8 * Complex.I) := by ring
    rw [hpow, hdiv]
    ring
  rw [map_zero, iterate_one, hval]
  intro heq
  have him := congr_arg Complex.im heq
  rw [Complex.conj_im] at him
  simp at him
  norm_num at him

/-- For $a \ge 0$, `critValPlus a (conj c)` lies in `filledJuliaSet n a (conj c)` if and only if
`critValPlus a c` lies in `filledJuliaSet n a c`. -/
theorem critValPlus_mem_filledJuliaSet_conj_c_iff_of_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {c : ℂ} :
    critValPlus a (starRingEnd ℂ c) ∈ filledJuliaSet n a (starRingEnd ℂ c) ↔
      critValPlus a c ∈ filledJuliaSet n a c := by
  rw [critValPlus_conj_of_nonneg ha, conj_mem_filledJuliaSet_conj_c_iff]

/-- For $a \ge 0$, `critValMinus a (conj c)` lies in `filledJuliaSet n a (conj c)` if and only if
`critValMinus a c` lies in `filledJuliaSet n a c`. -/
theorem critValMinus_mem_filledJuliaSet_conj_c_iff_of_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {c : ℂ} :
    critValMinus a (starRingEnd ℂ c) ∈ filledJuliaSet n a (starRingEnd ℂ c) ↔
      critValMinus a c ∈ filledJuliaSet n a c := by
  rw [critValMinus_conj_of_nonneg ha, conj_mem_filledJuliaSet_conj_c_iff]

/-- For $a < 0$, `critValMinus a (conj c)` lies in `filledJuliaSet n a (conj c)` if and only if
`critValPlus a c` lies in `filledJuliaSet n a c`. -/
theorem critValMinus_mem_filledJuliaSet_conj_c_iff_of_neg {n : ℕ} {a : ℝ} (ha : a < 0)
    {c : ℂ} :
    critValMinus a (starRingEnd ℂ c) ∈ filledJuliaSet n a (starRingEnd ℂ c) ↔
      critValPlus a c ∈ filledJuliaSet n a c := by
  rw [critValMinus_conj_eq_conj_critValPlus_of_neg ha, conj_mem_filledJuliaSet_conj_c_iff]

/-- For $a < 0$, `critValPlus a (conj c)` lies in `filledJuliaSet n a (conj c)` if and only if
`critValMinus a c` lies in `filledJuliaSet n a c`. -/
theorem critValPlus_mem_filledJuliaSet_conj_c_iff_of_neg {n : ℕ} {a : ℝ} (ha : a < 0)
    {c : ℂ} :
    critValPlus a (starRingEnd ℂ c) ∈ filledJuliaSet n a (starRingEnd ℂ c) ↔
      critValMinus a c ∈ filledJuliaSet n a c := by
  rw [critValPlus_conj_eq_conj_critValMinus_of_neg ha, conj_mem_filledJuliaSet_conj_c_iff]

/-- For every real $a \in \mathbb{R}$ (both $a \ge 0$ and $a < 0$), the $c$-plane boundedness locus
is symmetric across the real axis $c \mapsto \overline{c}$. -/
theorem conj_mem_boundednessLocusC_iff (n : ℕ) (a : ℝ) {c : ℂ} :
    starRingEnd ℂ c ∈ boundednessLocusC n a ↔ c ∈ boundednessLocusC n a := by
  rcases le_or_gt 0 a with ha | ha
  · simp only [mem_boundednessLocusC_iff,
      critValPlus_mem_filledJuliaSet_conj_c_iff_of_nonneg ha,
      critValMinus_mem_filledJuliaSet_conj_c_iff_of_nonneg ha]
  · simp only [mem_boundednessLocusC_iff,
      critValPlus_mem_filledJuliaSet_conj_c_iff_of_neg ha,
      critValMinus_mem_filledJuliaSet_conj_c_iff_of_neg ha, or_comm]

/-- For odd $n$ and every real $a \in \mathbb{R}$, the $c$-plane boundedness locus is symmetric
across the imaginary axis $c \mapsto -\overline{c}$. -/
theorem neg_conj_mem_boundednessLocusC_iff {n : ℕ} (hn : Odd n) (a : ℝ) {c : ℂ} :
    -starRingEnd ℂ c ∈ boundednessLocusC n a ↔ c ∈ boundednessLocusC n a := by
  rw [neg_mem_boundednessLocusC_iff hn, conj_mem_boundednessLocusC_iff]

/-- For odd $n$ and real $a$, reflecting both parameter and point across the imaginary axis
($w \mapsto -\overline{w}$) conjugates every iterate of `genMcMullen`. -/
theorem iterate_genMcMullen_neg_conj {n : ℕ} (hn : Odd n) (a : ℝ) (c z : ℂ) (m : ℕ) :
    (genMcMullen n a (-starRingEnd ℂ c))^[m] (-starRingEnd ℂ z) =
      -starRingEnd ℂ ((genMcMullen n a c)^[m] z) := by
  rw [iterate_genMcMullen_neg hn, iterate_genMcMullen_conj]

/-- For odd $n$ and real $a$, $-\overline{z}$ lies in `filledJuliaSet n a (-conj c)` if and only if
$z$ lies in `filledJuliaSet n a c`. -/
theorem neg_conj_mem_filledJuliaSet_neg_conj_iff {n : ℕ} (hn : Odd n) (a : ℝ) {c z : ℂ} :
    -starRingEnd ℂ z ∈ filledJuliaSet n a (-starRingEnd ℂ c) ↔
      z ∈ filledJuliaSet n a c := by
  rw [neg_mem_filledJuliaSet_neg_c_iff hn, conj_mem_filledJuliaSet_conj_c_iff]

/-- For odd $n$ and $a \ge 0$, the forward orbit of $v_-$ at parameter $-\overline{c}$ is the
imaginary-axis reflection $-\overline{(\cdot)}$ of the forward orbit of $v_+$ at parameter $c$. -/
theorem iterate_neg_conj_critValMinus_eq {n : ℕ} (hn : Odd n) {a : ℝ} (ha : 0 ≤ a)
    (c : ℂ) (m : ℕ) :
    (genMcMullen n a (-starRingEnd ℂ c))^[m] (critValMinus a (-starRingEnd ℂ c)) =
      -starRingEnd ℂ ((genMcMullen n a c)^[m] (critValPlus a c)) := by
  rw [iterate_genMcMullen_neg_critValMinus hn, critValPlus_conj_of_nonneg ha,
    iterate_genMcMullen_conj]

/-- For odd $n$ and $a \ge 0$, the forward orbit of $v_+$ at parameter $-\overline{c}$ is the
imaginary-axis reflection $-\overline{(\cdot)}$ of the forward orbit of $v_-$ at parameter $c$. -/
theorem iterate_neg_conj_critValPlus_eq {n : ℕ} (hn : Odd n) {a : ℝ} (ha : 0 ≤ a)
    (c : ℂ) (m : ℕ) :
    (genMcMullen n a (-starRingEnd ℂ c))^[m] (critValPlus a (-starRingEnd ℂ c)) =
      -starRingEnd ℂ ((genMcMullen n a c)^[m] (critValMinus a c)) := by
  rw [iterate_genMcMullen_neg_critValPlus hn, critValMinus_conj_of_nonneg ha,
    iterate_genMcMullen_conj]

/-- For odd $n$ and $a \ge 0$, `critValMinus a (-conj c)` lies in `filledJuliaSet n a (-conj c)` if
and only if `critValPlus a c` lies in `filledJuliaSet n a c`. -/
theorem critValMinus_mem_filledJuliaSet_neg_conj_iff {n : ℕ} (hn : Odd n) {a : ℝ}
    (ha : 0 ≤ a) {c : ℂ} :
    critValMinus a (-starRingEnd ℂ c) ∈ filledJuliaSet n a (-starRingEnd ℂ c) ↔
      critValPlus a c ∈ filledJuliaSet n a c := by
  rw [critValMinus_mem_filledJuliaSet_neg_c_iff hn,
    critValPlus_mem_filledJuliaSet_conj_c_iff_of_nonneg ha]

/-- For odd $n$ and $a \ge 0$, `critValPlus a (-conj c)` lies in `filledJuliaSet n a (-conj c)` if
and only if `critValMinus a c` lies in `filledJuliaSet n a c`. -/
theorem critValPlus_mem_filledJuliaSet_neg_conj_iff {n : ℕ} (hn : Odd n) {a : ℝ}
    (ha : 0 ≤ a) {c : ℂ} :
    critValPlus a (-starRingEnd ℂ c) ∈ filledJuliaSet n a (-starRingEnd ℂ c) ↔
      critValMinus a c ∈ filledJuliaSet n a c := by
  rw [critValPlus_mem_filledJuliaSet_neg_c_iff hn,
    critValMinus_mem_filledJuliaSet_conj_c_iff_of_nonneg ha]

end Papers.arxiv_2206_10102

end
