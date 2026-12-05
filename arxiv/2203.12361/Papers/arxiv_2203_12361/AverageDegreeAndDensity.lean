module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jia-Bao Liu, Yan Bao, and Wu-Ting Zheng, "Analyses of Some Structural Properties on a Class of
Hierarchical Scale-free Networks", arXiv:2203.12361 (v1, 2022), https://arxiv.org/abs/2203.12361v1,
DOI: 10.1142/S0218348X22501365. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2203_12361.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Degree and Edge Density of Hierarchical Scale-Free Networks

This module formalizes Sections 3.1 and 3.2 of Liu, Bao, and Zheng (`arXiv:2203.12361v1`),
deriving exact closed-form expressions and large-generation asymptotic limits for the mean vertex
degree $\langle k_t \rangle$ and edge density $\rho$ of the hierarchical fractal scale-free network
$G_t^z$ for every block count $z > 2$ and generation $t \in \mathbb{N}$. Together, bounded
asymptotic mean degree $\lim_{t \to \infty} \langle k_t \rangle = \frac{4 z + 2}{3}$ and vanishing
asymptotic edge density $\lim_{t \to \infty} \rho(G_t^z) = 0$ establish the sparsity of $G_t^z$.

## Main declarations

- `Papers.arxiv_2203_12361.graphMeanDegree_hierarchicalNet`: exact formula
  $\langle k_t \rangle = \frac{4}{3} (1 - z) \left(\frac{z - 1}{z}\right)^t + \frac{4 z + 2}{3}$.
- `Papers.arxiv_2203_12361.graphMeanDegree_hierarchicalNet_eq_km`: equivalent proof-display form
  $\langle k_t \rangle = -\frac{4}{3} z \left(\frac{z - 1}{z}\right)^{t + 1} + \frac{4 z + 2}{3}$.
- `Papers.arxiv_2203_12361.tendsto_graphMeanDegree_hierarchicalNet`: asymptotic convergence
  $\langle k_t \rangle \to \frac{4 z + 2}{3}$ as $t \to \infty$.
- `Papers.arxiv_2203_12361.graphEdgeDensity_hierarchicalNet`: exact edge-density formula
  $\rho(G_t^z) = \frac{2 ((2 z + 1) z^t - 2 (z - 1)^{t + 1})}{3 z^t (3 z^t - 1)}$.
- `Papers.arxiv_2203_12361.tendsto_graphEdgeDensity_hierarchicalNet`: asymptotic sparsity
  $\rho(G_t^z) \to 0$ as $t \to \infty$.
- `Papers.arxiv_2203_12361.erratum_rho_printed_exponent_counterexample`: machine-checked witness at
  $(z, t) = (3, 0)$ confirming that the printed exponent $z + 1$ in place of $t + 1$ in the
  numerator of the edge-density display does not match $\rho(G_0^3) = 1$.
- `Papers.arxiv_2203_12361.graphMeanDegree_hierarchicalNet_three_zero`,
  `Papers.arxiv_2203_12361.graphMeanDegree_hierarchicalNet_three_one`,
  `Papers.arxiv_2203_12361.graphEdgeDensity_hierarchicalNet_three_zero`,
  `Papers.arxiv_2203_12361.graphEdgeDensity_hierarchicalNet_three_one`: concrete numerical
  evaluations for $z = 3$ at generations $t = 0$ and $t = 1$.

## Source correspondence

- Section 3.1 (`\label{sct3.1}`, `\label{km}`):
  `Papers.arxiv_2203_12361.graphMeanDegree_hierarchicalNet`,
  `Papers.arxiv_2203_12361.graphMeanDegree_hierarchicalNet_eq_km`,
  `Papers.arxiv_2203_12361.tendsto_graphMeanDegree_hierarchicalNet`.
- Section 3.2 (`\label{sct3.2}`, `\label{rho}`):
  `Papers.arxiv_2203_12361.graphEdgeDensity_hierarchicalNet`,
  `Papers.arxiv_2203_12361.tendsto_graphEdgeDensity_hierarchicalNet`,
  `Papers.arxiv_2203_12361.erratum_rho_printed_exponent_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2203_12361

open SimpleGraph

/-! ### Section 3.1: Mean Vertex Degree and Its Asymptotic Limit -/

/-- Closed-form mean vertex degree of the hierarchical network $G_t^z$ for every block count
$z > 2$ and generation $t \in \mathbb{N}$:
$\langle k_t \rangle = \frac{4}{3} (1 - z) \left(\frac{z - 1}{z}\right)^t + \frac{4 z + 2}{3}$. -/
theorem graphMeanDegree_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    graphMeanDegree (hierarchicalNet z t) =
      (4 : ℝ) / 3 * (1 - (z : ℝ)) * (((z : ℝ) - 1) / (z : ℝ)) ^ t + (4 * (z : ℝ) + 2) / 3 := by
  rw [graphMeanDegree_def, cast_card_edgeFinset_hierarchicalNet hz t, card_hierarchicalNetVertex,
    div_pow]
  push_cast
  have hz0 : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hz0]
  ring

/-- Equivalent closed-form expression for the mean vertex degree of $G_t^z$ absorbing the factor
$1 - z$ into $\left(\frac{z - 1}{z}\right)^{t + 1}$: for $z > 2$ and $t \in \mathbb{N}$,
$\langle k_t \rangle = -\frac{4}{3} z \left(\frac{z - 1}{z}\right)^{t + 1} + \frac{4 z + 2}{3}$. -/
theorem graphMeanDegree_hierarchicalNet_eq_km {z : ℕ} (hz : 2 < z) (t : ℕ) :
    graphMeanDegree (hierarchicalNet z t) =
      -(4 : ℝ) / 3 * (z : ℝ) * (((z : ℝ) - 1) / (z : ℝ)) ^ (t + 1) + (4 * (z : ℝ) + 2) / 3 := by
  rw [graphMeanDegree_hierarchicalNet hz t, pow_succ]
  have hz0 : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hz0]
  ring

/-- Asymptotic limit of the mean vertex degree of $G_t^z$: for every block count $z > 2$,
$\langle k_t \rangle \to \frac{4 z + 2}{3}$ as $t \to \infty$. -/
theorem tendsto_graphMeanDegree_hierarchicalNet {z : ℕ} (hz : 2 < z) :
    Filter.Tendsto (fun t : ℕ ↦ graphMeanDegree (hierarchicalNet z t))
      Filter.atTop (nhds ((4 * (z : ℝ) + 2) / 3)) := by
  have hfun :
      (fun t : ℕ ↦ graphMeanDegree (hierarchicalNet z t)) =
        fun t : ℕ ↦
          (4 : ℝ) / 3 * (1 - (z : ℝ)) * (((z : ℝ) - 1) / (z : ℝ)) ^ t +
            (4 * (z : ℝ) + 2) / 3 :=
    funext (graphMeanDegree_hierarchicalNet hz)
  rw [hfun]
  have hz_gt : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hr_nonneg : 0 ≤ ((z : ℝ) - 1) / (z : ℝ) :=
    div_nonneg (by linarith) hz_pos.le
  have hr_lt_one : ((z : ℝ) - 1) / (z : ℝ) < 1 :=
    (div_lt_one hz_pos).mpr (by linarith)
  have hpow : Filter.Tendsto (fun t : ℕ ↦ (((z : ℝ) - 1) / (z : ℝ)) ^ t)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  have hlim :=
    (hpow.const_mul ((4 : ℝ) / 3 * (1 - (z : ℝ)))).add
      (tendsto_const_nhds (x := (4 * (z : ℝ) + 2) / 3))
  simpa using hlim

/-! ### Section 3.2: Edge Density, Asymptotic Sparsity, and Source Erratum Witness -/

/-- Exact closed-form edge density of the hierarchical network $G_t^z$ for every block count
$z > 2$ and generation $t \in \mathbb{N}$:
$\rho(G_t^z) = \frac{2 ((2 z + 1) z^t - 2 (z - 1)^{t + 1})}{3 z^t (3 z^t - 1)}$. -/
theorem graphEdgeDensity_hierarchicalNet {z : ℕ} (hz : 2 < z) (t : ℕ) :
    graphEdgeDensity (hierarchicalNet z t) =
      2 * ((2 * (z : ℝ) + 1) * (z : ℝ) ^ t - 2 * ((z : ℝ) - 1) ^ (t + 1)) /
        (3 * (z : ℝ) ^ t * (3 * (z : ℝ) ^ t - 1)) := by
  rw [graphEdgeDensity_def, cast_card_edgeFinset_hierarchicalNet hz t, card_hierarchicalNetVertex]
  push_cast
  rfl

/-- Asymptotic sparsity of the hierarchical network $G_t^z$: for every block count $z > 2$, the
edge density $\rho(G_t^z)$ converges to `0` as $t \to \infty$. -/
theorem tendsto_graphEdgeDensity_hierarchicalNet {z : ℕ} (hz : 2 < z) :
    Filter.Tendsto (fun t : ℕ ↦ graphEdgeDensity (hierarchicalNet z t))
      Filter.atTop (nhds 0) := by
  have hz_gt : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hrewrite :
      ∀ t : ℕ,
        graphEdgeDensity (hierarchicalNet z t) =
          graphMeanDegree (hierarchicalNet z t) *
            (((1 : ℝ) / 3) * ((1 : ℝ) / (z : ℝ)) ^ t /
              (1 - (1 / 3 : ℝ) * ((1 : ℝ) / (z : ℝ)) ^ t)) := by
    intro t
    rw [graphEdgeDensity_def, graphMeanDegree_def, card_hierarchicalNetVertex]
    push_cast
    have hzt_pos : (0 : ℝ) < (z : ℝ) ^ t := pow_pos hz_pos t
    have hzt_ge_one : (1 : ℝ) ≤ (z : ℝ) ^ t := one_le_pow₀ (by linarith)
    have hzt_ne : (z : ℝ) ^ t ≠ 0 := hzt_pos.ne'
    have hden_ne : 3 * (z : ℝ) ^ t - 1 ≠ 0 := by linarith
    have hden2_ne : 1 - 1 / 3 * (1 / (z : ℝ)) ^ t ≠ 0 := by
      rw [one_div_pow]
      intro hzero
      apply hden_ne
      field_simp [hzt_ne] at hzero
      linarith
    rw [one_div_pow]
    field_simp [hzt_ne, hden_ne, hden2_ne]
  simp_rw [hrewrite]
  have hinv_nonneg : 0 ≤ (1 : ℝ) / (z : ℝ) := by positivity
  have hinv_lt_one : (1 : ℝ) / (z : ℝ) < 1 := (div_lt_one hz_pos).mpr (by linarith)
  have hpow_z : Filter.Tendsto (fun t : ℕ ↦ ((1 : ℝ) / (z : ℝ)) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt_one
  have hnum :
      Filter.Tendsto (fun t : ℕ ↦ ((1 : ℝ) / 3) * ((1 : ℝ) / (z : ℝ)) ^ t)
        Filter.atTop (nhds (((1 : ℝ) / 3) * 0)) :=
    hpow_z.const_mul ((1 : ℝ) / 3)
  have hden :
      Filter.Tendsto (fun t : ℕ ↦ (1 : ℝ) - (1 / 3 : ℝ) * ((1 : ℝ) / (z : ℝ)) ^ t)
        Filter.atTop (nhds ((1 : ℝ) - (1 / 3 : ℝ) * 0)) :=
    tendsto_const_nhds.sub (hpow_z.const_mul (1 / 3 : ℝ))
  have hden_ne : (1 : ℝ) - (1 / 3 : ℝ) * 0 ≠ 0 := by norm_num
  have hfrac :
      Filter.Tendsto
        (fun t : ℕ ↦
          ((1 : ℝ) / 3) * ((1 : ℝ) / (z : ℝ)) ^ t /
            ((1 : ℝ) - (1 / 3 : ℝ) * ((1 : ℝ) / (z : ℝ)) ^ t))
        Filter.atTop (nhds ((((1 : ℝ) / 3) * 0) / ((1 : ℝ) - (1 / 3 : ℝ) * 0))) :=
    hnum.div hden hden_ne
  have hprod := (tendsto_graphMeanDegree_hierarchicalNet hz).mul hfrac
  simpa using hprod

/-! ### Concrete Witnesses and Erratum Counterexample -/

/-- At block count `z = 3` and generation `t = 0`, the initial network $G_0^3$ is a triangle with
mean vertex degree `2`. -/
theorem graphMeanDegree_hierarchicalNet_three_zero :
    graphMeanDegree (hierarchicalNet 3 0) = 2 := by
  rw [graphMeanDegree_hierarchicalNet (by decide : 2 < 3) 0]
  norm_num

/-- At block count `z = 3` and generation `t = 1`, the network $G_1^3$ has `9` vertices, `13`
edges, and mean vertex degree `26 / 9`. -/
theorem graphMeanDegree_hierarchicalNet_three_one :
    graphMeanDegree (hierarchicalNet 3 1) = 26 / 9 := by
  rw [graphMeanDegree_hierarchicalNet (by decide : 2 < 3) 1]
  norm_num

/-- At block count `z = 3` and generation `t = 0`, the initial triangle $G_0^3$ is complete and has
edge density `1`. -/
theorem graphEdgeDensity_hierarchicalNet_three_zero :
    graphEdgeDensity (hierarchicalNet 3 0) = 1 := by
  rw [graphEdgeDensity_hierarchicalNet (by decide : 2 < 3) 0]
  norm_num

/-- At block count `z = 3` and generation `t = 1`, the network $G_1^3$ has edge density
`13 / 36`. -/
theorem graphEdgeDensity_hierarchicalNet_three_one :
    graphEdgeDensity (hierarchicalNet 3 1) = 13 / 36 := by
  rw [graphEdgeDensity_hierarchicalNet (by decide : 2 < 3) 1]
  norm_num

/-- Counterexample witnessing the typographical exponent $(z - 1)^{z + 1}$ (in place of
$(z - 1)^{t + 1}$) in the printed edge-density display at $(z, t) = (3, 0)$, which satisfies all
standing hypotheses ($z > 2$ and $t \ge 0$): $\rho(G_0^3) = 1$, whereas the printed formula
evaluates to $-25 / 3$. -/
theorem erratum_rho_printed_exponent_counterexample :
    graphEdgeDensity (hierarchicalNet 3 0) ≠
      2 * ((2 * (3 : ℝ) + 1) * (3 : ℝ) ^ 0 - 2 * ((3 : ℝ) - 1) ^ (3 + 1)) /
        (3 * (3 : ℝ) ^ 0 * (3 * (3 : ℝ) ^ 0 - 1)) := by
  rw [graphEdgeDensity_hierarchicalNet_three_zero]
  norm_num

end Papers.arxiv_2203_12361
