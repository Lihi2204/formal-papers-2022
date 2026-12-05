module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2210_12103.SecondMomentExact

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuous Optimization of the Second-Moment Exponent $f(\mathbf{z})$ on $J$

This module establishes the global maximization of the second-moment rate function $f(\mathbf{z})$
over the $9$-dimensional polytope $J$ (Sections 2 and 3 of Delcourt–Huq–Prałat,
`arXiv:2210.12103`):

1. **Continuous polytope `polytopeJ`, linear functional `bLinear`, and exponent `exponentF`**:
   the compact convex polytope $J \subset [0, 1/2]^9$, the linear functional
   $b(\mathbf{z}) \in [0, 7/2]$, the $12$ group weights `groupWeights z : Fin 12 → ℝ`, the
   continuous exponent function `exponentF`, and the prefactor `prefactorG0`.
2. **Unique global maximizer `zHat` (`exponentF_lt_of_ne_zHat`)**:
   $\hat{\mathbf{z}} = (1/4, 1/144, 7/72, 1/144, 7/72, 1/144, 7/72, 1/144, 7/72)$ satisfies
   $b(\hat{\mathbf{z}}) = 9/4$ and $f(\hat{\mathbf{z}}) = \log(81/8)$, and $f(\mathbf{z}) <
   f(\hat{\mathbf{z}})$ for every $\mathbf{z} \in J \setminus \{\hat{\mathbf{z}}\}$.

## Main declarations

* `Papers.arxiv_2210_12103.IsInPolytopeJ`, `Papers.arxiv_2210_12103.polytopeJ`,
  `Papers.arxiv_2210_12103.compact_polytopeJ`, `Papers.arxiv_2210_12103.scaledConfig`,
  `Papers.arxiv_2210_12103.scaledConfig_mem_polytopeJ`.
* `Papers.arxiv_2210_12103.bLinear`, `Papers.arxiv_2210_12103.groupWeights`,
  `Papers.arxiv_2210_12103.entH`, `Papers.arxiv_2210_12103.exponentF`,
  `Papers.arxiv_2210_12103.prefactorG0`.
* `Papers.arxiv_2210_12103.zHat`, `Papers.arxiv_2210_12103.zHat_mem_polytopeJ`,
  `Papers.arxiv_2210_12103.bLinear_zHat`, `Papers.arxiv_2210_12103.exponentF_zHat`,
  `Papers.arxiv_2210_12103.prefactorG0_zHat`,
  `Papers.arxiv_2210_12103.exponentF_lt_of_ne_zHat`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Sections 2 & 3,
critical point $\hat{\mathbf{z}}$ and boundary cases $z = 0$ and $z = 1/2$).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Set Topology
open scoped BigOperators

namespace Papers.arxiv_2210_12103

/-! ### 1. Continuous Polytope $J$, Linear Functional $b(\mathbf{z})$, and $f(\mathbf{z})$ -/

/-- Membership predicate for the continuous polytope $J \subset \mathbb{R}^9$. -/
def IsInPolytopeJ (z : Fin 9 → ℝ) : Prop :=
  (∀ i : Fin 9, 0 ≤ z i) ∧
    z 0 ≤ 1 / 2 ∧
    z 1 + z 2 ≤ z 0 ∧
    z 7 + z 8 ≤ z 0 ∧
    z 3 + z 4 ≤ 1 / 2 - z 0 ∧
    z 5 + z 6 ≤ 1 / 2 - z 0

/-- The polytope $J$ as a set in `Fin 9 → ℝ`. -/
def polytopeJ : Set (Fin 9 → ℝ) :=
  {z | IsInPolytopeJ z}

/-- Every point `z ∈ polytopeJ` lies in `[0, 1/2]^9`. -/
lemma mem_Icc_of_mem_polytopeJ {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ) (i : Fin 9) :
    z i ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rcases hz with ⟨hnn, h0, h12, h78, h34, h56⟩
  refine ⟨hnn i, ?_⟩
  have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3; have h4 := hnn 4
  have h5 := hnn 5; have h6 := hnn 6; have h7 := hnn 7; have h8 := hnn 8
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- `polytopeJ` is compact in `Fin 9 → ℝ`. -/
theorem compact_polytopeJ : IsCompact polytopeJ := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 9 ↦ Set.Icc (0 : ℝ) (1 / 2)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun z hz i _ ↦ mem_Icc_of_mem_polytopeJ hz i
  have h1 : IsClosed {z : Fin 9 → ℝ | ∀ i : Fin 9, 0 ≤ z i} := by
    have heq : {z : Fin 9 → ℝ | ∀ i : Fin 9, 0 ≤ z i} =
        ⋂ i : Fin 9, {z : Fin 9 → ℝ | 0 ≤ z i} := by
      ext z; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {z : Fin 9 → ℝ | z 0 ≤ 1 / 2} :=
    isClosed_le (continuous_apply 0) continuous_const
  have h3 : IsClosed {z : Fin 9 → ℝ | z 1 + z 2 ≤ z 0} :=
    isClosed_le ((continuous_apply 1).add (continuous_apply 2)) (continuous_apply 0)
  have h4 : IsClosed {z : Fin 9 → ℝ | z 7 + z 8 ≤ z 0} :=
    isClosed_le ((continuous_apply 7).add (continuous_apply 8)) (continuous_apply 0)
  have h5 : IsClosed {z : Fin 9 → ℝ | z 3 + z 4 ≤ 1 / 2 - z 0} :=
    isClosed_le ((continuous_apply 3).add (continuous_apply 4))
      (continuous_const.sub (continuous_apply 0))
  have h6 : IsClosed {z : Fin 9 → ℝ | z 5 + z 6 ≤ 1 / 2 - z 0} :=
    isClosed_le ((continuous_apply 5).add (continuous_apply 6))
      (continuous_const.sub (continuous_apply 0))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- Rescaled configuration vector `z(k) = k / (2 * m)` in `Fin 9 → ℝ`. -/
noncomputable def scaledConfig (m : ℕ) (k : Fin 9 → ℕ) : Fin 9 → ℝ :=
  fun i ↦ (k i : ℝ) / (2 * (m : ℝ))

/-- Definitional unfolding of `scaledConfig`. -/
lemma scaledConfig_def (m : ℕ) (k : Fin 9 → ℕ) :
    scaledConfig m k = fun i ↦ (k i : ℝ) / (2 * (m : ℝ)) :=
  rfl

/-- For `m ≥ 1` and `IsFeasibleConfig m k`, `scaledConfig m k ∈ polytopeJ`. -/
theorem scaledConfig_mem_polytopeJ {m : ℕ} (hm : 1 ≤ m) {k : Fin 9 → ℕ}
    (hk : IsFeasibleConfig m k) : scaledConfig m k ∈ polytopeJ := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rcases hk with ⟨h0, h12, h78, h34, h56⟩
  have h0R : (k 0 : ℝ) ≤ m := by exact_mod_cast h0
  have h12R : (k 1 : ℝ) + (k 2 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast h12
  have h78R : (k 7 : ℝ) + (k 8 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast h78
  have h34R : (k 3 : ℝ) + (k 4 : ℝ) ≤ (m : ℝ) - (k 0 : ℝ) := by
    have : k 3 + k 4 + k 0 ≤ m := by omega
    have hR : (k 3 : ℝ) + (k 4 : ℝ) + (k 0 : ℝ) ≤ m := by exact_mod_cast this
    linarith
  have h56R : (k 5 : ℝ) + (k 6 : ℝ) ≤ (m : ℝ) - (k 0 : ℝ) := by
    have : k 5 + k 6 + k 0 ≤ m := by omega
    have hR : (k 5 : ℝ) + (k 6 : ℝ) + (k 0 : ℝ) ≤ m := by exact_mod_cast this
    linarith
  refine ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) hm_pos.le, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [scaledConfig]
  · rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [← add_div, div_le_div_iff₀ hm_pos hm_pos]
    nlinarith
  · rw [← add_div, div_le_div_iff₀ hm_pos hm_pos]
    nlinarith
  · have hsub : 1 / 2 - (k 0 : ℝ) / (2 * (m : ℝ)) = ((m : ℝ) - (k 0 : ℝ)) / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne']
    rw [← add_div, hsub, div_le_div_iff₀ hm_pos hm_pos]
    nlinarith
  · have hsub : 1 / 2 - (k 0 : ℝ) / (2 * (m : ℝ)) = ((m : ℝ) - (k 0 : ℝ)) / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne']
    rw [← add_div, hsub, div_le_div_iff₀ hm_pos hm_pos]
    nlinarith

/-- The linear functional $b(\mathbf{z}) = 2 z_{211} + 2 z_{200} + z_{111} - z_{110} - z_{101} +
z_{100} + 2 + z - 2 z_{210} - 2 z_{201}$. -/
def bLinear (z : Fin 9 → ℝ) : ℝ :=
  2 * z 1 + 2 * z 7 + z 2 - z 4 - z 6 + z 8 + 2 + z 0 - 2 * z 3 - 2 * z 5

/-- Definitional unfolding of `bLinear`. -/
lemma bLinear_def (z : Fin 9 → ℝ) :
    bLinear z = 2 * z 1 + 2 * z 7 + z 2 - z 4 - z 6 + z 8 + 2 + z 0 - 2 * z 3 - 2 * z 5 :=
  rfl

/-- On `polytopeJ`, `0 ≤ bLinear z` and `bLinear z ≤ 9 / 2`. -/
theorem bLinear_bounds_of_mem_polytopeJ {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ) :
    0 ≤ bLinear z ∧ bLinear z ≤ 9 / 2 := by
  rcases hz with ⟨hnn, h0, h12, h78, h34, h56⟩
  have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3; have h4 := hnn 4
  have h5 := hnn 5; have h6 := hnn 6; have h7 := hnn 7; have h8 := hnn 8
  dsimp only [bLinear]
  constructor <;> linarith

/-- The `12` continuous group weight functions `Fin 12 → ℝ` of `z : Fin 9 → ℝ`. -/
noncomputable def groupWeights (z : Fin 9 → ℝ) : Fin 12 → ℝ
  | 0 => z 1
  | 1 => z 2
  | 2 => z 0 - z 1 - z 2
  | 3 => z 7
  | 4 => z 8
  | 5 => z 0 - z 7 - z 8
  | 6 => z 3
  | 7 => z 4
  | 8 => 1 / 2 - z 0 - z 3 - z 4
  | 9 => z 5
  | 10 => z 6
  | 11 => 1 / 2 - z 0 - z 5 - z 6

private lemma sum_fin12 (f : Fin 12 → ℝ) :
    ∑ j : Fin 12, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  have hu : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by
    decide
  rw [hu]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

private lemma prod_fin12 (f : Fin 12 → ℝ) :
    ∏ j : Fin 12, f j =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 * f 11 := by
  have hu : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by
    decide
  rw [hu]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
  ring

/-- Componentwise evaluation of `groupWeights z` on each of the `12` group indices. -/
lemma groupWeights_apply (z : Fin 9 → ℝ) :
    groupWeights z 0 = z 1 ∧ groupWeights z 1 = z 2 ∧
    groupWeights z 2 = z 0 - z 1 - z 2 ∧ groupWeights z 3 = z 7 ∧
    groupWeights z 4 = z 8 ∧ groupWeights z 5 = z 0 - z 7 - z 8 ∧
    groupWeights z 6 = z 3 ∧ groupWeights z 7 = z 4 ∧
    groupWeights z 8 = 1 / 2 - z 0 - z 3 - z 4 ∧ groupWeights z 9 = z 5 ∧
    groupWeights z 10 = z 6 ∧ groupWeights z 11 = 1 / 2 - z 0 - z 5 - z 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every `groupWeights z j` is non-negative on `polytopeJ`, and their sum is `1`. -/
lemma groupWeights_nonneg_and_sum {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ) :
    (∀ j : Fin 12, 0 ≤ groupWeights z j) ∧ ∑ j : Fin 12, groupWeights z j = 1 := by
  rcases hz with ⟨hnn, h0, h12, h78, h34, h56⟩
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> dsimp only [groupWeights] <;> linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4,
      hnn 5, hnn 6, hnn 7, hnn 8]
  · rw [sum_fin12]
    dsimp only [groupWeights]
    ring

/-- The entropy function $h(x) = x \log x$ with $h(0) = 0$, defined via `-Real.negMulLog x`. -/
noncomputable def entH (x : ℝ) : ℝ :=
  -Real.negMulLog x

/-- Definitional unfolding of `entH`. -/
lemma entH_def (x : ℝ) : entH x = -Real.negMulLog x :=
  rfl

@[simp]
lemma entH_zero : entH 0 = 0 := by
  simp [entH]

lemma entH_eq_mul_log (x : ℝ) : entH x = x * Real.log x := by
  simp [entH, Real.negMulLog]

lemma continuous_entH : Continuous entH :=
  Real.continuous_negMulLog.neg

/-- The exponential rate function $f(\mathbf{z})$ on $\mathbb{R}^9$ (Section 2 of the paper). -/
noncomputable def exponentF (z : Fin 9 → ℝ) : ℝ :=
  entH (bLinear z) + entH (9 / 2 - bLinear z) +
    Real.log (9 * 4 * 7 * 3) - (9 / 2 : ℝ) * Real.log 9 -
    (z 1 + z 7 + z 3 + z 5) * Real.log 7 -
    (z 1 + z 7 + z 3 + z 5 + z 2 + z 8 + z 4 + z 6) * Real.log 3 +
    (z 2 + z 8 + z 4 + z 6) * Real.log 2 -
    ∑ j : Fin 12, entH (groupWeights z j)

/-- Definitional unfolding of `exponentF`. -/
lemma exponentF_def (z : Fin 9 → ℝ) :
    exponentF z =
      entH (bLinear z) + entH (9 / 2 - bLinear z) +
        Real.log (9 * 4 * 7 * 3) - (9 / 2 : ℝ) * Real.log 9 -
        (z 1 + z 7 + z 3 + z 5) * Real.log 7 -
        (z 1 + z 7 + z 3 + z 5 + z 2 + z 8 + z 4 + z 6) * Real.log 3 +
        (z 2 + z 8 + z 4 + z 6) * Real.log 2 -
        ∑ j : Fin 12, entH (groupWeights z j) :=
  rfl

/-- `exponentF` is continuous everywhere on `Fin 9 → ℝ`. -/
theorem continuous_exponentF : Continuous exponentF := by
  have hb : Continuous bLinear := by
    unfold bLinear
    fun_prop
  have hw : ∀ j : Fin 12, Continuous fun z : Fin 9 → ℝ ↦ groupWeights z j := by
    intro j
    fin_cases j <;> dsimp only [groupWeights] <;> fun_prop
  have hent := continuous_entH
  unfold exponentF
  fun_prop

/-- The polynomial prefactor $g_0(\mathbf{z}) = n^{9/2} g(\mathbf{z})$ at interior points of $J$. -/
noncomputable def prefactorG0 (z : Fin 9 → ℝ) : ℝ :=
  Real.sqrt (bLinear z * (9 - 2 * bLinear z)) /
    (Real.sqrt (2048 * Real.pi ^ 9) * ∏ j : Fin 12, Real.sqrt (groupWeights z j))

/-- Definitional unfolding of `prefactorG0`. -/
lemma prefactorG0_def (z : Fin 9 → ℝ) :
    prefactorG0 z =
      Real.sqrt (bLinear z * (9 - 2 * bLinear z)) /
        (Real.sqrt (2048 * Real.pi ^ 9) * ∏ j : Fin 12, Real.sqrt (groupWeights z j)) :=
  rfl

/-! ### 2. Interior Critical Point $\hat{\mathbf{z}}$ and Symmetry -/

/-- The unique interior critical point $\hat{\mathbf{z}} = (1/4, 1/144, 7/72, 1/144, 7/72,
1/144, 7/72, 1/144, 7/72)$. -/
noncomputable def zHat : Fin 9 → ℝ
  | 0 => 1 / 4
  | 1 => 1 / 144
  | 2 => 7 / 72
  | 3 => 1 / 144
  | 4 => 7 / 72
  | 5 => 1 / 144
  | 6 => 7 / 72
  | 7 => 1 / 144
  | 8 => 7 / 72

/-- Coordinate values of `zHat`. -/
lemma zHat_apply :
    zHat 0 = 1 / 4 ∧ zHat 1 = 1 / 144 ∧ zHat 2 = 7 / 72 ∧
    zHat 3 = 1 / 144 ∧ zHat 4 = 7 / 72 ∧ zHat 5 = 1 / 144 ∧
    zHat 6 = 7 / 72 ∧ zHat 7 = 1 / 144 ∧ zHat 8 = 7 / 72 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `zHat` lies strictly in the interior of `polytopeJ`. -/
theorem zHat_mem_polytopeJ : zHat ∈ polytopeJ := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try fin_cases i) <;> dsimp only [zHat] <;> norm_num

/-- At `zHat`, `bLinear zHat = 9 / 4`. -/
@[simp]
theorem bLinear_zHat : bLinear zHat = 9 / 4 := by
  dsimp only [bLinear, zHat]
  norm_num

/-- Exact value `exponentF zHat = Real.log (81 / 8)`. -/
theorem exponentF_zHat : exponentF zHat = Real.log (81 / 8) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog48 : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
    rw [show (48 : ℝ) = 16 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog72 : Real.log 72 = 3 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (72 : ℝ) = 8 * 9 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, hlog9]
    norm_num
  have hlog144 : Real.log 144 = 4 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (144 : ℝ) = 16 * 9 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, hlog9]
    norm_num
  have hlog756 : Real.log 756 = 2 * Real.log 2 + 3 * Real.log 3 + Real.log 7 := by
    rw [show (756 : ℝ) = 4 * 27 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      hlog4, show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog81_8 : Real.log (81 / 8) = 4 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (81 : ℝ) = 3 ^ 4 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]
    norm_num
  simp only [exponentF, sum_fin12, entH_eq_mul_log, bLinear_zHat, groupWeights, zHat]
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num),
    hlog4, hlog9, hlog48, hlog72, hlog144, hlog756, hlog81_8]
  ring

/-- Exact value `prefactorG0 zHat`. -/
theorem prefactorG0_zHat :
    prefactorG0 zHat =
      (81 / 7 : ℝ) * Real.sqrt ((2 ^ 39 * 3 ^ 16 / 7 ^ 6) / (2 * Real.pi) ^ 9) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb_val : bLinear zHat * (9 - 2 * bLinear zHat) = 81 / 8 := by
    rw [bLinear_zHat]; norm_num
  have hw_val : ∏ j : Fin 12, Real.sqrt (groupWeights zHat j) =
      (Real.sqrt (1 / 144) * Real.sqrt (7 / 72) * Real.sqrt (7 / 48)) ^ 4 := by
    rw [prod_fin12]
    simp only [groupWeights, zHat]
    norm_num
    ring
  rw [prefactorG0, hb_val, hw_val]
  have hsq1 : Real.sqrt (81 / 8 : ℝ) = 9 / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_div (by norm_num), show (81 : ℝ) = 9 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), show (8 : ℝ) = 4 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq2048 : Real.sqrt (2048 * Real.pi ^ 9) = 32 * Real.sqrt 2 * Real.sqrt (Real.pi ^ 9) := by
    rw [Real.sqrt_mul (by norm_num), show (2048 : ℝ) = 1024 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), show (1024 : ℝ) = 32 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq144 : Real.sqrt (1 / 144 : ℝ) = 1 / 12 := by
    rw [one_div, Real.sqrt_inv, show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsq72 : Real.sqrt (7 / 72 : ℝ) = Real.sqrt 7 / (6 * Real.sqrt 2) := by
    rw [Real.sqrt_div (by norm_num), show (72 : ℝ) = 36 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq48 : Real.sqrt (7 / 48 : ℝ) = Real.sqrt 7 / (4 * Real.sqrt 3) := by
    rw [Real.sqrt_div (by norm_num), show (48 : ℝ) = 16 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqDet : Real.sqrt ((2 ^ 39 * 3 ^ 16 / 7 ^ 6) / (2 * Real.pi) ^ 9) =
      (2 ^ 15 * 3 ^ 8 / 7 ^ 3) / Real.sqrt (Real.pi ^ 9) := by
    have hsimp : (2 ^ 39 * 3 ^ 16 / 7 ^ 6 : ℝ) / (2 * Real.pi) ^ 9 =
        (2 ^ 15 * 3 ^ 8 / 7 ^ 3 : ℝ) ^ 2 / Real.pi ^ 9 := by
      rw [mul_pow]
      field_simp [hpi.ne']
    rw [hsimp, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsq1, hsq2048, hsq144, hsq72, hsq48, hsqDet]
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq7_ne : Real.sqrt 7 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqpi_ne : Real.sqrt (Real.pi ^ 9) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hsq2_ne, hsq3_ne, hsq7_ne, hsqpi_ne]
  have hsq3_4 : Real.sqrt 3 ^ 4 = 3 ^ 2 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [hsq3]
  have hsq7_8 : Real.sqrt 7 ^ 8 = 7 ^ 4 := by
    calc Real.sqrt 7 ^ 8 = (Real.sqrt 7 ^ 2) ^ 4 := by ring
      _ = 7 ^ 4 := by rw [hsq7]
  rw [hsq2, hsq3_4, hsq7_8]
  norm_num

/-- Involution on `Fin 9 → ℝ` swapping `z 0 ↔ 1 / 2 - z 0` and `(z 1, z 2, z 7, z 8) ↔
(z 3, z 4, z 5, z 6)`. -/
noncomputable def reflectZ (z : Fin 9 → ℝ) : Fin 9 → ℝ
  | 0 => 1 / 2 - z 0
  | 1 => z 3
  | 2 => z 4
  | 3 => z 1
  | 4 => z 2
  | 5 => z 7
  | 6 => z 8
  | 7 => z 5
  | 8 => z 6

/-- Coordinate evaluation of `reflectZ z`. -/
lemma reflectZ_apply (z : Fin 9 → ℝ) :
    reflectZ z 0 = 1 / 2 - z 0 ∧ reflectZ z 1 = z 3 ∧ reflectZ z 2 = z 4 ∧
    reflectZ z 3 = z 1 ∧ reflectZ z 4 = z 2 ∧ reflectZ z 5 = z 7 ∧
    reflectZ z 6 = z 8 ∧ reflectZ z 7 = z 5 ∧ reflectZ z 8 = z 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma reflectZ_mem_polytopeJ {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ) : reflectZ z ∈ polytopeJ := by
  rcases hz with ⟨hnn, h0, h12, h78, h34, h56⟩
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> dsimp only [reflectZ] <;> linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4,
      hnn 5, hnn 6, hnn 7, hnn 8]
  · dsimp only [reflectZ]; linarith [hnn 0]
  · dsimp only [reflectZ]; exact h34
  · dsimp only [reflectZ]; exact h56
  · dsimp only [reflectZ]; linarith
  · dsimp only [reflectZ]; linarith

lemma bLinear_reflectZ (z : Fin 9 → ℝ) : bLinear (reflectZ z) = 9 / 2 - bLinear z := by
  dsimp only [bLinear, reflectZ]
  ring

/-- `exponentF` is invariant under `reflectZ`. -/
theorem exponentF_reflectZ (z : Fin 9 → ℝ) : exponentF (reflectZ z) = exponentF z := by
  have hb := bLinear_reflectZ z
  have hw : ∑ j : Fin 12, entH (groupWeights (reflectZ z) j) =
      ∑ j : Fin 12, entH (groupWeights z j) := by
    simp only [sum_fin12, groupWeights, reflectZ]
    have h1 : 1 / 2 - (1 / 2 - z 0) - z 1 - z 2 = z 0 - z 1 - z 2 := by ring
    have h2 : 1 / 2 - (1 / 2 - z 0) - z 7 - z 8 = z 0 - z 7 - z 8 := by ring
    rw [h1, h2]
    ring
  simp only [exponentF, hb, hw, reflectZ]
  ring

/-! ### 3. Boundary Exclusion and Uniqueness of Global Maximum on $J$ -/

/-- 1D entropy boundary repulsion: if `w t = c * t` with `c > 0` and `|R t - R 0| ≤ M * t` on
`(0, δ]`, then `R 0 - entH (w 0) < R t - entH (w t)` for sufficiently small `t ∈ (0, δ]`. -/
lemma exists_pos_lt_of_entH_repulsion {R w : ℝ → ℝ} {c M δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hw : ∀ t, w t = c * t)
    (hR : ∀ t ∈ Set.Ioc 0 δ, |R t - R 0| ≤ M * t) :
    ∃ t ∈ Set.Ioc 0 δ, R 0 - entH (w 0) < R t - entH (w t) := by
  let t₀ := min δ (Real.exp (-((|M| + 1) / c + 1)) / c)
  have ht₀_pos : 0 < t₀ := lt_min hδ (by positivity)
  have ht₀_le : t₀ ≤ δ := min_le_left _ _
  refine ⟨t₀, ⟨ht₀_pos, ht₀_le⟩, ?_⟩
  have hw0 : entH (w 0) = 0 := by simp [hw]
  have hwt : entH (w t₀) = c * t₀ * Real.log (c * t₀) := by
    rw [entH_eq_mul_log, hw]
  have hlog_lt : Real.log (c * t₀) ≤ -((|M| + 1) / c + 1) := by
    have hct_le : c * t₀ ≤ Real.exp (-((|M| + 1) / c + 1)) := by
      have h1 : t₀ ≤ Real.exp (-((|M| + 1) / c + 1)) / c := min_le_right _ _
      rw [mul_comm]
      exact (le_div_iff₀ hc).mp h1
    calc Real.log (c * t₀) ≤ Real.log (Real.exp (-((|M| + 1) / c + 1))) :=
          Real.log_le_log (by positivity) hct_le
      _ = -((|M| + 1) / c + 1) := Real.log_exp _
  have hR_bound := hR t₀ ⟨ht₀_pos, ht₀_le⟩
  have hR_low : R 0 - |M| * t₀ ≤ R t₀ := by
    have h1 := (abs_sub_le_iff.mp hR_bound).2
    have h2 : M * t₀ ≤ |M| * t₀ := mul_le_mul_of_nonneg_right (le_abs_self M) ht₀_pos.le
    linarith
  have hent_neg : c * t₀ * Real.log (c * t₀) ≤ -((|M| + 1) * t₀) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_lt (mul_nonneg hc.le ht₀_pos.le)
    have h2 : c * t₀ * -((|M| + 1) / c + 1) = -((|M| + 1) * t₀) - c * t₀ := by
      field_simp [hc.ne']
      ring
    linarith [mul_pos hc ht₀_pos]
  rw [hw0, hwt]
  linarith

lemma abs_entH_sub_le_of_pos {a b x y : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) :
    |entH x - entH y| ≤ (|Real.log a| + |Real.log b| + 1) * |x - y| := by
  have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
  have hdiff : ∀ u ∈ Set.Icc a b, HasDerivAt entH (Real.log u + 1) u := by
    intro u hu
    have hu_pos : 0 < u := ha.trans_le hu.1
    have h1 := (Real.hasDerivAt_negMulLog hu_pos.ne').neg
    convert h1 using 1
    · ext w; simp [entH]
    · ring
  have hbound : ∀ u ∈ Set.Icc a b, ‖Real.log u + 1‖ ≤ |Real.log a| + |Real.log b| + 1 := by
    intro u hu
    rw [Real.norm_eq_abs]
    have hlog1 : Real.log a ≤ Real.log u := Real.log_le_log ha hu.1
    have hlog2 : Real.log u ≤ Real.log b := Real.log_le_log (ha.trans_le hu.1) hu.2
    have habs_log : |Real.log u| ≤ |Real.log a| + |Real.log b| := by
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le (Real.log a), le_abs_self (Real.log b),
          abs_nonneg (Real.log a), abs_nonneg (Real.log b)]
    linarith [abs_add_le (Real.log u) 1, show |(1 : ℝ)| = 1 by norm_num]
  exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hdiff u hu).hasDerivWithinAt) hbound hy hx

/-- General affine-ray boundary repulsion lemma for `exponentF` on `polytopeJ`. -/
private lemma not_isMaxOn_of_affine_ray {z v : Fin 9 → ℝ} {δ c : ℝ} {j₀ : Fin 12}
    (hδ : 0 < δ) (hc : 0 < c)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) δ, z + t • v ∈ polytopeJ)
    (hb_bounds : ∃ a b', 0 < a ∧ b' < 9 / 2 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) δ, bLinear (z + t • v) ∈ Set.Icc a b')
    (hw0 : ∀ t : ℝ, groupWeights (z + t • v) j₀ = c * t)
    (hw_other : ∀ j : Fin 12, j ≠ j₀ →
      (∀ t : ℝ, groupWeights (z + t • v) j = 0) ∨
      (∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, a ≤ groupWeights (z + t • v) j)) :
    ¬ IsMaxOn exponentF polytopeJ z := by
  intro hmax
  obtain ⟨ab, bb, hab_pos, hbb_lt, hab_mem⟩ := hb_bounds
  have hb'_pos : 0 < 9 / 2 - bb := by linarith
  have hw_step : ∀ (j : Fin 12) (t : ℝ),
      groupWeights (z + t • v) j - groupWeights z j =
        t * (groupWeights (z + 1 • v) j - groupWeights z j) := by
    intro j t
    fin_cases j <;> simp only [groupWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hb_step : ∀ t : ℝ,
      bLinear (z + t • v) - bLinear z = t * (bLinear (z + 1 • v) - bLinear z) := by
    intro t
    simp only [bLinear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw_lip : ∀ j : Fin 12, ∃ M_j : ℝ, 0 ≤ M_j ∧
      (j ≠ j₀ → ∀ t ∈ Set.Ioc (0 : ℝ) δ,
        |entH (groupWeights (z + t • v) j) - entH (groupWeights z j)| ≤ M_j * t) := by
    intro j
    by_cases hj : j = j₀
    · exact ⟨0, le_refl 0, fun hne ↦ absurd hj hne⟩
    · rcases hw_other j hj with h0 | ⟨aj, haj_pos, haj_le⟩
      · have hz0 : groupWeights z j = 0 := by simpa using h0 0
        refine ⟨0, le_refl 0, fun _ t _ ↦ ?_⟩
        simp [h0, hz0]
      · let Lj := |Real.log aj| + |Real.log 1| + 1
        let Dj := |groupWeights (z + 1 • v) j - groupWeights z j|
        refine ⟨Lj * Dj, by positivity, fun _ t ht ↦ ?_⟩
        have ht_icc : t ∈ Set.Icc (0 : ℝ) δ := ⟨ht.1.le, ht.2⟩
        have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) δ := ⟨le_refl 0, hδ.le⟩
        have h_le1 : ∀ s ∈ Set.Icc (0 : ℝ) δ, groupWeights (z + s • v) j ≤ 1 := by
          intro s hs
          have hsum := (groupWeights_nonneg_and_sum (hmem s hs)).2
          have hnn := (groupWeights_nonneg_and_sum (hmem s hs)).1
          have hle_sum : groupWeights (z + s • v) j ≤ ∑ i : Fin 12, groupWeights (z + s • v) i :=
            Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)
          linarith
        have hsub := abs_entH_sub_le_of_pos haj_pos
          ⟨haj_le t ht_icc, h_le1 t ht_icc⟩ ⟨haj_le 0 h0_icc, h_le1 0 h0_icc⟩
        simp only [zero_smul, add_zero] at hsub
        rw [hw_step j t, abs_mul, abs_of_pos ht.1] at hsub
        calc |entH (groupWeights (z + t • v) j) - entH (groupWeights z j)|
            ≤ Lj * (t * Dj) := hsub
          _ = Lj * Dj * t := by ring
  choose M_j _ hM_j using hw_lip
  let Lb := |Real.log ab| + |Real.log bb| + 1
  let Lb' := |Real.log (9 / 2 - bb)| + |Real.log (9 / 2)| + 1
  let Db := |bLinear (z + 1 • v) - bLinear z|
  let Dlin := |-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
      (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
      (v 2 + v 8 + v 4 + v 6) * Real.log 2|
  let M := (Lb + Lb') * Db + Dlin + ∑ j ∈ Finset.univ.erase j₀, M_j j
  let R (t : ℝ) : ℝ := exponentF (z + t • v) + entH (groupWeights (z + t • v) j₀)
  have hR_lip : ∀ t ∈ Set.Ioc (0 : ℝ) δ, |R t - R 0| ≤ M * t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) δ := ⟨ht.1.le, ht.2⟩
    have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) δ := ⟨le_refl 0, hδ.le⟩
    have hb_t := bLinear_bounds_of_mem_polytopeJ (hmem t ht_icc)
    have hb_0 := bLinear_bounds_of_mem_polytopeJ (hmem 0 h0_icc)
    have h1 := abs_entH_sub_le_of_pos hab_pos (hab_mem t ht_icc) (hab_mem 0 h0_icc)
    simp only [zero_smul, add_zero] at h1
    have hx2 : 9 / 2 - bLinear (z + t • v) ∈ Set.Icc (9 / 2 - bb) (9 / 2) :=
      ⟨by linarith [(hab_mem t ht_icc).2], by linarith [hb_t.1]⟩
    have hy2 : 9 / 2 - bLinear z ∈ Set.Icc (9 / 2 - bb) (9 / 2) := by
      have h0b := (hab_mem 0 h0_icc).2
      have h0a := hb_0.1
      simp only [zero_smul, add_zero] at h0b h0a
      exact ⟨by linarith, by linarith⟩
    have h2 := abs_entH_sub_le_of_pos hb'_pos hx2 hy2
    rw [hb_step t, abs_mul, abs_of_pos ht.1] at h1
    have hb_sub : |(9 / 2 - bLinear (z + t • v)) - (9 / 2 - bLinear z)| = t * Db := by
      rw [show (9 / 2 - bLinear (z + t • v)) - (9 / 2 - bLinear z) =
        -(bLinear (z + t • v) - bLinear z) by ring, abs_neg, hb_step t, abs_mul, abs_of_pos ht.1]
    rw [hb_sub] at h2
    have hsum_er :
        (∑ j : Fin 12, entH (groupWeights (z + t • v) j)) - entH (groupWeights (z + t • v) j₀) =
        ∑ j ∈ Finset.univ.erase j₀, entH (groupWeights (z + t • v) j) :=
      (Finset.sum_erase_eq_sub (Finset.mem_univ j₀)).symm
    have hsum_er0 :
        (∑ j : Fin 12, entH (groupWeights z j)) - entH (groupWeights z j₀) =
        ∑ j ∈ Finset.univ.erase j₀, entH (groupWeights z j) :=
      (Finset.sum_erase_eq_sub (Finset.mem_univ j₀)).symm
    have hR_eq : R t - R 0 =
        (entH (bLinear (z + t • v)) - entH (bLinear z)) +
        (entH (9 / 2 - bLinear (z + t • v)) - entH (9 / 2 - bLinear z)) +
        t * (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
          (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
          (v 2 + v 8 + v 4 + v 6) * Real.log 2) -
        ∑ j ∈ Finset.univ.erase j₀,
          (entH (groupWeights (z + t • v) j) - entH (groupWeights z j)) := by
      simp only [R, exponentF, zero_smul, add_zero,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
      linarith [hsum_er, hsum_er0]
    rw [hR_eq]
    have htri := abs_sub_le
      ((entH (bLinear (z + t • v)) - entH (bLinear z)) +
        (entH (9 / 2 - bLinear (z + t • v)) - entH (9 / 2 - bLinear z)) +
        t * (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
          (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
          (v 2 + v 8 + v 4 + v 6) * Real.log 2))
      0
      (∑ j ∈ Finset.univ.erase j₀,
        (entH (groupWeights (z + t • v) j) - entH (groupWeights z j)))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    have htri2 := abs_add_le
      ((entH (bLinear (z + t • v)) - entH (bLinear z)) +
        (entH (9 / 2 - bLinear (z + t • v)) - entH (9 / 2 - bLinear z)))
      (t * (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
        (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
        (v 2 + v 8 + v 4 + v 6) * Real.log 2))
    have htri3 := abs_add_le
      (entH (bLinear (z + t • v)) - entH (bLinear z))
      (entH (9 / 2 - bLinear (z + t • v)) - entH (9 / 2 - bLinear z))
    have hsum_bd : |∑ j ∈ Finset.univ.erase j₀,
        (entH (groupWeights (z + t • v) j) - entH (groupWeights z j))| ≤
        (∑ j ∈ Finset.univ.erase j₀, M_j j) * t := by
      calc |∑ j ∈ Finset.univ.erase j₀,
              (entH (groupWeights (z + t • v) j) - entH (groupWeights z j))|
          ≤ ∑ j ∈ Finset.univ.erase j₀,
              |entH (groupWeights (z + t • v) j) - entH (groupWeights z j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.erase j₀, M_j j * t :=
            Finset.sum_le_sum fun j hj ↦ hM_j j (Finset.ne_of_mem_erase hj) t ht
        _ = (∑ j ∈ Finset.univ.erase j₀, M_j j) * t := (Finset.sum_mul _ _ _).symm
    have hlin_abs : |t * (-(v 1 + v 7 + v 3 + v 5) * Real.log 7 -
        (v 1 + v 7 + v 3 + v 5 + v 2 + v 8 + v 4 + v 6) * Real.log 3 +
        (v 2 + v 8 + v 4 + v 6) * Real.log 2)| = Dlin * t := by
      rw [abs_mul, abs_of_pos ht.1, mul_comm]
    dsimp only [Db] at h2
    dsimp only [M, Lb, Lb', Db]
    linarith
  obtain ⟨t, ht, hlt⟩ := exists_pos_lt_of_entH_repulsion hc hδ hw0 hR_lip
  have hmem_t : z + t • v ∈ polytopeJ := hmem t ⟨ht.1.le, ht.2⟩
  have hle_max : exponentF (z + t • v) ≤ exponentF z := hmax hmem_t
  simp only [R, zero_smul, add_zero, add_sub_cancel_right] at hlt
  linarith

/-- Perturbation helper for a triple `(z i₁, z i₂, S - z i₁ - z i₂)` with `S > 0`. -/
lemma exists_pair_perturbation {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ)
    {i₁ i₂ : Fin 9} (hi1 : i₁ ≠ 0) (hi2 : i₂ ≠ 0) (hne : i₁ ≠ i₂)
    {S : ℝ} (hS_pos : 0 < S)
    (hsum_eq : (S = z 0 ∧ (i₁ = 1 ∧ i₂ = 2 ∨ i₁ = 7 ∧ i₂ = 8)) ∨
      (S = 1 / 2 - z 0 ∧ (i₁ = 3 ∧ i₂ = 4 ∨ i₁ = 5 ∧ i₂ = 6)))
    (hzero : z i₁ = 0 ∨ z i₂ = 0 ∨ S - z i₁ - z i₂ = 0) :
    ∃ (v : Fin 9 → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) δ, z + t • v ∈ polytopeJ) ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → v i = 0) ∧
      ((z i₁ = 0 ∧ v i₁ = 1 ∧ (v i₂ = 0 ∨ v i₂ = -1)) ∨
       (z i₂ = 0 ∧ v i₂ = 1 ∧ (v i₁ = 0 ∨ v i₁ = -1)) ∨
       (S - z i₁ - z i₂ = 0 ∧ ((v i₁ = -1 ∧ v i₂ = 0) ∨ (v i₁ = 0 ∧ v i₂ = -1)))) := by
  have hnn := hz.1
  have h1 := hnn i₁
  have h2 := hnn i₂
  have hrem : 0 ≤ S - z i₁ - z i₂ := by
    rcases hz with ⟨_, _, h12, h78, h34, h56⟩
    rcases hsum_eq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      linarith
  have hmem_of_bounds : ∀ (v : Fin 9 → ℝ) (δ : ℝ), 0 < δ →
      (∀ i, i ≠ i₁ → i ≠ i₂ → v i = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) δ, 0 ≤ z i₁ + t * v i₁) →
      (∀ t ∈ Set.Icc (0 : ℝ) δ, 0 ≤ z i₂ + t * v i₂) →
      (∀ t ∈ Set.Icc (0 : ℝ) δ, (z i₁ + t * v i₁) + (z i₂ + t * v i₂) ≤ S) →
      ∀ t ∈ Set.Icc (0 : ℝ) δ, z + t • v ∈ polytopeJ := by
    intro v δ _ hv0 hb1 hb2 hbs t ht
    rcases hz with ⟨hnn', h0', h12', h78', h34', h56'⟩
    have hv_other : ∀ i, i ≠ i₁ → i ≠ i₂ → (z + t • v) i = z i := by
      intro i hi1' hi2'
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0 i hi1' hi2']
    have hv0_eq : (z + t • v) 0 = z 0 := hv_other 0 hi1.symm hi2.symm
    refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hi_a : i = i₁
      · subst hi_a; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hb1 t ht
      · by_cases hi_b : i = i₂
        · subst hi_b; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hb2 t ht
        · rw [hv_other i hi_a hi_b]; exact hnn' i
    · rw [hv0_eq]; exact h0'
    · rcases hsum_eq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hv0_eq]; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hbs t ht
      · rw [hv0_eq, hv_other 1 (by decide) (by decide), hv_other 2 (by decide) (by decide)]
        exact h12'
      · rw [hv0_eq, hv_other 1 (by decide) (by decide), hv_other 2 (by decide) (by decide)]
        exact h12'
      · rw [hv0_eq, hv_other 1 (by decide) (by decide), hv_other 2 (by decide) (by decide)]
        exact h12'
    · rcases hsum_eq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hv0_eq, hv_other 7 (by decide) (by decide), hv_other 8 (by decide) (by decide)]
        exact h78'
      · rw [hv0_eq]; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hbs t ht
      · rw [hv0_eq, hv_other 7 (by decide) (by decide), hv_other 8 (by decide) (by decide)]
        exact h78'
      · rw [hv0_eq, hv_other 7 (by decide) (by decide), hv_other 8 (by decide) (by decide)]
        exact h78'
    · rcases hsum_eq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hv0_eq, hv_other 3 (by decide) (by decide), hv_other 4 (by decide) (by decide)]
        exact h34'
      · rw [hv0_eq, hv_other 3 (by decide) (by decide), hv_other 4 (by decide) (by decide)]
        exact h34'
      · rw [hv0_eq]; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hbs t ht
      · rw [hv0_eq, hv_other 3 (by decide) (by decide), hv_other 4 (by decide) (by decide)]
        exact h34'
    · rcases hsum_eq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hv0_eq, hv_other 5 (by decide) (by decide), hv_other 6 (by decide) (by decide)]
        exact h56'
      · rw [hv0_eq, hv_other 5 (by decide) (by decide), hv_other 6 (by decide) (by decide)]
        exact h56'
      · rw [hv0_eq, hv_other 5 (by decide) (by decide), hv_other 6 (by decide) (by decide)]
        exact h56'
      · rw [hv0_eq]; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hbs t ht
  rcases hzero with hz1 | hz2 | hz3
  · by_cases h2pos : 0 < z i₂
    · let v : Fin 9 → ℝ := fun i ↦ if i = i₁ then 1 else if i = i₂ then -1 else 0
      refine ⟨v, z i₂ / 2, by linarith, ?_, ?_,
        Or.inl ⟨hz1, by simp [v], Or.inr (by simp [v, hne.symm])⟩⟩
      · refine hmem_of_bounds v (z i₂ / 2) (by linarith) ?_ ?_ ?_ ?_
        · intro i ha hb; simp [v, ha, hb]
        · intro t ht; simp [v, hz1]; linarith [ht.1]
        · intro t ht; simp [v, hne.symm]; linarith [ht.2]
        · intro t ht; simp [v, hne.symm, hz1]; linarith
      · intro i ha hb; simp [v, ha, hb]
    · have h2eq : z i₂ = 0 := le_antisymm (not_lt.mp h2pos) h2
      let v : Fin 9 → ℝ := fun i ↦ if i = i₁ then 1 else 0
      refine ⟨v, S / 2, by linarith, ?_, ?_,
        Or.inl ⟨hz1, by simp [v], Or.inl (by simp [v, hne.symm])⟩⟩
      · refine hmem_of_bounds v (S / 2) (by linarith) ?_ ?_ ?_ ?_
        · intro i ha _; simp [v, ha]
        · intro t ht; simp [v, hz1]; linarith [ht.1]
        · intro t _; simp [v, hne.symm, h2eq]
        · intro t ht; simp [v, hne.symm, hz1, h2eq]; linarith [ht.2]
      · intro i ha _; simp [v, ha]
  · by_cases h1pos : 0 < z i₁
    · let v : Fin 9 → ℝ := fun i ↦ if i = i₂ then 1 else if i = i₁ then -1 else 0
      refine ⟨v, z i₁ / 2, by linarith, ?_, ?_,
        Or.inr (Or.inl ⟨hz2, by simp [v], Or.inr (by simp [v, hne])⟩)⟩
      · refine hmem_of_bounds v (z i₁ / 2) (by linarith) ?_ ?_ ?_ ?_
        · intro i ha hb; simp [v, ha, hb]
        · intro t ht; simp [v, hne]; linarith [ht.2]
        · intro t ht; simp [v, hz2]; linarith [ht.1]
        · intro t ht; simp [v, hne, hz2]; linarith
      · intro i ha hb; simp [v, ha, hb]
    · have h1eq : z i₁ = 0 := le_antisymm (not_lt.mp h1pos) h1
      let v : Fin 9 → ℝ := fun i ↦ if i = i₂ then 1 else 0
      refine ⟨v, S / 2, by linarith, ?_, ?_,
        Or.inr (Or.inl ⟨hz2, by simp [v], Or.inl (by simp [v, hne])⟩)⟩
      · refine hmem_of_bounds v (S / 2) (by linarith) ?_ ?_ ?_ ?_
        · intro i _ hb; simp [v, hb]
        · intro t _; simp [v, hne, h1eq]
        · intro t ht; simp [v, hz2]; linarith [ht.1]
        · intro t ht; simp [v, hne, h1eq, hz2]; linarith [ht.2]
      · intro i _ hb; simp [v, hb]
  · by_cases h1pos : 0 < z i₁
    · let v : Fin 9 → ℝ := fun i ↦ if i = i₁ then -1 else 0
      refine ⟨v, z i₁ / 2, by linarith, ?_, ?_,
        Or.inr (Or.inr ⟨hz3, Or.inl ⟨by simp [v], by simp [v, hne.symm]⟩⟩)⟩
      · refine hmem_of_bounds v (z i₁ / 2) (by linarith) ?_ ?_ ?_ ?_
        · intro i ha _; simp [v, ha]
        · intro t ht; simp [v]; linarith [ht.2]
        · intro t _; simp [v, hne.symm, h2]
        · intro t ht; simp [v, hne.symm]; linarith [ht.1]
      · intro i ha _; simp [v, ha]
    · have h1eq : z i₁ = 0 := le_antisymm (not_lt.mp h1pos) h1
      have h2pos : 0 < z i₂ := by linarith
      let v : Fin 9 → ℝ := fun i ↦ if i = i₂ then -1 else 0
      refine ⟨v, z i₂ / 2, by linarith, ?_, ?_,
        Or.inr (Or.inr ⟨hz3, Or.inr ⟨by simp [v, hne], by simp [v]⟩⟩)⟩
      · refine hmem_of_bounds v (z i₂ / 2) (by linarith) ?_ ?_ ?_ ?_
        · intro i _ hb; simp [v, hb]
        · intro t _; simp [v, hne, h1eq]
        · intro t ht; simp [v]; linarith [ht.2]
        · intro t ht; simp [v, hne, h1eq]; linarith [ht.1]
      · intro i _ hb; simp [v, hb]

/-- Any point `z ∈ polytopeJ` with `0 < z 0 < 1 / 2` and at least one zero group weight cannot
be a global maximizer of `exponentF` on `polytopeJ`. -/
lemma not_isMaxOn_of_interior_z0_zero_weight {z : Fin 9 → ℝ} (hz : z ∈ polytopeJ)
    (hz0_pos : 0 < z 0) (hz0_lt : z 0 < 1 / 2)
    (hzero : ∃ j : Fin 12, groupWeights z j = 0) :
    ¬ IsMaxOn exponentF polytopeJ z := by
  have hb_pos_z : 0 < bLinear z := by
    rcases hz with ⟨hnn, _, _, _, h34, h56⟩
    dsimp only [bLinear]
    linarith [hnn 1, hnn 2, hnn 4, hnn 6, hnn 7, hnn 8]
  have hb_lt_z : bLinear z < 9 / 2 := by
    rcases hz with ⟨hnn, _, h12, h78, _, _⟩
    dsimp only [bLinear]
    linarith [hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7, hnn 8]
  have htriple (i₁ i₂ : Fin 9) (ja jb jc : Fin 12) (hja_ne_jb : ja ≠ jb)
      (hja_ne_jc : ja ≠ jc) (hjb_ne_jc : jb ≠ jc)
      (hi1 : i₁ ≠ 0) (hi2 : i₂ ≠ 0) (hne : i₁ ≠ i₂)
      (S : ℝ) (hS_pos : 0 < S)
      (hsum_eq : (S = z 0 ∧ (i₁ = 1 ∧ i₂ = 2 ∨ i₁ = 7 ∧ i₂ = 8)) ∨
        (S = 1 / 2 - z 0 ∧ (i₁ = 3 ∧ i₂ = 4 ∨ i₁ = 5 ∧ i₂ = 6)))
      (hja : ∀ y : Fin 9 → ℝ, y 0 = z 0 → groupWeights y ja = y i₁)
      (hjb : ∀ y : Fin 9 → ℝ, y 0 = z 0 → groupWeights y jb = y i₂)
      (hjc : ∀ y : Fin 9 → ℝ, y 0 = z 0 → groupWeights y jc = S - y i₁ - y i₂)
      (hother_indep : ∀ j : Fin 12, j ≠ ja → j ≠ jb → j ≠ jc →
        ∀ y v : Fin 9 → ℝ, (∀ i, i ≠ i₁ → i ≠ i₂ → v i = 0) →
          groupWeights (y + v) j = groupWeights y j)
      (htrip_zero : groupWeights z ja = 0 ∨ groupWeights z jb = 0 ∨ groupWeights z jc = 0) :
      ¬ IsMaxOn exponentF polytopeJ z := by
    rw [hja z rfl, hjb z rfl, hjc z rfl] at htrip_zero
    obtain ⟨v, δ, hδ, hmem, hv0, hcases⟩ :=
      exists_pair_perturbation hz hi1 hi2 hne hS_pos hsum_eq htrip_zero
    have hy0 : ∀ t : ℝ, (z + t • v) 0 = z 0 := fun t ↦ by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0 0 hi1.symm hi2.symm]
    let bstep := |bLinear (z + 1 • v) - bLinear z|
    let bgap := 9 / 2 - bLinear z
    let δ' := min δ (min (bLinear z / (2 * (bstep + 1))) (bgap / (2 * (bstep + 1))))
    have hδ' : 0 < δ' := lt_min hδ (lt_min (by positivity) (by positivity))
    have hmem' : ∀ t ∈ Set.Icc (0 : ℝ) δ', z + t • v ∈ polytopeJ :=
      fun t ht ↦ hmem t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    let δ'' := δ' / 2
    have hδ'' : 0 < δ'' := by positivity
    have hδ''_le : δ'' ≤ δ' := half_le_self hδ'.le
    have hmem'' : ∀ t ∈ Set.Icc (0 : ℝ) δ'', z + t • v ∈ polytopeJ :=
      fun t ht ↦ hmem' t ⟨ht.1, ht.2.trans hδ''_le⟩
    have hb_ray : ∃ a b', 0 < a ∧ b' < 9 / 2 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) δ'', bLinear (z + t • v) ∈ Set.Icc a b' := by
      refine ⟨bLinear z / 2, (9 / 2 + bLinear z) / 2, by linarith, by linarith, fun t ht ↦ ?_⟩
      have hdiff : bLinear (z + t • v) - bLinear z = t * (bLinear (z + 1 • v) - bLinear z) := by
        simp only [bLinear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hstep_pos : (0 : ℝ) < bstep + 1 := by positivity
      have ht_le1 : t ≤ bLinear z / (2 * (bstep + 1)) :=
        (ht.2.trans hδ''_le).trans ((min_le_right _ _).trans (min_le_left _ _))
      have ht_le2 : t ≤ bgap / (2 * (bstep + 1)) :=
        (ht.2.trans hδ''_le).trans ((min_le_right _ _).trans (min_le_right _ _))
      have habs1 : |t * (bLinear (z + 1 • v) - bLinear z)| ≤ bLinear z / 2 := by
        rw [abs_mul, abs_of_nonneg ht.1]
        have h1 : t * bstep ≤ (bLinear z / (2 * (bstep + 1))) * (bstep + 1) :=
          mul_le_mul ht_le1 (by linarith) (abs_nonneg _) (by positivity)
        have h2 : (bLinear z / (2 * (bstep + 1))) * (bstep + 1) = bLinear z / 2 := by
          field_simp [hstep_pos.ne']
        linarith
      have habs2 : |t * (bLinear (z + 1 • v) - bLinear z)| ≤ bgap / 2 := by
        rw [abs_mul, abs_of_nonneg ht.1]
        have h1 : t * bstep ≤ (bgap / (2 * (bstep + 1))) * (bstep + 1) :=
          mul_le_mul ht_le2 (by linarith) (abs_nonneg _) (by positivity)
        have h2 : (bgap / (2 * (bstep + 1))) * (bstep + 1) = bgap / 2 := by
          field_simp [hstep_pos.ne']
        linarith
      refine ⟨by linarith [(abs_le.mp habs1).1], ?_⟩
      dsimp only [bgap] at habs2
      linarith [(abs_le.mp habs2).2]
    have hw_indep : ∀ j : Fin 12, j ≠ ja → j ≠ jb → j ≠ jc →
        (∀ t : ℝ, groupWeights (z + t • v) j = 0) ∨
        (∃ a > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ'', a ≤ groupWeights (z + t • v) j) := by
      intro j h1 h2 h3
      have hconst : ∀ t : ℝ, groupWeights (z + t • v) j = groupWeights z j := by
        intro t
        exact hother_indep j h1 h2 h3 z (t • v) fun i ha hb ↦ by
          simp [Pi.smul_apply, smul_eq_mul, hv0 i ha hb]
      by_cases h0 : groupWeights z j = 0
      · left; intro t; rw [hconst t, h0]
      · right
        have hpos : 0 < groupWeights z j :=
          lt_of_le_of_ne ((groupWeights_nonneg_and_sum hz).1 j) (Ne.symm h0)
        exact ⟨groupWeights z j, hpos, fun t _ ↦ by rw [hconst t]⟩
    have hnn_w := (groupWeights_nonneg_and_sum hz).1
    have hja_nn : 0 ≤ z i₁ := by simpa [hja z rfl] using hnn_w ja
    have hjb_nn : 0 ≤ z i₂ := by simpa [hjb z rfl] using hnn_w jb
    have hjc_nn : 0 ≤ S - z i₁ - z i₂ := by simpa [hjc z rfl] using hnn_w jc
    rcases hcases with ⟨hz1, hv1, hv2⟩ | ⟨hz2, hv2, hv1⟩ | ⟨hz3, ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩⟩
    · refine not_isMaxOn_of_affine_ray (j₀ := ja) (c := 1) hδ'' zero_lt_one hmem'' hb_ray
        (fun t ↦ by simp [hja _ (hy0 t), hz1, hv1]) fun j hj ↦ ?_
      by_cases hjb_eq : j = jb
      · subst hjb_eq
        rcases hv2 with hv2_0 | hv2_neg
        · by_cases hz2_0 : z i₂ = 0
          · left; intro t; simp [hjb _ (hy0 t), hz2_0, hv2_0]
          · right; refine ⟨z i₂, lt_of_le_of_ne hjb_nn (Ne.symm hz2_0), fun t _ ↦ ?_⟩
            simp [hjb _ (hy0 t), hv2_0]
        · right; refine ⟨δ'', hδ'', fun t ht ↦ ?_⟩
          have hnn_d := (hmem' δ' ⟨hδ'.le, le_refl δ'⟩).1 i₂
          simp only [hjb _ (hy0 t), Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv2_neg] at hnn_d ⊢
          dsimp only [δ''] at ht ⊢
          linarith [ht.2]
      · by_cases hjc_eq : j = jc
        · subst hjc_eq
          rcases hv2 with hv2_0 | hv2_neg
          · right; refine ⟨δ'', hδ'', fun t ht ↦ ?_⟩
            have h2 :=
              (groupWeights_nonneg_and_sum (hmem' δ' ⟨hδ'.le, le_refl δ'⟩)).1 j
            simp only [hjc _ (hy0 t), hjc _ (hy0 δ'), Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, hz1, hv1, hv2_0] at h2 ⊢
            dsimp only [δ''] at ht ⊢
            linarith [ht.2]
          · by_cases hjc_0 : S - z i₁ - z i₂ = 0
            · left; intro t
              simp [hjc _ (hy0 t), hz1, hv1, hv2_neg]
              linarith
            · right; refine ⟨S - z i₁ - z i₂, lt_of_le_of_ne hjc_nn (Ne.symm hjc_0), fun t _ ↦ ?_⟩
              simp only [hjc _ (hy0 t), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                hz1, hv1, hv2_neg]
              linarith
        · exact hw_indep j hj hjb_eq hjc_eq
    · refine not_isMaxOn_of_affine_ray (j₀ := jb) (c := 1) hδ'' zero_lt_one hmem'' hb_ray
        (fun t ↦ by simp [hjb _ (hy0 t), hz2, hv2]) fun j hj ↦ ?_
      by_cases hja_eq : j = ja
      · subst hja_eq
        rcases hv1 with hv1_0 | hv1_neg
        · by_cases hz1_0 : z i₁ = 0
          · left; intro t; simp [hja _ (hy0 t), hz1_0, hv1_0]
          · right; refine ⟨z i₁, lt_of_le_of_ne hja_nn (Ne.symm hz1_0), fun t _ ↦ ?_⟩
            simp [hja _ (hy0 t), hv1_0]
        · right; refine ⟨δ'', hδ'', fun t ht ↦ ?_⟩
          have hnn_d := (hmem' δ' ⟨hδ'.le, le_refl δ'⟩).1 i₁
          simp only [hja _ (hy0 t), Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1_neg] at hnn_d ⊢
          dsimp only [δ''] at ht ⊢
          linarith [ht.2]
      · by_cases hjc_eq : j = jc
        · subst hjc_eq
          rcases hv1 with hv1_0 | hv1_neg
          · right; refine ⟨δ'', hδ'', fun t ht ↦ ?_⟩
            have h2 :=
              (groupWeights_nonneg_and_sum (hmem' δ' ⟨hδ'.le, le_refl δ'⟩)).1 j
            simp only [hjc _ (hy0 t), hjc _ (hy0 δ'), Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, hz2, hv2, hv1_0] at h2 ⊢
            dsimp only [δ''] at ht ⊢
            linarith [ht.2]
          · by_cases hjc_0 : S - z i₁ - z i₂ = 0
            · left; intro t
              simp [hjc _ (hy0 t), hz2, hv2, hv1_neg]
              linarith
            · right; refine ⟨S - z i₁ - z i₂, lt_of_le_of_ne hjc_nn (Ne.symm hjc_0), fun t _ ↦ ?_⟩
              simp only [hjc _ (hy0 t), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                hz2, hv2, hv1_neg]
              linarith
        · exact hw_indep j hja_eq hj hjc_eq
    · refine not_isMaxOn_of_affine_ray (j₀ := jc) (c := 1) hδ'' zero_lt_one hmem'' hb_ray
        (fun t ↦ by simp [hjc _ (hy0 t), hv1, hv2]; linarith) fun j hj ↦ ?_
      by_cases hja_eq : j = ja
      · subst hja_eq
        right; refine ⟨δ'', hδ'', fun t ht ↦ ?_⟩
        have hnn_d := (hmem' δ' ⟨hδ'.le, le_refl δ'⟩).1 i₁
        simp only [hja _ (hy0 t), Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1] at hnn_d ⊢
        dsimp only [δ''] at ht ⊢
        linarith [ht.2]
      · by_cases hjb_eq : j = jb
        · subst hjb_eq
          by_cases hz2_0 : z i₂ = 0
          · left; intro t; simp [hjb _ (hy0 t), hz2_0, hv2]
          · right; refine ⟨z i₂, lt_of_le_of_ne hjb_nn (Ne.symm hz2_0), fun t _ ↦ ?_⟩
            simp [hjb _ (hy0 t), hv2]
        · exact hw_indep j hja_eq hjb_eq hj
    · refine not_isMaxOn_of_affine_ray (j₀ := jc) (c := 1) hδ'' zero_lt_one hmem'' hb_ray
        (fun t ↦ by simp [hjc _ (hy0 t), hv1, hv2]; linarith) fun j hj ↦ ?_
      by_cases hja_eq : j = ja
      · subst hja_eq
        by_cases hz1_0 : z i₁ = 0
        · left; intro t; simp [hja _ (hy0 t), hz1_0, hv1]
        · right; refine ⟨z i₁, lt_of_le_of_ne hja_nn (Ne.symm hz1_0), fun t _ ↦ ?_⟩
          simp [hja _ (hy0 t), hv1]
      · by_cases hjb_eq : j = jb
        · subst hjb_eq
          right; refine ⟨δ'', hδ'', fun t ht ↦ ?_⟩
          have hnn_d := (hmem' δ' ⟨hδ'.le, le_refl δ'⟩).1 i₂
          simp only [hjb _ (hy0 t), Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv2] at hnn_d ⊢
          dsimp only [δ''] at ht ⊢
          linarith [ht.2]
        · exact hw_indep j hja_eq hjb_eq hj
  obtain ⟨j₀, hj₀⟩ := hzero
  fin_cases j₀
  · exact htriple 1 2 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (z 0) hz0_pos (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h0 h1 h2 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h0) <;> (try exact absurd rfl h1) <;>
          (try exact absurd rfl h2) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 3 (by decide) (by decide),
            hv 4 (by decide) (by decide), hv 5 (by decide) (by decide),
            hv 6 (by decide) (by decide), hv 7 (by decide) (by decide),
            hv 8 (by decide) (by decide)])
      (Or.inl hj₀)
  · exact htriple 1 2 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (z 0) hz0_pos (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h0 h1 h2 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h0) <;> (try exact absurd rfl h1) <;>
          (try exact absurd rfl h2) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 3 (by decide) (by decide),
            hv 4 (by decide) (by decide), hv 5 (by decide) (by decide),
            hv 6 (by decide) (by decide), hv 7 (by decide) (by decide),
            hv 8 (by decide) (by decide)])
      (Or.inr (Or.inl hj₀))
  · exact htriple 1 2 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (z 0) hz0_pos (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h0 h1 h2 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h0) <;> (try exact absurd rfl h1) <;>
          (try exact absurd rfl h2) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 3 (by decide) (by decide),
            hv 4 (by decide) (by decide), hv 5 (by decide) (by decide),
            hv 6 (by decide) (by decide), hv 7 (by decide) (by decide),
            hv 8 (by decide) (by decide)])
      (Or.inr (Or.inr hj₀))
  · exact htriple 7 8 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (z 0) hz0_pos (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h3 h4 h5 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h3) <;> (try exact absurd rfl h4) <;>
          (try exact absurd rfl h5) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 1 (by decide) (by decide),
            hv 2 (by decide) (by decide), hv 3 (by decide) (by decide),
            hv 4 (by decide) (by decide), hv 5 (by decide) (by decide),
            hv 6 (by decide) (by decide)])
      (Or.inl hj₀)
  · exact htriple 7 8 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (z 0) hz0_pos (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h3 h4 h5 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h3) <;> (try exact absurd rfl h4) <;>
          (try exact absurd rfl h5) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 1 (by decide) (by decide),
            hv 2 (by decide) (by decide), hv 3 (by decide) (by decide),
            hv 4 (by decide) (by decide), hv 5 (by decide) (by decide),
            hv 6 (by decide) (by decide)])
      (Or.inr (Or.inl hj₀))
  · exact htriple 7 8 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (z 0) hz0_pos (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h3 h4 h5 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h3) <;> (try exact absurd rfl h4) <;>
          (try exact absurd rfl h5) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 1 (by decide) (by decide),
            hv 2 (by decide) (by decide), hv 3 (by decide) (by decide),
            hv 4 (by decide) (by decide), hv 5 (by decide) (by decide),
            hv 6 (by decide) (by decide)])
      (Or.inr (Or.inr hj₀))
  · exact htriple 3 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 / 2 - z 0) (by linarith) (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h6 h7 h8 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h6) <;> (try exact absurd rfl h7) <;>
          (try exact absurd rfl h8) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 1 (by decide) (by decide),
            hv 2 (by decide) (by decide), hv 5 (by decide) (by decide),
            hv 6 (by decide) (by decide), hv 7 (by decide) (by decide),
            hv 8 (by decide) (by decide)])
      (Or.inl hj₀)
  · exact htriple 3 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 / 2 - z 0) (by linarith) (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h6 h7 h8 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h6) <;> (try exact absurd rfl h7) <;>
          (try exact absurd rfl h8) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 1 (by decide) (by decide),
            hv 2 (by decide) (by decide), hv 5 (by decide) (by decide),
            hv 6 (by decide) (by decide), hv 7 (by decide) (by decide),
            hv 8 (by decide) (by decide)])
      (Or.inr (Or.inl hj₀))
  · exact htriple 3 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 / 2 - z 0) (by linarith) (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h6 h7 h8 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h6) <;> (try exact absurd rfl h7) <;>
          (try exact absurd rfl h8) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 1 (by decide) (by decide),
            hv 2 (by decide) (by decide), hv 5 (by decide) (by decide),
            hv 6 (by decide) (by decide), hv 7 (by decide) (by decide),
            hv 8 (by decide) (by decide)])
      (Or.inr (Or.inr hj₀))
  · exact htriple 5 6 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 / 2 - z 0) (by linarith) (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h9 h10 h11 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h9) <;> (try exact absurd rfl h10) <;>
          (try exact absurd rfl h11) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 1 (by decide) (by decide),
            hv 2 (by decide) (by decide), hv 3 (by decide) (by decide),
            hv 4 (by decide) (by decide), hv 7 (by decide) (by decide),
            hv 8 (by decide) (by decide)])
      (Or.inl hj₀)
  · exact htriple 5 6 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 / 2 - z 0) (by linarith) (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h9 h10 h11 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h9) <;> (try exact absurd rfl h10) <;>
          (try exact absurd rfl h11) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 1 (by decide) (by decide),
            hv 2 (by decide) (by decide), hv 3 (by decide) (by decide),
            hv 4 (by decide) (by decide), hv 7 (by decide) (by decide),
            hv 8 (by decide) (by decide)])
      (Or.inr (Or.inl hj₀))
  · exact htriple 5 6 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (1 / 2 - z 0) (by linarith) (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ hy0 ↦ by simp [groupWeights, hy0])
      (fun j h9 h10 h11 y v hv ↦ by
        fin_cases j <;> (try exact absurd rfl h9) <;> (try exact absurd rfl h10) <;>
          (try exact absurd rfl h11) <;>
          simp [groupWeights, hv 0 (by decide) (by decide), hv 1 (by decide) (by decide),
            hv 2 (by decide) (by decide), hv 3 (by decide) (by decide),
            hv 4 (by decide) (by decide), hv 7 (by decide) (by decide),
            hv 8 (by decide) (by decide)])
      (Or.inr (Or.inr hj₀))

end Papers.arxiv_2210_12103
