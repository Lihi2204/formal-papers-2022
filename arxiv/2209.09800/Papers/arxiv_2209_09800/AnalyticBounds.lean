module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09800.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Compact

/-!
# Concave Simplex Optimization and Analytic Bounds for Matchstick Graphs

Real, integer, quadratic, radical, and compact-simplex optimization estimates underlying the
twelve-claim inductive proof of Harborth's conjecture in Jérémy Lavollée and Konrad Swanepoel,
*A tight bound for the number of edges of matchstick graphs* (`arXiv:2209.09800`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Small-shift `matchstickPhi` edge bounds**: `matchstickPhi_five_sub_four_lt_one`,
  `claim1_edge_bound`, `claim2_cutVertex_edge_bound`,
  `seven_lt_of_five_le_lt_matchstickPhi_sub_one`, `claim5_quad_split_edge_bound`.
- **Quadratic and radical excess bounds**: `claim6_nat_and_excess_bounds`.
- **Concave simplex minimization and largest-component threshold**: `simplexDomain`,
  `isCompact_simplexDomain`, `min_sum_matchstickPhi_of_le_three_quarters`,
  `min_sum_matchstickPhi_on_simplexDomain`, `claim9_contradiction`,
  `exists_gt_three_quarters_of_claim9`.
- **Remainder-split, hexagonal-isoperimetric, and final contradiction bounds**:
  `claim10_sqrt_bound`, `claim12_excess_lt`, `conclusion_contradiction`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Section 2.2 (`main.tex:153–177`, Claims `\label{mindegree}` and `\label{2-connected}`):
  `matchstickPhi_five_sub_four_lt_one`, `claim1_edge_bound`, `claim2_cutVertex_edge_bound`.
- Section 2.4 (`main.tex:234–243, 303–329`, Claims `\label{Fgeq2}` and `\label{Fbound1}`):
  `seven_lt_of_five_le_lt_matchstickPhi_sub_one`, `claim5_quad_split_edge_bound`,
  `claim6_nat_and_excess_bounds`.
- Section 2.5 (`main.tex:390–424`, Claim `\label{n1bound}`): `simplexDomain`,
  `min_sum_matchstickPhi_of_le_three_quarters`, `claim9_contradiction`.
- Section 2.6 (`main.tex:508–511, 651–664`, Claims `\label{eq1}` and `\label{Fbound2}`):
  `claim10_sqrt_bound`, `claim12_excess_lt`.
- Section 2.7 (`main.tex:666–684`): `conclusion_contradiction`.
-/

public section

namespace Papers.arxiv_2209_09800

open Function Set

/-! ### 1. Small-shift `matchstickPhi` inequalities -/

/-- Numerical shift bound `φ(5) - φ(4) = √57 - √45 < 1`. -/
theorem matchstickPhi_five_sub_four_lt_one : matchstickPhi 5 - matchstickPhi 4 < 1 := by
  rw [matchstickPhi_eq, matchstickPhi_eq,
    show (12 : ℝ) * 5 - 3 = 57 by norm_num, show (12 : ℝ) * 4 - 3 = 45 by norm_num]
  have h45 : (6 : ℝ) < Real.sqrt 45 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq57 : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)
  have hsq45 : Real.sqrt 45 ^ 2 = 45 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 57]

/-- Inductive edge upper bound when deleting a vertex of degree at most `2` for `n ≥ 5`. -/
theorem claim1_edge_bound {n : ℕ} (hn : 5 ≤ n) {e' : ℝ}
    (he' : e' ≤ 3 * ((n - 1 : ℕ) : ℝ) - Real.sqrt (12 * ((n - 1 : ℕ) : ℝ) - 3)) :
    e' + 2 < 3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3) := by
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hsub] at he'
  have hphi_n : Real.sqrt (12 * (n : ℝ) - 3) = matchstickPhi (n : ℝ) + 3 := by
    rw [matchstickPhi_eq]; ring
  have hphi_nm1 : Real.sqrt (12 * ((n : ℝ) - 1) - 3) = matchstickPhi ((n : ℝ) - 1) + 3 := by
    rw [matchstickPhi_eq]; ring
  have h54 := matchstickPhi_five_sub_four_lt_one
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp only [Nat.cast_ofNat] at he' hphi_n hphi_nm1 ⊢
    norm_num at he' hphi_nm1
    linarith
  · have hn_gt5 : (5 : ℝ) < (n : ℝ) := by exact_mod_cast hgt
    have hconc := matchstickPhi_add_lt (a := (n : ℝ)) (b := 4) (c := 1)
      (by linarith) (by norm_num) (by norm_num)
    norm_num at hconc
    linarith

/-- Inductive edge upper bound across a cut-vertex decomposition `n = n₁ + n₂ - 1` with
`n₁, n₂ ≥ 2`. -/
theorem claim2_cutVertex_edge_bound {n n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn : n = n₁ + n₂ - 1)
    {e₁ e₂ : ℝ}
    (he₁ : e₁ ≤ 3 * (n₁ : ℝ) - Real.sqrt (12 * (n₁ : ℝ) - 3))
    (he₂ : e₂ ≤ 3 * (n₂ : ℝ) - Real.sqrt (12 * (n₂ : ℝ) - 3)) :
    e₁ + e₂ < 3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3) := by
  have hn_cast : (n : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) - 1 := by
    rw [hn, Nat.cast_sub (by omega : 1 ≤ n₁ + n₂), Nat.cast_add, Nat.cast_one]
  have hn₁_real : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₂_real : (2 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
  have hconc := matchstickPhi_add_lt (a := (n : ℝ)) (b := 1) (c := (n₂ : ℝ) - 1)
    (by linarith) le_rfl (by linarith)
  rw [matchstickPhi_one, add_zero, show (n : ℝ) - ((n₂ : ℝ) - 1) = (n₁ : ℝ) by linarith,
    show (1 : ℝ) + ((n₂ : ℝ) - 1) = (n₂ : ℝ) by ring] at hconc
  rw [matchstickPhi_eq, matchstickPhi_eq, matchstickPhi_eq] at hconc
  linarith

/-- If `b ≥ 5` and `b < φ(n) - 1`, then `n > 7`. -/
theorem seven_lt_of_five_le_lt_matchstickPhi_sub_one {n b : ℕ}
    (hb : 5 ≤ b) (hbound : (b : ℝ) < matchstickPhi (n : ℝ) - 1) : 7 < n := by
  have hb_real : (5 : ℝ) ≤ b := by exact_mod_cast hb
  rw [matchstickPhi_eq] at hbound
  have hgt9 : (9 : ℝ) < Real.sqrt (12 * (n : ℝ) - 3) := by linarith
  by_contra hle
  have hn_le7 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
  have hle9 : Real.sqrt (12 * (n : ℝ) - 3) ≤ 9 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  linarith

/-- Inductive edge upper bound across a shared interior quadrilateral edge (`n ≥ 8`,
`n₁, n₂ ≥ 3`, `n₁ + n₂ = n + 2`). -/
theorem claim5_quad_split_edge_bound {n n₁ n₂ : ℕ}
    (hn : 8 ≤ n) (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hsum : n₁ + n₂ = n + 2)
    {e₁ e₂ : ℝ}
    (he₁ : e₁ ≤ 3 * (n₁ : ℝ) - Real.sqrt (12 * (n₁ : ℝ) - 3))
    (he₂ : e₂ ≤ 3 * (n₂ : ℝ) - Real.sqrt (12 * (n₂ : ℝ) - 3)) :
    e₁ + e₂ - 1 < 3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3) := by
  have hsum_real : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) + 2 := by exact_mod_cast hsum
  have hn_real : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hstep1 : matchstickPhi ((n : ℝ) - 1) + matchstickPhi 3 ≤
      matchstickPhi (n₁ : ℝ) + matchstickPhi (n₂ : ℝ) := by
    rcases eq_or_lt_of_le hn₁ with rfl | hn₁_gt
    · have h2 : (n₂ : ℝ) = (n : ℝ) - 1 := by simp only [Nat.cast_ofNat] at hsum_real; linarith
      rw [Nat.cast_ofNat, h2, add_comm]
    · rcases eq_or_lt_of_le hn₂ with rfl | hn₂_gt
      · have h1 : (n₁ : ℝ) = (n : ℝ) - 1 := by simp only [Nat.cast_ofNat] at hsum_real; linarith
        rw [Nat.cast_ofNat, h1]
      · have h1_gt : (3 : ℝ) < n₁ := by exact_mod_cast hn₁_gt
        have h2_gt : (3 : ℝ) < n₂ := by exact_mod_cast hn₂_gt
        have hc := matchstickPhi_add_lt (a := (n : ℝ) - 1) (b := 3) (c := (n₂ : ℝ) - 3)
          (by linarith) (by norm_num) (by linarith)
        rw [show (n : ℝ) - 1 - ((n₂ : ℝ) - 3) = (n₁ : ℝ) by linarith,
          show (3 : ℝ) + ((n₂ : ℝ) - 3) = (n₂ : ℝ) by ring] at hc
        exact hc.le
  have hstep2 : matchstickPhi (n : ℝ) + matchstickPhi 6 <
      matchstickPhi ((n : ℝ) - 1) + matchstickPhi 7 := by
    have hc := matchstickPhi_add_lt (a := (n : ℝ)) (b := 6) (c := 1)
      (by linarith) (by norm_num) (by norm_num)
    simpa [show (6 : ℝ) + 1 = 7 by norm_num] using hc
  have hnum : matchstickPhi 7 - matchstickPhi 6 - matchstickPhi 3 + 2 < 0 := by
    rw [matchstickPhi_eq, matchstickPhi_eq, matchstickPhi_eq,
      show (12 : ℝ) * 7 - 3 = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (12 : ℝ) * 6 - 3 = 69 by norm_num, show (12 : ℝ) * 3 - 3 = 33 by norm_num]
    have h69 : (8.306 : ℝ) < Real.sqrt 69 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h33 : (5.744 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hphi_n : Real.sqrt (12 * (n : ℝ) - 3) = matchstickPhi (n : ℝ) + 3 := by
    rw [matchstickPhi_eq]; ring
  have hphi_1 : Real.sqrt (12 * (n₁ : ℝ) - 3) = matchstickPhi (n₁ : ℝ) + 3 := by
    rw [matchstickPhi_eq]; ring
  have hphi_2 : Real.sqrt (12 * (n₂ : ℝ) - 3) = matchstickPhi (n₂ : ℝ) + 3 := by
    rw [matchstickPhi_eq]; ring
  linarith

/-! ### 2. Claim 6 quadratic and radical analysis -/

private lemma pi_mul_sqrt_three_bounds :
    (5.44139 : ℝ) < Real.pi * Real.sqrt 3 ∧ Real.pi * Real.sqrt 3 < 5.44140 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hs3_lo : (1.732050 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < 1.732051 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by nlinarith, by nlinarith⟩

/-- From the circular isoperimetric quadratic inequality for `n ≥ 5`, `F ≥ 2`, and `b ≥ 3` with
`b < φ(n) - F`, it follows that `n ≥ 147`, `F < (φ(n) - 8) / 11`, and
`F < (1 / 11) √(12n - 3) - 1`. -/
theorem claim6_nat_and_excess_bounds {n F b : ℕ}
    (hn : 5 ≤ n) (hF : 2 ≤ F) (hb : 3 ≤ b)
    (hb_lt : (b : ℝ) < matchstickPhi (n : ℝ) - (F : ℝ))
    (hiso : (Real.pi * Real.sqrt 3 / 6) * (matchstickPhi (n : ℝ) ^ 2 - 6 * (F : ℝ)) <
      (matchstickPhi (n : ℝ) - (F : ℝ)) ^ 2) :
    147 ≤ n ∧
      (F : ℝ) < (matchstickPhi (n : ℝ) - 8) / 11 ∧
      (F : ℝ) < (1 / 11) * Real.sqrt (12 * (n : ℝ) - 3) - 1 := by
  set φ : ℝ := matchstickPhi (n : ℝ)
  set f : ℝ := (F : ℝ)
  set s : ℝ := Real.pi * Real.sqrt 3
  obtain ⟨hs_lo, hs_hi⟩ := pi_mul_sqrt_three_bounds
  change (5.44139 : ℝ) < s at hs_lo
  change s < 5.44140 at hs_hi
  have hf_ge2 : (2 : ℝ) ≤ f := by dsimp [f]; exact_mod_cast hF
  have hb_ge3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hf_lt_φ3 : f < φ - 3 := by linarith
  have hQ_pos : 0 < f ^ 2 - (2 * φ - s) * f + (1 - s / 6) * φ ^ 2 := by linarith
  have hn147 : 147 ≤ n := by
    by_contra hlt147
    have hn_le146 : (n : ℝ) ≤ 146 := by exact_mod_cast (by omega : n ≤ 146)
    have hn_ge5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hφ_gt : (4.5 : ℝ) < φ := by
      dsimp [φ]; rw [matchstickPhi_eq]
      have : (7.5 : ℝ) < Real.sqrt (12 * (n : ℝ) - 3) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      linarith
    have hφ_lt : φ < 38.83 := by
      dsimp [φ]; rw [matchstickPhi_eq]
      have : Real.sqrt (12 * (n : ℝ) - 3) < 41.83 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      linarith
    have hQ2_pos : 0 < 4 - 2 * (2 * φ - s) + (1 - s / 6) * φ ^ 2 := by
      have hdiff : (f ^ 2 - (2 * φ - s) * f + (1 - s / 6) * φ ^ 2) -
          (4 - 2 * (2 * φ - s) + (1 - s / 6) * φ ^ 2) =
          (f - 2) * (f + 2 - (2 * φ - s)) := by ring
      have hneg : (f - 2) * (f + 2 - (2 * φ - s)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hpoly : 0 < 0.55861 * φ ^ 2 - 24 * φ + 89.2968 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr hφ_gt) (sub_pos.mpr hφ_lt)]
  have hφ_gt38 : (38.96 : ℝ) < φ := by
    have hn_real : (147 : ℝ) ≤ n := by exact_mod_cast hn147
    dsimp [φ]; rw [matchstickPhi_eq]
    have : (41.96 : ℝ) < Real.sqrt (12 * (n : ℝ) - 3) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    linarith
  let f₀ : ℝ := (φ - 8) / 11
  have hQ0_neg : f₀ ^ 2 - (2 * φ - s) * f₀ + (1 - s / 6) * φ ^ 2 < 0 := by
    have hid : 726 * (f₀ ^ 2 - (2 * φ - s) * f₀ + (1 - s / 6) * φ ^ 2) =
        (600 - 121 * s) * φ ^ 2 + (960 + 66 * s) * φ + (384 - 528 * s) := by
      dsimp [f₀]; ring
    nlinarith
  have hf_lt_f₀ : f < f₀ := by
    have hdiff : (f ^ 2 - (2 * φ - s) * f + (1 - s / 6) * φ ^ 2) -
        (f₀ ^ 2 - (2 * φ - s) * f₀ + (1 - s / 6) * φ ^ 2) =
        (f - f₀) * (f + f₀ - (2 * φ - s)) := by ring
    have hsum_neg : f + f₀ - (2 * φ - s) < 0 := by dsimp [f₀]; linarith
    nlinarith
  have hf_lt_sqrt : f < (1 / 11) * Real.sqrt (12 * (n : ℝ) - 3) - 1 := by
    have hident : f₀ = (1 / 11) * Real.sqrt (12 * (n : ℝ) - 3) - 1 := by
      dsimp [f₀, φ]; rw [matchstickPhi_eq]; ring
    linarith
  exact ⟨hn147, hf_lt_f₀, hf_lt_sqrt⟩

/-! ### 3. Concave simplex minimization and Claim 9 contradiction -/

/-- Ordered compact simplex domain
`D_ℓ = {x ∈ ℝ^ℓ | ∀ i, 3 ≤ x_i ≤ n_upper, x_1 ≥ ⋯ ≥ x_ℓ, ∑ x_i = N}`. -/
def simplexDomain (n_upper N : ℝ) (ℓ : ℕ) : Set (Fin ℓ → ℝ) :=
  {x | (∀ i : Fin ℓ, 3 ≤ x i ∧ x i ≤ n_upper) ∧ Antitone x ∧ ∑ i : Fin ℓ, x i = N}

/-- Explicit set-builder formula for `simplexDomain`. -/
theorem simplexDomain_def (n_upper N : ℝ) (ℓ : ℕ) :
    simplexDomain n_upper N ℓ =
      {x | (∀ i : Fin ℓ, 3 ≤ x i ∧ x i ≤ n_upper) ∧ Antitone x ∧ ∑ i : Fin ℓ, x i = N} := by rfl

/-- Membership characterization for `simplexDomain`. -/
@[simp, grind =]
theorem mem_simplexDomain_iff {n_upper N : ℝ} {ℓ : ℕ} {x : Fin ℓ → ℝ} :
    x ∈ simplexDomain n_upper N ℓ ↔
      (∀ i : Fin ℓ, 3 ≤ x i ∧ x i ≤ n_upper) ∧ Antitone x ∧ ∑ i : Fin ℓ, x i = N := by rfl

private lemma isCompact_unorderedSimplexDomain (n_upper N : ℝ) (ℓ : ℕ) :
    IsCompact {x : Fin ℓ → ℝ |
      (∀ i : Fin ℓ, 3 ≤ x i ∧ x i ≤ n_upper) ∧ ∑ i : Fin ℓ, x i = N} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin ℓ ↦ Set.Icc (3 : ℝ) n_upper) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsum_cont : Continuous (fun x : Fin ℓ → ℝ ↦ ∑ i : Fin ℓ, x i) := by fun_prop
  have hclosed : IsClosed {x : Fin ℓ → ℝ | ∑ i : Fin ℓ, x i = N} :=
    isClosed_eq hsum_cont continuous_const
  convert hbox.inter_right hclosed using 1
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc]

/-- The ordered domain `simplexDomain n_upper N ℓ` is compact in `Fin ℓ → ℝ`. -/
theorem isCompact_simplexDomain (n_upper N : ℝ) (ℓ : ℕ) :
    IsCompact (simplexDomain n_upper N ℓ) := by
  have hanti : IsClosed {x : Fin ℓ → ℝ | Antitone x} := by
    have heq : {x : Fin ℓ → ℝ | Antitone x} =
        ⋂ (i : Fin ℓ) (j : Fin ℓ) (_ : i ≤ j), {x : Fin ℓ → ℝ | x j ≤ x i} := by
      ext x; simp [Antitone]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply j) (continuous_apply i)
  convert (isCompact_unorderedSimplexDomain n_upper N ℓ).inter_right hanti using 1
  ext x; simp only [simplexDomain, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto

private lemma matchstickPhi_add_three_lt {t : ℝ} (ht : 3 ≤ t) :
    matchstickPhi (t + 3) < matchstickPhi t + matchstickPhi 3 := by
  have hbase : matchstickPhi 6 < 2 * matchstickPhi 3 := by
    rw [matchstickPhi_eq, matchstickPhi_eq,
      show (12 : ℝ) * 6 - 3 = 69 by norm_num, show (12 : ℝ) * 3 - 3 = 33 by norm_num]
    have h69 : Real.sqrt 69 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq69 : Real.sqrt 69 ^ 2 = 69 := Real.sq_sqrt (by norm_num)
    have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 69, Real.sqrt_nonneg 33]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · rw [show (3 : ℝ) + 3 = 6 by norm_num]; linarith
  · have hc := matchstickPhi_add_lt (a := t + 3) (b := 3) (c := 3)
      (by linarith) (by norm_num) (by norm_num)
    rw [show t + 3 - 3 = t by ring, show (3 : ℝ) + 3 = 6 by norm_num] at hc
    linarith

private lemma sum_pair_decomp {k : ℕ} (f : Fin k → ℝ) {i j : Fin k} (hij : i ≠ j) :
    ∑ r : Fin k, f r =
      f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

private lemma sum_three_le_univ {k : ℕ} {f : Fin k → ℝ} (hf : ∀ u, 0 ≤ f u)
    {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ ∑ u : Fin k, f u := by
  rw [sum_pair_decomp f hab]
  have hc_mem : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  have hle : f c ≤ ∑ r ∈ (Finset.univ.erase a).erase b, f r :=
    Finset.single_le_sum (fun u _ ↦ hf u) hc_mem
  linarith

private lemma min_sum_matchstickPhi_core {n N : ℝ}
    (hn : 13 ≤ n) (hN_lo : 3 * n / 4 + 3 < N) (hN_hi : N < 6 * n / 4 - 3) :
    ∀ k : ℕ, ∀ x : Fin k → ℝ,
      (∀ i : Fin k, 3 ≤ x i ∧ x i ≤ 3 * n / 4) → ∑ i : Fin k, x i = N →
      matchstickPhi (3 * n / 4) + matchstickPhi (N - 3 * n / 4) ≤
        ∑ i : Fin k, matchstickPhi (x i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x₀ hx₀_bounds hx₀_sum
    let M : ℝ := 3 * n / 4
    let U : Set (Fin k → ℝ) :=
      {y | (∀ i : Fin k, 3 ≤ y i ∧ y i ≤ M) ∧ ∑ i : Fin k, y i = N}
    let Φ : (Fin k → ℝ) → ℝ := fun y ↦ ∑ i : Fin k, matchstickPhi (y i)
    have hΦ_cont : Continuous Φ := by
      dsimp [Φ]; rw [matchstickPhi_def]; fun_prop
    obtain ⟨y, ⟨hy_bounds, hy_sum⟩, hy_min⟩ :=
      (isCompact_unorderedSimplexDomain M N k).exists_isMinOn
        ⟨x₀, hx₀_bounds, hx₀_sum⟩ hΦ_cont.continuousOn
    have hy_le_x₀ : Φ y ≤ Φ x₀ := hy_min ⟨hx₀_bounds, hx₀_sum⟩
    have hno_two_open : ∀ {i j : Fin k}, i ≠ j →
        ¬ ((3 < y i ∧ y i < M) ∧ (3 < y j ∧ y j < M)) := by
      intro i j hij ⟨⟨hi3, hiM⟩, ⟨hj3, hjM⟩⟩
      have hpert : ∀ {p q : Fin k}, p ≠ q → y q ≤ y p →
          3 < y p → y p < M → 3 < y q → y q < M → False := by
        intro p q hpq hqp hp3 hpM hq3 hqM
        let ε : ℝ := min (M - y p) (y q - 3)
        have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
        have hε_p : ε ≤ M - y p := min_le_left _ _
        have hε_q : ε ≤ y q - 3 := min_le_right _ _
        let y' : Fin k → ℝ := Function.update (Function.update y p (y p + ε)) q (y q - ε)
        have hy'_p : y' p = y p + ε := by
          dsimp [y']; rw [Function.update_of_ne hpq, Function.update_self]
        have hy'_q : y' q = y q - ε := by dsimp [y']; rw [Function.update_self]
        have hy'_other : ∀ r ∈ (Finset.univ.erase p).erase q, y' r = y r := by
          intro r hr
          obtain ⟨hrq, hrp⟩ := Finset.mem_erase.mp hr
          obtain ⟨hrp, _⟩ := Finset.mem_erase.mp hrp
          dsimp [y']; rw [Function.update_of_ne hrq, Function.update_of_ne hrp]
        have hy'_mem : y' ∈ U := by
          refine ⟨fun r ↦ ?_, ?_⟩
          · by_cases hrq : r = q
            · subst hrq; rw [hy'_q]; exact ⟨by linarith, by linarith⟩
            · by_cases hrp : r = p
              · subst hrp; rw [hy'_p]; exact ⟨by linarith, by linarith⟩
              · have h := hy'_other r (Finset.mem_erase.mpr
                  ⟨hrq, Finset.mem_erase.mpr ⟨hrp, Finset.mem_univ r⟩⟩)
                rw [h]; exact hy_bounds r
          · rw [sum_pair_decomp y' hpq, hy'_p, hy'_q,
              Finset.sum_congr rfl fun r hr ↦ hy'_other r hr, ← hy_sum, sum_pair_decomp y hpq]
            ring
        have hlt_phi : Φ y' < Φ y := by
          dsimp [Φ]
          rw [sum_pair_decomp (fun r ↦ matchstickPhi (y' r)) hpq,
            sum_pair_decomp (fun r ↦ matchstickPhi (y r)) hpq, hy'_p, hy'_q,
            Finset.sum_congr rfl fun r hr ↦ by rw [hy'_other r hr]]
          have hc := matchstickPhi_add_lt (a := y p + ε) (b := y q - ε) (c := ε)
            (by linarith) (by linarith) hε_pos
          rw [show y p + ε - ε = y p by ring, show y q - ε + ε = y q by ring] at hc
          linarith
        exact (hlt_phi.trans_le (hy_min hy'_mem)).false
      rcases le_total (y j) (y i) with hji | hij_le
      · exact hpert hij hji hi3 hiM hj3 hjM
      · exact hpert hij.symm hij_le hj3 hjM hi3 hiM
    cases k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hy_sum
      linarith
    | succ k1 =>
      cases k1 with
      | zero =>
        rw [Fin.sum_univ_one] at hy_sum
        have := (hy_bounds 0).2; dsimp [M] at this hN_lo; linarith
      | succ k2 =>
        cases k2 with
        | zero =>
          rw [Fin.sum_univ_two] at hy_sum
          have h0 := hy_bounds 0; have h1 := hy_bounds 1
          have h0_gt3 : 3 < y 0 := by dsimp [M] at h1 hN_lo; linarith
          have h1_gt3 : 3 < y 1 := by dsimp [M] at h0 hN_lo; linarith
          have hnot_both_M : ¬ (y 0 = M ∧ y 1 = M) := by
            rintro ⟨e0, e1⟩; dsimp [M] at e0 e1; linarith
          have heq_pair : (y 0 = M ∧ y 1 = N - M) ∨ (y 1 = M ∧ y 0 = N - M) := by
            rcases lt_or_eq_of_le h0.2 with h0_lt | h0_eq
            · rcases lt_or_eq_of_le h1.2 with h1_lt | h1_eq
              · exact (hno_two_open (by decide : (0 : Fin 2) ≠ 1)
                  ⟨⟨h0_gt3, h0_lt⟩, ⟨h1_gt3, h1_lt⟩⟩).elim
              · exact Or.inr ⟨h1_eq, by linarith⟩
            · exact Or.inl ⟨h0_eq, by linarith⟩
          have hΦy : Φ y = matchstickPhi M + matchstickPhi (N - M) := by
            dsimp [Φ]; rw [Fin.sum_univ_two]
            rcases heq_pair with ⟨e0, e1⟩ | ⟨e1, e0⟩
            · rw [e0, e1]
            · rw [e0, e1]; ring
          dsimp [Φ, M] at hΦy hy_le_x₀; linarith
        | succ m =>
          have hy_nonneg : ∀ u : Fin (m + 3), 0 ≤ y u := fun u ↦ by linarith [(hy_bounds u).1]
          have hno_two_M : ∀ {r s : Fin (m + 3)}, r ≠ s → ¬ (y r = M ∧ y s = M) := by
            intro r s hrs ⟨hrM, hsM⟩
            let p₀ : Fin (m + 3) := ⟨0, by omega⟩
            let p₁ : Fin (m + 3) := ⟨1, by omega⟩
            let p₂ : Fin (m + 3) := ⟨2, by omega⟩
            have hp01 : p₀ ≠ p₁ := by simp [p₀, p₁]
            have hp02 : p₀ ≠ p₂ := by simp [p₀, p₂]
            have hp12 : p₁ ≠ p₂ := by simp [p₁, p₂]
            have hex_t : ∃ t : Fin (m + 3), r ≠ t ∧ s ≠ t := by
              by_cases hr0 : r = p₀
              · by_cases hs1 : s = p₁
                · exact ⟨p₂, hr0 ▸ hp02, hs1 ▸ hp12⟩
                · exact ⟨p₁, hr0 ▸ hp01, hs1⟩
              · by_cases hs0 : s = p₀
                · by_cases hr1 : r = p₁
                    <;> [exact ⟨p₂, hr1 ▸ hp12, hs0 ▸ hp02⟩; exact ⟨p₁, hr1, hs0 ▸ hp01⟩]
                · exact ⟨p₀, hr0, hs0⟩
            obtain ⟨t, hrt, hst⟩ := hex_t
            have h3sum := sum_three_le_univ hy_nonneg hrs hrt hst
            have ht3 := (hy_bounds t).1
            rw [hrM, hsM, hy_sum] at h3sum; dsimp [M] at h3sum; linarith
          have hex_three : ∃ i : Fin (m + 3), y i = 3 := by
            by_contra hnone; push Not at hnone
            let p₀ : Fin (m + 3) := ⟨0, by omega⟩
            let p₁ : Fin (m + 3) := ⟨1, by omega⟩
            let p₂ : Fin (m + 3) := ⟨2, by omega⟩
            have hp01 : p₀ ≠ p₁ := by simp [p₀, p₁]
            have hp02 : p₀ ≠ p₂ := by simp [p₀, p₂]
            have hp12 : p₁ ≠ p₂ := by simp [p₁, p₂]
            have hgt3 : ∀ u : Fin (m + 3), 3 < y u := fun u ↦
              lt_of_le_of_ne (hy_bounds u).1 (hnone u).symm
            rcases lt_or_eq_of_le (hy_bounds p₀).2 with h0 | h0 <;>
              rcases lt_or_eq_of_le (hy_bounds p₁).2 with h1 | h1 <;>
              rcases lt_or_eq_of_le (hy_bounds p₂).2 with h2 | h2
            · exact hno_two_open hp01 ⟨⟨hgt3 p₀, h0⟩, ⟨hgt3 p₁, h1⟩⟩
            · exact hno_two_open hp01 ⟨⟨hgt3 p₀, h0⟩, ⟨hgt3 p₁, h1⟩⟩
            · exact hno_two_open hp02 ⟨⟨hgt3 p₀, h0⟩, ⟨hgt3 p₂, h2⟩⟩
            · exact hno_two_M hp12 ⟨h1, h2⟩
            · exact hno_two_open hp12 ⟨⟨hgt3 p₁, h1⟩, ⟨hgt3 p₂, h2⟩⟩
            · exact hno_two_M hp02 ⟨h0, h2⟩
            · exact hno_two_M hp01 ⟨h0, h1⟩
            · exact hno_two_M hp01 ⟨h0, h1⟩
          obtain ⟨i, hi3⟩ := hex_three
          have hex_small : ∃ j : Fin (m + 3), j ≠ i ∧ y j ≤ M - 3 := by
            let p₀ : Fin (m + 3) := ⟨0, by omega⟩
            let p₁ : Fin (m + 3) := ⟨1, by omega⟩
            let p₂ : Fin (m + 3) := ⟨2, by omega⟩
            have hp01 : p₀ ≠ p₁ := by simp [p₀, p₁]
            have hp02 : p₀ ≠ p₂ := by simp [p₀, p₂]
            have hp12 : p₁ ≠ p₂ := by simp [p₁, p₂]
            have hex_two : ∃ j₁ j₂ : Fin (m + 3), i ≠ j₁ ∧ i ≠ j₂ ∧ j₁ ≠ j₂ := by
              by_cases hi0 : i = p₀
              · exact ⟨p₁, p₂, hi0 ▸ hp01, hi0 ▸ hp02, hp12⟩
              · by_cases hi1 : i = p₁
                · exact ⟨p₀, p₂, hi0, hi1 ▸ hp12, hp02⟩
                · exact ⟨p₀, p₁, hi0, hi1, hp01⟩
            obtain ⟨j₁, j₂, hij₁, hij₂, hj₁₂⟩ := hex_two
            by_contra hall; push Not at hall
            have h1 := hall j₁ hij₁.symm
            have h2 := hall j₂ hij₂.symm
            have h3sum := sum_three_le_univ hy_nonneg hij₁ hij₂ hj₁₂
            rw [hi3, hy_sum] at h3sum; dsimp [M] at h1 h2; linarith
          obtain ⟨j, hij, hj_le⟩ := hex_small
          obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hij
          let f_base : Fin (m + 2) → ℝ := y ∘ i.succAbove
          let z : Fin (m + 2) → ℝ := Function.update f_base j₀ (f_base j₀ + 3)
          have hz_bounds : ∀ r : Fin (m + 2), 3 ≤ z r ∧ z r ≤ M := fun r ↦ by
            by_cases hr : r = j₀
            · subst hr; dsimp [z, f_base]; rw [Function.update_self]
              exact ⟨by linarith [(hy_bounds (i.succAbove r)).1], by linarith⟩
            · dsimp [z, f_base]; rw [Function.update_of_ne hr]; exact hy_bounds (i.succAbove r)
          have hz_sum : ∑ r : Fin (m + 2), z r = N := by
            have hdiff : (∑ r : Fin (m + 2), z r) - ∑ r : Fin (m + 2), f_base r = 3 := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
              · dsimp [z]; rw [Function.update_self]; ring
              · intro r _ hr; dsimp [z]; rw [Function.update_of_ne hr, sub_self]
              · intro h; exact (h (Finset.mem_univ j₀)).elim
            have htot : N = y i + ∑ r : Fin (m + 2), f_base r := by
              rw [← hy_sum, Fin.sum_univ_succAbove y i]; rfl
            rw [hi3] at htot; linarith
          have hz_phi : (∑ r : Fin (m + 2), matchstickPhi (z r)) < Φ y := by
            have hdiff : (∑ r : Fin (m + 2), matchstickPhi (z r)) -
                ∑ r : Fin (m + 2), matchstickPhi (f_base r) =
                matchstickPhi (f_base j₀ + 3) - matchstickPhi (f_base j₀) := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
              · dsimp [z]; rw [Function.update_self]
              · intro r _ hr; dsimp [z]; rw [Function.update_of_ne hr, sub_self]
              · intro h; exact (h (Finset.mem_univ j₀)).elim
            have htot : Φ y = matchstickPhi 3 + ∑ r : Fin (m + 2), matchstickPhi (f_base r) := by
              dsimp [Φ]; rw [Fin.sum_univ_succAbove _ i, hi3]; rfl
            have hmerge := matchstickPhi_add_three_lt (hy_bounds (i.succAbove j₀)).1
            change matchstickPhi (f_base j₀ + 3) <
              matchstickPhi (f_base j₀) + matchstickPhi 3 at hmerge
            linarith
          have hih := ih (m + 2) (by omega) z hz_bounds hz_sum
          dsimp [Φ] at hz_phi hy_le_x₀; linarith

/-- **Concave simplex minimization (`main.tex:397–415`)**: if `13 ≤ n`,
`3n / 4 + 3 < N < 6n / 4 - 3`, `3 ≤ x_i ≤ 3n / 4` for all `i : Fin k`, and `∑ x_i = N`, then
`∑ φ(x_i)` is bounded below by `φ(3n / 4) + φ(N - 3n / 4)` and hence by
`(√3 / 2) √(12n - 3) + √(12(N - 3n / 4) - 15 / 4) - 6`. -/
theorem min_sum_matchstickPhi_of_le_three_quarters {n N : ℝ} {k : ℕ} {x : Fin k → ℝ}
    (hn : 13 ≤ n) (hN_lo : 3 * n / 4 + 3 < N) (hN_hi : N < 6 * n / 4 - 3)
    (hx_bounds : ∀ i : Fin k, 3 ≤ x i ∧ x i ≤ 3 * n / 4)
    (hx_sum : ∑ i : Fin k, x i = N) :
    matchstickPhi (3 * n / 4) + matchstickPhi (N - 3 * n / 4) ≤
      ∑ i : Fin k, matchstickPhi (x i) ∧
    (Real.sqrt 3 / 2) * Real.sqrt (12 * n - 3) +
      Real.sqrt (12 * (N - 3 * n / 4) - 15 / 4) - 6 ≤
      ∑ i : Fin k, matchstickPhi (x i) := by
  have h1 := min_sum_matchstickPhi_core hn hN_lo hN_hi k x hx_bounds hx_sum
  refine ⟨h1, ?_⟩
  have hconc := matchstickPhi_add_lt
    (a := 3 * n / 4 + 1 / 16) (b := N - 3 * n / 4 - 1 / 16) (c := 1 / 16)
    (by linarith) (by linarith) (by norm_num)
  rw [show 3 * n / 4 + 1 / 16 - 1 / 16 = 3 * n / 4 by ring,
    show N - 3 * n / 4 - 1 / 16 + 1 / 16 = N - 3 * n / 4 by ring] at hconc
  have hterm1 : matchstickPhi (3 * n / 4 + 1 / 16) =
      (Real.sqrt 3 / 2) * Real.sqrt (12 * n - 3) - 3 := by
    rw [matchstickPhi_eq,
      show 12 * (3 * n / 4 + 1 / 16) - 3 = (3 / 4) * (12 * n - 3) by ring,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt (3 / 4) = Real.sqrt 3 / 2 by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
  have hterm2 : matchstickPhi (N - 3 * n / 4 - 1 / 16) =
      Real.sqrt (12 * (N - 3 * n / 4) - 15 / 4) - 3 := by
    rw [matchstickPhi_eq,
      show 12 * (N - 3 * n / 4 - 1 / 16) - 3 = 12 * (N - 3 * n / 4) - 15 / 4 by ring]
  linarith

/-- Specialization of `min_sum_matchstickPhi_of_le_three_quarters` to any point in the ordered
compact domain `simplexDomain (3 * n / 4) N ℓ`. -/
theorem min_sum_matchstickPhi_on_simplexDomain {n N : ℝ} {ℓ : ℕ} {x : Fin ℓ → ℝ}
    (hn : 13 ≤ n) (hN_lo : 3 * n / 4 + 3 < N) (hN_hi : N < 6 * n / 4 - 3)
    (hx : x ∈ simplexDomain (3 * n / 4) N ℓ) :
    matchstickPhi (3 * n / 4) + matchstickPhi (N - 3 * n / 4) ≤
      ∑ i : Fin ℓ, matchstickPhi (x i) :=
  (min_sum_matchstickPhi_of_le_three_quarters hn hN_lo hN_hi hx.1 hx.2.2).1

/-- **Claim 9 contradiction (`\label{n1bound}`, `main.tex:380–424`)**: for `n ≥ 147` and
`F < (1 / 11) √(12n - 3) - 1`, no tuple `sz : Fin k → ℕ` of component sizes in `[3, 3n / 4]` with
`n - 2F ≤ ∑ sz_i ≤ n + 4F` can satisfy `∑ φ(sz_i) < (14 / 11) √(12n - 3) - 6`. -/
theorem claim9_contradiction {n F : ℕ}
    (hn : 147 ≤ n)
    (hF_ub : (F : ℝ) < (1 / 11) * Real.sqrt (12 * (n : ℝ) - 3) - 1)
    {k : ℕ} {sz : Fin k → ℕ}
    (hsz_lo : ∀ i : Fin k, 3 ≤ sz i)
    (hsz_hi : ∀ i : Fin k, (sz i : ℝ) ≤ 3 * (n : ℝ) / 4)
    (hsum_lo : n - 2 * F ≤ ∑ i : Fin k, sz i)
    (hsum_hi : ∑ i : Fin k, sz i ≤ n + 4 * F)
    (hphi_ub : (∑ i : Fin k, matchstickPhi (sz i : ℝ)) <
      (14 / 11) * Real.sqrt (12 * (n : ℝ) - 3) - 6) : False := by
  let x : Fin k → ℝ := fun i ↦ (sz i : ℝ)
  let N : ℝ := ∑ i : Fin k, x i
  let S : ℝ := Real.sqrt (12 * (n : ℝ) - 3)
  have hn_real : (147 : ℝ) ≤ n := by exact_mod_cast hn
  have hS_sq : S ^ 2 = 12 * (n : ℝ) - 3 := Real.sq_sqrt (by linarith)
  have hS_gt : (41.96 : ℝ) < S := by dsimp [S]; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hN_ge : (n : ℝ) - 2 * (F : ℝ) ≤ N := by
    have h1 : ((n - 2 * F : ℕ) : ℝ) ≤ N := by
      dsimp [N, x]; rw [← Nat.cast_sum]; exact_mod_cast hsum_lo
    have h2 : (n : ℝ) - 2 * (F : ℝ) ≤ ((n - 2 * F : ℕ) : ℝ) := by
      by_cases hle : 2 * F ≤ n
      · rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
      · have hgt : (n : ℝ) < 2 * (F : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hle
        linarith [Nat.cast_nonneg (α := ℝ) (n - 2 * F)]
    linarith
  have hN_le : N ≤ (n : ℝ) + 4 * (F : ℝ) := by
    dsimp [N, x]; rw [← Nat.cast_sum]; exact_mod_cast hsum_hi
  have hN_lo : 3 * (n : ℝ) / 4 + 3 < N := by nlinarith
  have hN_hi : N < 6 * (n : ℝ) / 4 - 3 := by nlinarith
  have hx_bounds : ∀ i : Fin k, 3 ≤ x i ∧ x i ≤ 3 * (n : ℝ) / 4 := fun i ↦
    ⟨by dsimp [x]; exact_mod_cast hsz_lo i, hsz_hi i⟩
  have hmin :=
    (min_sum_matchstickPhi_of_le_three_quarters (by linarith) hN_lo hN_hi hx_bounds rfl).2
  change (Real.sqrt 3 / 2) * S + Real.sqrt (12 * (N - 3 * (n : ℝ) / 4) - 15 / 4) - 6 ≤
    ∑ i : Fin k, matchstickPhi (sz i : ℝ) at hmin
  have hrad_lt : Real.sqrt (12 * (N - 3 * (n : ℝ) / 4) - 15 / 4) <
      (14 / 11 - Real.sqrt 3 / 2) * S := by linarith
  have hs3_lo : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcoef_sq : (14 / 11 - Real.sqrt 3 / 2) ^ 2 < 1 / 6 := by
    have hpos : 0 < 14 / 11 - Real.sqrt 3 / 2 := by
      have hs3_hi : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hub : 14 / 11 - Real.sqrt 3 / 2 < 2237 / 5500 := by linarith
    nlinarith
  have hrad_sq : 12 * (N - 3 * (n : ℝ) / 4) - 15 / 4 < (1 / 6) * S ^ 2 := by
    have harg_nonneg : 0 ≤ 12 * (N - 3 * (n : ℝ) / 4) - 15 / 4 := by linarith
    have hsq1 : 12 * (N - 3 * (n : ℝ) / 4) - 15 / 4 <
        (14 / 11 - Real.sqrt 3 / 2) ^ 2 * S ^ 2 := by
      have h0 := Real.sqrt_nonneg (12 * (N - 3 * (n : ℝ) / 4) - 15 / 4)
      have hsq_eq := Real.sq_sqrt harg_nonneg
      nlinarith
    nlinarith
  have hF_lower : (1 / 12) * S ^ 2 - 3 < 24 * (F : ℝ) := by linarith
  nlinarith [sq_nonneg (11 * S - 144)]

/-- Positive form of Claim 9 (`\label{n1bound}`, `main.tex:376`): under the boundary-sum and
vertex-cover bounds, at least one lattice component has strictly more than `3n / 4` vertices. -/
theorem exists_gt_three_quarters_of_claim9 {n F : ℕ}
    (hn : 147 ≤ n)
    (hF_ub : (F : ℝ) < (1 / 11) * Real.sqrt (12 * (n : ℝ) - 3) - 1)
    {k : ℕ} {sz : Fin k → ℕ}
    (hsz_lo : ∀ i : Fin k, 3 ≤ sz i)
    (hsum_lo : n - 2 * F ≤ ∑ i : Fin k, sz i)
    (hsum_hi : ∑ i : Fin k, sz i ≤ n + 4 * F)
    (hphi_ub : (∑ i : Fin k, matchstickPhi (sz i : ℝ)) <
      (14 / 11) * Real.sqrt (12 * (n : ℝ) - 3) - 6) :
    ∃ i : Fin k, 3 * (n : ℝ) / 4 < (sz i : ℝ) := by
  by_contra hall; push Not at hall
  exact claim9_contradiction hn hF_ub hsz_lo hall hsum_lo hsum_hi hphi_ub

/-! ### 4. Claims 10 & 12 algebraic bounds and Section 2.7 final contradiction -/

/-- Algebraic radical reduction in Claim 10 (`\label{eq1}`, `main.tex:509–511`). -/
theorem claim10_sqrt_bound {n n₁ k F : ℕ}
    (hn₁ : n₁ ≤ n) (hk_lo : 1 ≤ k) (hk_hi : k ≤ 2 * F)
    (h : Real.sqrt (12 * ((n - n₁ + k : ℕ) : ℝ) - 3) <
      3 * (k : ℝ) + Real.sqrt (12 * (n : ℝ) - 3) - Real.sqrt (12 * (n₁ : ℝ) - 3)) :
    Real.sqrt (12 * ((n - n₁ : ℕ) : ℝ)) <
      6 * (F : ℝ) + Real.sqrt (12 * (n : ℝ) - 3) - Real.sqrt (12 * (n₁ : ℝ) - 3) := by
  have hsub : ((n - n₁ : ℕ) : ℝ) = (n : ℝ) - (n₁ : ℝ) := Nat.cast_sub hn₁
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_lo
  have hkF : (k : ℝ) ≤ 2 * (F : ℝ) := by exact_mod_cast hk_hi
  have hn1_real : (n₁ : ℝ) ≤ n := by exact_mod_cast hn₁
  have hle_sqrt : Real.sqrt (12 * ((n - n₁ : ℕ) : ℝ)) ≤
      Real.sqrt (12 * ((n - n₁ + k : ℕ) : ℝ) - 3) := by
    refine Real.sqrt_le_sqrt ?_
    rw [Nat.cast_add, hsub]; linarith
  linarith

/-- Improved upper bound on `F` in Claim 12 (`\label{Fbound2}`, `main.tex:651–664`). -/
theorem claim12_excess_lt {n n₁ F b : ℕ}
    (hn : 147 ≤ n) (hn₁_pos : 1 ≤ n₁) (hn₁_le : n₁ ≤ n) (hb : 3 ≤ b)
    (hb_lt : (b : ℝ) < matchstickPhi (n : ℝ) - (F : ℝ))
    (hF_ub : (F : ℝ) < (1 / 11) * Real.sqrt (12 * (n : ℝ) - 3) - 1)
    {b_star : ℝ} (hb_star_nonneg : 0 ≤ b_star)
    (hb_star_lt : b_star < Real.sqrt (12 * (n : ℝ) - 3) - Real.sqrt (12 * (n₁ : ℝ) - 3))
    (hiso : 12 * (n : ℝ) + 6 - 6 * Real.sqrt (12 * (n : ℝ) - 3) - 6 * (F : ℝ) ≤
      ((b : ℝ) + (2 / Real.sqrt 3 - 1) * b_star) ^ 2) :
    (F : ℝ) <
      (1 / 6) * (Real.sqrt (12 * (n : ℝ) - 3) - Real.sqrt (12 * (n₁ : ℝ) - 3)) + 1 / 2 := by
  have hn_real : (147 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁_real : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁_pos
  have hn₁_le_real : (n₁ : ℝ) ≤ n := by exact_mod_cast hn₁_le
  have hb_real : (3 : ℝ) ≤ b := by exact_mod_cast hb
  rw [matchstickPhi_eq] at hb_lt
  have hS_sq0 : Real.sqrt (12 * (n : ℝ) - 3) ^ 2 = 12 * (n : ℝ) - 3 := Real.sq_sqrt (by linarith)
  have hS_pos0 : 0 < Real.sqrt (12 * (n : ℝ) - 3) := Real.sqrt_pos.mpr (by linarith)
  have hS₁_le0 : Real.sqrt (12 * (n₁ : ℝ) - 3) ≤ Real.sqrt (12 * (n : ℝ) - 3) :=
    Real.sqrt_le_sqrt (by linarith)
  have hc_bounds : 0 < 2 / Real.sqrt 3 - 1 ∧ 2 / Real.sqrt 3 - 1 < 1 / 6 := by
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs3_gt : (12 : ℝ) / 7 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    refine ⟨by rw [sub_pos, one_lt_div hs3_pos]; exact hs3_lt2, ?_⟩
    have : 2 / Real.sqrt 3 < 7 / 6 := (div_lt_div_iff₀ hs3_pos (by norm_num)).mpr (by linarith)
    linarith
  generalize Real.sqrt (12 * (n : ℝ) - 3) = S
    at hS_sq0 hS_pos0 hS₁_le0 hb_lt hF_ub hb_star_lt hiso ⊢
  generalize Real.sqrt (12 * (n₁ : ℝ) - 3) = S₁ at hS₁_le0 hb_star_lt ⊢
  generalize 2 / Real.sqrt 3 - 1 = c at hc_bounds hiso
  obtain ⟨hc_pos, hc_lt⟩ := hc_bounds
  have hlhs_pos : 0 < (b : ℝ) + c * b_star :=
    add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hc_pos.le hb_star_nonneg)
  have hrhs_gt : (b : ℝ) + c * b_star < S - 3 + c * (S - S₁) - (F : ℝ) := by
    have hmul : c * b_star < c * (S - S₁) := mul_lt_mul_of_pos_left hb_star_lt hc_pos
    linarith
  have hsq_lt : ((b : ℝ) + c * b_star) ^ 2 < (S - 3 + c * (S - S₁) - (F : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hrhs_gt hlhs_pos.le (by decide)
  have hcDF_gt : -(1 / 2 : ℝ) < c * (S - S₁) - (F : ℝ) := by
    by_contra hle; push Not at hle
    have hu_pos : 0 < S - 3 + c * (S - S₁) - (F : ℝ) := lt_trans hlhs_pos hrhs_gt
    have hu_le : S - 3 + c * (S - S₁) - (F : ℝ) ≤ S - 7 / 2 := by linarith
    have hupper_sq : (S - 3 + c * (S - S₁) - (F : ℝ)) ^ 2 ≤ (S - 7 / 2) ^ 2 :=
      pow_le_pow_left₀ hu_pos.le hu_le 2
    have hexp : 12 * (n : ℝ) + 6 - 6 * S - 6 * (F : ℝ) < S ^ 2 - 7 * S + 49 / 4 := by linarith
    linarith
  have hcD_le : c * (S - S₁) ≤ (1 / 6) * (S - S₁) :=
    mul_le_mul_of_nonneg_right hc_lt.le (sub_nonneg.mpr hS₁_le0)
  linarith

/-- **Final inductive contradiction (`main.tex:666–684`)**: combining `n₁ > 3n / 4`, `F ≥ 2`,
Claim 10, and Claim 12 yields `False`. -/
theorem conclusion_contradiction {n n₁ F : ℕ}
    (hn : 5 ≤ n) (hn₁_le : n₁ ≤ n) (hF : 2 ≤ F)
    (hn₁_gt : 3 * (n : ℝ) / 4 < (n₁ : ℝ))
    (heq1 : Real.sqrt (12 * ((n - n₁ : ℕ) : ℝ)) <
      6 * (F : ℝ) + Real.sqrt (12 * (n : ℝ) - 3) - Real.sqrt (12 * (n₁ : ℝ) - 3))
    (hF2 : (F : ℝ) <
      (1 / 6) * (Real.sqrt (12 * (n : ℝ) - 3) - Real.sqrt (12 * (n₁ : ℝ) - 3)) + 1 / 2) :
    False := by
  have hn_real : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁_le_real : (n₁ : ℝ) ≤ n := by exact_mod_cast hn₁_le
  have hF_real : (2 : ℝ) ≤ F := by exact_mod_cast hF
  have h4n₁_nat : 3 * n + 1 ≤ 4 * n₁ := by
    have hlt : (3 * n : ℕ) < (4 * n₁ : ℕ) := by
      exact_mod_cast (by linarith : 3 * (n : ℝ) < 4 * (n₁ : ℝ))
    omega
  have hn₁_ge4_real : (4 : ℝ) ≤ n₁ := by exact_mod_cast (by omega : 4 ≤ n₁)
  have h4n₁_real : 3 * (n : ℝ) + 1 ≤ 4 * (n₁ : ℝ) := by exact_mod_cast h4n₁_nat
  have hS_pos : 0 < Real.sqrt (12 * (n : ℝ) - 3) := Real.sqrt_pos.mpr (by linarith)
  have hS₁_pos : 0 < Real.sqrt (12 * (n₁ : ℝ) - 3) := Real.sqrt_pos.mpr (by linarith)
  have hR_nonneg : 0 ≤ Real.sqrt (12 * ((n - n₁ : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have hS_sq : Real.sqrt (12 * (n : ℝ) - 3) ^ 2 = 12 * (n : ℝ) - 3 := Real.sq_sqrt (by linarith)
  have hS₁_sq : Real.sqrt (12 * (n₁ : ℝ) - 3) ^ 2 = 12 * (n₁ : ℝ) - 3 :=
    Real.sq_sqrt (by linarith)
  have hR_sq : Real.sqrt (12 * ((n - n₁ : ℕ) : ℝ)) ^ 2 = 12 * ((n : ℝ) - (n₁ : ℝ)) := by
    rw [Nat.cast_sub hn₁_le]; exact Real.sq_sqrt (by linarith)
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  generalize Real.sqrt (12 * (n : ℝ) - 3) = S at hS_pos hS_sq heq1 hF2
  generalize Real.sqrt (12 * (n₁ : ℝ) - 3) = S₁ at hS₁_pos hS₁_sq heq1 hF2
  generalize Real.sqrt (12 * ((n - n₁ : ℕ) : ℝ)) = R at hR_nonneg hR_sq heq1
  generalize Real.sqrt 3 = r3 at hs3_pos hs3_gt1 hsq3
  have hD_gt9 : 9 < S - S₁ := by linarith
  have hR_lt_D : R < (7 / 3) * (S - S₁) := by linarith
  have hDS_eq : (S - S₁) * (S + S₁) = R ^ 2 := by
    have : (S - S₁) * (S + S₁) = S ^ 2 - S₁ ^ 2 := by ring
    linarith
  have hR_pos : 0 < R := by
    have hpos_sq : 0 < R ^ 2 := by
      rw [← hDS_eq]; exact mul_pos (by linarith) (by linarith)
    rcases eq_or_lt_of_le hR_nonneg with rfl | hpos
    · norm_num at hpos_sq
    · exact hpos
  have hsum_lt_R : (3 / 7) * (S + S₁) < R := by
    have hmul : R * (S + S₁) < (7 / 3) * R ^ 2 := by
      calc R * (S + S₁) < (7 / 3) * (S - S₁) * (S + S₁) :=
            mul_lt_mul_of_pos_right hR_lt_D (by linarith)
        _ = (7 / 3) * R ^ 2 := by rw [mul_assoc, hDS_eq]
    have hdiv : S + S₁ < (7 / 3) * R := lt_of_mul_lt_mul_left (by linarith) hR_pos.le
    linarith
  have hS₁_gt : (r3 / 2) * S < S₁ := by
    have hsq_gt : ((r3 / 2) * S) ^ 2 < S₁ ^ 2 := by
      have : ((r3 / 2) * S) ^ 2 = (r3 ^ 2 / 4) * S ^ 2 := by ring
      rw [this, hsq3]; linarith
    by_contra hle; push Not at hle
    have : S₁ ^ 2 ≤ ((r3 / 2) * S) ^ 2 := pow_le_pow_left₀ hS₁_pos.le hle 2
    linarith
  have hR_lt_half : R < (1 / 2) * S := by
    have hsq_lt : R ^ 2 < ((1 / 2) * S) ^ 2 := by
      have : ((1 / 2) * S) ^ 2 = S ^ 2 / 4 := by ring
      rw [this]; linarith
    by_contra hle; push Not at hle
    have : ((1 / 2) * S) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
    linarith
  have hlin : (3 / 7) * (1 + r3 / 2) * S < (1 / 2) * S := by linarith
  have hcoef : (3 / 7 : ℝ) * (1 + r3 / 2) < 1 / 2 := lt_of_mul_lt_mul_right hlin hS_pos.le
  linarith

end Papers.arxiv_2209_09800
