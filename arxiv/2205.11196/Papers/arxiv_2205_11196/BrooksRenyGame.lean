module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard von Stengel, "Zero-Sum Games and
   Linear Programming Duality", arXiv:2205.11196, https://arxiv.org/abs/2205.11196, DOI:
   https://doi.org/10.1287/moor.2022.0149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11196.BrooksRenyMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The Brooks–Reny Zero-Sum Game Theorem

This module formalizes Theorem 9 and Remark 7 from Section 9
of Bernhard von Stengel, *Zero-Sum Games and Linear Programming Duality* (`arXiv:2205.11196`),
building on the Brooks–Reny matrix definitions in
`Papers.arxiv_2205_11196.BrooksRenyMatrix`:

- **Theorem 9 (Brooks and Reny)** (`\label{t-BR}`, `brooks_reny_theorem`): proved unconditionally
  under standard Lean axioms via an extremal min-max strategy of minimum support and maximum tight
  row set, showing that `P = brooksRenyGameMatrix A b c` has game value `v ≥ 0`, with
  `(α • x*, α • y*)` primal and dual optimal and `∑ j, (α • x*) j + ∑ i, (α • y*) i ≤ α` when
  `v = 0`, and every max-min strategy `(x, y, t)` providing a separating infeasibility certificate
  `A *ᵥ x ≤ 0`, `0 ≤ x`, `0 ≤ Aᵀ *ᵥ y`, `0 ≤ y`, `c ⬝ᵥ x > b ⬝ᵥ y` when `v > 0`.
- **Non-vacuity witnesses**: explicit `Fin 1` / `Fin 2` witnesses for both Case (a) and Case (b).

## Main declarations

- `Papers.arxiv_2205_11196.brooks_reny_theorem`.
- `Papers.arxiv_2205_11196.brooks_reny_case_a_witness`,
  `Papers.arxiv_2205_11196.brooks_reny_case_b_witness`.

## Source correspondence

- `9bsum.tex` (`\label{s-adler}`, lines 2322–2433, equation
  `(\ref{mmBR})`, Theorem `\ref{t-BR}`, and Remark 7).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_11196

section BrooksRenyTheorem

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma brooksReny_scaled_feasible_of_nonpos
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {z : Convexity.StdSimplex ℝ ((n ⊕ m) ⊕ Unit)} {v : ℝ}
    (hz : IsMinMaxStrategy (brooksRenyGameMatrix A b c) z v) (hv : v ≤ 0) :
    let α := brooksRenyAlpha A b c
    let x : n → ℝ := fun j ↦ z.weights (.inl (.inl j))
    let y : m → ℝ := fun i ↦ z.weights (.inl (.inr i))
    IsPrimalFeasible A b (α • x) ∧ IsDualFeasible A c (α • y) ∧
      b ⬝ᵥ (α • y) ≤ c ⬝ᵥ (α • x) + v := by
  dsimp only
  set α := brooksRenyAlpha A b c
  have hα : 0 < α := brooksRenyAlpha_pos A b c
  let x : n → ℝ := fun j ↦ z.weights (.inl (.inl j))
  let y : m → ℝ := fun i ↦ z.weights (.inl (.inr i))
  have hrow : ∀ r, (brooksRenyGameMatrix A b c *ᵥ ⇑z.weights) r ≤ v :=
    (isMinMaxStrategy_iff.mp hz).1
  have hP : ∀ r, (brooksRenyGameMatrix A b c *ᵥ ⇑z.weights) r =
      α * (brooksRenyHatA A b c *ᵥ fun w ↦ z.weights (.inl w)) r + brooksRenyShift b c r :=
    brooksRenyGameMatrix_mulVec_of_sum_eq_one A b c z.total_of_fintype
  have hx_feas : IsPrimalFeasible A b (α • x) := by
    refine isPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ mul_nonneg hα.le (z.weights_nonneg _)⟩
    have hi := hrow (.inl (.inr i))
    rw [hP, brooksRenyHatA_mulVec_inl_inr, brooksRenyShift_inl_inr] at hi
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linarith
  have hy_feas : IsDualFeasible A c (α • y) := by
    refine isDualFeasible_iff.mpr ⟨fun j ↦ ?_, fun i ↦ mul_nonneg hα.le (z.weights_nonneg _)⟩
    have hj := hrow (.inl (.inl j))
    rw [hP, brooksRenyHatA_mulVec_inl_inl, brooksRenyShift_inl_inl] at hj
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linarith
  have hlast := hrow (.inr ())
  rw [hP, brooksRenyHatA_mulVec_inr, brooksRenyShift_inr] at hlast
  simp only [add_zero, neg_dotProduct] at hlast
  refine ⟨hx_feas, hy_feas, ?_⟩
  simp only [dotProduct_smul, smul_eq_mul]
  linarith

private lemma brooksReny_value_nonneg
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {z : Convexity.StdSimplex ℝ ((n ⊕ m) ⊕ Unit)} {v : ℝ}
    (hz : IsMinMaxStrategy (brooksRenyGameMatrix A b c) z v) :
    0 ≤ v := by
  by_contra hv_lt
  push Not at hv_lt
  obtain ⟨hx_feas, hy_feas, hgap⟩ := brooksReny_scaled_feasible_of_nonpos A b c hz hv_lt.le
  have hwd := weak_duality (A := A) hx_feas hy_feas
  linarith

private lemma brooksReny_case_a
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {z : Convexity.StdSimplex ℝ ((n ⊕ m) ⊕ Unit)}
    (hz : IsMinMaxStrategy (brooksRenyGameMatrix A b c) z 0) :
    let α := brooksRenyAlpha A b c
    let x : n → ℝ := fun j ↦ z.weights (.inl (.inl j))
    let y : m → ℝ := fun i ↦ z.weights (.inl (.inr i))
    IsPrimalOptimal A b c (α • x) ∧
    IsDualOptimal A b c (α • y) ∧
    ∑ j : n, (α • x) j + ∑ i : m, (α • y) i ≤ α := by
  dsimp only
  set α := brooksRenyAlpha A b c
  have hα : 0 < α := brooksRenyAlpha_pos A b c
  let x : n → ℝ := fun j ↦ z.weights (.inl (.inl j))
  let y : m → ℝ := fun i ↦ z.weights (.inl (.inr i))
  obtain ⟨hx_feas, hy_feas, hgap⟩ := brooksReny_scaled_feasible_of_nonpos A b c hz le_rfl
  rw [add_zero] at hgap
  have heq : c ⬝ᵥ (α • x) = b ⬝ᵥ (α • y) :=
    le_antisymm (weak_duality (A := A) hx_feas hy_feas) hgap
  have hsum : ∑ j : n, (α • x) j + ∑ i : m, (α • y) i ≤ α := by
    have htot := z.total_of_fintype
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit] at htot
    have ht0 : 0 ≤ z.weights (.inr ()) := z.weights_nonneg (.inr ())
    have hxy : ∑ j : n, x j + ∑ i : m, y i ≤ 1 := by linarith
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    nlinarith
  exact ⟨isPrimalOptimal_of_eq_dual hx_feas hy_feas heq,
    isDualOptimal_of_eq_primal hx_feas hy_feas heq, hsum⟩

private noncomputable def mkStdSimplex {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    Convexity.StdSimplex ℝ ι :=
  ⟨Finsupp.equivFunOnFinite.symm w, hw0, by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact hw1⟩

@[simp] private lemma mkStdSimplex_weights {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (i : ι) :
    (mkStdSimplex w hw0 hw1).weights i = w i := rfl

private lemma brooksReny_exists_minMax_last_pos
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) {v : ℝ}
    (hv : IsGameValue (brooksRenyGameMatrix A b c) v) (hv_pos : 0 < v) :
    ∃ z : Convexity.StdSimplex ℝ ((n ⊕ m) ⊕ Unit),
      IsMinMaxStrategy (brooksRenyGameMatrix A b c) z v ∧ 0 < z.weights (.inr ()) := by
  classical
  let I := (n ⊕ m) ⊕ Unit
  let P := brooksRenyGameMatrix A b c
  let α := brooksRenyAlpha A b c
  let hatA := brooksRenyHatA A b c
  let d := brooksRenyShift b c
  have hα : 0 < α := brooksRenyAlpha_pos A b c
  by_contra hno_pos
  push Not at hno_pos
  have hall_t0 : ∀ z : Convexity.StdSimplex ℝ I,
      IsMinMaxStrategy P z v → z.weights (.inr ()) = 0 :=
    fun z hz ↦ le_antisymm (hno_pos z hz) (z.weights_nonneg (.inr ()))
  let suppCard : Convexity.StdSimplex ℝ I → ℕ :=
    fun z ↦ (Finset.univ.filter fun k : I ↦ 0 < z.weights k).card
  let tightCard : Convexity.StdSimplex ℝ I → ℕ :=
    fun z ↦ (Finset.univ.filter fun r : I ↦ (P *ᵥ ⇑z.weights) r = v).card
  obtain ⟨z₀, hz₀⟩ := (isGameValue_iff.mp hv).1
  have hmin_supp : ∃ k_min : ℕ, (∃ z : Convexity.StdSimplex ℝ I, IsMinMaxStrategy P z v ∧
      suppCard z = k_min) ∧ ∀ z : Convexity.StdSimplex ℝ I, IsMinMaxStrategy P z v →
      k_min ≤ suppCard z := by
    let S_cards : Finset ℕ := (Finset.range (Fintype.card I + 1)).filter fun k ↦
      ∃ z : Convexity.StdSimplex ℝ I, IsMinMaxStrategy P z v ∧ suppCard z = k
    have hne : S_cards.Nonempty := ⟨suppCard z₀, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), z₀, hz₀, rfl⟩⟩
    exact ⟨S_cards.min' hne, (Finset.mem_filter.mp (S_cards.min'_mem hne)).2, fun z hz ↦
      Finset.min'_le _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), z, hz, rfl⟩)⟩
  obtain ⟨k_min, ⟨z₁, hz₁, hsupp₁⟩, hk_min⟩ := hmin_supp
  let T_cards : Finset ℕ := (Finset.range (Fintype.card I + 1)).filter fun t ↦
    ∃ z : Convexity.StdSimplex ℝ I, IsMinMaxStrategy P z v ∧ suppCard z = k_min ∧ tightCard z = t
  have hT_ne : T_cards.Nonempty := ⟨tightCard z₁, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), z₁, hz₁, hsupp₁, rfl⟩⟩
  obtain ⟨zStar, hzStar, hsuppStar, htightStar⟩ :=
    (Finset.mem_filter.mp (T_cards.max'_mem hT_ne)).2
  have hzStar_row : ∀ r, (P *ᵥ ⇑zStar.weights) r ≤ v := (isMinMaxStrategy_iff.mp hzStar).1
  have hzStar_opt : ∀ (x' : Convexity.StdSimplex ℝ I) (v' : ℝ),
      (∀ r, (P *ᵥ ⇑x'.weights) r ≤ v') → v ≤ v' := (isMinMaxStrategy_iff.mp hzStar).2
  have htight_max : ∀ z : Convexity.StdSimplex ℝ I,
      IsMinMaxStrategy P z v → suppCard z = k_min → tightCard z ≤ tightCard zStar := by
    intro z hz hsupp
    rw [htightStar]
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), z, hz, hsupp, rfl⟩)
  have htStar : zStar.weights (.inr ()) = 0 := hall_t0 zStar hzStar
  let wStar : n ⊕ m → ℝ := fun j ↦ zStar.weights (.inl j)
  have hwStar_nonneg : ∀ j, 0 ≤ wStar j := fun j ↦ zStar.weights_nonneg (.inl j)
  have hwStar_sum : ∑ j : n ⊕ m, wStar j = 1 := by
    have htot : ∑ k : (n ⊕ m) ⊕ Unit, zStar.weights k = 1 := zStar.total_of_fintype
    rw [Fintype.sum_sum_type] at htot
    simp only [Fintype.sum_unique] at htot
    change ∑ j : n ⊕ m, wStar j + zStar.weights (.inr ()) = 1 at htot
    linarith
  let Sw : Finset (n ⊕ m) := Finset.univ.filter fun j ↦ 0 < wStar j
  let T : Finset I := Finset.univ.filter fun r : I ↦ (P *ᵥ ⇑zStar.weights) r = v
  -- Step A: perturbing `zStar` toward `.inr ()` gives `v ≤ max (vecMaxNorm b) (vecMaxNorm c)`
  have hv_le_max : v ≤ max (vecMaxNorm b) (vecMaxNorm c) := by
    by_contra hlt_max
    push Not at hlt_max
    have hd_lt : ∀ r : I, d r < v := fun r ↦ (le_abs_self (d r)).trans_lt
      ((abs_brooksRenyShift_le b c r).trans_lt hlt_max)
    let slack : Finset I := Finset.univ.filter fun r : I ↦ r ∉ T
    let ε : ℝ := if hs : slack.Nonempty then
      min (1 / 2) ((slack.inf' hs fun r ↦ (v - (P *ᵥ ⇑zStar.weights) r) /
        (|d r - (P *ᵥ ⇑zStar.weights) r| + 1)) / 2)
    else 1 / 2
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hs
      · refine lt_min (by norm_num) (half_pos ?_)
        rw [Finset.lt_inf'_iff]
        intro r hr
        have hr_notT : r ∉ T := (Finset.mem_filter.mp hr).2
        have hr_lt : (P *ᵥ ⇑zStar.weights) r < v :=
          (hzStar_row r).lt_of_ne fun heq ↦ hr_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩)
        exact div_pos (sub_pos.mpr hr_lt) (by positivity)
      · norm_num
    have hε_lt_one : ε < 1 := by
      dsimp only [ε]
      split_ifs with hs
      · linarith [min_le_left (1 / 2 : ℝ)
          ((slack.inf' hs fun r ↦ (v - (P *ᵥ ⇑zStar.weights) r) /
            (|d r - (P *ᵥ ⇑zStar.weights) r| + 1)) / 2)]
      · norm_num
    let zEpsVec : I → ℝ := fun k ↦
      match k with
      | .inl j => (1 - ε) * wStar j
      | .inr () => ε
    have hzEps_nonneg : ∀ k, 0 ≤ zEpsVec k := fun k ↦ by
      rcases k with j | ⟨⟩
      · exact mul_nonneg (by linarith) (hwStar_nonneg j)
      · exact hε_pos.le
    have hzEps_sum : ∑ k : I, zEpsVec k = 1 := by
      dsimp only [I, zEpsVec]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, ← Finset.mul_sum, hwStar_sum]
      ring
    let zEps := mkStdSimplex zEpsVec hzEps_nonneg hzEps_sum
    have hrow_strict : ∀ r : I, (P *ᵥ ⇑zEps.weights) r < v := by
      intro r
      have h1 : (P *ᵥ ⇑zEps.weights) r =
          (1 - ε) * (P *ᵥ ⇑zStar.weights) r + ε * d r := by
        rw [brooksRenyGameMatrix_mulVec_of_sum_eq_one A b c zEps.total_of_fintype,
          brooksRenyGameMatrix_mulVec_of_sum_eq_one A b c zStar.total_of_fintype]
        simp only [zEps, mkStdSimplex_weights, zEpsVec]
        have hlin : (hatA *ᵥ fun w ↦ (1 - ε) * wStar w) r = (1 - ε) * (hatA *ᵥ wStar) r := by
          have hsm : (fun w ↦ (1 - ε) * wStar w) = (1 - ε) • wStar := rfl
          rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [hlin]
        change α * ((1 - ε) * (hatA *ᵥ wStar) r) + d r =
          (1 - ε) * (α * (hatA *ᵥ wStar) r + d r) + ε * d r
        ring
      rw [h1]
      by_cases hrT : r ∈ T
      · rw [(Finset.mem_filter.mp hrT).2]
        nlinarith [hd_lt r]
      · have hr_lt : (P *ᵥ ⇑zStar.weights) r < v :=
          (hzStar_row r).lt_of_ne fun heq ↦ hrT (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩)
        have hden_pos : 0 < |d r - (P *ᵥ ⇑zStar.weights) r| + 1 := by positivity
        have hr_sl : r ∈ slack := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrT⟩
        have hs_ne : slack.Nonempty := ⟨r, hr_sl⟩
        have hε_le : ε ≤ (v - (P *ᵥ ⇑zStar.weights) r) /
            (|d r - (P *ᵥ ⇑zStar.weights) r| + 1) := by
          dsimp only [ε]
          split_ifs
          have hinf := Finset.inf'_le (fun r' ↦ (v - (P *ᵥ ⇑zStar.weights) r') /
            (|d r' - (P *ᵥ ⇑zStar.weights) r'| + 1)) hr_sl
          have hpos_inf : 0 ≤ slack.inf' hs_ne fun r' ↦ (v - (P *ᵥ ⇑zStar.weights) r') /
              (|d r' - (P *ᵥ ⇑zStar.weights) r'| + 1) := by
            rw [Finset.le_inf'_iff]
            intro r' hr'
            have hr'_lt : (P *ᵥ ⇑zStar.weights) r' < v := (hzStar_row r').lt_of_ne fun heq ↦
              (Finset.mem_filter.mp hr').2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r', heq⟩)
            exact div_nonneg (sub_nonneg.mpr hr'_lt.le) (by positivity)
          exact (min_le_right _ _).trans (by linarith)
        have hmul : ε * (|d r - (P *ᵥ ⇑zStar.weights) r| + 1) ≤ v - (P *ᵥ ⇑zStar.weights) r :=
          (le_div_iff₀ hden_pos).mp hε_le
        have habs : d r - (P *ᵥ ⇑zStar.weights) r ≤ |d r - (P *ᵥ ⇑zStar.weights) r| :=
          le_abs_self _
        nlinarith
    let v' : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r : I ↦ (P *ᵥ ⇑zEps.weights) r
    have hv'_lt : v' < v := (Finset.sup'_lt_iff _).mpr fun r _ ↦ hrow_strict r
    have hv_le' : v ≤ v' := hzStar_opt zEps v' fun r ↦
      Finset.le_sup' (fun r' : I ↦ (P *ᵥ ⇑zEps.weights) r') (Finset.mem_univ r)
    linarith
  -- Step B: zero-sum kernel of `hatA` restricted to `Sw` and `T` is trivial
  have hker_trivial : ∀ u : n ⊕ m → ℝ,
      (∀ j, j ∉ Sw → u j = 0) →
      (∑ j ∈ Sw, u j = 0) →
      (∀ r ∈ T, (hatA *ᵥ u) r = 0) →
      u = 0 := by
    intro u hu_supp hu_sum hu_T
    by_contra hu_ne
    have hu_sum_all : ∑ j : n ⊕ m, u j = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ Sw) (fun j _ hj ↦ hu_supp j hj)]
      exact hu_sum
    have hex_pos : ∃ j₀ ∈ Sw, 0 < u j₀ := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ j ∈ Sw, u j = 0 := fun j hj ↦ le_antisymm (hno j hj) (by
        by_contra hlt
        push Not at hlt
        have hlt_sum : ∑ j' ∈ Sw, u j' < ∑ _j' ∈ Sw, (0 : ℝ) :=
          Finset.sum_lt_sum (fun j' hj' ↦ hno j' hj') ⟨j, hj, hlt⟩
        simp only [Finset.sum_const_zero] at hlt_sum
        linarith)
      apply hu_ne
      ext j
      by_cases hj : j ∈ Sw
      · exact hall0 j hj
      · exact hu_supp j hj
    let Pset : Finset (n ⊕ m) := Sw.filter fun j ↦ 0 < u j
    obtain ⟨j₀, hj₀Sw, hj₀_pos⟩ := hex_pos
    have hP_ne : Pset.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀Sw, hj₀_pos⟩⟩
    let lamMax : ℝ := Pset.inf' hP_ne fun j ↦ wStar j / u j
    have hlamMax_pos : 0 < lamMax := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      obtain ⟨hjSw, hju⟩ := Finset.mem_filter.mp hj
      exact div_pos (Finset.mem_filter.mp hjSw).2 hju
    let Rbad : Finset I := Finset.univ.filter fun r : I ↦ r ∉ T ∧ (hatA *ᵥ u) r < 0
    let lam : ℝ := if hR : Rbad.Nonempty then
      min lamMax (Rbad.inf' hR fun r ↦
        (v - (P *ᵥ ⇑zStar.weights) r) / (-(α * (hatA *ᵥ u) r)))
    else lamMax
    have hlam_pos : 0 < lam := by
      dsimp only [lam]
      split_ifs with hR
      · refine lt_min hlamMax_pos ?_
        rw [Finset.lt_inf'_iff]
        intro r hr
        obtain ⟨_, hr_notT, hr_neg⟩ := Finset.mem_filter.mp hr
        have hr_lt : (P *ᵥ ⇑zStar.weights) r < v :=
          (hzStar_row r).lt_of_ne (by simpa [T] using hr_notT)
        exact div_pos (sub_pos.mpr hr_lt) (neg_pos.mpr (mul_neg_of_pos_of_neg hα hr_neg))
      · exact hlamMax_pos
    have hlam_le_max : lam ≤ lamMax := by
      dsimp only [lam]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    let zNewVec : I → ℝ := fun k ↦ match k with | .inl j => wStar j - lam * u j | .inr () => 0
    have hzNew0 : ∀ k, 0 ≤ zNewVec k := fun k ↦ by
      rcases k with j | ⟨⟩
      · by_cases hjSw : j ∈ Sw
        · by_cases hju : 0 < u j
          · have hjP : j ∈ Pset := Finset.mem_filter.mpr ⟨hjSw, hju⟩
            have hle : lam ≤ wStar j / u j := hlam_le_max.trans (Finset.inf'_le _ hjP)
            have hmul : lam * u j ≤ wStar j := (le_div_iff₀ hju).mp hle
            simp only [zNewVec]; linarith
          · push Not at hju
            have hmul : lam * u j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hju
            simp only [zNewVec]; linarith [hwStar_nonneg j]
        · have hw0 : wStar j = 0 :=
            le_antisymm (not_lt.mp (by simpa [Sw] using hjSw)) (hwStar_nonneg j)
          simp [zNewVec, hw0, hu_supp j hjSw]
      · exact le_rfl
    have hzNew1 : ∑ k : I, zNewVec k = 1 := by
      dsimp only [I, zNewVec]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hwStar_sum, hu_sum_all]
      ring
    let zNew := mkStdSimplex zNewVec hzNew0 hzNew1
    have hcalc_row : ∀ r : I, (P *ᵥ ⇑zNew.weights) r =
        (P *ᵥ ⇑zStar.weights) r - lam * α * (hatA *ᵥ u) r := by
      intro r
      rw [brooksRenyGameMatrix_mulVec_of_sum_eq_one A b c zNew.total_of_fintype,
        brooksRenyGameMatrix_mulVec_of_sum_eq_one A b c zStar.total_of_fintype]
      simp only [zNew, mkStdSimplex_weights, zNewVec]
      have hlin : (hatA *ᵥ fun w ↦ wStar w - lam * u w) r =
          (hatA *ᵥ wStar) r - lam * (hatA *ᵥ u) r := by
        have hsub : (fun w ↦ wStar w - lam * u w) = wStar - lam • u := rfl
        rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin]
      change α * ((hatA *ᵥ wStar) r - lam * (hatA *ᵥ u) r) + d r =
        α * (hatA *ᵥ wStar) r + d r - lam * α * (hatA *ᵥ u) r
      ring
    have hzNew_mm : IsMinMaxStrategy P zNew v := by
      refine isMinMaxStrategy_iff.mpr ⟨fun r ↦ ?_, hzStar_opt⟩
      rw [hcalc_row]
      by_cases hrT : r ∈ T
      · rw [(Finset.mem_filter.mp hrT).2, hu_T r hrT]; ring_nf; exact le_rfl
      · by_cases hru : (hatA *ᵥ u) r < 0
        · have hrR : r ∈ Rbad := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrT, hru⟩
          have hR_ne : Rbad.Nonempty := ⟨r, hrR⟩
          have hden : 0 < -(α * (hatA *ᵥ u) r) := neg_pos.mpr (mul_neg_of_pos_of_neg hα hru)
          have hle : lam ≤ (v - (P *ᵥ ⇑zStar.weights) r) / (-(α * (hatA *ᵥ u) r)) := by
            dsimp only [lam]
            split_ifs
            exact (min_le_right _ _).trans (Finset.inf'_le (fun r' ↦
              (v - (P *ᵥ ⇑zStar.weights) r') / (-(α * (hatA *ᵥ u) r'))) hrR)
          have hmul := (le_div_iff₀ hden).mp hle
          linarith
        · push Not at hru
          have hmul : 0 ≤ lam * α * (hatA *ᵥ u) r :=
            mul_nonneg (mul_nonneg hlam_pos.le hα.le) hru
          linarith [hzStar_row r]
    by_cases hlam_eq : lam = lamMax
    · -- `lam = lamMax` strictly decreases support
      obtain ⟨j₁, hj₁P, hj₁_min⟩ := Pset.exists_min_image (fun j ↦ wStar j / u j) hP_ne
      have hj₁_eq : lam = wStar j₁ / u j₁ := hlam_eq.trans
        (le_antisymm (Finset.inf'_le _ hj₁P) (Finset.le_inf' _ _ fun j hj ↦ hj₁_min j hj))
      have hsupp_lt : suppCard zNew < suppCard zStar := by
        refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩)
        · rw [Finset.mem_filter] at hk ⊢
          refine ⟨Finset.mem_univ k, ?_⟩
          rcases k with j | ⟨⟩
          · by_cases hjSw : j ∈ Sw
            · exact (Finset.mem_filter.mp hjSw).2
            · have hw0 : wStar j = 0 :=
                le_antisymm (not_lt.mp (by simpa [Sw] using hjSw)) (hwStar_nonneg j)
              simp [zNew, zNewVec, hw0, hu_supp j hjSw] at hk
          · simp [zNew, zNewVec] at hk
        · have hmem : (.inl j₁ : I) ∈ Finset.univ.filter fun k : I ↦ 0 < zNew.weights k :=
            hsub (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁P).1).2⟩)
          rw [Finset.mem_filter] at hmem
          have hju₁ : 0 < u j₁ := (Finset.mem_filter.mp hj₁P).2
          have h0 : zNew.weights (.inl j₁) = 0 := by
            simp [zNew, zNewVec, hj₁_eq, div_mul_cancel₀ _ hju₁.ne']
          linarith [hmem.2]
      have hle_min := hk_min zNew hzNew_mm
      linarith
    · -- `lam < lamMax` preserves support and strictly enlarges tight rows
      have hlam_lt : lam < lamMax := hlam_le_max.lt_of_ne hlam_eq
      have hR_ne : Rbad.Nonempty := by
        by_contra hR_empty
        dsimp only [lam] at hlam_eq
        rw [dite_eq_right hR_empty] at hlam_eq
        exact hlam_eq rfl
      have hsupp_eq : suppCard zNew = k_min := by
        rw [← hsuppStar]
        dsimp only [suppCard, I]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases k with j | ⟨⟩
        · refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
          · by_cases hjSw : j ∈ Sw
            · exact (Finset.mem_filter.mp hjSw).2
            · have hw0 : wStar j = 0 :=
                le_antisymm (not_lt.mp (by simpa [Sw] using hjSw)) (hwStar_nonneg j)
              simp [zNew, zNewVec, hw0, hu_supp j hjSw] at hj
          · by_cases hju : 0 < u j
            · have hjP : j ∈ Pset := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hju⟩
              have hlt : lam < wStar j / u j := hlam_lt.trans_le (Finset.inf'_le _ hjP)
              have hmul : lam * u j < wStar j := (lt_div_iff₀ hju).mp hlt
              simp only [zNew, mkStdSimplex_weights, zNewVec]
              linarith
            · push Not at hju
              have hmul : lam * u j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hju
              simp only [zNew, mkStdSimplex_weights, zNewVec]
              linarith
        · simp only [zNew, mkStdSimplex_weights, zNewVec, htStar, lt_self_iff_false]
      obtain ⟨r₁, hr₁R, hr₁_min⟩ := Rbad.exists_min_image
        (fun r ↦ (v - (P *ᵥ ⇑zStar.weights) r) / (-(α * (hatA *ᵥ u) r))) hR_ne
      have hr₁_eq : lam =
          (v - (P *ᵥ ⇑zStar.weights) r₁) / (-(α * (hatA *ᵥ u) r₁)) := by
        have hinf_eq : (Rbad.inf' hR_ne fun r ↦
            (v - (P *ᵥ ⇑zStar.weights) r) / (-(α * (hatA *ᵥ u) r))) =
            (v - (P *ᵥ ⇑zStar.weights) r₁) / (-(α * (hatA *ᵥ u) r₁)) :=
          le_antisymm (Finset.inf'_le _ hr₁R) (Finset.le_inf' _ _ fun r hr ↦ hr₁_min r hr)
        have hmin_eq : lam = Rbad.inf' hR_ne fun r ↦
            (v - (P *ᵥ ⇑zStar.weights) r) / (-(α * (hatA *ᵥ u) r)) := by
          dsimp only [lam] at hlam_lt ⊢
          split_ifs at hlam_lt ⊢
          exact min_eq_right ((min_lt_iff.mp hlam_lt).resolve_left (lt_irrefl _)).le
        exact hmin_eq.trans hinf_eq
      have htight_lt : tightCard zStar < tightCard zNew := by
        refine Finset.card_lt_card (Finset.ssubset_def.mpr ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩)
        · rw [Finset.mem_filter] at hr ⊢
          refine ⟨Finset.mem_univ r, ?_⟩
          rw [hcalc_row, hr.2, hu_T r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr.2⟩)]
          ring
        · obtain ⟨_, hr₁_notT, hr₁_neg⟩ := Finset.mem_filter.mp hr₁R
          have hmem : r₁ ∈ Finset.univ.filter fun r : I ↦ (P *ᵥ ⇑zStar.weights) r = v := by
            refine hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, ?_⟩)
            rw [hcalc_row]
            have hden : -(α * (hatA *ᵥ u) r₁) ≠ 0 :=
              (neg_pos.mpr (mul_neg_of_pos_of_neg hα hr₁_neg)).ne'
            have hmul : lam * (-(α * (hatA *ᵥ u) r₁)) = v - (P *ᵥ ⇑zStar.weights) r₁ := by
              rw [hr₁_eq, div_mul_cancel₀ _ hden]
            linarith
          exact hr₁_notT hmem
      have hle_tight := htight_max zNew hzNew_mm hsupp_eq
      linarith
  -- Step C: analyze `hatA` restricted to `T × Sw`
  let k := Sw.card
  let eSw : Fin k ≃ {j // j ∈ Sw} := Sw.equivFin.symm
  let cols : Fin k ↪ n ⊕ m := ⟨fun a ↦ (eSw a).1, fun a₁ a₂ h ↦ eSw.injective (Subtype.ext h)⟩
  let B : Matrix {r // r ∈ T} (Fin k) ℝ := Matrix.of fun r a ↦ hatA r.1 (cols a)
  by_cases hspan : ∃ yT : {r // r ∈ T} → ℝ, Bᵀ *ᵥ yT = fun _ : Fin k ↦ 1
  · -- Subcase C1: `1` is in the row span of `B`, so `B` has full column rank `k`
    obtain ⟨yT, hyT⟩ := hspan
    have hB_inj : Function.Injective B.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u1 hu1
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu1
      let u : n ⊕ m → ℝ := fun j ↦ if hj : j ∈ Sw then u1 (eSw.symm ⟨j, hj⟩) else 0
      have hu_supp : ∀ j, j ∉ Sw → u j = 0 := fun j hj ↦ dite_eq_right hj
      have hu_T : ∀ r ∈ T, (hatA *ᵥ u) r = 0 := by
        intro r hr
        have hsum : (hatA *ᵥ u) r = (B *ᵥ u1) ⟨r, hr⟩ := by
          simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, cols]
          rw [← Finset.sum_subset (Finset.subset_univ Sw) (fun j _ hj ↦ by simp [hu_supp j hj])]
          refine (Finset.sum_coe_sort Sw (fun j ↦ hatA r j * u j)).symm.trans ?_
          refine Fintype.sum_equiv eSw.symm _ _ fun s ↦ ?_
          dsimp only [u]
          split_ifs with h
          · congr 1; exact congrArg (hatA r) (congrArg Subtype.val (eSw.apply_symm_apply s)).symm
          · exact False.elim (h s.2)
        rw [hsum, hu1, Pi.zero_apply]
      have hu_sum : ∑ j ∈ Sw, u j = 0 := by
        have hsum1 : ∑ j ∈ Sw, u j = ∑ a : Fin k, u1 a := by
          refine (Finset.sum_coe_sort Sw u).symm.trans ?_
          refine Fintype.sum_equiv eSw.symm (fun s : {j // j ∈ Sw} ↦ u s.1) u1 fun s ↦ ?_
          dsimp only [u]
          split_ifs with h
          · rfl
          · exact False.elim (h s.2)
        rw [hsum1]
        have hdot : (fun _ : Fin k ↦ (1 : ℝ)) ⬝ᵥ u1 = 0 := by
          rw [← hyT, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hu1, dotProduct_zero]
        simpa [dotProduct] using hdot
      have hu0 := hker_trivial u hu_supp hu_sum hu_T
      ext a
      have ha := congrFun hu0 (cols a)
      dsimp only [u, cols] at ha
      split_ifs at ha with h
      · change u1 (eSw.symm (eSw a)) = 0 at ha
        rwa [Equiv.symm_apply_apply] at ha
      · exact False.elim (h (eSw a).2)
    have hB_rank : B.rank = k := by
      have hfin := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [LinearMap.ker_eq_bot.mpr hB_inj, finrank_bot, add_zero, Module.finrank_pi,
        Fintype.card_fin] at hfin
      exact hfin
    obtain ⟨rowsT, colsK, hdet⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_of_eq hB_rank.symm)
    let rows : Fin k ↪ I := ⟨fun a ↦ (rowsT a).1,
      fun a₁ a₂ h ↦ rowsT.injective (Subtype.ext h)⟩
    let cols' : Fin k ↪ n ⊕ m := colsK.trans cols
    let W : Matrix (Fin k) (Fin k) ℝ := hatA.submatrix rows cols'
    have hW_eq : W = B.submatrix rowsT colsK := rfl
    have hW_unit : IsUnit W.det := by
      rw [hW_eq]
      exact Ne.isUnit hdet
    have hk_le_r : k ≤ hatA.rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rows, cols', hW_eq ▸ hdet⟩
    have hW_inv_le : matrixMaxNorm W⁻¹ ≤ maxSubmatrixInvNorm hatA :=
      matrixMaxNorm_inv_le_maxSubmatrixInvNorm hatA rows cols' hW_unit
    let ePerm : Fin k ≃ Fin k := Equiv.ofBijective colsK
      ((Fintype.bijective_iff_injective_and_card colsK).mpr ⟨colsK.injective, rfl⟩)
    let wTil : Fin k → ℝ := fun a ↦ wStar (cols' a)
    have hsum_restrict : ∀ f : n ⊕ m → ℝ, (∀ j, j ∉ Sw → f j = 0) →
        ∑ a : Fin k, f (cols' a) = ∑ j : n ⊕ m, f j := by
      intro f hf0
      have h1 : ∑ a : Fin k, f (cols' a) = ∑ a : Fin k, f (cols a) :=
        Fintype.sum_equiv ePerm _ _ fun a ↦ rfl
      have h2 : ∑ a : Fin k, f (cols a) = ∑ s : {j // j ∈ Sw}, f s.1 :=
        Fintype.sum_equiv eSw (fun a ↦ f (cols a)) (fun s : {j // j ∈ Sw} ↦ f s.1) fun _ ↦ rfl
      rw [h1, h2, Finset.sum_coe_sort Sw f,
        Finset.sum_subset (Finset.subset_univ Sw) (fun j _ hj ↦ hf0 j hj)]
    have hwStar_supp : ∀ j, j ∉ Sw → wStar j = 0 := fun j hj ↦
      le_antisymm (not_lt.mp (by simpa [Sw] using hj)) (hwStar_nonneg j)
    have hwTil_sum : ∑ a : Fin k, wTil a = 1 :=
      (hsum_restrict wStar hwStar_supp).trans hwStar_sum
    have hWw : W *ᵥ wTil = fun a : Fin k ↦ α⁻¹ * (v - d (rows a)) := by
      ext a
      have hrT : rows a ∈ T := (rowsT a).2
      have hreq : (P *ᵥ ⇑zStar.weights) (rows a) = v := (Finset.mem_filter.mp hrT).2
      rw [brooksRenyGameMatrix_mulVec_of_sum_eq_one A b c zStar.total_of_fintype] at hreq
      have hhat : (hatA *ᵥ fun w ↦ zStar.weights (.inl w)) (rows a) = (W *ᵥ wTil) a := by
        simp only [Matrix.mulVec, dotProduct, W, Matrix.submatrix_apply, wTil, wStar]
        exact (hsum_restrict (fun j ↦ hatA (rows a) j * wStar j)
          (fun j hj ↦ by simp [hwStar_supp j hj])).symm
      rw [hhat] at hreq
      have hα_ne : α ≠ 0 := hα.ne'
      calc (W *ᵥ wTil) a = α⁻¹ * (α * (W *ᵥ wTil) a) := by field_simp [hα_ne]
        _ = α⁻¹ * (v - d (rows a)) := by congr 1; linarith
    have hwTil_eq : wTil = W⁻¹ *ᵥ fun a : Fin k ↦ α⁻¹ * (v - d (rows a)) := by
      rw [← hWw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW_unit, Matrix.one_mulVec]
    have hα_eq : α = ∑ a : Fin k, ∑ b' : Fin k, W⁻¹ a b' * (v - d (rows b')) := by
      have h1 : α * ∑ a : Fin k, wTil a =
          ∑ a : Fin k, ∑ b' : Fin k, W⁻¹ a b' * (v - d (rows b')) := by
        conv_lhs => rw [hwTil_eq]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
        have hα_ne : α ≠ 0 := hα.ne'
        calc α * (W⁻¹ a b' * (α⁻¹ * (v - d (rows b'))))
            = (α * α⁻¹) * (W⁻¹ a b' * (v - d (rows b'))) := by ring
          _ = W⁻¹ a b' * (v - d (rows b')) := by rw [mul_inv_cancel₀ hα_ne, one_mul]
      rwa [hwTil_sum, mul_one] at h1
    let Mmax := max (vecMaxNorm b) (vecMaxNorm c)
    have hMmax_nonneg : 0 ≤ Mmax := (vecMaxNorm_nonneg b).trans (le_max_left _ _)
    have hterm_le : ∀ (a b' : Fin k),
        W⁻¹ a b' * (v - d (rows b')) ≤ maxSubmatrixInvNorm hatA * (2 * Mmax) := by
      intro a b'
      have h1 : |W⁻¹ a b'| ≤ maxSubmatrixInvNorm hatA :=
        (abs_apply_le_matrixMaxNorm W⁻¹ a b').trans hW_inv_le
      have h2 : |v - d (rows b')| ≤ 2 * Mmax := by
        calc |v - d (rows b')| ≤ |v| + |d (rows b')| := abs_sub v (d (rows b'))
          _ = v + |d (rows b')| := by rw [abs_of_pos hv_pos]
          _ ≤ Mmax + Mmax := add_le_add hv_le_max (abs_brooksRenyShift_le b c (rows b'))
          _ = 2 * Mmax := by ring
      calc W⁻¹ a b' * (v - d (rows b')) ≤ |W⁻¹ a b' * (v - d (rows b'))| := le_abs_self _
        _ = |W⁻¹ a b'| * |v - d (rows b')| := abs_mul _ _
        _ ≤ maxSubmatrixInvNorm hatA * (2 * Mmax) :=
            mul_le_mul h1 h2 (abs_nonneg _) (maxSubmatrixInvNorm_nonneg hatA)
    have hsum_le : α ≤ (k : ℝ) ^ 2 * (maxSubmatrixInvNorm hatA * (2 * Mmax)) := by
      rw [hα_eq]
      calc ∑ a : Fin k, ∑ b' : Fin k, W⁻¹ a b' * (v - d (rows b'))
          ≤ ∑ _a : Fin k, ∑ _b' : Fin k, maxSubmatrixInvNorm hatA * (2 * Mmax) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b' _ ↦ hterm_le a b'
        _ = (k : ℝ) ^ 2 * (maxSubmatrixInvNorm hatA * (2 * Mmax)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
            ring
    have hk_sq : (k : ℝ) ^ 2 ≤ (hatA.rank : ℝ) ^ 2 := by gcongr
    have hbound : (k : ℝ) ^ 2 * (maxSubmatrixInvNorm hatA * (2 * Mmax)) ≤
        2 * (hatA.rank : ℝ) ^ 2 * Mmax * maxSubmatrixInvNorm hatA := by
      have hnonneg : 0 ≤ maxSubmatrixInvNorm hatA * (2 * Mmax) :=
        mul_nonneg (maxSubmatrixInvNorm_nonneg hatA) (mul_nonneg zero_le_two hMmax_nonneg)
      calc (k : ℝ) ^ 2 * (maxSubmatrixInvNorm hatA * (2 * Mmax))
          ≤ (hatA.rank : ℝ) ^ 2 * (maxSubmatrixInvNorm hatA * (2 * Mmax)) :=
            mul_le_mul_of_nonneg_right hk_sq hnonneg
        _ = 2 * (hatA.rank : ℝ) ^ 2 * Mmax * maxSubmatrixInvNorm hatA := by ring
    have hα_def : α = 2 * (hatA.rank : ℝ) ^ 2 * Mmax * maxSubmatrixInvNorm hatA + 1 :=
      brooksRenyAlpha_def A b c
    linarith
  · -- Subcase C2: `1` is not in the row span of `B`, giving `u` with `B *ᵥ u = 0` and `1ᵀ u = 1`
    obtain ⟨u0, hu0B, hu0_dot⟩ := (Matrix.not_exists_mulVec_eq_iff Bᵀ (fun _ : Fin k ↦ 1)).mp hspan
    have hBu0 : B *ᵥ u0 = 0 := by
      ext r
      have hr := congrFun hu0B r
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hr ⊢
      exact (Finset.sum_congr rfl fun r' _ ↦ mul_comm _ _).trans hr
    have hsum0_ne : ∑ a : Fin k, u0 a ≠ 0 := by
      intro h0
      simp only [dotProduct, mul_one, h0] at hu0_dot
      norm_num at hu0_dot
    let σ : ℝ := ∑ a : Fin k, u0 a
    let u1 : Fin k → ℝ := fun a ↦ σ⁻¹ * u0 a
    have hBu1 : B *ᵥ u1 = 0 := by
      have h1 : u1 = σ⁻¹ • u0 := rfl
      rw [h1, Matrix.mulVec_smul, hBu0, smul_zero]
    have hsum_u1 : ∑ a : Fin k, u1 a = 1 := by
      simp only [u1, ← Finset.mul_sum, σ, inv_mul_cancel₀ hsum0_ne]
    let u : n ⊕ m → ℝ := fun j ↦ if hj : j ∈ Sw then u1 (eSw.symm ⟨j, hj⟩) else 0
    have hu_supp : ∀ j, j ∉ Sw → u j = 0 := fun j hj ↦ dite_eq_right hj
    have hu_sum : ∑ j : n ⊕ m, u j = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ Sw) (fun j _ hj ↦ hu_supp j hj)]
      refine (Finset.sum_coe_sort Sw u).symm.trans ?_
      have heq : ∑ s : {j // j ∈ Sw}, u s.1 = ∑ a : Fin k, u1 a :=
        Fintype.sum_equiv eSw.symm _ _ fun s ↦ by
          dsimp only [u]
          split_ifs with h
          · rfl
          · exact False.elim (h s.2)
      rw [heq, hsum_u1]
    have hu_T : ∀ r ∈ T, (hatA *ᵥ u) r = 0 := by
      intro r hr
      have hsum : (hatA *ᵥ u) r = (B *ᵥ u1) ⟨r, hr⟩ := by
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, cols]
        rw [← Finset.sum_subset (Finset.subset_univ Sw) (fun j _ hj ↦ by simp [hu_supp j hj])]
        refine (Finset.sum_coe_sort Sw (fun j ↦ hatA r j * u j)).symm.trans ?_
        refine Fintype.sum_equiv eSw.symm _ _ fun s ↦ ?_
        dsimp only [u]
        split_ifs with h
        · congr 1; exact congrArg (hatA r) (congrArg Subtype.val (eSw.apply_symm_apply s)).symm
        · exact False.elim (h s.2)
      rw [hsum, hBu1, Pi.zero_apply]
    -- Perturb `zStar = (wStar, 0)` to `zEps = (wStar - ε u, ε)` for small `ε > 0`
    let slack : Finset I := Finset.univ.filter fun r : I ↦ r ∉ T
    let bndCoord : ℝ := if hSw : Sw.Nonempty then
      Sw.inf' hSw fun j ↦ wStar j / (|u j| + 1) else 1
    let bndRow : ℝ := if hsl : slack.Nonempty then
      slack.inf' hsl fun r ↦ (v - (P *ᵥ ⇑zStar.weights) r) / (α * |(hatA *ᵥ u) r| + 1) else 1
    let ε : ℝ := min (1 / 2) (min bndCoord bndRow)
    have hbndCoord_pos : 0 < bndCoord := by
      dsimp only [bndCoord]
      split_ifs with hSw
      · rw [Finset.lt_inf'_iff]
        intro j hj
        exact div_pos (Finset.mem_filter.mp hj).2 (by positivity)
      · exact zero_lt_one
    have hbndRow_pos : 0 < bndRow := by
      dsimp only [bndRow]
      split_ifs with hsl
      · rw [Finset.lt_inf'_iff]
        intro r hr
        have hr_lt : (P *ᵥ ⇑zStar.weights) r < v :=
          (hzStar_row r).lt_of_ne (by simpa [T] using (Finset.mem_filter.mp hr).2)
        exact div_pos (sub_pos.mpr hr_lt) (by positivity)
      · exact zero_lt_one
    have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min hbndCoord_pos hbndRow_pos)
    let zEpsVec : I → ℝ := fun idx ↦ match idx with | .inl j => wStar j - ε * u j | .inr () => ε
    have hzEps0 : ∀ idx, 0 ≤ zEpsVec idx := fun idx ↦ by
      rcases idx with j | ⟨⟩
      · by_cases hjSw : j ∈ Sw
        · have hSw_ne : Sw.Nonempty := ⟨j, hjSw⟩
          have hle : ε ≤ wStar j / (|u j| + 1) := by
            have h1 : ε ≤ bndCoord :=
              (min_le_right (1 / 2 : ℝ) (min bndCoord bndRow)).trans (min_le_left bndCoord bndRow)
            dsimp only [bndCoord] at h1
            split_ifs at h1
            exact h1.trans (Finset.inf'_le (fun j' ↦ wStar j' / (|u j'| + 1)) hjSw)
          have hmul : ε * (|u j| + 1) ≤ wStar j := (le_div_iff₀ (by positivity)).mp hle
          have habs : u j ≤ |u j| := le_abs_self _
          simp only [zEpsVec]
          nlinarith
        · have hw0 : wStar j = 0 :=
            le_antisymm (not_lt.mp (by simpa [Sw] using hjSw)) (hwStar_nonneg j)
          simp [zEpsVec, hw0, hu_supp j hjSw]
      · exact hε_pos.le
    have hzEps1 : ∑ idx : I, zEpsVec idx = 1 := by
      dsimp only [I, zEpsVec]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hwStar_sum, hu_sum]
      ring
    let zEps := mkStdSimplex zEpsVec hzEps0 hzEps1
    have hzEps_mm : IsMinMaxStrategy P zEps v := by
      refine isMinMaxStrategy_iff.mpr ⟨fun r ↦ ?_, hzStar_opt⟩
      have hcalc : (P *ᵥ ⇑zEps.weights) r =
          (P *ᵥ ⇑zStar.weights) r - ε * α * (hatA *ᵥ u) r := by
        rw [brooksRenyGameMatrix_mulVec_of_sum_eq_one A b c zEps.total_of_fintype,
          brooksRenyGameMatrix_mulVec_of_sum_eq_one A b c zStar.total_of_fintype]
        simp only [zEps, mkStdSimplex_weights, zEpsVec]
        have hlin : (hatA *ᵥ fun w ↦ wStar w - ε * u w) r =
            (hatA *ᵥ wStar) r - ε * (hatA *ᵥ u) r := by
          have hsub : (fun w ↦ wStar w - ε * u w) = wStar - ε • u := rfl
          rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hlin]
        change α * ((hatA *ᵥ wStar) r - ε * (hatA *ᵥ u) r) + d r =
          α * (hatA *ᵥ wStar) r + d r - ε * α * (hatA *ᵥ u) r
        ring
      rw [hcalc]
      by_cases hrT : r ∈ T
      · rw [(Finset.mem_filter.mp hrT).2, hu_T r hrT]; ring_nf; exact le_rfl
      · have hr_sl : r ∈ slack := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrT⟩
        have hsl_ne : slack.Nonempty := ⟨r, hr_sl⟩
        have hle : ε ≤ (v - (P *ᵥ ⇑zStar.weights) r) / (α * |(hatA *ᵥ u) r| + 1) := by
          have h1 : ε ≤ bndRow := (min_le_right _ _).trans (min_le_right bndCoord bndRow)
          dsimp only [bndRow] at h1
          split_ifs at h1
          exact h1.trans (Finset.inf'_le (fun r' ↦
            (v - (P *ᵥ ⇑zStar.weights) r') / (α * |(hatA *ᵥ u) r'| + 1)) hr_sl)
        have hmul : ε * (α * |(hatA *ᵥ u) r| + 1) ≤ v - (P *ᵥ ⇑zStar.weights) r :=
          (le_div_iff₀ (by positivity)).mp hle
        have habs : -(hatA *ᵥ u) r ≤ |(hatA *ᵥ u) r| := neg_le_abs _
        have hmul2 : ε * α * (-(hatA *ᵥ u) r) ≤ ε * α * |(hatA *ᵥ u) r| :=
          mul_le_mul_of_nonneg_left habs (mul_nonneg hε_pos.le hα.le)
        linarith
    have ht_pos : 0 < zEps.weights (.inr ()) := hε_pos
    linarith [hno_pos zEps hzEps_mm]

private lemma brooksReny_case_b
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) {v : ℝ}
    (hv : IsGameValue (brooksRenyGameMatrix A b c) v) (hv_pos : 0 < v)
    {z : Convexity.StdSimplex ℝ ((n ⊕ m) ⊕ Unit)}
    (hz : IsMaxMinStrategy (brooksRenyGameMatrix A b c) z v) :
    let x : n → ℝ := fun j ↦ z.weights (.inl (.inl j))
    let y : m → ℝ := fun i ↦ z.weights (.inl (.inr i))
    (∀ i, (A *ᵥ x) i ≤ 0) ∧ (∀ j, 0 ≤ x j) ∧
    (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ (∀ i, 0 ≤ y i) ∧
    b ⬝ᵥ y < c ⬝ᵥ x ∧
    ((¬ ∃ x', IsPrimalFeasible A b x') ∨ (¬ ∃ y', IsDualFeasible A c y')) := by
  dsimp only
  set P := brooksRenyGameMatrix A b c
  set α := brooksRenyAlpha A b c
  have hα : 0 < α := brooksRenyAlpha_pos A b c
  obtain ⟨zStar, hzStar, htStar⟩ := brooksReny_exists_minMax_last_pos A b c hv hv_pos
  have hz_col : ∀ k, v ≤ (⇑z.weights ᵥ* P) k := (isMaxMinStrategy_iff.mp hz).1
  have hzStar_row : ∀ r, (P *ᵥ ⇑zStar.weights) r ≤ v := (isMinMaxStrategy_iff.mp hzStar).1
  let x : n → ℝ := fun j ↦ z.weights (.inl (.inl j))
  let y : m → ℝ := fun i ↦ z.weights (.inl (.inr i))
  let t : ℝ := z.weights (.inr ())
  -- Complementary slackness between `z` (max-min) and `zStar` (min-max)
  have hcs_sum : ∑ k, ((⇑z.weights ᵥ* P) k - v) * zStar.weights k = 0 := by
    have hnonneg : 0 ≤ ∑ k, ((⇑z.weights ᵥ* P) k - v) * zStar.weights k :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (sub_nonneg.mpr (hz_col k)) (zStar.weights_nonneg k)
    have hle : ∑ k, ((⇑z.weights ᵥ* P) k - v) * zStar.weights k ≤ 0 := by
      have hexp : ∑ k, ((⇑z.weights ᵥ* P) k - v) * zStar.weights k =
          (⇑z.weights) ⬝ᵥ (P *ᵥ ⇑zStar.weights) - v := by
        calc ∑ k, ((⇑z.weights ᵥ* P) k - v) * zStar.weights k
            = ∑ k, (⇑z.weights ᵥ* P) k * zStar.weights k - ∑ k, v * zStar.weights k := by
              simp only [sub_mul, Finset.sum_sub_distrib]
          _ = (⇑z.weights ᵥ* P) ⬝ᵥ (⇑zStar.weights) - v * ∑ k, zStar.weights k := by
              simp only [dotProduct, ← Finset.mul_sum]
          _ = (⇑z.weights) ⬝ᵥ (P *ᵥ ⇑zStar.weights) - v := by
              rw [← Matrix.dotProduct_mulVec, zStar.total_of_fintype, mul_one]
      rw [hexp]
      have hdot : (⇑z.weights) ⬝ᵥ (P *ᵥ ⇑zStar.weights) ≤ v := by
        calc (⇑z.weights) ⬝ᵥ (P *ᵥ ⇑zStar.weights)
            ≤ ∑ r, z.weights r * v := Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (hzStar_row r) (z.weights_nonneg r)
          _ = v := by rw [← Finset.sum_mul, z.total_of_fintype, one_mul]
      linarith
    exact le_antisymm hle hnonneg
  have hcs_last : ((⇑z.weights ᵥ* P) (.inr ()) - v) * zStar.weights (.inr ()) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (hz_col k)) (zStar.weights_nonneg k)).mp hcs_sum
      (.inr ()) (Finset.mem_univ _)
  have hlast_eq : c ⬝ᵥ x - b ⬝ᵥ y = v := by
    have h0 := (mul_eq_zero.mp hcs_last).resolve_right htStar.ne'
    rw [brooksRenyGameMatrix_vecMul_inr] at h0
    linarith
  have hcol_x : ∀ j, α * c j * t ≤ α * (Aᵀ *ᵥ y) j := fun j ↦ by
    have hj := hz_col (.inl (.inl j))
    rw [brooksRenyGameMatrix_vecMul_inl_inl] at hj
    change v ≤ (c ⬝ᵥ x - b ⬝ᵥ y) + α * (Aᵀ *ᵥ y) j - α * c j * t at hj
    linarith
  have hcol_y : ∀ i, α * (A *ᵥ x) i ≤ α * b i * t := fun i ↦ by
    have hi := hz_col (.inl (.inr i))
    rw [brooksRenyGameMatrix_vecMul_inl_inr] at hi
    change v ≤ (c ⬝ᵥ x - b ⬝ᵥ y) - α * (A *ᵥ x) i + α * b i * t at hi
    linarith
  have ht0 : t = 0 := by
    by_contra hne
    have ht : 0 < t := (z.weights_nonneg (.inr ())).lt_of_ne' hne
    have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
    have hx_feas : IsPrimalFeasible A b (t⁻¹ • x) := by
      refine isPrimalFeasible_iff.mpr
        ⟨fun i ↦ ?_, fun j ↦ mul_nonneg ht_inv.le (z.weights_nonneg _)⟩
      have hi : (A *ᵥ x) i ≤ b i * t := by nlinarith [hcol_y i]
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc t⁻¹ * (A *ᵥ x) i ≤ t⁻¹ * (b i * t) := mul_le_mul_of_nonneg_left hi ht_inv.le
        _ = b i := by field_simp [ht.ne']
    have hy_feas : IsDualFeasible A c (t⁻¹ • y) := by
      refine isDualFeasible_iff.mpr
        ⟨fun j ↦ ?_, fun i ↦ mul_nonneg ht_inv.le (z.weights_nonneg _)⟩
      have hj : c j * t ≤ (Aᵀ *ᵥ y) j := by nlinarith [hcol_x j]
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc c j = t⁻¹ * (c j * t) := by field_simp [ht.ne']
        _ ≤ t⁻¹ * (Aᵀ *ᵥ y) j := mul_le_mul_of_nonneg_left hj ht_inv.le
    have hwd := weak_duality (A := A) hx_feas hy_feas
    simp only [dotProduct_smul, smul_eq_mul] at hwd
    have hstrict : t⁻¹ * (b ⬝ᵥ y) < t⁻¹ * (c ⬝ᵥ x) :=
      mul_lt_mul_of_pos_left (by linarith) ht_inv
    linarith
  have hAx0 : ∀ i, (A *ᵥ x) i ≤ 0 := fun i ↦ by
    have hi := hcol_y i
    rw [ht0, mul_zero] at hi
    nlinarith
  have hAy0 : ∀ j, 0 ≤ (Aᵀ *ᵥ y) j := fun j ↦ by
    have hj := hcol_x j
    rw [ht0, mul_zero] at hj
    nlinarith
  refine ⟨hAx0, fun j ↦ z.weights_nonneg _, hAy0, fun i ↦ z.weights_nonneg _, by linarith, ?_⟩
  rcases lt_or_ge (b ⬝ᵥ y) 0 with hby | hby
  · left
    rintro ⟨x', hx'⟩
    obtain ⟨hx'1, hx'2⟩ := isPrimalFeasible_iff.mp hx'
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ x' ≤ b ⬝ᵥ y :=
      calc (Aᵀ *ᵥ y) ⬝ᵥ x' = y ⬝ᵥ (A *ᵥ x') := by
            rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        _ ≤ y ⬝ᵥ b := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hx'1 i) (z.weights_nonneg _)
        _ = b ⬝ᵥ y := dotProduct_comm y b
    have h2 : 0 ≤ (Aᵀ *ᵥ y) ⬝ᵥ x' :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hAy0 j) (hx'2 j)
    linarith
  · right
    have hcx : 0 < c ⬝ᵥ x := by linarith
    rintro ⟨y', hy'⟩
    obtain ⟨hy'1, hy'2⟩ := isDualFeasible_iff.mp hy'
    have h1 : c ⬝ᵥ x ≤ y' ⬝ᵥ (A *ᵥ x) :=
      calc c ⬝ᵥ x ≤ (Aᵀ *ᵥ y') ⬝ᵥ x := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hy'1 j) (z.weights_nonneg _)
        _ = y' ⬝ᵥ (A *ᵥ x) := by
            rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    have h2 : y' ⬝ᵥ (A *ᵥ x) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy'2 i) (hAx0 i)
    linarith

/-- **Theorem 9 (Brooks and Reny)** (`\label{t-BR}`, lines 2322–2375 & Remark 7, lines 2400–2409):
the Brooks–Reny zero-sum game `P = brooksRenyGameMatrix A b c` has unique game value `v ≥ 0`, and:
- **(a)** if `v = 0`, then for every min-max strategy `z* = (x*, y*, t*)` of `P`, `(α • x*, α • y*)`
  is a pair of optimal solutions to `(P)` and `(D)` satisfying
  `∑ j, (α • x*) j + ∑ i, (α • y*) i ≤ α`;
- **(b)** if `v > 0`, then every max-min strategy `z = (x, y, t)` of `P` satisfies `A *ᵥ x ≤ 0`,
  `0 ≤ x`, `0 ≤ Aᵀ *ᵥ y`, `0 ≤ y`, and `c ⬝ᵥ x > b ⬝ᵥ y`, certifying that at least one of `(P)` or
  `(D)` is infeasible. -/
theorem brooks_reny_theorem (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    ∃ v : ℝ, IsGameValue (brooksRenyGameMatrix A b c) v ∧ 0 ≤ v ∧
      (v = 0 → ∀ zStar : Convexity.StdSimplex ℝ ((n ⊕ m) ⊕ Unit),
        IsMinMaxStrategy (brooksRenyGameMatrix A b c) zStar 0 →
        let α := brooksRenyAlpha A b c
        let xStar : n → ℝ := fun j ↦ zStar.weights (.inl (.inl j))
        let yStar : m → ℝ := fun i ↦ zStar.weights (.inl (.inr i))
        IsPrimalOptimal A b c (α • xStar) ∧
        IsDualOptimal A b c (α • yStar) ∧
        ∑ j : n, (α • xStar) j + ∑ i : m, (α • yStar) i ≤ α) ∧
      (0 < v → ∀ z : Convexity.StdSimplex ℝ ((n ⊕ m) ⊕ Unit),
        IsMaxMinStrategy (brooksRenyGameMatrix A b c) z v →
        let x : n → ℝ := fun j ↦ z.weights (.inl (.inl j))
        let y : m → ℝ := fun i ↦ z.weights (.inl (.inr i))
        (∀ i, (A *ᵥ x) i ≤ 0) ∧ (∀ j, 0 ≤ x j) ∧
        (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ (∀ i, 0 ≤ y i) ∧
        b ⬝ᵥ y < c ⬝ᵥ x ∧
        ((¬ ∃ x', IsPrimalFeasible A b x') ∨ (¬ ∃ y', IsDualFeasible A c y'))) := by
  obtain ⟨v, hv, _⟩ := minimax_theorem (brooksRenyGameMatrix A b c)
  obtain ⟨z₀, hz₀⟩ := (isGameValue_iff.mp hv).1
  have hv_nonneg : 0 ≤ v := brooksReny_value_nonneg A b c hz₀
  exact ⟨v, hv, hv_nonneg,
    fun hv0 zStar hzStar ↦ brooksReny_case_a A b c hzStar,
    fun hv_pos z hz ↦ brooksReny_case_b A b c hv hv_pos hz⟩

end BrooksRenyTheorem

/-! ### Concrete `Fin 1` / `Fin 2` non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete `Fin 1 × Fin 2` non-vacuity witness for Theorem 9 Case (a) (`v = 0`):
for `max (x_0 + 2 x_1)` subject to `x_0 + x_1 ≤ 1`, `x ≥ 0`, the Brooks–Reny game has value `0`
and an explicit min-max strategy recovering the primal optimal `![0, 1]` and dual optimal `![2]`.
-/
theorem brooks_reny_case_a_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let b : Fin 1 → ℝ := ![1]
    let c : Fin 2 → ℝ := ![1, 2]
    IsGameValue (brooksRenyGameMatrix A b c) 0 ∧
    ∃ zStar : Convexity.StdSimplex ℝ ((Fin 2 ⊕ Fin 1) ⊕ Unit),
      IsMinMaxStrategy (brooksRenyGameMatrix A b c) zStar 0 ∧
      brooksRenyAlpha A b c • (fun j ↦ zStar.weights (.inl (.inl j))) = ![0, 1] ∧
      brooksRenyAlpha A b c • (fun i ↦ zStar.weights (.inl (.inr i))) = ![2] := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  set b : Fin 1 → ℝ := ![1]
  set c : Fin 2 → ℝ := ![1, 2]
  set P := brooksRenyGameMatrix A b c
  set α := brooksRenyAlpha A b c
  have hα_pos : 0 < α := brooksRenyAlpha_pos A b c
  have hα_ge : 5 ≤ α := by
    have hnorm_b : vecMaxNorm b = 1 := by rw [vecMaxNorm_of_nonempty]; simp [b]
    have hnorm_c : vecMaxNorm c = 2 := by
      rw [vecMaxNorm_of_nonempty]; simp [c, Fin.univ_succ]
    let rows1 : Fin 1 ↪ (Fin 2 ⊕ Fin 1) ⊕ Unit :=
      ⟨fun _ ↦ .inl (.inr 0), fun a b _ ↦ Subsingleton.elim a b⟩
    let cols1 : Fin 1 ↪ Fin 2 ⊕ Fin 1 :=
      ⟨fun _ ↦ .inl 0, fun a b _ ↦ Subsingleton.elim a b⟩
    let W1 : Matrix (Fin 1) (Fin 1) ℝ := (brooksRenyHatA A b c).submatrix rows1 cols1
    have hW1_eq : W1 = 1 := by
      ext i j; fin_cases i; fin_cases j
      change brooksRenyHatA A b c (.inl (.inr 0)) (.inl 0) = 1; simp [A]
    have hW1_unit : IsUnit W1.det := by rw [hW1_eq]; simp
    have h1_le_r : 1 ≤ (brooksRenyHatA A b c).rank := by
      have hdet : W1.det ≠ 0 := by rw [hW1_eq]; simp
      exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rows1, cols1, hdet⟩
    have h1_le_inv : 1 ≤ maxSubmatrixInvNorm (brooksRenyHatA A b c) := by
      have hle :=
        matrixMaxNorm_inv_le_maxSubmatrixInvNorm (brooksRenyHatA A b c) rows1 cols1 hW1_unit
      have hnormW1 : (1 : ℝ) ≤ matrixMaxNorm W1⁻¹ := by
        simpa [show W1⁻¹ = 1 by rw [hW1_eq]; simp] using abs_apply_le_matrixMaxNorm W1⁻¹ 0 0
      linarith
    have hr_real : (1 : ℝ) ≤ ((brooksRenyHatA A b c).rank : ℝ) := by exact_mod_cast h1_le_r
    rw [show α = brooksRenyAlpha A b c from rfl, brooksRenyAlpha_def, hnorm_b, hnorm_c,
      show max (1 : ℝ) 2 = 2 by norm_num]
    nlinarith [sq_nonneg (((brooksRenyHatA A b c).rank : ℝ) - 1)]
  let zVec : (Fin 2 ⊕ Fin 1) ⊕ Unit → ℝ := fun k ↦
    match k with
    | .inl (.inl 0) => 0
    | .inl (.inl 1) => α⁻¹
    | .inl (.inr 0) => 2 * α⁻¹
    | .inr () => 1 - 3 * α⁻¹
  have hz0 : ∀ k, 0 ≤ zVec k := fun k ↦ by
    rcases k with (j | i) | ⟨⟩
    · fin_cases j <;> dsimp [zVec] <;> positivity
    · fin_cases i; dsimp [zVec]; positivity
    · dsimp [zVec]
      have hinv : 3 * α⁻¹ ≤ 1 := by
        calc 3 * α⁻¹ = 3 / α := (div_eq_mul_inv 3 α).symm
          _ ≤ 1 := (div_le_one hα_pos).mpr (by linarith)
      linarith
  have hz1 : ∑ k, zVec k = 1 := by
    dsimp only [zVec]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique, Fin.default_eq_zero]
    ring
  let zStar := mkStdSimplex zVec hz0 hz1
  have hw_x0 : zStar.weights (.inl (.inl 0)) = 0 := rfl
  have hw_x1 : zStar.weights (.inl (.inl 1)) = α⁻¹ := rfl
  have hw_y0 : zStar.weights (.inl (.inr 0)) = 2 * α⁻¹ := rfl
  have hPzStar : ∀ r, (P *ᵥ ⇑zStar.weights) r ≤ 0 := fun r ↦ by
    rw [brooksRenyGameMatrix_mulVec_of_sum_eq_one A b c zStar.total_of_fintype]
    rcases r with (j | i) | ⟨⟩
    · fin_cases j
      · rw [brooksRenyHatA_mulVec_inl_inl, brooksRenyShift_inl_inl]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_one, hw_y0, A, c]
        change α * -(1 * (2 * α⁻¹)) + 1 ≤ 0
        have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_pos.ne'
        have hle : 5 * α⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hα_pos]; exact hα_ge
        linarith [show α * -(1 * (2 * α⁻¹)) = -2 * (α * α⁻¹) by ring]
      · rw [brooksRenyHatA_mulVec_inl_inl, brooksRenyShift_inl_inl]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_one, hw_y0, A, c]
        change α * -(1 * (2 * α⁻¹)) + 2 ≤ 0
        have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_pos.ne'
        linarith [show α * -(1 * (2 * α⁻¹)) = -2 * (α * α⁻¹) by ring]
    · fin_cases i
      rw [brooksRenyHatA_mulVec_inl_inr, brooksRenyShift_inl_inr]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw_x0, hw_x1, A, b]
      change α * (1 * 0 + 1 * α⁻¹) + -1 ≤ 0
      have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_pos.ne'
      linarith [show α * (1 * 0 + 1 * α⁻¹) = α * α⁻¹ by ring]
    · rw [brooksRenyHatA_mulVec_inr, brooksRenyShift_inr]
      simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, hw_x0, hw_x1, hw_y0, b, c,
        Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
      exact le_rfl
  obtain ⟨v, hv, hv_nonneg, _, _⟩ := brooks_reny_theorem A b c
  have hv0 : v = 0 := by
    obtain ⟨z_mm, hz_mm⟩ := (isGameValue_iff.mp hv).1
    linarith [(isMinMaxStrategy_iff.mp hz_mm).2 zStar 0 hPzStar]
  rw [hv0] at hv
  have hzStar_mm : IsMinMaxStrategy P zStar 0 :=
    isMinMaxStrategy_iff.mpr ⟨hPzStar, fun x' v' h' ↦ by
      obtain ⟨z_mm, hz_mm⟩ := (isGameValue_iff.mp hv).1
      exact (isMinMaxStrategy_iff.mp hz_mm).2 x' v' h'⟩
  refine ⟨hv, zStar, hzStar_mm, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [zStar, zVec, b, mul_inv_cancel₀ hα_pos.ne']
  · ext i; fin_cases i
    simp only [Pi.smul_apply, smul_eq_mul, zStar, mkStdSimplex_weights, zVec]
    field_simp [hα_pos.ne']; rfl

/-- Concrete `Fin 2 × Fin 1` non-vacuity witness for Theorem 9 Case (b) (`v > 0`):
for the infeasible primal LP `max x_0` subject to `x_0 ≤ 1` and `-x_0 ≤ -2` (`x_0 ≥ 2`), the
Brooks–Reny game has strictly positive value `v > 0`, and any max-min strategy certifies primal
infeasibility. -/
theorem brooks_reny_case_b_witness :
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let b : Fin 2 → ℝ := ![1, -2]
    let c : Fin 1 → ℝ := ![1]
    ∃ v : ℝ, IsGameValue (brooksRenyGameMatrix A b c) v ∧ 0 < v ∧
      ∃ z : Convexity.StdSimplex ℝ ((Fin 1 ⊕ Fin 2) ⊕ Unit),
        IsMaxMinStrategy (brooksRenyGameMatrix A b c) z v ∧
        let x : Fin 1 → ℝ := fun j ↦ z.weights (.inl (.inl j))
        let y : Fin 2 → ℝ := fun i ↦ z.weights (.inl (.inr i))
        (∀ i, (A *ᵥ x) i ≤ 0) ∧ (∀ j, 0 ≤ x j) ∧
        (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ (∀ i, 0 ≤ y i) ∧
        b ⬝ᵥ y < c ⬝ᵥ x ∧
        (¬ ∃ x', IsPrimalFeasible A b x') := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
  set b : Fin 2 → ℝ := ![1, -2]
  set c : Fin 1 → ℝ := ![1]
  have hnoP : ¬ ∃ x' : Fin 1 → ℝ, IsPrimalFeasible A b x' := by
    rintro ⟨x', hx'⟩
    obtain ⟨hx'1, -⟩ := isPrimalFeasible_iff.mp hx'
    have h0 := hx'1 0
    have h1 := hx'1 1
    simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul] at h0 h1
    linarith
  obtain ⟨v, hv, hv_nonneg, hcase_a, hcase_b⟩ := brooks_reny_theorem A b c
  have hv_pos : 0 < v := by
    refine hv_nonneg.lt_of_ne' fun hv0 ↦ ?_
    have hv' : IsGameValue (brooksRenyGameMatrix A b c) 0 := hv0 ▸ hv
    obtain ⟨zStar, hzStar⟩ := (isGameValue_iff.mp hv').1
    obtain ⟨hxopt, -, -⟩ := hcase_a hv0 zStar hzStar
    exact hnoP ⟨_, (isPrimalOptimal_iff.mp hxopt).1⟩
  obtain ⟨z, hz⟩ := (isGameValue_iff.mp hv).2
  obtain ⟨hAx, hx0, hAy, hy0, hlt, _⟩ := hcase_b hv_pos z hz
  exact ⟨v, hv, hv_pos, z, hz, hAx, hx0, hAy, hy0, hlt, hnoP⟩

end NonVacuityWitnesses

end Papers.arxiv_2205_11196
