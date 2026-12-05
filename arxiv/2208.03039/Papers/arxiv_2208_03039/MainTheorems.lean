module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
O. G. Styrt, "Orthogonality graphs of matrices over commutative rings", arXiv:2208.03039
(2022-08-05), https://arxiv.org/abs/2208.03039. Original paper copyright (c) 2022 O. G. Styrt,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2208_03039.Diameter

/-!
# Main Diameter and Radius Theorems for Matrix Orthogonality Graphs

This module formalizes the two headline results of `main.tex`
(`Theorem \ref{main}`, `Theorem \ref{submain}`, and the criteria `\eqref{crit}` and `\eqref{cond}`)
inside `Papers.arxiv_2208_03039`, together with concrete separation examples over `ZMod 4`,
`ZMod 2 × ZMod 4`, and `ZMod 6`.

## Main declarations

- `Papers.arxiv_2208_03039.PairwiseOrthogonalTripleCondition`: condition `\eqref{crit}`,
  requiring every `a₀ ∈ Z_R` to extend to three nonzero elements `a₀, a₁, a₂` (`a₁, a₂ ≠ 0`) with
  `aᵢ * aⱼ = 0` for `i ≠ j`.
- `Papers.arxiv_2208_03039.RadiusTwoCondition`: condition `\eqref{cond}`, requiring `c ∈ R^*`
  such that `Ann(c) ∩ Ann(a) ≠ 0` for all `a ∈ Z_R`.
- `Papers.arxiv_2208_03039.orthogonalityGraph_ediam_eq_three_or_four`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_diam_eq_three_or_four`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_ediam_eq_three_iff`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_diam_eq_three_iff`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_ediam_eq_four_iff`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_diam_eq_four_iff`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_dist_scalar_le_two`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_main`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_main_edist`: full characterization of
  connectedness, diameter `∈ {3, 4}`, criterion `\eqref{crit}`, and distance `≤ 2` to a scalar
  matrix.
- `Papers.arxiv_2208_03039.orthogonalityGraph_radius_ne_top`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_two_le_radius_and_le_four`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_two_le_radius_toNat_and_le_four`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_radius_eq_two_or_three_of_tripleCrit`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_radius_toNat_eq_two_or_three_of_tripleCrit`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_radius_eq_two_iff`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_radius_toNat_eq_two_iff`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_submain`: radius bounds `2 ≤ rad ≤ 4`,
  `rad ∈ {2, 3}` under `\eqref{crit}`, and the exact `rad = 2` criterion `\eqref{cond}`.
- `Papers.arxiv_2208_03039.orthogonalityGraph_zmod_four_diam_and_radius`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_zmod_two_prod_four_diam_and_radius`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_zmod_six_diam_and_radius`: concrete rings realizing
  `(diam, rad)` in `(3, 2)`, `(4, 2)`, and `(4, {3, 4})` for all matrix sizes `n > 1`.

## Source correspondence

- Condition `\eqref{crit}` (`main.tex`, line 612):
  `Papers.arxiv_2208_03039.PairwiseOrthogonalTripleCondition`.
- `Theorem \ref{main}` (`main.tex`, lines 609–614, 864–865):
  `Papers.arxiv_2208_03039.orthogonalityGraph_ediam_eq_three_or_four`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_diam_eq_three_or_four`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_ediam_eq_three_iff`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_diam_eq_three_iff`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_dist_scalar_le_two`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_main`,
  `Papers.arxiv_2208_03039.orthogonalityGraph_main_edist`.
- Condition `\eqref{cond}` (`main.tex`, line 622):
  `Papers.arxiv_2208_03039.RadiusTwoCondition`.
- `Theorem \ref{submain}` (`main.tex`, lines 616–624, 864–889):
  - Item `(1)`:
    `Papers.arxiv_2208_03039.orthogonalityGraph_two_le_radius_and_le_four`,
    `Papers.arxiv_2208_03039.orthogonalityGraph_two_le_radius_toNat_and_le_four`.
  - Item `(2)`:
    `Papers.arxiv_2208_03039.orthogonalityGraph_radius_eq_two_or_three_of_tripleCrit`,
    `Papers.arxiv_2208_03039.orthogonalityGraph_radius_toNat_eq_two_or_three_of_tripleCrit`.
  - Item `(3)`:
    `Papers.arxiv_2208_03039.orthogonalityGraph_radius_eq_two_iff`,
    `Papers.arxiv_2208_03039.orthogonalityGraph_radius_toNat_eq_two_iff`.
  - Combined statement: `Papers.arxiv_2208_03039.orthogonalityGraph_submain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03039

section Criteria

variable (R : Type*) [CommRing R]

/-- The pairwise-orthogonal triple criterion: for every `a₀ ∈ Z_R`, there exist `a₁, a₂ ∈ R \ {0}`
such that the triple `(a₀, a₁, a₂)` satisfies `aᵢ * aⱼ = 0` for all `i ≠ j` in `Fin 3`. -/
def PairwiseOrthogonalTripleCondition : Prop :=
  ∀ a₀ ∈ twoSidedZeroDivisors R, ∃ a₁ a₂ : R,
    a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
      let a : Fin 3 → R := fun i ↦ if i = 0 then a₀ else if i = 1 then a₁ else a₂
      ∀ i j : Fin 3, i ≠ j → a i * a j = 0

/-- Definitional unfolding of `PairwiseOrthogonalTripleCondition`. -/
theorem pairwiseOrthogonalTripleCondition_def :
    PairwiseOrthogonalTripleCondition R =
      (∀ a₀ ∈ twoSidedZeroDivisors R, ∃ a₁ a₂ : R,
        a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
          let a : Fin 3 → R := fun i ↦ if i = 0 then a₀ else if i = 1 then a₁ else a₂
          ∀ i j : Fin 3, i ≠ j → a i * a j = 0) := by
  rw [PairwiseOrthogonalTripleCondition]

/-- The radius-two criterion: there exists a nonzero element `c : R` such that `Ann(c) ⊓ Ann(a)`
is nonzero for every `a ∈ Z_R`. -/
def RadiusTwoCondition : Prop :=
  ∃ c : R, c ≠ 0 ∧ ∀ a ∈ twoSidedZeroDivisors R,
    annihilatorIdeal c ⊓ annihilatorIdeal a ≠ ⊥

/-- Definitional unfolding of `RadiusTwoCondition`. -/
theorem radiusTwoCondition_def :
    RadiusTwoCondition R =
      (∃ c : R, c ≠ 0 ∧ ∀ a ∈ twoSidedZeroDivisors R,
        annihilatorIdeal c ⊓ annihilatorIdeal a ≠ ⊥) := by
  rw [RadiusTwoCondition]

variable {R}

/-- Explicit product formulation of `PairwiseOrthogonalTripleCondition`. -/
theorem pairwiseOrthogonalTripleCondition_iff_mul_eq_zero :
    PairwiseOrthogonalTripleCondition R ↔
      ∀ a₀ ∈ twoSidedZeroDivisors R,
        ∃ a₁ a₂ : R, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₀ * a₁ = 0 ∧ a₀ * a₂ = 0 ∧ a₁ * a₂ = 0 := by
  rw [pairwiseOrthogonalTripleCondition_def]
  constructor
  · intro h a₀ ha₀
    obtain ⟨a₁, a₂, ha₁, ha₂, hpair⟩ := h a₀ ha₀
    refine ⟨a₁, a₂, ha₁, ha₂, ?_, ?_, ?_⟩
    · simpa using hpair 0 1 (by decide)
    · simpa using hpair 0 2 (by decide)
    · simpa using hpair 1 2 (by decide)
  · intro h a₀ ha₀
    obtain ⟨a₁, a₂, ha₁, ha₂, h01, h02, h12⟩ := h a₀ ha₀
    refine ⟨a₁, a₂, ha₁, ha₂, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [mul_comm]

/-- `PairwiseOrthogonalTripleCondition` holds iff no zero-divisor has a zero-divisor-free
annihilator ideal. -/
theorem pairwiseOrthogonalTripleCondition_iff_not_exists_hasNoZeroDivisors :
    PairwiseOrthogonalTripleCondition R ↔
      ¬ ∃ a ∈ twoSidedZeroDivisors R, IdealHasNoZeroDivisors (annihilatorIdeal a) := by
  rw [pairwiseOrthogonalTripleCondition_iff_mul_eq_zero]
  constructor
  · rintro h ⟨a₀, ha₀, hno⟩
    obtain ⟨a₁, a₂, ha₁, ha₂, h01, h02, h12⟩ := h a₀ ha₀
    exact idealHasNoZeroDivisors_iff.mp hno a₁ (mem_annihilatorIdeal_iff.mpr h01)
      a₂ (mem_annihilatorIdeal_iff.mpr h02) ha₁ ha₂ h12
  · intro h a₀ ha₀
    have hnot : ¬ IdealHasNoZeroDivisors (annihilatorIdeal a₀) :=
      fun hno ↦ h ⟨a₀, ha₀, hno⟩
    rw [not_idealHasNoZeroDivisors_iff] at hnot
    obtain ⟨a₁, ha₁_ann, a₂, ha₂_ann, ha₁, ha₂, h12⟩ := hnot
    exact ⟨a₁, a₂, ha₁, ha₂, mem_annihilatorIdeal_iff.mp ha₁_ann,
      mem_annihilatorIdeal_iff.mp ha₂_ann, h12⟩

/-- Elementwise witness formulation of `RadiusTwoCondition`. -/
theorem radiusTwoCondition_iff_exists_mul_eq_zero :
    RadiusTwoCondition R ↔
      ∃ c : R, c ≠ 0 ∧ ∀ a ∈ twoSidedZeroDivisors R, ∃ b : R, b ≠ 0 ∧ c * b = 0 ∧ a * b = 0 := by
  rw [radiusTwoCondition_def]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall₂_congr fun a _ ↦ ?_
  rw [Submodule.ne_bot_iff]
  simp only [Submodule.mem_inf, mem_annihilatorIdeal_iff]
  exact ⟨fun ⟨b, hbc, hb0⟩ ↦ ⟨b, hb0, hbc.1, hbc.2⟩,
    fun ⟨b, hb0, hcb, hab⟩ ↦ ⟨b, ⟨hcb, hab⟩, hb0⟩⟩

end Criteria

section MainTheorems

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Extended diameter of `O(M_n(R))` is `3` or `4` whenever `Z_R ≠ {0}` and `n > 1`. -/
theorem orthogonalityGraph_ediam_eq_three_or_four
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam = 3 ∨
      (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam = 4 := by
  let _ : NeZero n := ⟨by omega⟩
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  have hge3 := three_le_orthogonalityGraph_ediam hZR hn
  have hle4 := orthogonalityGraph_ediam_le_four (R := R) (ι := Fin n) hZR
  have hne_top : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hle4
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hk] at hge3 hle4 ⊢
  norm_cast at hge3 hle4 ⊢
  omega

/-- Diameter (`ℕ`) of `O(M_n(R))` is `3` or `4` whenever `Z_R ≠ {0}` and `n > 1`. -/
theorem orthogonalityGraph_diam_eq_three_or_four
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).diam = 3 ∨
      (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).diam = 4 := by
  let _ : NeZero n := ⟨by omega⟩
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  have hge3 := three_le_orthogonalityGraph_diam hZR hn
  have hle4 := orthogonalityGraph_diam_le_four (R := R) (ι := Fin n) hZR
  omega

/-- For `n > 1` and `Z_R ≠ {0}`, `ediam O(M_n(R)) = 3` iff `PairwiseOrthogonalTripleCondition R`
holds. -/
theorem orthogonalityGraph_ediam_eq_three_iff
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam = 3 ↔
      PairwiseOrthogonalTripleCondition R := by
  let _ : NeZero n := ⟨by omega⟩
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  have hge3 := three_le_orthogonalityGraph_ediam hZR hn
  have hlt := three_lt_orthogonalityGraph_ediam_iff hZR hn
  rw [pairwiseOrthogonalTripleCondition_iff_not_exists_hasNoZeroDivisors, ← hlt]
  constructor
  · intro heq hlt3
    rw [heq] at hlt3
    exact lt_irrefl (3 : ℕ∞) hlt3
  · intro hnot
    exact le_antisymm (not_lt.mp hnot) hge3

/-- For `n > 1` and `Z_R ≠ {0}`, `diam O(M_n(R)) = 3` iff `PairwiseOrthogonalTripleCondition R`
holds. -/
theorem orthogonalityGraph_diam_eq_three_iff
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).diam = 3 ↔
      PairwiseOrthogonalTripleCondition R := by
  let _ : NeZero n := ⟨by omega⟩
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  have hle4 := orthogonalityGraph_ediam_le_four (R := R) (ι := Fin n) hZR
  have hne_top : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hle4
  rw [← orthogonalityGraph_ediam_eq_three_iff hZ hn, ← ENat.natCast_inj,
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top, Nat.cast_ofNat]

/-- For `n > 1` and `Z_R ≠ {0}`, `ediam O(M_n(R)) = 4` iff `PairwiseOrthogonalTripleCondition R`
fails. -/
theorem orthogonalityGraph_ediam_eq_four_iff
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).ediam = 4 ↔
      ¬ PairwiseOrthogonalTripleCondition R := by
  have h34 := orthogonalityGraph_ediam_eq_three_or_four hZ hn
  have h3 := orthogonalityGraph_ediam_eq_three_iff hZ hn
  constructor
  · intro h4 hcrit
    have h3' := h3.mpr hcrit
    rw [h4] at h3'
    exact (by decide : (4 : ℕ∞) ≠ 3) h3'
  · intro hncrit
    exact h34.resolve_left (fun h3' ↦ hncrit (h3.mp h3'))

/-- For `n > 1` and `Z_R ≠ {0}`, `diam O(M_n(R)) = 4` iff `PairwiseOrthogonalTripleCondition R`
fails. -/
theorem orthogonalityGraph_diam_eq_four_iff
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).diam = 4 ↔
      ¬ PairwiseOrthogonalTripleCondition R := by
  have h34 := orthogonalityGraph_diam_eq_three_or_four hZ hn
  have h3 := orthogonalityGraph_diam_eq_three_iff hZ hn
  constructor
  · intro h4 hcrit
    have h3' := h3.mpr hcrit
    omega
  · intro hncrit
    exact h34.resolve_left (fun h3' ↦ hncrit (h3.mp h3'))

/-- Every vertex of `O(M_n(R))` is reachable from and has graph distance `dist` at most `2` from
some scalar matrix `bE` (`b ∈ Z_R^*`). -/
theorem orthogonalityGraph_dist_scalar_le_two
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n)
    (A : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R)) :
    ∃ b : nonZeroTwoSidedZeroDivisors R,
      (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).Reachable A
          (@scalarVertex _ (Fin n) _ _ _ ⟨⟨0, by omega⟩⟩ b) ∧
        (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).dist A
          (@scalarVertex _ (Fin n) _ _ _ ⟨⟨0, by omega⟩⟩ b) ≤ 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  obtain ⟨b, hb⟩ := orthogonalityGraph_edist_scalar_le_two hZR A
  exact ⟨b, SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hb),
    ENat.toNat_le_of_le_natCast hb⟩

/-- Main diameter and scalar-proximity theorem (`ℕ`-metric form): if `R` is a nontrivial
commutative ring with `Z_R ≠ {0}` and `n > 1`, then `O(M_n(R))` is connected, has diameter `3` or
`4` (with `diam = 3` iff `PairwiseOrthogonalTripleCondition R` holds), and every vertex lies at
distance at most `2` from some scalar matrix `bE` (`b ∈ Z_R^*`). -/
theorem orthogonalityGraph_main
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    let G := orthogonalityGraph (Matrix (Fin n) (Fin n) R)
    G.Connected ∧
      (G.diam = 3 ∨ G.diam = 4) ∧
      (G.diam = 3 ↔ PairwiseOrthogonalTripleCondition R) ∧
      (∀ A : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R),
        ∃ b : nonZeroTwoSidedZeroDivisors R,
          G.dist A (@scalarVertex _ (Fin n) _ _ _ ⟨⟨0, by omega⟩⟩ b) ≤ 2) := by
  let _ : NeZero n := ⟨by omega⟩
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  exact ⟨orthogonalityGraph_connected hZR,
    orthogonalityGraph_diam_eq_three_or_four hZ hn,
    orthogonalityGraph_diam_eq_three_iff hZ hn,
    fun A ↦ let ⟨b, hb⟩ := orthogonalityGraph_dist_scalar_le_two hZ hn A; ⟨b, hb.2⟩⟩

/-- Main diameter and scalar-proximity theorem (extended-metric form): extended diameter
`ediam ∈ {3, 4}` and extended distance `edist ≤ 2` to a scalar matrix. -/
theorem orthogonalityGraph_main_edist
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    let G := orthogonalityGraph (Matrix (Fin n) (Fin n) R)
    G.Connected ∧
      (G.ediam = 3 ∨ G.ediam = 4) ∧
      (G.ediam = 3 ↔ PairwiseOrthogonalTripleCondition R) ∧
      (∀ A : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R),
        ∃ b : nonZeroTwoSidedZeroDivisors R,
          G.edist A (@scalarVertex _ (Fin n) _ _ _ ⟨⟨0, by omega⟩⟩ b) ≤ 2) := by
  let _ : NeZero n := ⟨by omega⟩
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  exact ⟨orthogonalityGraph_connected hZR,
    orthogonalityGraph_ediam_eq_three_or_four hZ hn,
    orthogonalityGraph_ediam_eq_three_iff hZ hn,
    fun A ↦ orthogonalityGraph_edist_scalar_le_two hZR A⟩

private lemma orthogonalityGraph_radius_le_four
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius ≤ 4 := by
  let _ : NeZero n := ⟨by omega⟩
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  obtain ⟨a₀, ha₀⟩ := hZR
  let _ : Nonempty (nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R)) :=
    ⟨scalarVertex ⟨a₀, ha₀⟩⟩
  exact SimpleGraph.radius_le_ediam.trans
    (orthogonalityGraph_ediam_le_four (R := R) (ι := Fin n) ⟨a₀, ha₀⟩)

/-- Under `Z_R ≠ {0}` and `n > 1`, `radius O(M_n(R)) ≠ ⊤`. -/
theorem orthogonalityGraph_radius_ne_top
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (orthogonalityGraph_radius_le_four hZ hn)

/-- Under `Z_R ≠ {0}` and `n > 1`, `2 ≤ radius O(M_n(R)) ≤ 4`. -/
theorem orthogonalityGraph_two_le_radius_and_le_four
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    2 ≤ (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius ∧
      (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius ≤ 4 := by
  have hle4 := orthogonalityGraph_radius_le_four hZ hn
  have hne_top : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hle4
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  have h3_le_ediam := three_le_orthogonalityGraph_ediam hZR hn
  have h3_le_2r : (3 : ℕ∞) ≤ 2 * (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius :=
    h3_le_ediam.trans SimpleGraph.ediam_le_two_mul_radius
  rw [← hk] at h3_le_2r hle4 ⊢
  norm_cast at h3_le_2r hle4 ⊢
  exact ⟨by omega, hle4⟩

/-- Under `Z_R ≠ {0}` and `n > 1`, `2 ≤ (radius O(M_n(R))).toNat ≤ 4`. -/
theorem orthogonalityGraph_two_le_radius_toNat_and_le_four
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    2 ≤ (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius.toNat ∧
      (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius.toNat ≤ 4 := by
  have h24 := orthogonalityGraph_two_le_radius_and_le_four hZ hn
  have hne_top := orthogonalityGraph_radius_ne_top hZ hn
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hk] at h24 ⊢
  simpa using h24

/-- Under `Z_R ≠ {0}`, `n > 1`, and `PairwiseOrthogonalTripleCondition R`,
`radius O(M_n(R)) ∈ {2, 3}`. -/
theorem orthogonalityGraph_radius_eq_two_or_three_of_tripleCrit
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n)
    (hcrit : PairwiseOrthogonalTripleCondition R) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius = 2 ∨
      (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius = 3 := by
  let _ : NeZero n := ⟨by omega⟩
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  obtain ⟨a₀, ha₀⟩ := hZR
  let _ : Nonempty (nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R)) :=
    ⟨scalarVertex ⟨a₀, ha₀⟩⟩
  have h2 := (orthogonalityGraph_two_le_radius_and_le_four hZ hn).1
  have h3 : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius ≤ 3 :=
    SimpleGraph.radius_le_ediam.trans ((orthogonalityGraph_ediam_eq_three_iff hZ hn).mpr hcrit).le
  have hne_top := orthogonalityGraph_radius_ne_top hZ hn
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hk] at h2 h3 ⊢
  norm_cast at h2 h3 ⊢
  omega

/-- Under `Z_R ≠ {0}`, `n > 1`, and `PairwiseOrthogonalTripleCondition R`,
`(radius O(M_n(R))).toNat ∈ {2, 3}`. -/
theorem orthogonalityGraph_radius_toNat_eq_two_or_three_of_tripleCrit
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n)
    (hcrit : PairwiseOrthogonalTripleCondition R) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius.toNat = 2 ∨
      (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius.toNat = 3 := by
  rcases orthogonalityGraph_radius_eq_two_or_three_of_tripleCrit hZ hn hcrit with h2 | h3
  · left; simp [h2]
  · right; simp [h3]

/-- Exact criterion for `radius O(M_n(R)) = 2`: under `Z_R ≠ {0}` and `n > 1`,
`radius O(M_n(R)) = 2` iff `RadiusTwoCondition R` holds. -/
theorem orthogonalityGraph_radius_eq_two_iff
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius = 2 ↔
      RadiusTwoCondition R := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hZR := twoSidedZeroDivisors_ne_singleton_zero_iff.mp hZ
  obtain ⟨a₀, ha₀⟩ := hZR
  let _ : Nonempty (nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R)) :=
    ⟨scalarVertex ⟨a₀, ha₀⟩⟩
  constructor
  · intro hrad
    obtain ⟨C, hC_ecc⟩ :=
      (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).exists_eccent_eq_radius
    rw [hrad] at hC_ecc
    have hC_le2 : ∀ A : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R),
        (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist C A ≤ 2 := fun A ↦
      SimpleGraph.edist_le_eccent.trans hC_ecc.le
    have hex : ∃ k l : Fin n, C.1 k l ≠ 0 := by
      by_contra! hall
      exact (mem_nonZeroTwoSidedZeroDivisors_iff.mp C.2).1 (Matrix.ext hall)
    obtain ⟨k, l, hckl⟩ := hex
    obtain ⟨m, hml⟩ := exists_ne l
    let σ : Equiv.Perm (Fin n) := Equiv.swap k m
    have hσk : σ k = m := Equiv.swap_apply_left k m
    refine ⟨C.1 k l, hckl, fun a ha ↦ ?_⟩
    let A : Matrix (Fin n) (Fin n) R := permSingleUpdate σ k a
    have hA_mem : A ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
      permSingleUpdate_mem_nonZeroTwoSidedZeroDivisors σ k ha
    let vA : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) := ⟨A, hA_mem⟩
    have hne : C ≠ vA := by
      intro heq
      have hkl := congrFun (congrFun (congrArg Subtype.val heq) k) l
      change C.1 k l = permSingleUpdate σ k a k l at hkl
      rw [permSingleUpdate_apply, hσk] at hkl
      simp only [hml, ↓reduceIte] at hkl
      exact hckl hkl
    have hnadj : ¬ (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).Adj C vA := by
      intro hadj
      rw [orthogonalityGraph_adj] at hadj
      obtain ⟨b, -, hCb⟩ := (isOrthogonal_permSingleUpdate_iff σ k a C.1).mp hadj.2.symm
      rw [hσk] at hCb
      have hkl := congrFun (congrFun hCb k) l
      rw [Matrix.single_apply] at hkl
      by_cases hmk : m = k ∧ k = l
      · exact hml (hmk.1.trans hmk.2)
      · simp only [hmk, ↓reduceIte] at hkl
        exact hckl hkl
    have hdist2 : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist C vA = 2 := by
      have hle := hC_le2 vA
      have hne0 : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist C vA ≠ 0 :=
        (SimpleGraph.edist_eq_zero_iff).not.mpr hne
      have hne1 : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist C vA ≠ 1 :=
        (SimpleGraph.edist_eq_one_iff_adj).not.mpr hnadj
      have hne_top : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).edist C vA ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) hle
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne_top
      rw [← hd] at hle hne0 hne1 ⊢
      norm_cast at hle hne0 hne1 ⊢
      omega
    obtain ⟨B, -, -, hCB, hBA⟩ :=
      exists_isOrthogonal_of_orthogonalityGraph_edist_eq_two hdist2
    obtain ⟨b, hb_ann, hBb⟩ := (isOrthogonal_permSingleUpdate_iff σ k a B.1).mp hBA.symm
    rw [hσk] at hBb
    have hb0 : b ≠ 0 := fun h0 ↦
      (mem_nonZeroTwoSidedZeroDivisors_iff.mp B.2).1 (by rw [hBb, h0, Matrix.single_zero])
    have hBC_mul : B.1 * C.1 = 0 := (isOrthogonal_iff.mp hCB).2
    have hml0 := congrFun (congrFun hBC_mul m) l
    rw [Matrix.mul_apply, Matrix.zero_apply, hBb] at hml0
    have hsum : ∑ t : Fin n, Matrix.single m k b m t * C.1 t l = b * C.1 k l := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro t _ ht
        simp [ht.symm]
      · intro hk_univ
        exact (hk_univ (Finset.mem_univ _)).elim
    rw [hsum] at hml0
    rw [Submodule.ne_bot_iff]
    refine ⟨b, Submodule.mem_inf.mpr ⟨mem_annihilatorIdeal_iff.mpr (mul_comm b _ ▸ hml0),
      hb_ann⟩, hb0⟩
  · rintro ⟨c, hc0, hcond⟩
    have hc_ann : annihilatorIdeal c ≠ ⊥ := by
      have h0 := hcond 0 zero_mem_twoSidedZeroDivisors
      simpa using h0
    have hc_mem : c ∈ nonZeroTwoSidedZeroDivisors R :=
      mem_nonZeroTwoSidedZeroDivisors_iff_annihilatorIdeal_ne_bot.mpr ⟨hc0, hc_ann⟩
    let vC : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
      scalarVertex ⟨c, hc_mem⟩
    have hecc : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).eccent vC ≤ 2 := by
      rw [SimpleGraph.eccent_le_iff]
      intro A
      have hdet_mem : A.1.det ∈ twoSidedZeroDivisors R :=
        (mem_nonZeroTwoSidedZeroDivisors_iff_det_mem.mp A.2).2
      have hinf := hcond A.1.det hdet_mem
      rw [Submodule.ne_bot_iff] at hinf
      obtain ⟨b, hb_inf, hb0⟩ := hinf
      rw [Submodule.mem_inf, mem_annihilatorIdeal_iff, mem_annihilatorIdeal_iff] at hb_inf
      have hbA : b ∈ detAnnihilator A.1 := mem_detAnnihilator_iff.mpr hb_inf.2
      obtain ⟨B, ⟨M, rfl⟩, hB0, hAB⟩ :=
        exists_orthogonal_in_smul_of_mem_detAnnihilator hb0 hbA
      have hCB : IsOrthogonal vC.1 (b • M) := by
        dsimp only [vC]
        rw [coe_scalarVertex, isOrthogonal_iff]
        have hbc : b * c = 0 := mul_comm b c ▸ hb_inf.1
        refine ⟨?_, ?_⟩
        · rw [Matrix.scalar_apply]
          ext i j
          rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hb_inf.1,
            zero_mul, Matrix.zero_apply]
        · rw [Matrix.scalar_apply]
          ext i j
          rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_right_comm, hbc,
            zero_mul, Matrix.zero_apply]
      have hB_mem : b • M ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) R) :=
        mem_nonZeroTwoSidedZeroDivisors_iff.mpr
          ⟨hB0, isTwoSidedZeroDivisor_of_isOrthogonal
            (mem_nonZeroTwoSidedZeroDivisors_iff.mp vC.2).1 hCB.symm⟩
      exact orthogonalityGraph_edist_le_two_of_isOrthogonal
        (y := ⟨b • M, hB_mem⟩) hCB hAB.symm
    have hle2 : (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius ≤ 2 :=
      SimpleGraph.radius_le_eccent.trans hecc
    have hge2 := (orthogonalityGraph_two_le_radius_and_le_four hZ hn).1
    exact le_antisymm hle2 hge2

/-- Exact criterion for `(radius O(M_n(R))).toNat = 2`: under `Z_R ≠ {0}` and `n > 1`,
`(radius O(M_n(R))).toNat = 2` iff `RadiusTwoCondition R` holds. -/
theorem orthogonalityGraph_radius_toNat_eq_two_iff
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius.toNat = 2 ↔
      RadiusTwoCondition R := by
  have hne_top := orthogonalityGraph_radius_ne_top hZ hn
  rw [← orthogonalityGraph_radius_eq_two_iff hZ hn, ← ENat.natCast_inj,
    ENat.natCast_toNat hne_top, Nat.cast_ofNat]

/-- Main radius theorem: for a nontrivial commutative ring `R` with `Z_R ≠ {0}` and `n > 1`,
the radius `r := (O(M_n(R))).radius` satisfies `2 ≤ r ≤ 4`, `PairwiseOrthogonalTripleCondition R`
implies `r ∈ {2, 3}`, and `r = 2 ↔ RadiusTwoCondition R`. -/
theorem orthogonalityGraph_submain
    (hZ : twoSidedZeroDivisors R ≠ {0}) {n : ℕ} (hn : 1 < n) :
    let r := (orthogonalityGraph (Matrix (Fin n) (Fin n) R)).radius
    (2 ≤ r ∧ r ≤ 4) ∧
      (PairwiseOrthogonalTripleCondition R → r = 2 ∨ r = 3) ∧
      (r = 2 ↔ RadiusTwoCondition R) :=
  ⟨orthogonalityGraph_two_le_radius_and_le_four hZ hn,
    orthogonalityGraph_radius_eq_two_or_three_of_tripleCrit hZ hn,
    orthogonalityGraph_radius_eq_two_iff hZ hn⟩

end MainTheorems

section SeparationWitnesses

/-- `ZMod 4` has zero-divisors other than `0`. -/
theorem zmod_four_twoSidedZeroDivisors_ne_singleton_zero :
    twoSidedZeroDivisors (ZMod 4) ≠ {0} := by
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  rw [twoSidedZeroDivisors_ne_singleton_zero_iff]
  refine ⟨2, mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨by decide, ?_⟩⟩
  rw [isTwoSidedZeroDivisor_iff_isLeftZeroDivisor, isLeftZeroDivisor_iff]
  exact ⟨2, by decide, by decide⟩

/-- `ZMod 4` satisfies `PairwiseOrthogonalTripleCondition`. -/
theorem zmod_four_pairwiseOrthogonalTripleCondition :
    PairwiseOrthogonalTripleCondition (ZMod 4) := by
  rw [pairwiseOrthogonalTripleCondition_iff_mul_eq_zero]
  intro a₀ ha₀
  rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
    isLeftZeroDivisor_iff] at ha₀
  have h2 : ∀ a : ZMod 4, (∃ b : ZMod 4, b ≠ 0 ∧ a * b = 0) → a * 2 = 0 := by decide
  exact ⟨2, 2, by decide, by decide, h2 a₀ ha₀, h2 a₀ ha₀, by decide⟩

/-- `ZMod 4` satisfies `RadiusTwoCondition`, witnessed by `c = 2`. -/
theorem zmod_four_radiusTwoCondition :
    RadiusTwoCondition (ZMod 4) := by
  rw [radiusTwoCondition_iff_exists_mul_eq_zero]
  refine ⟨2, by decide, fun a ha ↦ ?_⟩
  rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
    isLeftZeroDivisor_iff] at ha
  have h2 : ∀ a : ZMod 4, (∃ b : ZMod 4, b ≠ 0 ∧ a * b = 0) → a * 2 = 0 := by decide
  exact ⟨2, by decide, by decide, h2 a ha⟩

/-- For every `n > 1`, `O(M_n(ZMod 4))` is connected with `diam = 3` and `radius = 2`. -/
theorem orthogonalityGraph_zmod_four_diam_and_radius {n : ℕ} (hn : 1 < n) :
    let G := orthogonalityGraph (Matrix (Fin n) (Fin n) (ZMod 4))
    G.Connected ∧ G.diam = 3 ∧ G.radius = 2 := by
  let _ : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hZ := zmod_four_twoSidedZeroDivisors_ne_singleton_zero
  have hmain := orthogonalityGraph_main hZ hn
  refine ⟨hmain.1, hmain.2.2.1.mpr zmod_four_pairwiseOrthogonalTripleCondition, ?_⟩
  exact (orthogonalityGraph_radius_eq_two_iff hZ hn).mpr zmod_four_radiusTwoCondition

/-- `ZMod 2 × ZMod 4` has zero-divisors other than `0`. -/
theorem zmod_two_prod_four_twoSidedZeroDivisors_ne_singleton_zero :
    twoSidedZeroDivisors (ZMod 2 × ZMod 4) ≠ {0} := by
  let _ : Nontrivial (ZMod 2 × ZMod 4) := ⟨⟨(0, 0), (1, 0), by decide⟩⟩
  rw [twoSidedZeroDivisors_ne_singleton_zero_iff]
  refine ⟨(1, 0), mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨by decide, ?_⟩⟩
  rw [isTwoSidedZeroDivisor_iff_isLeftZeroDivisor, isLeftZeroDivisor_iff]
  exact ⟨(0, 1), by decide, by decide⟩

/-- `ZMod 2 × ZMod 4` fails `PairwiseOrthogonalTripleCondition`: `Ann((0, 1))` has no
zero-divisors. -/
theorem zmod_two_prod_four_not_pairwiseOrthogonalTripleCondition :
    ¬ PairwiseOrthogonalTripleCondition (ZMod 2 × ZMod 4) := by
  rw [pairwiseOrthogonalTripleCondition_iff_not_exists_hasNoZeroDivisors, not_not]
  refine ⟨(0, 1), ?_, ?_⟩
  · rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
      isLeftZeroDivisor_iff]
    exact ⟨(1, 0), by decide, by decide⟩
  · rw [idealHasNoZeroDivisors_iff]
    intro x hx y hy hx0 hy0
    rw [mem_annihilatorIdeal_iff] at hx hy
    have hno : ∀ x y : ZMod 2 × ZMod 4,
        (0, 1) * x = 0 → (0, 1) * y = 0 → x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
    exact hno x y hx hy hx0 hy0

/-- `ZMod 2 × ZMod 4` satisfies `RadiusTwoCondition`, witnessed by `c = (0, 2)`. -/
theorem zmod_two_prod_four_radiusTwoCondition :
    RadiusTwoCondition (ZMod 2 × ZMod 4) := by
  rw [radiusTwoCondition_iff_exists_mul_eq_zero]
  refine ⟨(0, 2), by decide, fun a ha ↦ ?_⟩
  rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
    isLeftZeroDivisor_iff] at ha
  have hdec : ∀ a : ZMod 2 × ZMod 4, (∃ b : ZMod 2 × ZMod 4, b ≠ 0 ∧ a * b = 0) →
      ∃ b : ZMod 2 × ZMod 4, b ≠ 0 ∧ (0, 2) * b = 0 ∧ a * b = 0 := by decide
  exact hdec a ha

/-- For every `n > 1`, `O(M_n(ZMod 2 × ZMod 4))` is connected with `diam = 4` and `radius = 2`. -/
theorem orthogonalityGraph_zmod_two_prod_four_diam_and_radius {n : ℕ} (hn : 1 < n) :
    let G := orthogonalityGraph (Matrix (Fin n) (Fin n) (ZMod 2 × ZMod 4))
    G.Connected ∧ G.diam = 4 ∧ G.radius = 2 := by
  let _ : Nontrivial (ZMod 2 × ZMod 4) := ⟨⟨(0, 0), (1, 0), by decide⟩⟩
  have hZ := zmod_two_prod_four_twoSidedZeroDivisors_ne_singleton_zero
  have hmain := orthogonalityGraph_main hZ hn
  refine ⟨hmain.1, (orthogonalityGraph_diam_eq_four_iff hZ hn).mpr
    zmod_two_prod_four_not_pairwiseOrthogonalTripleCondition, ?_⟩
  exact (orthogonalityGraph_radius_eq_two_iff hZ hn).mpr zmod_two_prod_four_radiusTwoCondition

/-- `ZMod 6` has zero-divisors other than `0`. -/
theorem zmod_six_twoSidedZeroDivisors_ne_singleton_zero :
    twoSidedZeroDivisors (ZMod 6) ≠ {0} := by
  let _ : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  rw [twoSidedZeroDivisors_ne_singleton_zero_iff]
  refine ⟨2, mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨by decide, ?_⟩⟩
  rw [isTwoSidedZeroDivisor_iff_isLeftZeroDivisor, isLeftZeroDivisor_iff]
  exact ⟨3, by decide, by decide⟩

/-- `ZMod 6` fails `PairwiseOrthogonalTripleCondition`: `Ann(2)` has no zero-divisors. -/
theorem zmod_six_not_pairwiseOrthogonalTripleCondition :
    ¬ PairwiseOrthogonalTripleCondition (ZMod 6) := by
  rw [pairwiseOrthogonalTripleCondition_iff_not_exists_hasNoZeroDivisors, not_not]
  refine ⟨2, ?_, ?_⟩
  · rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
      isLeftZeroDivisor_iff]
    exact ⟨3, by decide, by decide⟩
  · rw [idealHasNoZeroDivisors_iff]
    intro x hx y hy hx0 hy0
    rw [mem_annihilatorIdeal_iff] at hx hy
    have hno : ∀ x y : ZMod 6, 2 * x = 0 → 2 * y = 0 → x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
    exact hno x y hx hy hx0 hy0

/-- `ZMod 6` fails `RadiusTwoCondition`: no nonzero `c` has `Ann(c) ∩ Ann(a) ≠ 0` for all
`a ∈ Z_R`. -/
theorem zmod_six_not_radiusTwoCondition :
    ¬ RadiusTwoCondition (ZMod 6) := by
  let _ : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  rw [radiusTwoCondition_iff_exists_mul_eq_zero]
  rintro ⟨c, hc0, hcond⟩
  have h0 : (0 : ZMod 6) ∈ twoSidedZeroDivisors (ZMod 6) := zero_mem_twoSidedZeroDivisors
  have h2 : (2 : ZMod 6) ∈ twoSidedZeroDivisors (ZMod 6) := by
    rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
      isLeftZeroDivisor_iff]
    exact ⟨3, by decide, by decide⟩
  have h3 : (3 : ZMod 6) ∈ twoSidedZeroDivisors (ZMod 6) := by
    rw [mem_twoSidedZeroDivisors_iff, isTwoSidedZeroDivisor_iff_isLeftZeroDivisor,
      isLeftZeroDivisor_iff]
    exact ⟨2, by decide, by decide⟩
  have hnot : ∀ c : ZMod 6, c ≠ 0 →
      (∃ b : ZMod 6, b ≠ 0 ∧ c * b = 0 ∧ 0 * b = 0) →
      (∃ b : ZMod 6, b ≠ 0 ∧ c * b = 0 ∧ 2 * b = 0) →
      (∃ b : ZMod 6, b ≠ 0 ∧ c * b = 0 ∧ 3 * b = 0) → False := by decide
  exact hnot c hc0 (hcond 0 h0) (hcond 2 h2) (hcond 3 h3)

/-- For every `n > 1`, `O(M_n(ZMod 6))` is connected with `diam = 4` and `radius ∈ {3, 4}`. -/
theorem orthogonalityGraph_zmod_six_diam_and_radius {n : ℕ} (hn : 1 < n) :
    let G := orthogonalityGraph (Matrix (Fin n) (Fin n) (ZMod 6))
    G.Connected ∧ G.diam = 4 ∧ (G.radius = 3 ∨ G.radius = 4) := by
  let _ : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  have hZ := zmod_six_twoSidedZeroDivisors_ne_singleton_zero
  have hmain := orthogonalityGraph_main hZ hn
  have hsub := orthogonalityGraph_submain hZ hn
  refine ⟨hmain.1, (orthogonalityGraph_diam_eq_four_iff hZ hn).mpr
    zmod_six_not_pairwiseOrthogonalTripleCondition, ?_⟩
  have hne2 : (orthogonalityGraph (Matrix (Fin n) (Fin n) (ZMod 6))).radius ≠ 2 :=
    mt (hsub.2.2).mp zmod_six_not_radiusTwoCondition
  have hne_top := orthogonalityGraph_radius_ne_top hZ hn
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h24 := hsub.1
  rw [← hk] at h24 hne2 ⊢
  norm_cast at h24 hne2 ⊢
  omega

end SeparationWitnesses

end Papers.arxiv_2208_03039
