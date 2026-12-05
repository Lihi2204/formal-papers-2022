module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Holmes, Thomas S. Salisbury,
   "Percolation of terraces, and enhancements for the orthant model", arXiv:2208.13115,
   https://arxiv.org/abs/2208.13115, DOI: https://doi.org/10.1090/btran/220. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13115.LocalModification

import Mathlib.Tactic.FinCases

/-!
# Proof-Step Counterexamples and Non-Vacuity Witness for `prop:modification`

Formalizes the two compiling finite counterexamples to intermediate proof claims in Section 3.2
(`prop:modification`) of Holmes and Salisbury, *Percolation of terraces, and enhancements for the
orthant model* (`arXiv:2208.13115`), together with a concrete non-vacuity witness for
`exists_localModification_pivotal_mem_sublatticeVd` on $\mathbb{Z}^2$.

## Main declarations

- `Papers.«arxiv-2208.13115».propModification_line1407_counterexample`: witness showing that a
  pivotal site $u \in \mathcal{P}_M(\omega_R) \setminus (V_d \cup o_+)$ need not satisfy
  $u - n e_j \in R$ for any $j$.
- `Papers.«arxiv-2208.13115».propModification_line1434_counterexample`: witness showing that for
  $i = i_1$, $v = u + e_{i_1} - e_j \in A$ need not belong to $\bar{\Delta}$.
- `Papers.«arxiv-2208.13115».localModification_witness_fin2`: concrete non-vacuity witness on
  $\mathbb{Z}^2$.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`, Section 3.2):
  - `\label{prop:modification}` (proof-step errata witnesses and $\mathbb{Z}^2$ witness).

## Formalization notes

Two intermediate claims in the proof of Proposition 42 (`prop:modification`) in
`Enhancements_Final.tex`
(`arXiv:2208.13115`, Section 3.2) do not hold unconditionally under its hypotheses and are
formally disproved by `propModification_line1407_counterexample` (line 1407: using
$u - 2 e_j \in R$ instead of $u - n e_j \in R$ repairs the index selection) and
`propModification_line1434_counterexample` (line 1434: branching on whether $v \in \bar{\Delta}$
repairs the $i = i_1$ case); see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

open Combinatorics.Grid ProbabilityTheory SimpleGraph

/-! ### Proof-Step Counterexamples and Non-Vacuity Witness -/

section CounterexamplesAndWitness

private lemma mem_cubeBox_two {N : ℕ} {x : Fin 2 → ℤ} :
    x ∈ cubeBox 2 N ↔ -(N : ℤ) ≤ x 0 ∧ x 0 ≤ N ∧ -(N : ℤ) ≤ x 1 ∧ x 1 ≤ N := by
  rw [mem_cubeBox, Fin.forall_fin_two]; tauto

private lemma halfOrthantClusterIn_two_neg0_box {N : ℕ} {ω : SiteConfig 2} (a₀ a₁ : ℤ) (k : ℕ)
    (hk : -(N : ℤ) ≤ a₀ - (k : ℤ) ∧ a₀ ≤ N ∧ -(N : ℤ) ≤ a₁ ∧ a₁ ≤ N)
    (hok : ∀ r : ℕ, r < k → ω ![a₀ - (r : ℤ), a₁] = false) :
    ![a₀ - (k : ℤ), a₁] ∈ halfOrthantClusterIn (cubeBox 2 N) ω ![a₀, a₁] := by
  rcases hk with ⟨h1, h2, h3, h4⟩
  have heq : ∀ r : ℕ, ![a₀, a₁] - (r : ℤ) • stdBasis 0 = ![a₀ - (r : ℤ), a₁] := fun r ↦ by
    ext m; fin_cases m <;> simp [stdBasis_apply]
  have hp := halfOrthantClusterIn_sub_smul_stdBasis (R := cubeBox 2 N) ![a₀, a₁] 0 k
    (fun r hr ↦ by rw [heq r]; exact ⟨mem_cubeBox_two.mpr (by simp; omega), hok r hr⟩)
    (by rw [heq k]; exact mem_cubeBox_two.mpr (by simp; omega))
  rwa [heq k] at hp

private lemma halfOrthantClusterIn_two_neg1_box {N : ℕ} {ω : SiteConfig 2} (a₀ a₁ : ℤ) (k : ℕ)
    (hk : -(N : ℤ) ≤ a₀ ∧ a₀ ≤ N ∧ -(N : ℤ) ≤ a₁ - (k : ℤ) ∧ a₁ ≤ N)
    (hok : ∀ r : ℕ, r < k → ω ![a₀, a₁ - (r : ℤ)] = false) :
    ![a₀, a₁ - (k : ℤ)] ∈ halfOrthantClusterIn (cubeBox 2 N) ω ![a₀, a₁] := by
  rcases hk with ⟨h1, h2, h3, h4⟩
  have heq : ∀ r : ℕ, ![a₀, a₁] - (r : ℤ) • stdBasis 1 = ![a₀, a₁ - (r : ℤ)] := fun r ↦ by
    ext m; fin_cases m <;> simp [stdBasis_apply]
  have hp := halfOrthantClusterIn_sub_smul_stdBasis (R := cubeBox 2 N) ![a₀, a₁] 1 k
    (fun r hr ↦ by rw [heq r]; exact ⟨mem_cubeBox_two.mpr (by simp; omega), hok r hr⟩)
    (by rw [heq k]; exact mem_cubeBox_two.mpr (by simp; omega))
  rwa [heq k] at hp

/-- Witness showing that at line 1407 in the proof of `prop:modification`
(`Enhancements_Final.tex`, `arXiv:2208.13115`), with $d = 2$, $n = 8 > \rho_2 + 4 = 7$,
$M = 9$, $N = 10$, $u = (-9, -8)$, and $\omega(z) = \mathrm{true} \iff z_0 + z_1 = -17$, all
hypotheses of Case II and line 1407 hold ($u \in \mathcal{P}_M(\omega_R) \setminus V_2$,
$o \notin \bar{Q}$, $u \notin o_+$, $u \notin \mathbf{1}_+$, and $u \notin S = (-M\mathbf{1})_-$),
yet no coordinate $j \in \mathrm{Fin}\,2$ satisfies $u - n e_j \in R$. -/
theorem propModification_line1407_counterexample :
    let n : ℕ := 8
    let M : ℕ := 9
    let N : ℕ := 10
    let u : Fin 2 → ℤ := ![(-9 : ℤ), (-8 : ℤ)]
    let ω : SiteConfig 2 := fun z ↦ decide (z 0 + z 1 = -17)
    sublatticePrime 2 + 4 < n ∧ n < M ∧ M < N ∧
      IsPivotalFor (cubeBox 2 N) 0 (-(M : ℤ) • onesVec 2) u ω ∧
      u ∉ sublatticeVd 2 ∧ (0 : Fin 2 → ℤ) ∉ localCubeBox 2 (n - 2) u N ∧ u ∉ upperCone 0 ∧
      u ∉ upperCone (onesVec 2) ∧ ¬ u ≤ -(M : ℤ) • onesVec 2 ∧
      ¬ ∃ j : Fin 2, u - (n : ℤ) • stdBasis j ∈ cubeBox 2 N := by
  intro n M N u ω
  have huR : u ∈ cubeBox 2 N := mem_cubeBox_two.mpr (by decide)
  have hpiv : IsPivotalFor (cubeBox 2 N) 0 (-(M : ℤ) • onesVec 2) u ω := by
    let Λ : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | z 0 + z 1 = -17}
    let P : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | -17 ≤ z 0 + z 1}
    have hP : IsGoodSet P := by
      refine ⟨fun w i ↦ ⟨-17 - (w 0 + w 1), ?_⟩, isSolidAbove_iff.mpr fun z hz w hzw ↦ by
        have h0 : z 0 ≤ w 0 := hzw 0; have h1 : z 1 ≤ w 1 := hzw 1
        change -17 ≤ z 0 + z 1 at hz; change -17 ≤ w 0 + w 1; linarith,
        fun i w ↦ ⟨-17 - (w 0 + w 1), fun k hk ↦ ?_⟩⟩
      · change -17 ≤ (w + (-17 - (w 0 + w 1)) • stdBasis i) 0 +
          (w + (-17 - (w 0 + w 1)) • stdBasis i) 1; fin_cases i <;> simp <;> omega
      · change -17 ≤ (w + k • stdBasis i) 0 + (w + k • stdBasis i) 1 at hk
        fin_cases i <;> simp at hk <;> omega
    have hΛ_eq : Λ = terraceOf P := by
      ext z; rw [mem_terraceOf_iff_of_isGoodSet hP]; simp only [Λ, P, Set.mem_ofPred_eq]
      refine ⟨fun hz ↦ ⟨by omega, 0, by simp; omega⟩,
        fun ⟨_, i, hi⟩ ↦ by fin_cases i <;> simp at hi <;> omega⟩
    have hω_true : setCoord ω u true = ω := by
      ext z; by_cases hz : z = u
      · subst hz; simp [ω, u]
      · exact setCoord_of_ne ω true hz
    have hω_sub : Λ ⊆ omega1 (setCoord ω u true) := fun z hz ↦ by
      rw [hω_true, mem_omega1]; exact decide_eq_true hz
    have hdisj : Disjoint (halfOrthantClusterIn (cubeBox 2 N) (setCoord ω u true) 0)
        (Set.Iic (-(M : ℤ) • onesVec 2)) := by
      rw [Set.disjoint_left]; intro w hw hws
      obtain ⟨z, hz, hzw⟩ := halfOrthantCluster_subset_upperClosureZ_of_terrace ⟨P, hP, hΛ_eq⟩
        hω_sub ⟨u, rfl, fun i ↦ by fin_cases i <;> decide⟩
        (envClusterIn_subset_envCluster _ _ _ _ _ hw)
      have h0 : z 0 ≤ w 0 := hzw 0; have h1 : z 1 ≤ w 1 := hzw 1
      have hs0 : w 0 ≤ -9 := by simpa [M] using hws 0
      have hs1 : w 1 ≤ -9 := by simpa [M] using hws 1
      have hsum : z 0 + z 1 = -17 := hz; linarith
    have hreach : ¬ Disjoint (halfOrthantClusterIn (cubeBox 2 N) (setCoord ω u false) 0)
        (Set.Iic (-(M : ℤ) • onesVec 2)) := by
      let ω0 := setCoord ω u false
      have h0_eq : (0 : Fin 2 → ℤ) = ![(0 : ℤ), (0 : ℤ)] := by decide
      have h_to_p1 : ![(-9 : ℤ), (0 : ℤ)] ∈ halfOrthantClusterIn (cubeBox 2 N) ω0 0 := by
        have hp := halfOrthantClusterIn_two_neg0_box (N := N) (ω := ω0) 0 0 9 (by decide)
          fun r _ ↦ by
            have hne : ![(0 : ℤ) - (r : ℤ), (0 : ℤ)] ≠ u := fun h ↦ by
              have h1 := congr_fun h 1; simp [u] at h1
            dsimp only [ω0]; rw [setCoord_of_ne ω false hne]; simp [ω]; omega
        rwa [← h0_eq, show (0 : ℤ) - (9 : ℕ) = -9 by decide] at hp
      have h_to_u : u ∈ halfOrthantClusterIn (cubeBox 2 N) ω0 ![(-9 : ℤ), (0 : ℤ)] := by
        have hp := halfOrthantClusterIn_two_neg1_box (N := N) (ω := ω0) (-9) 0 8 (by decide)
          fun r hr ↦ by
            have hne : ![(-9 : ℤ), (0 : ℤ) - (r : ℤ)] ≠ u := fun h ↦ by
              have h1 := congr_fun h 1; simp [u] at h1; omega
            dsimp only [ω0]; rw [setCoord_of_ne ω false hne]; simp [ω]; omega
        rwa [show ![(-9 : ℤ), (0 : ℤ) - (8 : ℕ)] = u by decide] at hp
      have h_to_s : -(M : ℤ) • onesVec 2 ∈ halfOrthantClusterIn (cubeBox 2 N) ω0 u := by
        refine Relation.ReflTransGen.single
          ⟨huR, neg_M_onesVec_mem_cubeBox (by decide : 9 ≤ 10), ?_⟩
        have hs := halfOrthantStep_sub_single (setCoord_same ω u false) 1
        have heq : u - stdBasis 1 = -(M : ℤ) • onesVec 2 := by ext m; fin_cases m <;> decide
        rwa [← stdBasis_def, heq] at hs
      exact Set.not_disjoint_iff.mpr ⟨-(M : ℤ) • onesVec 2,
        envClusterIn_trans h_to_p1 (envClusterIn_trans h_to_u h_to_s), Set.mem_Iic.mpr le_rfl⟩
    exact ⟨huR, hdisj, hreach⟩
  have hnot_Vd : u ∉ sublatticeVd 2 := by
    rw [mem_sublatticeVd_iff, sublatticePrime_two, sublatticeHash_two]; decide
  have h0_notQb : (0 : Fin 2 → ℤ) ∉ localCubeBox 2 (n - 2) u N := fun h ↦ by
    have h0 := ((mem_localCubeBox.mp h).2 0).2; change (0 : ℤ) ≤ -9 + 6 at h0; omega
  have hnot_0 : u ∉ upperCone 0 := fun h ↦ by have h0 := h 0; change (0 : ℤ) ≤ -9 at h0; omega
  have hnot_ones : u ∉ upperCone (onesVec 2) := fun h ↦ by
    have h0 := h 0; change (1 : ℤ) ≤ -9 at h0; omega
  have hnot_S : ¬ u ≤ -(M : ℤ) • onesVec 2 := fun h ↦ by
    have h1 := h 1; change (-8 : ℤ) ≤ -9 at h1; omega
  have hno_j : ¬ ∃ j : Fin 2, u - (n : ℤ) • stdBasis j ∈ cubeBox 2 N := by
    rintro ⟨j, hj⟩; fin_cases j
    · have h0 := (mem_cubeBox.mp hj 0).1; simp [u, n, N] at h0
    · have h1 := (mem_cubeBox.mp hj 1).1; simp [u, n, N] at h1
  exact ⟨by rw [sublatticePrime_two]; decide, by decide, by decide, hpiv, hnot_Vd, h0_notQb,
    hnot_0, hnot_ones, hnot_S, hno_j⟩

/-- Witness showing that at line 1434 in the proof of `prop:modification`
(`Enhancements_Final.tex`, `arXiv:2208.13115`, special case $i = i_1$): with $d = 2$,
$n = 8 > \rho_2 + 4 = 7$, $M = 9$, $N = 10$, $u = (-8, 5)$, and
$\omega(z) = \mathrm{true} \iff z_0 = -8$, all Case II hypotheses hold,
$\Delta = \{z \in R \mid z_0 = -8\}$ is the unique `IsIteratedPushUp R Qbar A C` terrace and has
$H_\Delta^R = \varnothing$ (so $\bar{\Delta} = \Delta$), $(i, j) = (0, 1)$ is the unique pair
satisfying $u + n e_i \in R$ and $u - n e_j \in R$ (with $i = i_1 = 0$ since $u + e_0 \in R
\setminus \Delta$ while $u + e_1 \in \Delta$), yet $v = u + e_0 - e_1 = (-7, 4) \in A \setminus
\bar{\Delta}$. -/
theorem propModification_line1434_counterexample :
    let n : ℕ := 8
    let M : ℕ := 9
    let N : ℕ := 10
    let R := cubeBox 2 N
    let Qbar := localCubeBox 2 (n - 2) ![(-8 : ℤ), (5 : ℤ)] N
    let u : Fin 2 → ℤ := ![(-8 : ℤ), (5 : ℤ)]
    let ω : SiteConfig 2 := fun z ↦ decide (z 0 = -8)
    let C := halfOrthantClusterIn R (setCoord ω u true) 0
    let Δ := boxTerraceOf R C
    let A : Set (Fin 2 → ℤ) :=
      {w | ∃ k : Fin 2, u + stdBasis 0 - stdBasis k ∈ C ∧ w = u + stdBasis 0 - stdBasis k}
    let v : Fin 2 → ℤ := u + stdBasis 0 - stdBasis 1
    sublatticePrime 2 + 4 < n ∧ n < M ∧ M < N ∧
      IsPivotalFor R 0 (-(M : ℤ) • onesVec 2) u ω ∧ u ∉ sublatticeVd 2 ∧
      (0 : Fin 2 → ℤ) ∉ Qbar ∧ u ∉ upperCone 0 ∧ u + stdBasis 0 ∈ R \ Δ ∧ u + stdBasis 1 ∈ Δ ∧
      u + (n : ℤ) • stdBasis 0 ∈ R ∧ u + (n : ℤ) • stdBasis 1 ∉ R ∧
      u - (n : ℤ) • stdBasis 1 ∈ R ∧ u - (n : ℤ) • stdBasis 0 ∉ R ∧
      Δ = {z ∈ R | z 0 = -8} ∧
      IsIteratedPushUp R Qbar A C Δ ∧
      (∀ Δ', IsIteratedPushUp R Qbar A C Δ' → Δ' = Δ) ∧
      boxTerraceInterior R Δ = ∅ ∧
      v ∈ A ∧ v ∉ Δ := by
  intro n M N R Qbar u ω C Δ A v
  have huR : u ∈ R := mem_cubeBox_two.mpr (by decide)
  have hω_true : setCoord ω u true = ω := by
    ext z; by_cases hz : z = u
    · subst hz; simp [ω, u]
    · exact setCoord_of_ne ω true hz
  let G : Set (Fin 2 → ℤ) := {z ∈ R | -8 ≤ z 0}
  have h0_eq : (0 : Fin 2 → ℤ) = ![(0 : ℤ), (0 : ℤ)] := by decide
  have hC_eq_G : C = G := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy; rw [show C = halfOrthantClusterIn R ω 0 by dsimp [C]; rw [hω_true]] at hy
      induction hy with
      | refl => exact ⟨zero_mem_cubeBox 2 N, by decide⟩
      | @tail a b _ hstep ih =>
        refine ⟨hstep.2.1, ?_⟩; have ha0 : -8 ≤ a 0 := ih.2
        have hs := hstep.2.2; rw [envStep_def] at hs
        cases ha : ω a <;> rw [ha] at hs
        · have ha_ne : a 0 ≠ -8 := by simp only [ω, decide_eq_false_iff_not] at ha; exact ha
          rcases halfOrthantStep_eq_add_or_sub hstep.2.2 with ⟨i, rfl | rfl⟩ <;>
            fin_cases i <;> simp <;> omega
        · simp only [↓reduceIte, mem_posDirs] at hs; rcases hs with ⟨i, hi⟩
          have hb : b = a + stdBasis i := by rw [← sub_add_cancel b a, hi, add_comm, ← stdBasis_def]
          rw [hb]; fin_cases i <;> simp <;> omega
    · intro y hy
      rw [show C = halfOrthantClusterIn R ω 0 by dsimp [C]; rw [hω_true]]
      have h0_to_m7 : ![(-7 : ℤ), (-10 : ℤ)] ∈ halfOrthantClusterIn R ω 0 := by
        have h1 : ![(-7 : ℤ), (0 : ℤ)] ∈ halfOrthantClusterIn R ω 0 := by
          have hp := halfOrthantClusterIn_two_neg0_box (N := N) (ω := ω) 0 0 7 (by decide)
            fun r hr ↦ by simp [ω]; omega
          rwa [← h0_eq, show (0 : ℤ) - (7 : ℕ) = -7 by decide] at hp
        have h2 : ![(-7 : ℤ), (-10 : ℤ)] ∈ halfOrthantClusterIn R ω ![(-7 : ℤ), (0 : ℤ)] := by
          have hp := halfOrthantClusterIn_two_neg1_box (N := N) (ω := ω) (-7) 0 10 (by decide)
            fun _ _ ↦ by simp [ω]
          rwa [show (0 : ℤ) - (10 : ℕ) = -10 by decide] at hp
        exact envClusterIn_trans h1 h2
      rcases mem_cubeBox_two.mp hy.1 with ⟨hy0l, hy0u, hy1l, hy1u⟩
      have hm7_R : ![(-7 : ℤ), (-10 : ℤ)] ∈ R := mem_cubeBox_two.mpr (by decide)
      by_cases hy8 : y 0 = -8
      · have hm7yR : ![(-7 : ℤ), y 1] ∈ R := mem_cubeBox_two.mpr (by simp [N]; omega)
        have hle : ![(-7 : ℤ), (-10 : ℤ)] ≤ ![(-7 : ℤ), y 1] := Fin.forall_fin_two.mpr
          ⟨le_rfl, by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hy1l⟩
        have hm7y : ![(-7 : ℤ), y 1] ∈ halfOrthantClusterIn R ω 0 :=
          envClusterIn_trans h0_to_m7 (halfOrthantClusterIn_Icc_of_le_sub ω hm7_R hm7yR hle)
        refine hm7y.tail ⟨hm7yR, hy.1, ?_⟩
        have hs := halfOrthantStep_sub_single (by simp [ω] : ω ![(-7 : ℤ), y 1] = false) 0
        have heq : ![(-7 : ℤ), y 1] - stdBasis 0 = y := by ext m; fin_cases m <;> [simp [hy8]; simp]
        rwa [← stdBasis_def, heq] at hs
      · have hy_gt : -7 ≤ y 0 := by have : -8 ≤ y 0 := hy.2; omega
        have hle : ![(-7 : ℤ), (-10 : ℤ)] ≤ y := Fin.forall_fin_two.mpr
          ⟨by simp only [Matrix.cons_val_zero]; exact hy_gt,
           by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hy1l⟩
        exact envClusterIn_trans h0_to_m7 (halfOrthantClusterIn_Icc_of_le_sub ω hm7_R hy.1 hle)
  have hΔ_eq : Δ = {z ∈ R | z 0 = -8} := by
    ext z; simp only [Δ, hC_eq_G, mem_boxTerraceOf, G, Set.mem_ofPred_eq, Set.mem_sdiff]
    refine ⟨fun ⟨⟨hzR, hz0⟩, i, hiR, hiNot⟩ ↦ ⟨hzR, ?_⟩, fun ⟨hzR, hz0⟩ ↦ ?_⟩
    · by_contra hne; apply hiNot; refine ⟨hiR, ?_⟩; fin_cases i <;> simp <;> omega
    · rcases mem_cubeBox_two.mp hzR with ⟨hz0l, hz0u, hz1l, hz1u⟩
      refine ⟨⟨hzR, by omega⟩, 0, mem_cubeBox_two.mpr (by simp [N]; omega),
        fun h ↦ by have h1 := h.2; simp at h1; omega⟩
  have hpiv : IsPivotalFor R 0 (-(M : ℤ) • onesVec 2) u ω := by
    refine ⟨huR, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro w hw hws
      have hwG : w ∈ G := hC_eq_G ▸ hw
      have h0 := hws 0; simp [M] at h0; have := hwG.2; omega
    · rw [Set.not_disjoint_iff]
      let ω0 := setCoord ω u false
      have h_to_p1 : ![(-7 : ℤ), (0 : ℤ)] ∈ halfOrthantClusterIn R ω0 0 := by
        have hp := halfOrthantClusterIn_two_neg0_box (N := N) (ω := ω0) 0 0 7 (by decide)
          fun r hr ↦ by
            have hne : ![(0 : ℤ) - (r : ℤ), (0 : ℤ)] ≠ u := fun h ↦ by
              have h1 := congr_fun h 1; simp [u] at h1
            dsimp only [ω0]; rw [setCoord_of_ne ω false hne]; simp [ω]; omega
        rwa [← h0_eq, show (0 : ℤ) - (7 : ℕ) = -7 by decide] at hp
      have hm7_to_m75 : ![(-7 : ℤ), (5 : ℤ)] ∈ halfOrthantClusterIn R ω0 ![(-7 : ℤ), (0 : ℤ)] :=
        halfOrthantClusterIn_Icc_of_le_sub ω0 (mem_cubeBox_two.mpr (by decide))
          (mem_cubeBox_two.mpr (by decide)) (Fin.forall_fin_two.mpr (by decide))
      have hm75_to_u : u ∈ halfOrthantClusterIn R ω0 ![(-7 : ℤ), (5 : ℤ)] := by
        refine Relation.ReflTransGen.single ⟨mem_cubeBox_two.mpr (by decide), huR, ?_⟩
        have hfalse : ω0 ![(-7 : ℤ), (5 : ℤ)] = false := by
          dsimp only [ω0]; rw [setCoord_of_ne ω false (fun h ↦ by
            have h0 := congr_fun h 0; simp [u] at h0)]; decide
        have hs := halfOrthantStep_sub_single hfalse 0
        have heq : ![(-7 : ℤ), (5 : ℤ)] - stdBasis 0 = u := by ext m; fin_cases m <;> decide
        rwa [← stdBasis_def, heq] at hs
      have hu_to_m95 : ![(-9 : ℤ), (5 : ℤ)] ∈ halfOrthantClusterIn R ω0 u := by
        refine Relation.ReflTransGen.single ⟨huR, mem_cubeBox_two.mpr (by decide), ?_⟩
        have hs := halfOrthantStep_sub_single (setCoord_same ω u false) 0
        have heq : u - stdBasis 0 = ![(-9 : ℤ), (5 : ℤ)] := by ext m; fin_cases m <;> decide
        rwa [← stdBasis_def, heq] at hs
      have hm95_to_s : -(M : ℤ) • onesVec 2 ∈ halfOrthantClusterIn R ω0 ![(-9 : ℤ), (5 : ℤ)] := by
        have hp := halfOrthantClusterIn_two_neg1_box (N := N) (ω := ω0) (-9) 5 14 (by decide)
          fun r _ ↦ by
            have hne : ![(-9 : ℤ), (5 : ℤ) - (r : ℤ)] ≠ u := fun h ↦ by
              have h0 := congr_fun h 0; simp [u] at h0
            dsimp only [ω0]; rw [setCoord_of_ne ω false hne]; simp [ω]
        rwa [show ![(-9 : ℤ), (5 : ℤ) - (14 : ℕ)] = -(M : ℤ) • onesVec 2 by
          ext m; fin_cases m <;> decide] at hp
      exact ⟨-(M : ℤ) • onesVec 2, envClusterIn_trans h_to_p1 (envClusterIn_trans hm7_to_m75
        (envClusterIn_trans hm75_to_u (envClusterIn_trans hu_to_m95 hm95_to_s))),
        Set.mem_Iic.mpr le_rfl⟩
  have hnot_Vd : u ∉ sublatticeVd 2 := by
    rw [mem_sublatticeVd_iff, sublatticePrime_two, sublatticeHash_two]; decide
  have h0_notQb : (0 : Fin 2 → ℤ) ∉ Qbar := fun h ↦ by
    have h0 := ((mem_localCubeBox.mp h).2 0).2; change (0 : ℤ) ≤ -8 + 6 at h0; omega
  have hnot_0 : u ∉ upperCone 0 := fun h ↦ by have h0 := h 0; change (0 : ℤ) ≤ -8 at h0; omega
  have hu0_diff : u + stdBasis 0 ∈ R \ Δ := ⟨mem_cubeBox_two.mpr (by decide),
    fun h ↦ by rw [hΔ_eq] at h; have h0 := h.2; change (-8 : ℤ) + 1 = -8 at h0; omega⟩
  have hu1_Δ : u + stdBasis 1 ∈ Δ := by
    rw [hΔ_eq]; exact ⟨mem_cubeBox_two.mpr (by decide), by decide⟩
  have hu_add0_R : u + (n : ℤ) • stdBasis 0 ∈ R := mem_cubeBox_two.mpr (by decide)
  have hu_add1_notR : u + (n : ℤ) • stdBasis 1 ∉ R := fun h ↦ by
    have h1 := (mem_cubeBox_two.mp h).2.2.2; change (5 : ℤ) + 8 ≤ 10 at h1; omega
  have hu_sub1_R : u - (n : ℤ) • stdBasis 1 ∈ R := mem_cubeBox_two.mpr (by decide)
  have hu_sub0_notR : u - (n : ℤ) • stdBasis 0 ∉ R := fun h ↦ by
    have h0 := (mem_cubeBox_two.mp h).1; change (-10 : ℤ) ≤ -8 - 8 at h0; omega
  have hH_empty : boxTerraceInterior R Δ = ∅ := by
    ext z; simp only [mem_boxTerraceInterior, Set.mem_empty_iff_false, iff_false, not_and,
      not_forall]
    intro hzΔ; rw [hΔ_eq] at hzΔ
    rcases mem_cubeBox_two.mp hzΔ.1 with ⟨hz0l, hz0u, hz1l, hz1u⟩
    have hz0 : z 0 = -8 := hzΔ.2
    refine ⟨0, ?_⟩; rw [not_or]
    refine ⟨fun h ↦ by rw [hΔ_eq] at h; have h0 := h.2; simp at h0; omega,
      not_not.mpr (mem_cubeBox_two.mpr (by simp [N]; omega))⟩
  have hno_cor : ∀ z ∈ relInterior R Qbar \ A, ¬(z ∈ Δ ∧ ∀ m : Fin 2, z - stdBasis m ∉ Δ) := by
    rintro z ⟨hzInt, _⟩ ⟨hzΔ, hcor⟩; rw [hΔ_eq] at hzΔ
    rcases mem_cubeBox_two.mp hzΔ.1 with ⟨hz0l, hz0u, hz1l, hz1u⟩
    have hz0 : z 0 = -8 := hzΔ.2
    have hqb1 := (mem_localCubeBox.mp (relInterior_subset R Qbar hzInt)).2 1
    change (5 : ℤ) - 6 ≤ z 1 ∧ z 1 ≤ 5 + 6 at hqb1
    exact hcor 1 (by rw [hΔ_eq]; exact ⟨mem_cubeBox_two.mpr (by simp [N]; omega), by simp [hz0]⟩)
  have hpush : IsIteratedPushUp R Qbar A C Δ := ⟨Relation.ReflTransGen.refl, hno_cor⟩
  have hpush_uniq : ∀ Δ', IsIteratedPushUp R Qbar A C Δ' → Δ' = Δ := by
    intro Δ' hΔ'
    rcases Relation.ReflTransGen.cases_head hΔ'.1 with hEq | ⟨b, hb, _⟩
    · exact hEq.symm
    · rcases hb with ⟨z, hzS, hzcor, _⟩
      exact absurd hzcor (hno_cor z hzS)
  have hvA : v ∈ A := ⟨1, by rw [hC_eq_G]; exact ⟨mem_cubeBox_two.mpr (by decide), by decide⟩, rfl⟩
  have hv_notΔ : v ∉ Δ := fun h ↦ by
    rw [hΔ_eq] at h; have h0 := h.2; change (-8 : ℤ) + 1 - 0 = -8 at h0; omega
  exact ⟨by rw [sublatticePrime_two]; decide, by decide, by decide, hpiv, hnot_Vd, h0_notQb,
    hnot_0, hu0_diff, hu1_Δ, hu_add0_R, hu_add1_notR, hu_sub1_R, hu_sub0_notR, hΔ_eq, hpush,
    hpush_uniq, hH_empty, hvA, hv_notΔ⟩

/-- Concrete non-vacuity witness on $\mathbb{Z}^2$: verifies that all hypotheses of
`exists_localModification_pivotal_mem_sublatticeVd` (`prop:modification`) are jointly inhabited
at $d = 2$, $n = 8$, $M = 9$, $N = 10$, $u = (-9, -8)$ and produces an explicit modified
configuration $\bar{\omega}$ with pivotal site $\bar{u} \in V_2 \cap Q_{n, u, N}$. -/
theorem localModification_witness_fin2 :
    let n : ℕ := 8
    let M : ℕ := 9
    let N : ℕ := 10
    let u : Fin 2 → ℤ := ![(-9 : ℤ), (-8 : ℤ)]
    let ω : SiteConfig 2 := fun z ↦ decide (z 0 + z 1 = -17)
    u ∉ sublatticeVd 2 ∧ ∃ ωbar : SiteConfig 2,
      (∀ z ∉ localCubeBox 2 n u N, ωbar z = ω z) ∧
      ∃ u_bar ∈ sublatticeVd 2 ∩ localCubeBox 2 n u N,
        IsPivotalFor (cubeBox 2 N) 0 (-(M : ℤ) • onesVec 2) u_bar ωbar := by
  have hc := propModification_line1407_counterexample
  exact ⟨hc.2.2.2.2.1, exists_localModification_pivotal_mem_sublatticeVd le_rfl hc.1 hc.2.1
    hc.2.2.1 hc.2.2.2.1⟩

end CounterexamplesAndWitness

end Papers.arxiv_2208_13115
