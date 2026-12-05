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

public import Papers.arxiv_2208_13115.LocalTerracePushUp
public import Papers.arxiv_2208_13115.TerraceCluster

import Mathlib.Data.Set.Card

/-!
# Boxes and Local Modification Path Helpers (`prop:modification`)

Formalizes the symmetric cubes $Q_N$, truncated local boxes $Q_{n, u, N}$, and path-reconstruction
helpers used in the proof of Proposition `prop:modification` (Section 3.1–3.2 of Holmes and
Salisbury, *Percolation of terraces, and enhancements for the orthant model*, `arXiv:2208.13115`).

## Main declarations

- `Papers.«arxiv-2208.13115».cubeBox`, `Papers.«arxiv-2208.13115».localCubeBox`,
  `Papers.«arxiv-2208.13115».localCubeBox_subset_cubeBox`: symmetric lattice box
  $Q_N = [-N \mathbf{1}, N \mathbf{1}]$ and truncated local box $Q_{n, u, N} = (u + Q_n) \cap Q_N$.
- `Papers.«arxiv-2208.13115».pivotal_of_modified_boxTerrace`: path reconstruction turning a
  modified $R$-terrace $\bar{\Delta}$ with a suitable site $\bar{u} \in V_d \cap \bar{Q}$ into a
  modified configuration $\bar{\omega}$ with $\bar{u}$ pivotal.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`, Section 3.1–3.2):
  - `Q_N`, `Q_{n, x, N}`: `cubeBox`, `localCubeBox`.
  - `\label{prop:modification}` ("Finding paths in $R$"): `pivotal_of_modified_boxTerrace`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

open Combinatorics.Grid ProbabilityTheory SimpleGraph

/-! ### Cube Boxes $Q_N$ and Truncated Local Boxes $Q_{n, u, N}$ -/

section Cubes

/-- Symmetric lattice cube $Q_N = [-N \mathbf{1}, N \mathbf{1}] \subset \mathbb{Z}^d$. -/
def cubeBox (d N : ℕ) : Set (Fin d → ℤ) :=
  Set.Icc (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d)

lemma cubeBox_def (d N : ℕ) :
    cubeBox d N = Set.Icc (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d) := rfl

@[simp, grind =]
lemma mem_cubeBox {d N : ℕ} {x : Fin d → ℤ} :
    x ∈ cubeBox d N ↔ ∀ i : Fin d, -(N : ℤ) ≤ x i ∧ x i ≤ (N : ℤ) := by
  simp only [cubeBox_def, Set.mem_Icc, Pi.le_def, Pi.smul_apply, smul_eq_mul,
    onesVec_apply, mul_one]
  exact ⟨fun ⟨h₁, h₂⟩ i ↦ ⟨h₁ i, h₂ i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- Truncated local box $Q_{n, u, N} = (u + Q_n) \cap Q_N$. -/
def localCubeBox (d n : ℕ) (u : Fin d → ℤ) (N : ℕ) : Set (Fin d → ℤ) :=
  Set.Icc (-(N : ℤ) • onesVec d ⊔ (u - (n : ℤ) • onesVec d))
    ((N : ℤ) • onesVec d ⊓ (u + (n : ℤ) • onesVec d))

lemma localCubeBox_def (d n : ℕ) (u : Fin d → ℤ) (N : ℕ) :
    localCubeBox d n u N =
      Set.Icc (-(N : ℤ) • onesVec d ⊔ (u - (n : ℤ) • onesVec d))
        ((N : ℤ) • onesVec d ⊓ (u + (n : ℤ) • onesVec d)) := rfl

@[simp, grind =]
lemma mem_localCubeBox {d n N : ℕ} {u x : Fin d → ℤ} :
    x ∈ localCubeBox d n u N ↔
      x ∈ cubeBox d N ∧ ∀ i : Fin d, u i - (n : ℤ) ≤ x i ∧ x i ≤ u i + (n : ℤ) := by
  simp only [localCubeBox_def, Set.mem_Icc, mem_cubeBox, Pi.le_def, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, sup_le_iff, le_inf_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨fun i ↦ ⟨h₁ i, h₃ i⟩, fun i ↦ ⟨h₂ i, h₄ i⟩⟩
  · rintro ⟨hR, hQ⟩
    exact ⟨⟨fun i ↦ (hR i).1, fun i ↦ (hQ i).1⟩, ⟨fun i ↦ (hR i).2, fun i ↦ (hQ i).2⟩⟩

lemma localCubeBox_subset_cubeBox (d n : ℕ) (u : Fin d → ℤ) (N : ℕ) :
    localCubeBox d n u N ⊆ cubeBox d N := fun _ hx ↦ (mem_localCubeBox.mp hx).1

end Cubes

/-! ### Geometry and Path Helpers for `prop:modification` -/

section ModificationHelpers

/-- The origin $0$ lies in every symmetric box $Q_N$. -/
lemma zero_mem_cubeBox (d N : ℕ) : (0 : Fin d → ℤ) ∈ cubeBox d N :=
  mem_cubeBox.mpr fun _ ↦ by simp only [Pi.zero_apply]; omega

/-- For $M \le N$, $-M \mathbf{1} \in Q_N$. -/
lemma neg_M_onesVec_mem_cubeBox {d M N : ℕ} (hMN : M ≤ N) :
    -(M : ℤ) • onesVec d ∈ cubeBox d N :=
  mem_cubeBox.mpr fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]; omega

/-- The symmetric box $Q_N$ is finite. -/
lemma finite_cubeBox (d N : ℕ) : (cubeBox d N).Finite :=
  (Finset.finite_toSet _).subset fun _ hx ↦ mem_boxFinset.mpr hx

/-- Equation `bar_int`: for $n \ge 2$, $\bar{Q} = Q_{n - 2, u, N}$ lies in $Q_{n, u, N}^{R:o}$. -/
lemma localCubeBox_subset_relInterior {d n N : ℕ} {u : Fin d → ℤ} (hn : 2 ≤ n) :
    localCubeBox d (n - 2) u N ⊆ relInterior (cubeBox d N) (localCubeBox d n u N) := by
  intro x hx
  rw [mem_localCubeBox] at hx
  rw [mem_relInterior]
  refine ⟨mem_localCubeBox.mpr ⟨hx.1, fun i ↦ ⟨by have := (hx.2 i).1; omega,
    by have := (hx.2 i).2; omega⟩⟩, fun i ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩⟩
  all_goals
    rw [mem_localCubeBox]
    refine ⟨hR, fun k ↦ ?_⟩
    have := hx.2 k
    simp only [Pi.add_apply, Pi.sub_apply, stdBasis_apply]
    split_ifs <;> omega

/-- If $y \in Q_N \setminus Q_{n, u, N}^{R:o}$ and $n \ge 2$, then $y + e_k \notin \bar{Q}$. -/
lemma add_stdBasis_notMem_localCubeBox_of_notMem_relInterior {d n N : ℕ} (hn : 2 ≤ n)
    {u y : Fin d → ℤ} (hyR : y ∈ cubeBox d N)
    (hy_not : y ∉ relInterior (cubeBox d N) (localCubeBox d n u N)) (k : Fin d) :
    y + stdBasis k ∉ localCubeBox d (n - 2) u N := by
  intro hmem
  rw [mem_localCubeBox] at hmem
  apply hy_not
  rw [mem_relInterior]
  refine ⟨mem_localCubeBox.mpr ⟨hyR, fun i ↦ ?_⟩, fun i ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩⟩
  · have := hmem.2 i
    simp only [Pi.add_apply, stdBasis_apply] at this
    split_ifs at this <;> omega
  all_goals
    rw [mem_localCubeBox]
    refine ⟨hR, fun m ↦ ?_⟩
    have := hmem.2 m
    simp only [Pi.add_apply, Pi.sub_apply, stdBasis_apply] at this ⊢
    split_ifs at this ⊢ <;> omega

/-- Any site in $\partial_{Q_N} Q_{m, u, N}$ satisfies $z_k = u_k \pm m$ in some coordinate $k$. -/
lemma exists_coord_eq_boundary_of_mem_relBoundary {d m N : ℕ} {u z : Fin d → ℤ}
    (hz : z ∈ relBoundary (cubeBox d N) (localCubeBox d m u N)) :
    ∃ k : Fin d, z k = u k + (m : ℤ) ∨ z k = u k - (m : ℤ) := by
  rcases hz with ⟨hzQ, i, ⟨haddR, haddNotQ⟩ | ⟨hsubR, hsubNotQ⟩⟩
  · rw [mem_localCubeBox] at hzQ haddNotQ
    refine ⟨i, Or.inl ?_⟩
    by_contra hne
    apply haddNotQ
    refine ⟨haddR, fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki; have := hzQ.2 k; simp only [Pi.add_apply, stdBasis_apply, ↓reduceIte]; omega
    · simp only [Pi.add_apply, stdBasis_apply, hki, ↓reduceIte, add_zero]; exact hzQ.2 k
  · rw [mem_localCubeBox] at hzQ hsubNotQ
    refine ⟨i, Or.inr ?_⟩
    by_contra hne
    apply hsubNotQ
    refine ⟨hsubR, fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki; have := hzQ.2 k; simp only [Pi.sub_apply, stdBasis_apply, ↓reduceIte]; omega
    · simp only [Pi.sub_apply, stdBasis_apply, hki, ↓reduceIte, sub_zero]; exact hzQ.2 k

/-- Every step in `halfOrthantStep` is $\pm e_i$ for some coordinate $i$. -/
lemma halfOrthantStep_eq_add_or_sub {d : ℕ} {ω : SiteConfig d} {a b : Fin d → ℤ}
    (h : halfOrthantStep ω a b) : ∃ i : Fin d, b = a + stdBasis i ∨ b = a - stdBasis i := by
  rw [halfOrthantStep_def, envStep_def] at h
  cases hω : ω a
  · rw [hω] at h; simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs, mem_posDirs,
      mem_negDirs] at h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, Or.inl (by rw [← sub_add_cancel b a, hi, add_comm, ← stdBasis_def])⟩
    · exact ⟨i, Or.inr (by rw [← sub_add_cancel b a, hi, neg_add_eq_sub, ← stdBasis_def])⟩
  · rw [hω] at h; simp only [↓reduceIte, mem_posDirs] at h
    rcases h with ⟨i, hi⟩
    exact ⟨i, Or.inl (by rw [← sub_add_cancel b a, hi, add_comm, ← stdBasis_def])⟩

private lemma pivotal_step_eq_of_not_true' {d : ℕ} {R : Set (Fin d → ℤ)} {ω : SiteConfig d}
    {u b c : Fin d → ℤ} (hstep0 : halfOrthantStepIn R (setCoord ω u false) b c)
    (hnot1 : ¬ halfOrthantStepIn R (setCoord ω u true) b c) :
    b = u ∧ ∃ j : Fin d, c = b - stdBasis j := by
  have hbu : b = u := by
    by_contra hne
    refine hnot1 ⟨hstep0.1, hstep0.2.1, ?_⟩
    have hstep0' := hstep0.2.2
    rw [envStep_def] at hstep0' ⊢
    simpa only [setCoord_of_ne ω true hne, setCoord_of_ne ω false hne] using hstep0'
  subst hbu
  have hneg : c - b ∈ negDirs d := by
    have hstep0' := hstep0.2.2
    rw [envStep_def] at hstep0'
    simp only [setCoord_same, Bool.false_eq_true, ↓reduceIte, mem_allDirs] at hstep0'
    rcases hstep0' with hpos | hneg
    · exfalso; refine hnot1 ⟨hstep0.1, hstep0.2.1, ?_⟩
      rw [envStep_def]; simp only [setCoord_same, ↓reduceIte]; exact hpos
    · exact hneg
  rcases hneg with ⟨j, hj⟩
  exact ⟨rfl, j, by rw [← sub_add_cancel c b, hj, neg_add_eq_sub, ← stdBasis_def]⟩

/-- Any pivotal site $u$ for $0 \to s_-$ inside $R = [a, b]$ belongs to the $1$-cluster
$\mathcal{C}_0^R(\omega^1)$ and has a lower neighbor $u - e_r \in R \setminus C$. -/
lemma exists_pivotal_mem_boxTerrace {d : ℕ} {a b s u : Fin d → ℤ} {ω : SiteConfig d}
    (hpiv : IsPivotalFor (Set.Icc a b) 0 s u ω) :
    let R := Set.Icc a b
    let ω1 := setCoord ω u true
    let C := halfOrthantClusterIn R ω1 0
    u ∈ C ∧ (∃ r : Fin d, u - stdBasis r ∈ R \ C) := by
  intro R ω1 C
  obtain ⟨w, hw0, hws⟩ := Set.not_disjoint_iff.mp hpiv.2.2
  have hw1 : w ∉ C := Set.disjoint_right.mp hpiv.2.1 hws
  have hsplit : u ∈ C ∧ ∃ j : Fin d, u - stdBasis j ∈ R ∧
      w ∈ halfOrthantClusterIn R ω1 (u - stdBasis j) := by
    let ω0 := setCoord ω u false
    change w ∈ halfOrthantClusterIn R ω0 0 at hw0
    change w ∉ halfOrthantClusterIn R ω1 0 at hw1
    clear hws
    induction hw0 with
    | refl => exact absurd (self_mem_halfOrthantClusterIn R ω1 0) hw1
    | @tail b c _ hstep ih =>
      have hstep0 : halfOrthantStepIn R ω0 b c := hstep
      by_cases hb1 : b ∈ C
      · obtain ⟨rfl, j, hcj⟩ := pivotal_step_eq_of_not_true' hstep0 (fun hs ↦ hw1 (hb1.tail hs))
        exact ⟨hb1, j, hcj ▸ hstep0.2.1, hcj ▸ self_mem_halfOrthantClusterIn R ω1 c⟩
      · obtain ⟨hu1, j, hjR, hb_from⟩ := ih hb1
        by_cases hstep1 : halfOrthantStepIn R ω1 b c
        · exact ⟨hu1, j, hjR, hb_from.tail hstep1⟩
        · obtain ⟨rfl, j', hcj⟩ := pivotal_step_eq_of_not_true' hstep0 hstep1
          exact ⟨hu1, j', hcj ▸ hstep0.2.1, hcj ▸ self_mem_halfOrthantClusterIn R ω1 c⟩
  obtain ⟨huC, j, hjR, hw_from⟩ := hsplit
  refine ⟨huC, j, hjR, fun hjC ↦ hw1 (envClusterIn_trans hjC hw_from)⟩

private lemma halfOrthantClusterIn_step_split {d : ℕ} {R : Set (Fin d → ℤ)} (C : Set (Fin d → ℤ))
    {ω : SiteConfig d} {x y : Fin d → ℤ} (hxR : x ∈ R) (hyC : y ∉ C)
    (hreach : y ∈ halfOrthantClusterIn R ω x) :
    (x ∈ R \ C ∧ y ∈ halfOrthantClusterIn (R \ C) ω x) ∨
      (∃ z ∈ C, ∃ w ∈ R \ C, halfOrthantStepIn R ω z w ∧
        y ∈ halfOrthantClusterIn (R \ C) ω w) := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl ⟨⟨hxR, hyC⟩, Relation.ReflTransGen.refl⟩
  | @head a b hstep _ ih =>
    rcases ih hstep.2.1 with ⟨hbRC, hwb⟩ | hright
    · by_cases haC : a ∈ C
      · exact Or.inr ⟨a, haC, b, hbRC, hstep, hwb⟩
      · exact Or.inl ⟨⟨hstep.1, haC⟩,
          Relation.ReflTransGen.head ⟨⟨hstep.1, haC⟩, hbRC, hstep.2.2⟩ hwb⟩
    · exact Or.inr hright

private lemma exists_first_in_Q_of_mem_cluster {d : ℕ} {R Q : Set (Fin d → ℤ)}
    {ω₁ ω₂ : SiteConfig d} {x y : Fin d → ℤ} (hyQ : y ∈ Q)
    (hagree : ∀ z ∉ Q, ω₁ z = ω₂ z) (hreach : y ∈ halfOrthantClusterIn R ω₁ x) :
    ∃ y₁ ∈ Q, y₁ ∈ halfOrthantClusterIn R ω₁ x ∧ y₁ ∈ halfOrthantClusterIn R ω₂ x ∧
      (y₁ = x ∨ y₁ ∈ relBoundary R Q) := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨y, hyQ, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, Or.inl rfl⟩
  | @head a b hstep _ ih =>
    by_cases haQ : a ∈ Q
    · exact ⟨a, haQ, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, Or.inl rfl⟩
    · have hstep2 : halfOrthantStepIn R ω₂ a b := by
        refine ⟨hstep.1, hstep.2.1, ?_⟩
        have hs := hstep.2.2
        rw [envStep_def] at hs ⊢
        rwa [← hagree a haQ]
      by_cases hbQ : b ∈ Q
      · have hbd : b ∈ relBoundary R Q := by
          refine ⟨hbQ, ?_⟩
          obtain ⟨i, hba | hba⟩ := halfOrthantStep_eq_add_or_sub hstep.2.2
          · exact ⟨i, Or.inr ⟨by rw [hba, add_sub_cancel_right]; exact hstep.1,
              by rw [hba, add_sub_cancel_right]; exact haQ⟩⟩
          · exact ⟨i, Or.inl ⟨by rw [hba, sub_add_cancel]; exact hstep.1,
              by rw [hba, sub_add_cancel]; exact haQ⟩⟩
        exact ⟨b, hbQ, Relation.ReflTransGen.single hstep, Relation.ReflTransGen.single hstep2,
          Or.inr hbd⟩
      · obtain ⟨y₁, hy₁Q, hy₁_1, hy₁_2, hy₁_bd⟩ := ih
        refine ⟨y₁, hy₁Q, Relation.ReflTransGen.head hstep hy₁_1,
          Relation.ReflTransGen.head hstep2 hy₁_2, ?_⟩
        rcases hy₁_bd with rfl | hbd
        · exact absurd hy₁Q hbQ
        · exact Or.inr hbd

/-- Interval `[z, y]` between `z ∈ Δ_+` and `y ∈ Δ` is contained in a $Q$-terrace `Δ`. -/
lemma mem_boxTerrace_of_Icc {d : ℕ} [NeZero d] {a b : Fin d → ℤ}
    {Δ : Set (Fin d → ℤ)} (hΔ : IsBoxTerrace (Set.Icc a b) Δ) {z y w : Fin d → ℤ}
    (hz : z ∈ upperClosureZ Δ) (hy : y ∈ Δ) (hw : w ∈ Set.Icc z y) : w ∈ Δ := by
  by_contra hnot
  have hdiff : w ∈ upperClosureZ Δ \ Δ :=
    ⟨isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Δ) z hz w hw.1, hnot⟩
  exact (isSolidAbove_iff.mp hΔ.isSolidAbove_upperClosureZ_diff w hdiff y hw.2).2 hy

private lemma halfOrthantClusterIn_congr_on_region {d : ℕ} {R S : Set (Fin d → ℤ)}
    {ω₁ ω₂ : SiteConfig d} (hRS : S ⊆ R) (hagree : ∀ z ∈ S, ω₁ z = ω₂ z)
    {x y : Fin d → ℤ} (h : y ∈ halfOrthantClusterIn S ω₁ x) :
    y ∈ halfOrthantClusterIn R ω₂ x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hstep ih =>
    refine ih.tail ⟨hRS hstep.1, hRS hstep.2.1, ?_⟩
    have hs := hstep.2.2
    rw [envStep_def] at hs ⊢
    rwa [← hagree a hstep.1]

/-- Any two points $x \le y$ in $[a, b]$ are connected inside $[a, b]$. -/
lemma halfOrthantClusterIn_Icc_of_le_sub {d : ℕ} {a b : Fin d → ℤ} (ω : SiteConfig d)
    {x y : Fin d → ℤ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    y ∈ halfOrthantClusterIn (Set.Icc a b) ω x :=
  envClusterIn_mono Set.Subset.rfl Set.Subset.rfl
    (show Set.Icc x y ⊆ Set.Icc a b from fun _ ⟨hxw, hwy⟩ ↦ ⟨hx.1.trans hxw, hwy.trans hy.2⟩)
    ω x (halfOrthantClusterIn_Icc_of_le ω ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy)

/-- Walking $k$ negative steps $-e_i$ along $\Omega_0 \cap R$ stays in `halfOrthantClusterIn R`. -/
lemma halfOrthantClusterIn_sub_smul_stdBasis {d : ℕ} {R : Set (Fin d → ℤ)}
    {ω : SiteConfig d} (a : Fin d → ℤ) (i : Fin d) (k : ℕ)
    (hok : ∀ r < k, a - (r : ℤ) • stdBasis i ∈ R ∧ ω (a - (r : ℤ) • stdBasis i) = false)
    (hlast : a - (k : ℤ) • stdBasis i ∈ R) :
    a - (k : ℤ) • stdBasis i ∈ halfOrthantClusterIn R ω a := by
  induction k with
  | zero => simp only [CharP.cast_eq_zero, zero_smul, sub_zero]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hprev := ih (fun r hr ↦ hok r (Nat.lt_succ_of_lt hr)) (hok k (Nat.lt_succ_self k)).1
    refine hprev.tail ⟨(hok k (Nat.lt_succ_self k)).1, hlast, ?_⟩
    have hs := halfOrthantStep_sub_single (hok k (Nat.lt_succ_self k)).2 i
    have hrew : (a - (k : ℤ) • stdBasis i) - stdBasis i =
        a - ((k + 1 : ℕ) : ℤ) • stdBasis i := by
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]; abel
    rwa [← stdBasis_def, hrew] at hs

private lemma halfOrthantClusterIn_of_adj_walk {d : ℕ} {R Q Δbar : Set (Fin d → ℤ)}
    {ω : SiteConfig d} (hQR : Q ⊆ R) (hfalse : ∀ z ∈ Q \ Δbar, ω z = false)
    {m : ℕ} (z : Fin (m + 1) → (Fin d → ℤ))
    (hzQ : ∀ k, z k ∈ Q) (hz_notΔ : ∀ k, z k ∉ Δbar)
    (hadj : ∀ k : Fin m, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) :
    z ⟨m, Nat.lt_succ_self m⟩ ∈ halfOrthantClusterIn R ω (z 0) := by
  have hQ : z ⟨m, Nat.lt_succ_self m⟩ ∈ halfOrthantClusterIn Q ω (z 0) := by
    suffices ∀ k (hk : k ≤ m), z ⟨k, Nat.lt_succ_of_le hk⟩ ∈ halfOrthantClusterIn Q ω (z 0) from
      this m le_rfl
    intro k; induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      let idx : Fin m := ⟨k, hk⟩
      have hf : ω (z idx.castSucc) = false := hfalse _ ⟨hzQ idx.castSucc, hz_notΔ idx.castSucc⟩
      obtain ⟨r, hdir | hdir⟩ := intLatticeGraph_adj_iff_exists_stdBasis.mp (hadj idx)
      · have hs := halfOrthantStep_add_single ω (z idx.castSucc) r
        rw [← stdBasis_def, ← hdir] at hs
        exact (ih (Nat.le_of_succ_le hk)).tail ⟨hzQ idx.castSucc, hzQ idx.succ, hs⟩
      · have hs := halfOrthantStep_sub_single hf r
        rw [← stdBasis_def, ← hdir] at hs
        exact (ih (Nat.le_of_succ_le hk)).tail ⟨hzQ idx.castSucc, hzQ idx.succ, hs⟩
  exact envClusterIn_mono Set.Subset.rfl Set.Subset.rfl hQR ω _ hQ

/-! ### Path Reconstruction from Modified Terrace Data -/

/-- Reconstructs a modified configuration $\bar{\omega}$ agreeing with $\omega$ outside
$Q_{n, u, N}$ and making $\bar{u} \in V_d \cap Q_{n, u, N}$ pivotal for $0 \to -M \mathbf{1}$
in $Q_N$, given an $R$-terrace $\bar{\Delta}$ satisfying the interface conditions \eqref{eqn0}–
\eqref{eqn5} of `prop:modification`. -/
lemma pivotal_of_modified_boxTerrace {d : ℕ} [NeZero d] {n M N : ℕ} (hn : 2 ≤ n)
    (hMN : M < N) {u : Fin d → ℤ} {ω : SiteConfig d}
    (hpiv : IsPivotalFor (cubeBox d N) 0 (-(M : ℤ) • onesVec d) u ω)
    {Δbar : Set (Fin d → ℤ)} {u_bar : Fin d → ℤ}
    (hΔbar_T : IsBoxTerrace (cubeBox d N) Δbar)
    (hΔbar_eq : Δbar = boxTerraceOf (cubeBox d N) (cubeBox d N ∩ upperClosureZ Δbar))
    (hΔbar_sdiff : Δbar ∩ (cubeBox d N \ localCubeBox d n u N) =
      boxTerraceOf (cubeBox d N) (halfOrthantClusterIn (cubeBox d N) (setCoord ω u true) 0) ∩
        (cubeBox d N \ localCubeBox d n u N))
    (hΔbar_pos_sdiff : upperClosureZ Δbar ∩
        (cubeBox d N \ relInterior (cubeBox d N) (localCubeBox d n u N)) =
      upperClosureZ (boxTerraceOf (cubeBox d N)
        (halfOrthantClusterIn (cubeBox d N) (setCoord ω u true) 0)) ∩
        (cubeBox d N \ relInterior (cubeBox d N) (localCubeBox d n u N)))
    (hΔbar_sub : upperClosureZ Δbar ⊆ upperClosureZ (boxTerraceOf (cubeBox d N)
      (halfOrthantClusterIn (cubeBox d N) (setCoord ω u true) 0)))
    (h0_mem : (0 : Fin d → ℤ) ∈ upperClosureZ Δbar)
    (hu_bar : u_bar ∈ Δbar ∩ sublatticeVd d ∩ localCubeBox d (n - 2) u N)
    (hu_bar_int : u_bar ∉ boxTerraceInterior (cubeBox d N) Δbar ∨ u_bar ∈ upperCone 0) :
    ∃ ωbar : SiteConfig d,
      (∀ z ∉ localCubeBox d n u N, ωbar z = ω z) ∧
      u_bar ∈ sublatticeVd d ∩ localCubeBox d n u N ∧
      IsPivotalFor (cubeBox d N) 0 (-(M : ℤ) • onesVec d) u_bar ωbar := by
  classical
  let R := cubeBox d N
  let Q := localCubeBox d n u N
  let s := -(M : ℤ) • onesVec d
  let ω1 := setCoord ω u true
  let ω0 := setCoord ω u false
  let C := halfOrthantClusterIn R ω1 0
  let Δ := boxTerraceOf R C
  have hsR : s ∈ R := neg_M_onesVec_mem_cubeBox hMN.le
  have hC_ne : C ≠ R := fun heq ↦ by
    dsimp only [C, R] at heq
    exact Set.disjoint_left.mp hpiv.2.1 (by rw [heq]; exact hsR) (Set.mem_Iic.mpr le_rfl)
  obtain ⟨hC_solid, hΔ_T, hΔ_sub, hcases⟩ := localCoStructure ω1 (zero_mem_cubeBox d N)
  have hC_ne' : Set.Icc (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d) ≠
      halfOrthantClusterIn (Set.Icc (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d)) ω1 0 :=
    fun h ↦ hC_ne h.symm
  have hΔ_pos_R : upperClosureZ Δ ∩ R = C := (hcases.resolve_left hC_ne').2
  let ωbar : SiteConfig d := fun z ↦ if z ∈ Q then decide (z ∈ Δbar) else ω z
  have hωbar_off : ∀ z ∉ Q, ωbar z = ω z := fun z hz ↦ by simp only [ωbar, hz, ↓reduceIte]
  have hu_bar_Qbar : u_bar ∈ localCubeBox d (n - 2) u N := hu_bar.2
  have hu_bar_intQ : u_bar ∈ relInterior R Q := localCubeBox_subset_relInterior hn hu_bar_Qbar
  have hu_bar_Q : u_bar ∈ Q := relInterior_subset R Q hu_bar_intQ
  have hu_bar_R : u_bar ∈ R := localCubeBox_subset_cubeBox d n u N hu_bar_Q
  have hωbar_true : setCoord ωbar u_bar true = ωbar := by
    ext z; by_cases hz : z = u_bar
    · subst hz; simp [ωbar, hu_bar_Q, hu_bar.1.1]
    · exact setCoord_of_ne ωbar true hz
  let ωbar0 := setCoord ωbar u_bar false
  have hΔbar_omega1 : Δbar ⊆ omega1 ωbar := fun z hz ↦ by
    rw [mem_omega1]
    by_cases hzQ : z ∈ Q
    · simp [ωbar, hzQ, hz]
    · have hzΔ : z ∈ Δ := by
        have hmem : z ∈ Δbar ∩ (R \ Q) := ⟨hz, hΔbar_T.subset hz, hzQ⟩
        rw [hΔbar_sdiff] at hmem; exact hmem.1
      have hz_ne_u : z ≠ u := fun h ↦ hzQ (h ▸ mem_localCubeBox.mpr ⟨hpiv.1, fun _ ↦ by omega⟩)
      have htrue1 : ω1 z = true := (hΔ_sub hzΔ).2
      rw [hωbar_off z hzQ]
      simpa only [ω1, setCoord_of_ne ω true hz_ne_u] using htrue1
  have hdisj : Disjoint (halfOrthantClusterIn R (setCoord ωbar u_bar true) 0) (Set.Iic s) := by
    rw [hωbar_true, Set.disjoint_left]
    intro w hw hws
    have hw_pos : w ∈ upperClosureZ Δbar ∩ R :=
      halfOrthantClusterIn_subset_upperClosureZ_of_isBoxTerrace hΔbar_T hΔbar_omega1
        ⟨h0_mem, zero_mem_cubeBox d N⟩ hw
    have hwC : w ∈ C := hΔ_pos_R ▸ ⟨hΔbar_sub hw_pos.1, hw_pos.2⟩
    exact Set.disjoint_left.mp hpiv.2.1 hwC hws
  have hωbar0_off : ∀ z ∉ Q, ωbar0 z = ω z := fun z hz ↦ by
    have hne : z ≠ u_bar := fun h ↦ hz (h ▸ hu_bar_Q)
    dsimp only [ωbar0]
    rw [setCoord_of_ne ωbar false hne, hωbar_off z hz]
  have hωbar0_false_on_Q_diff : ∀ z ∈ Q \ Δbar, ωbar0 z = false := fun z ⟨hzQ, hzNot⟩ ↦ by
    by_cases hzu : z = u_bar
    · subst hzu; simp [ωbar0]
    · dsimp only [ωbar0]; rw [setCoord_of_ne ωbar false hzu]; simp [ωbar, hzQ, hzNot]
  have h0_to_u_bar : u_bar ∈ halfOrthantClusterIn R ωbar0 0 := by
    rcases hu_bar_int with hnot_int | hcone
    · rw [mem_boxTerraceInterior] at hnot_int; push Not at hnot_int
      obtain ⟨j, hjNotΔ, hjR⟩ := hnot_int hu_bar.1.1
      have hjQ : u_bar + stdBasis j ∈ Q := ((mem_relInterior.mp hu_bar_intQ).2 j).1 hjR
      have hj_diff : u_bar + stdBasis j ∈ upperClosureZ Δbar \ Δbar :=
        ⟨isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Δbar) u_bar
          (subset_upperClosureZ Δbar hu_bar.1.1) _ (le_add_stdBasis u_bar j), hjNotΔ⟩
      have huC : u ∈ C := (exists_pivotal_mem_boxTerrace hpiv).1
      have huQ : u ∈ Q := mem_localCubeBox.mpr ⟨hpiv.1, fun _ ↦ by omega⟩
      have hagree1 : ∀ z ∉ Q, ω1 z = ωbar0 z := fun z hzQ ↦ by
        have hzu : z ≠ u := fun h ↦ hzQ (h ▸ huQ)
        dsimp only [ω1]; rw [setCoord_of_ne ω true hzu, hωbar0_off z hzQ]
      obtain ⟨y₁, hy₁Q, hy₁C, hy₁_reach, hy₁_bd⟩ :=
        exists_first_in_Q_of_mem_cluster huQ hagree1 huC
      have hy₁_pos_Δ : y₁ ∈ upperClosureZ Δ := by
        have hmem : y₁ ∈ C := hy₁C
        rw [← hΔ_pos_R] at hmem; exact hmem.1
      have hy₁_pos : y₁ ∈ upperClosureZ Δbar := by
        rcases hy₁_bd with rfl | hbd
        · exact h0_mem
        · have hmem : y₁ ∈ upperClosureZ Δ ∩ (R \ relInterior R Q) :=
            ⟨hy₁_pos_Δ, localCubeBox_subset_cubeBox d n u N hy₁Q, fun hi ↦ hi.2 hbd⟩
          rw [← hΔbar_pos_sdiff] at hmem; exact hmem.1
      let Qb : Fin d → ℤ := (N : ℤ) • onesVec d ⊓ (u + (n : ℤ) • onesVec d)
      have hQb_Q : Qb ∈ Q := by
        rw [mem_localCubeBox]; refine ⟨mem_cubeBox.mpr fun i ↦ ?_, fun i ↦ ?_⟩
        · have h1 := (mem_cubeBox.mp hpiv.1) i
          simp only [Qb, Pi.inf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply,
            mul_one]; exact ⟨le_inf (by omega) (by omega), inf_le_left⟩
        · have h1 := (mem_cubeBox.mp hpiv.1) i
          simp only [Qb, Pi.inf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply,
            mul_one]; exact ⟨le_inf (by omega) (by omega), inf_le_right⟩
      have hy₁_le_Qb : y₁ ≤ Qb := (Set.mem_Icc.mp hy₁Q).2
      have hj_le_Qb : u_bar + stdBasis j ≤ Qb := (Set.mem_Icc.mp hjQ).2
      have hQb_diff : Qb ∈ upperClosureZ Δbar \ Δbar :=
        isSolidAbove_iff.mp hΔbar_T.isSolidAbove_upperClosureZ_diff _ hj_diff Qb hj_le_Qb
      have hQb_from_y₁ : Qb ∈ halfOrthantClusterIn R ωbar0 y₁ :=
        halfOrthantClusterIn_Icc_of_le_sub ωbar0 (localCubeBox_subset_cubeBox d n u N hy₁Q)
          (localCubeBox_subset_cubeBox d n u N hQb_Q) hy₁_le_Qb
      obtain ⟨m, z, _, hz_notΔ, hbox, _, hz0, hzm, hadj, _⟩ :=
        hΔbar_T.exists_selfAvoiding_path_upperClosureZ_diff hQb_diff hj_diff
      have hzQ : ∀ k, z k ∈ Q := fun k ↦
        ⟨(le_inf hQb_Q.1 hjQ.1).trans (hbox k).1, (hbox k).2.trans (sup_le hQb_Q.2 hjQ.2)⟩
      have hj_from_Qb : u_bar + stdBasis j ∈ halfOrthantClusterIn R ωbar0 Qb := by
        rw [← hz0, ← hzm]
        exact halfOrthantClusterIn_of_adj_walk (localCubeBox_subset_cubeBox d n u N)
          hωbar0_false_on_Q_diff z hzQ hz_notΔ hadj
      have hf_j : ωbar0 (u_bar + stdBasis j) = false :=
        hωbar0_false_on_Q_diff _ ⟨hjQ, hjNotΔ⟩
      have hstep_back : halfOrthantStepIn R ωbar0 (u_bar + stdBasis j) u_bar := by
        refine ⟨hjR, hu_bar_R, ?_⟩
        have hs := halfOrthantStep_sub_single hf_j j
        rwa [← stdBasis_def, add_sub_cancel_right] at hs
      exact envClusterIn_trans hy₁_reach
        (envClusterIn_trans hQb_from_y₁ (hj_from_Qb.tail hstep_back))
    · exact halfOrthantClusterIn_Icc_of_le_sub ωbar0 (zero_mem_cubeBox d N) hu_bar_R hcone
  have hu_bar_to_S : ¬ Disjoint (halfOrthantClusterIn R ωbar0 0) (Set.Iic s) := by
    obtain ⟨y₀, hy₀_reach, hy₀_le⟩ := Set.not_disjoint_iff.mp hpiv.2.2
    have hy₀_notC : y₀ ∉ C := fun hy₀C ↦ Set.disjoint_left.mp hpiv.2.1 hy₀C hy₀_le
    have hsplit0 := halfOrthantClusterIn_step_split C (zero_mem_cubeBox d N) hy₀_notC hy₀_reach
    rcases hsplit0 with ⟨h0_notC, _⟩ | ⟨z, hzC, w, hwRC, hzw, hw_to_y₀⟩
    · exact absurd (self_mem_halfOrthantClusterIn R ω1 0) h0_notC.2
    · have hnot1 : ¬ halfOrthantStepIn R ω1 z w := fun hs ↦ hwRC.2 (hzC.tail hs)
      obtain ⟨hzu, r, hwr⟩ := pivotal_step_eq_of_not_true' hzw hnot1
      have hwQ : w ∈ Q := mem_localCubeBox.mpr ⟨hwRC.1, fun k ↦ by
        rw [hwr, hzu]; by_cases hkr : k = r
        · subst hkr; simp only [sub_stdBasis_apply, ↓reduceIte]; omega
        · simp only [sub_stdBasis_apply, hkr, ↓reduceIte]; omega⟩
      have hy₂_ex : ∃ y₂ ∈ Q \ C, y₀ ∈ halfOrthantClusterIn R ωbar0 y₂ := by
        by_cases hy₀Q : y₀ ∈ Q
        · exact ⟨y₀, ⟨hy₀Q, hy₀_notC⟩, Relation.ReflTransGen.refl⟩
        · have hsplitQ := halfOrthantClusterIn_step_split Q hwRC hy₀Q hw_to_y₀
          rcases hsplitQ with ⟨⟨_, hwNotQ⟩, _⟩ | ⟨y₂, hy₂Q, w₂, hw₂RCQ, hy₂w₂, hw₂_to_y₀⟩
          · exact absurd hwQ hwNotQ
          · have hy₂_notΔ : y₂ ∉ Δbar := fun hy₂Δ ↦ hy₂w₂.1.2 <| hΔ_pos_R ▸
              ⟨hΔbar_sub (subset_upperClosureZ Δbar hy₂Δ), hΔbar_T.subset hy₂Δ⟩
            have hy₂_false : ωbar0 y₂ = false := hωbar0_false_on_Q_diff y₂ ⟨hy₂Q, hy₂_notΔ⟩
            have hstep_y₂w₂ : halfOrthantStepIn R ωbar0 y₂ w₂ := by
              refine ⟨hy₂w₂.1.1, hw₂RCQ.1.1, ?_⟩
              have hs := hy₂w₂.2.2; rw [envStep_def] at hs ⊢
              simp only [hy₂_false, Bool.false_eq_true, ↓reduceIte]
              cases h0y : setCoord ω u false y₂ <;>
                simp only [h0y, Bool.false_eq_true, ↓reduceIte] at hs
              · exact hs
              · exact posDirs_subset_allDirs d hs
            have hw₂_reach : y₀ ∈ halfOrthantClusterIn R ωbar0 w₂ := by
              refine halfOrthantClusterIn_congr_on_region
                (show (R \ C) \ Q ⊆ R from Set.sdiff_subset.trans Set.sdiff_subset)
                (fun v hv ↦ ?_) hw₂_to_y₀
              have hvu : v ≠ u := fun h ↦ hv.1.2 (h ▸ (exists_pivotal_mem_boxTerrace hpiv).1)
              rw [hωbar0_off v hv.2]
              exact setCoord_of_ne ω false hvu
            exact ⟨y₂, ⟨hy₂Q, hy₂w₂.1.2⟩, Relation.ReflTransGen.head hstep_y₂w₂ hw₂_reach⟩
      obtain ⟨y₂, ⟨hy₂Q, hy₂_notC⟩, hy₀_from_y₂⟩ := hy₂_ex
      have hy₂_notPos : y₂ ∉ upperClosureZ Δbar := fun hy₂Pos ↦ hy₂_notC <|
        hΔ_pos_R ▸ ⟨hΔbar_sub hy₂Pos, localCubeBox_subset_cubeBox d n u N hy₂Q⟩
      have hu_bar_sub_ex : ∃ i : Fin d, u_bar - stdBasis i ∈ R \ upperClosureZ Δbar := by
        have hu_mem := hu_bar.1.1
        rw [hΔbar_eq] at hu_mem
        obtain ⟨i, hiR, hiNot⟩ := hu_mem.2
        exact ⟨i, hiR, fun hpos ↦ hiNot ⟨hiR, hpos⟩⟩
      obtain ⟨i, hiR, hiNotPos⟩ := hu_bar_sub_ex
      have hiQ : u_bar - stdBasis i ∈ Q := ((mem_relInterior.mp hu_bar_intQ).2 i).2 hiR
      obtain ⟨m, z, _, hz_notΔ, _, hzQ, hz0, hzm, hadj, _⟩ :=
        exists_selfAvoiding_path_compl_upperClosureZ_in_Icc (a := -(N : ℤ) • onesVec d ⊔
          (u - (n : ℤ) • onesVec d)) (b := (N : ℤ) • onesVec d ⊓ (u + (n : ℤ) • onesVec d))
          hiNotPos hy₂_notPos
      have hy₂_from_sub : y₂ ∈ halfOrthantClusterIn R ωbar0 (u_bar - stdBasis i) := by
        rw [← hz0, ← hzm]
        exact halfOrthantClusterIn_of_adj_walk (localCubeBox_subset_cubeBox d n u N)
          hωbar0_false_on_Q_diff z (hzQ hiQ hy₂Q) hz_notΔ hadj
      have hstep_sub : halfOrthantStepIn R ωbar0 u_bar (u_bar - stdBasis i) :=
        ⟨hu_bar_R, hiR, halfOrthantStep_sub_single (by simp [ωbar0] : ωbar0 u_bar = false) i⟩
      exact Set.not_disjoint_iff.mpr ⟨y₀, envClusterIn_trans
        (Relation.ReflTransGen.tail h0_to_u_bar hstep_sub)
        (envClusterIn_trans hy₂_from_sub hy₀_from_y₂), hy₀_le⟩
  exact ⟨ωbar, hωbar_off, ⟨hu_bar.1.2, hu_bar_Q⟩, hu_bar_R, hdisj, hu_bar_to_S⟩

end ModificationHelpers

end Papers.arxiv_2208_13115
