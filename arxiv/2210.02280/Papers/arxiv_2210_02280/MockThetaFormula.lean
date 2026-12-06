module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.MockThetaProp31

/-!
# Residue-Class Decomposition: Note 3.1 and Proposition 3.2 (Section 3)

This module formalizes the second half of Section 3 of Minoru Wakimoto, *Mock theta functions and
indefinite modular forms II* (`arXiv:2210.02280v1`):

- **Note 3.1** (`\label{m1:note:2022-917a}`, Eq. `\label{m1:eqn:2022-917h}`): residue-class
  decomposition of the finite difference sum in Proposition 3.1.
- **Proposition 3.2** (`\label{m1:prop:2022-917b}`, Eq. `\label{m1:eqn:2022-917k}`):
  rewritten form of Proposition 3.1 in the variables $(j, r, s)$ used throughout Sections 4--9.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Section 3,
lines 879--1141.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Residue-class summands and index bijections -/

/-- First residue-class summand (`k = 2mr - s`, `0 ≤ s ≤ m`) in Note 3.1 and Proposition 3.2. -/
noncomputable def prop32Part1Term (m : ℝ) (τ z1 z2 : ℂ) (j r s : ℤ) : ℂ :=
  (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2)) *
    cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r - s) ^ 2) / (4 * m))) *
    cexp (2 * π * I * m * (j + 1 / (4 * (m + 1 / 2))) * (z1 - z2)) *
    cexp (-π * I * (2 * (m : ℂ) * r - s) * (z1 - z2)) *
    (thetaPlus s m τ (z1 + z2) + thetaPlus (-s) m τ (z1 + z2))

@[simp]
theorem prop32Part1Term_def (m : ℝ) (τ z1 z2 : ℂ) (j r s : ℤ) :
    prop32Part1Term m τ z1 z2 j r s =
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2)) *
        cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r - s) ^ 2) / (4 * m))) *
        cexp (2 * π * I * m * (j + 1 / (4 * (m + 1 / 2))) * (z1 - z2)) *
        cexp (-π * I * (2 * (m : ℂ) * r - s) * (z1 - z2)) *
        (thetaPlus s m τ (z1 + z2) + thetaPlus (-s) m τ (z1 + z2)) := by
  rfl

/-- Second residue-class summand (`k = 2mr + s`, `0 < s < m`) in Note 3.1 and Proposition 3.2. -/
noncomputable def prop32Part2Term (m : ℝ) (τ z1 z2 : ℂ) (j r s : ℤ) : ℂ :=
  (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2)) *
    cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r + s) ^ 2) / (4 * m))) *
    cexp (2 * π * I * m * (j + 1 / (4 * (m + 1 / 2))) * (z1 - z2)) *
    cexp (-π * I * (2 * (m : ℂ) * r + s) * (z1 - z2)) *
    (thetaPlus s m τ (z1 + z2) + thetaPlus (-s) m τ (z1 + z2))

@[simp]
theorem prop32Part2Term_def (m : ℝ) (τ z1 z2 : ℂ) (j r s : ℤ) :
    prop32Part2Term m τ z1 z2 j r s =
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2)) *
        cexp (2 * π * I * τ * (-((2 * (m : ℂ) * r + s) ^ 2) / (4 * m))) *
        cexp (2 * π * I * m * (j + 1 / (4 * (m + 1 / 2))) * (z1 - z2)) *
        cexp (-π * I * (2 * (m : ℂ) * r + s) * (z1 - z2)) *
        (thetaPlus s m τ (z1 + z2) + thetaPlus (-s) m τ (z1 + z2)) := by
  rfl

/-- Relating `prop31Summand` at $k = rM - s$ to `prop32Part1Term` when $m = M/2$. -/
theorem prop31Summand_sub_eq_prop32Part1Term {M : ℕ} (hM : 0 < M) (τ z1 z2 : ℂ)
    (j r s : ℤ) :
    prop31Summand ((M : ℝ) / 2) τ z1 z2 j (r * M - s) =
      prop32Part1Term ((M : ℝ) / 2) τ z1 z2 j r s := by
  let m : ℝ := (M : ℝ) / 2
  have hm_ne : m ≠ 0 := by dsimp [m]; positivity
  have hrm : ((r * (M : ℤ) - s : ℤ) : ℝ) = -(s : ℝ) + 2 * r * m := by
    dsimp [m]; push_cast; ring
  have hth1 : thetaPlus ((r * (M : ℤ) - s : ℤ) : ℝ) ((M : ℝ) / 2) τ (z1 + z2) =
      thetaPlus (-s : ℝ) ((M : ℝ) / 2) τ (z1 + z2) := by
    change thetaPlus ((r * (M : ℤ) - s : ℤ) : ℝ) m τ (z1 + z2) =
      thetaPlus (-s : ℝ) m τ (z1 + z2)
    rw [hrm]; exact thetaPlus_shift_index (-s : ℝ) hm_ne r τ (z1 + z2)
  have hth2 : thetaPlus (-((r * (M : ℤ) - s : ℤ) : ℝ)) ((M : ℝ) / 2) τ (z1 + z2) =
      thetaPlus (s : ℝ) ((M : ℝ) / 2) τ (z1 + z2) := by
    change thetaPlus (-((r * (M : ℤ) - s : ℤ) : ℝ)) m τ (z1 + z2) =
      thetaPlus (s : ℝ) m τ (z1 + z2)
    rw [show -((r * (M : ℤ) - s : ℤ) : ℝ) = (s : ℝ) + 2 * (-r : ℤ) * m by
      dsimp [m]; push_cast; ring]
    exact thetaPlus_shift_index (s : ℝ) hm_ne (-r) τ (z1 + z2)
  rw [prop31Summand_def, prop32Part1Term_def, hth1, hth2,
    add_comm (thetaPlus (-s : ℝ) ((M : ℝ) / 2) τ (z1 + z2))]
  have hC : ((r * (M : ℤ) - s : ℤ) : ℂ) = 2 * (((M : ℝ) / 2 : ℝ) : ℂ) * r - s := by
    push_cast; ring
  rw [hC]

/-- Relating `prop31Summand` at $k = rM + s$ to `prop32Part2Term` when $m = M/2$. -/
theorem prop31Summand_add_eq_prop32Part2Term {M : ℕ} (hM : 0 < M) (τ z1 z2 : ℂ)
    (j r s : ℤ) :
    prop31Summand ((M : ℝ) / 2) τ z1 z2 j (r * M + s) =
      prop32Part2Term ((M : ℝ) / 2) τ z1 z2 j r s := by
  let m : ℝ := (M : ℝ) / 2
  have hm_ne : m ≠ 0 := by dsimp [m]; positivity
  have hrm : ((r * (M : ℤ) + s : ℤ) : ℝ) = (s : ℝ) + 2 * r * m := by
    dsimp [m]; push_cast; ring
  have hth1 : thetaPlus ((r * (M : ℤ) + s : ℤ) : ℝ) ((M : ℝ) / 2) τ (z1 + z2) =
      thetaPlus (s : ℝ) ((M : ℝ) / 2) τ (z1 + z2) := by
    change thetaPlus ((r * (M : ℤ) + s : ℤ) : ℝ) m τ (z1 + z2) =
      thetaPlus (s : ℝ) m τ (z1 + z2)
    rw [hrm]; exact thetaPlus_shift_index (s : ℝ) hm_ne r τ (z1 + z2)
  have hth2 : thetaPlus (-((r * (M : ℤ) + s : ℤ) : ℝ)) ((M : ℝ) / 2) τ (z1 + z2) =
      thetaPlus (-s : ℝ) ((M : ℝ) / 2) τ (z1 + z2) := by
    change thetaPlus (-((r * (M : ℤ) + s : ℤ) : ℝ)) m τ (z1 + z2) =
      thetaPlus (-s : ℝ) m τ (z1 + z2)
    rw [show -((r * (M : ℤ) + s : ℤ) : ℝ) = -(s : ℝ) + 2 * (-r : ℤ) * m by
      dsimp [m]; push_cast; ring]
    exact thetaPlus_shift_index (-s : ℝ) hm_ne (-r) τ (z1 + z2)
  rw [prop31Summand_def, prop32Part2Term_def, hth1, hth2]
  have hC : ((r * (M : ℤ) + s : ℤ) : ℂ) = 2 * (((M : ℝ) / 2 : ℝ) : ℂ) * r + s := by
    push_cast; ring
  rw [hC]

private lemma sum_Ioc_zero_mul_eq {M : ℕ} (hM : 0 < M) (j : ℤ) (f : ℤ → ℂ) :
    ∑ k ∈ Finset.Ioc (0 : ℤ) (j * M), f k =
      ∑ r ∈ Finset.Ioc (0 : ℤ) j, ∑ s ∈ Finset.Ico (0 : ℤ) M, f (r * M - s) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun k _ ↦ ((k - 1) / (M : ℤ) + 1, (M : ℤ) - 1 - (k - 1) % (M : ℤ)))
    (fun p _ ↦ p.1 * (M : ℤ) - p.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    have hM0 : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    have hm1 : 0 ≤ (k - 1) % (M : ℤ) := Int.emod_nonneg _ hM0.ne'
    have hm2 : (k - 1) % (M : ℤ) < M := Int.emod_lt_of_pos _ hM0
    have hq1 : 0 ≤ (k - 1) / (M : ℤ) := Int.ediv_nonneg (by omega) hM0.le
    have hq2 : (k - 1) / (M : ℤ) < j := by
      have hdiv : (M : ℤ) * ((k - 1) / (M : ℤ)) ≤ k - 1 := by
        linarith [Int.mul_ediv_add_emod (k - 1) M]
      nlinarith
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ico] at hp
    have hM0 : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    have hp1 : 1 ≤ p.1 := by omega
    have hp2 : p.2 ≤ (M : ℤ) - 1 := by omega
    rw [Finset.mem_Ioc]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro k _
    have h := Int.mul_ediv_add_emod (k - 1) M
    linarith
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ico] at hp
    have hM0 : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    have hsplit : p.1 * (M : ℤ) - p.2 - 1 = ((M : ℤ) - 1 - p.2) + (p.1 - 1) * M := by ring
    have hdiv : (p.1 * (M : ℤ) - p.2 - 1) / (M : ℤ) = p.1 - 1 := by
      rw [hsplit, Int.add_mul_ediv_right _ _ hM0.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    have hmod : (p.1 * (M : ℤ) - p.2 - 1) % (M : ℤ) = (M : ℤ) - 1 - p.2 := by
      rw [hsplit, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    ext <;> simp [hdiv, hmod]
  · intro k _
    congr 1
    have h := Int.mul_ediv_add_emod (k - 1) M
    linarith

private lemma sum_Ioc_mul_zero_eq {M : ℕ} (hM : 0 < M) (j : ℤ) (f : ℤ → ℂ) :
    ∑ k ∈ Finset.Ioc (j * M) (0 : ℤ), f k =
      ∑ r ∈ Finset.Ioc j (0 : ℤ), ∑ s ∈ Finset.Ico (0 : ℤ) M, f (r * M - s) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun k _ ↦ (-((-k) / (M : ℤ)), (-k) % (M : ℤ)))
    (fun p _ ↦ p.1 * (M : ℤ) - p.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    have hM0 : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    have hm1 : 0 ≤ (-k) % (M : ℤ) := Int.emod_nonneg _ hM0.ne'
    have hm2 : (-k) % (M : ℤ) < M := Int.emod_lt_of_pos _ hM0
    have hq1 : 0 ≤ (-k) / (M : ℤ) := Int.ediv_nonneg (by omega) hM0.le
    have hq2 : (-k) / (M : ℤ) < -j := by
      have hdiv : (M : ℤ) * ((-k) / (M : ℤ)) ≤ -k := by
        linarith [Int.mul_ediv_add_emod (-k) M]
      nlinarith
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ico] at hp
    have hM0 : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    have hp1 : j + 1 ≤ p.1 := by omega
    have hp2 : p.2 ≤ (M : ℤ) - 1 := by omega
    rw [Finset.mem_Ioc]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro k _
    have h := Int.mul_ediv_add_emod (-k) M
    linarith
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ico] at hp
    have hM0 : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    have hsplit : -(p.1 * (M : ℤ) - p.2) = p.2 + (-p.1) * M := by ring
    have hdiv : (-(p.1 * (M : ℤ) - p.2)) / (M : ℤ) = -p.1 := by
      rw [hsplit, Int.add_mul_ediv_right _ _ hM0.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    have hmod : (-(p.1 * (M : ℤ) - p.2)) % (M : ℤ) = p.2 := by
      rw [hsplit, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hdiv, hmod]
    ext <;> simp
  · intro k _
    congr 1
    have h := Int.mul_ediv_add_emod (-k) M
    linarith

private lemma sum_Ico_zero_nat_split {M : ℕ} (hM : 0 < M) (g : ℤ → ℂ) :
    ∑ s ∈ Finset.Ico (0 : ℤ) M, g s =
      (∑ s ∈ Finset.Icc (0 : ℤ) ((M / 2 : ℕ) : ℤ), g s) +
        ∑ s ∈ Finset.Ioo (0 : ℤ) (((M + 1) / 2 : ℕ) : ℤ), g (M - s) := by
  have hpart : Finset.Ico (0 : ℤ) M =
      Finset.Icc (0 : ℤ) ((M / 2 : ℕ) : ℤ) ∪
        Finset.Ico (((M / 2 : ℕ) : ℤ) + 1) M := by
    ext s
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (0 : ℤ) ((M / 2 : ℕ) : ℤ))
      (Finset.Ico (((M / 2 : ℕ) : ℤ) + 1) M) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hs1 hs2
    omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij' (fun s _ ↦ (M : ℤ) - s) (fun s _ ↦ (M : ℤ) - s) ?_ ?_ ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_Ico] at hs; simp only [Finset.mem_Ioo]; omega
  · intro s hs; simp only [Finset.mem_Ioo] at hs; simp only [Finset.mem_Ico]; omega
  · intro s _; ring
  · intro s _; ring
  · intro s _; congr 1; ring

private lemma note_3_1_finset_eq {M : ℕ} (hM : 0 < M) (τ z1 z2 : ℂ) (j : ℤ) :
    let m : ℝ := (M : ℝ) / 2
    let S1 : Finset ℤ := Finset.Icc 0 ((M / 2 : ℕ) : ℤ)
    let S2 : Finset ℤ := Finset.Ioo 0 (((M + 1) / 2 : ℕ) : ℤ)
    ((∑ k ∈ Finset.Ioc (0 : ℤ) (j * M), prop31Summand m τ z1 z2 j k) -
        ∑ k ∈ Finset.Ioc (j * M) (0 : ℤ), prop31Summand m τ z1 z2 j k) =
      ((∑ r ∈ Finset.Ioc (0 : ℤ) j, ∑ s ∈ S1, prop32Part1Term m τ z1 z2 j r s) -
        ∑ r ∈ Finset.Ioc j (0 : ℤ), ∑ s ∈ S1, prop32Part1Term m τ z1 z2 j r s) +
      ((∑ r ∈ Finset.Ico (0 : ℤ) j, ∑ s ∈ S2, prop32Part2Term m τ z1 z2 j r s) -
        ∑ r ∈ Finset.Ico j (0 : ℤ), ∑ s ∈ S2, prop32Part2Term m τ z1 z2 j r s) := by
  intro m S1 S2
  have h1 := sum_Ioc_zero_mul_eq hM j (prop31Summand m τ z1 z2 j)
  have h2 := sum_Ioc_mul_zero_eq hM j (prop31Summand m τ z1 z2 j)
  have hs1 (r : ℤ) :
      ∑ s ∈ Finset.Ico (0 : ℤ) M, prop31Summand m τ z1 z2 j (r * M - s) =
        (∑ s ∈ S1, prop32Part1Term m τ z1 z2 j r s) +
          ∑ s ∈ S2, prop32Part2Term m τ z1 z2 j (r - 1) s := by
    rw [sum_Ico_zero_nat_split hM]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact prop31Summand_sub_eq_prop32Part1Term hM τ z1 z2 j r s
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show r * (M : ℤ) - ((M : ℤ) - s) = (r - 1) * M + s by ring]
      exact prop31Summand_add_eq_prop32Part2Term hM τ z1 z2 j (r - 1) s
  have hIco (a b : ℤ) :
      (∑ r ∈ Finset.Ioc a b, ∑ s ∈ S2, prop32Part2Term m τ z1 z2 j (r - 1) s) =
        ∑ r ∈ Finset.Ico a b, ∑ s ∈ S2, prop32Part2Term m τ z1 z2 j r s := by
    refine Finset.sum_bij' (fun r _ ↦ r - 1) (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ioc] at hr; simp only [Finset.mem_Ico]; omega
    · intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_Ioc]; omega
    · intro r _; ring
    · intro r _; ring
    · intro _ _; rfl
  rw [h1, h2]
  simp only [hs1, Finset.sum_add_distrib, hIco]
  ring

/-! ### Gaussian bounds and outer summability -/

private lemma re_two_pi_I_mul_real_tau (τ : ℂ) (x : ℝ) :
    (2 * π * I * τ * (x : ℂ)).re = -2 * π * τ.im * x := by
  have h : 2 * π * I * τ * (x : ℂ) = (((2 * π * x : ℝ) : ℂ) * τ) * I := by
    push_cast; ring
  rw [h, Complex.mul_I_re, Complex.im_ofReal_mul]
  ring

private lemma re_two_pi_I_mul_real_diff (x : ℝ) (z1 z2 : ℂ) :
    (2 * π * I * (x : ℂ) * (z1 - z2)).re = -2 * π * x * (z1.im - z2.im) := by
  have h : 2 * π * I * (x : ℂ) * (z1 - z2) = (((2 * π * x : ℝ) : ℂ) * (z1 - z2)) * I := by
    push_cast; ring
  rw [h, Complex.mul_I_re, Complex.im_ofReal_mul, Complex.sub_im]
  ring

private lemma norm_prop31Summand_le {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im)
    (z1 z2 : ℂ) :
    ∃ D B : ℝ, ∀ j k : ℤ, |k| ≤ |j| * M →
      ‖prop31Summand ((M : ℝ) / 2) τ z1 z2 j k‖ ≤
        D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
  let m : ℝ := (M : ℝ) / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hm1 : 0 < m + 1 / 2 := by linarith
  let Cθ : ℝ := ∑ s ∈ Finset.Ico (0 : ℤ) M,
    ‖thetaPlus s m τ (z1 + z2) + thetaPlus (-s) m τ (z1 + z2)‖
  have hθ : ∀ k : ℤ, ‖thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)‖ ≤ Cθ := by
    intro k
    have hM0 : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    let s : ℤ := k % M
    let q : ℤ := k / M
    have hs_mem : s ∈ Finset.Ico (0 : ℤ) M :=
      Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0⟩
    have hm2 : (2 : ℝ) * m = M := by dsimp [m]; ring
    have hdivR : ((M : ℤ) : ℝ) * (q : ℝ) + (s : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.mul_ediv_add_emod k M
    have hkq1 : (k : ℝ) = (s : ℝ) + 2 * q * m := by
      dsimp [m]; rw [← hdivR]; push_cast; ring
    have hkq2 : -(k : ℝ) = -(s : ℝ) + 2 * (-q : ℤ) * m := by
      rw [hkq1]; push_cast; ring
    have htp1 : thetaPlus (k : ℝ) m τ (z1 + z2) = thetaPlus (s : ℝ) m τ (z1 + z2) := by
      rw [hkq1]; exact thetaPlus_shift_index (s : ℝ) hm.ne' q τ (z1 + z2)
    have htp2 : thetaPlus (-(k : ℝ)) m τ (z1 + z2) = thetaPlus (-(s : ℝ)) m τ (z1 + z2) := by
      rw [hkq2]; exact thetaPlus_shift_index (-(s : ℝ)) hm.ne' (-q) τ (z1 + z2)
    rw [htp1, htp2]
    exact Finset.single_le_sum
      (f := fun s : ℤ ↦ ‖thetaPlus s m τ (z1 + z2) + thetaPlus (-s) m τ (z1 + z2)‖)
      (fun _ _ ↦ norm_nonneg _) hs_mem
  let C0 : ℝ := Real.exp (-2 * π * τ.im / (16 * (m + 1 / 2)) +
    2 * π * m / (4 * (m + 1 / 2)) * |z1.im - z2.im|) * Cθ
  let B : ℝ := π * τ.im + 4 * π * m * |z1.im - z2.im|
  refine ⟨C0, B, fun j k hk ↦ ?_⟩
  have hnorm : ‖prop31Summand m τ z1 z2 j k‖ =
      Real.exp (-2 * π * τ.im * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2 -
        (k : ℝ) ^ 2 / (4 * m))) *
        Real.exp (-2 * π * m * (j + 1 / (4 * (m + 1 / 2))) * (z1.im - z2.im) +
          π * k * (z1.im - z2.im)) *
        ‖thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)‖ := by
    simp only [prop31Summand_def, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_exp]
    have hr1 : 2 * π * I * τ * (((m : ℂ) + 1 / 2) * ((j : ℂ) +
          1 / (4 * ((m : ℂ) + 1 / 2))) ^ 2) =
        2 * π * I * τ * (((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hr2 : 2 * π * I * τ * (-((k : ℂ) ^ 2) / (4 * (m : ℂ))) =
        2 * π * I * τ * ((-((k : ℝ) ^ 2) / (4 * m) : ℝ) : ℂ) := by
      push_cast; ring
    have hr3 : 2 * π * I * (m : ℂ) * ((j : ℂ) + 1 / (4 * ((m : ℂ) + 1 / 2))) * (z1 - z2) =
        2 * π * I * ((m * (j + 1 / (4 * (m + 1 / 2))) : ℝ) : ℂ) * (z1 - z2) := by
      push_cast; ring
    have hr4 : -π * I * k * (z1 - z2) =
        2 * π * I * ((-(1 / 2 : ℝ) * k : ℝ) : ℂ) * (z1 - z2) := by
      push_cast; ring
    rw [hr1, hr2, hr3, hr4, re_two_pi_I_mul_real_tau, re_two_pi_I_mul_real_tau,
      re_two_pi_I_mul_real_diff, re_two_pi_I_mul_real_diff]
    rw [← Real.exp_add (-2 * π * τ.im * _), mul_assoc (Real.exp _),
      ← Real.exp_add (-2 * π * (m * _) * _)]
    congr 2
    · congr 1; ring
    · congr 1; ring
  have hkR : |(k : ℝ)| ≤ 2 * m * |(j : ℝ)| := by
    have hk' : |(k : ℝ)| ≤ |(j : ℝ)| * M := by exact_mod_cast hk
    dsimp [m]; linarith
  have hk2 : (k : ℝ) ^ 2 / (4 * m) ≤ m * (j : ℝ) ^ 2 := by
    have hsq : (k : ℝ) ^ 2 ≤ (2 * m * |(j : ℝ)|) ^ 2 := by
      rw [← sq_abs (k : ℝ)]
      exact sq_le_sq' (by linarith [abs_nonneg (k : ℝ)]) hkR
    rw [div_le_iff₀ (by positivity)]
    calc
      (k : ℝ) ^ 2 ≤ (2 * m * |(j : ℝ)|) ^ 2 := hsq
      _ = m * (j : ℝ) ^ 2 * (4 * m) := by rw [mul_pow, sq_abs]; ring
  have hquad : (1 / 2 : ℝ) * (j : ℝ) ^ 2 - (1 / 2 : ℝ) * |(j : ℝ)| + 1 / (16 * (m + 1 / 2)) ≤
      (m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2 - (k : ℝ) ^ 2 / (4 * m) := by
    have hex : (m + 1 / 2) * ((j : ℝ) + 1 / (4 * (m + 1 / 2))) ^ 2 - m * (j : ℝ) ^ 2 =
        (1 / 2 : ℝ) * (j : ℝ) ^ 2 + (1 / 2 : ℝ) * j + 1 / (16 * (m + 1 / 2)) := by
      field_simp [hm1.ne']; ring
    have hj : -|(j : ℝ)| ≤ (j : ℝ) := neg_abs_le _
    linarith
  have htau_exp :
      -2 * π * τ.im * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2 - (k : ℝ) ^ 2 / (4 * m)) ≤
        -(π * τ.im) * (j : ℝ) ^ 2 + (π * τ.im) * |(j : ℝ)| -
          2 * π * τ.im / (16 * (m + 1 / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 2 * π * τ.im)
    calc
      -2 * π * τ.im * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2 - (k : ℝ) ^ 2 / (4 * m))
        = -(2 * π * τ.im * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2 -
            (k : ℝ) ^ 2 / (4 * m))) := by ring
      _ ≤ -(2 * π * τ.im * ((1 / 2 : ℝ) * (j : ℝ) ^ 2 - (1 / 2 : ℝ) * |(j : ℝ)| +
            1 / (16 * (m + 1 / 2)))) := neg_le_neg hmul
      _ = -(π * τ.im) * (j : ℝ) ^ 2 + (π * τ.im) * |(j : ℝ)| -
            2 * π * τ.im / (16 * (m + 1 / 2)) := by ring
  have hz_exp :
      -2 * π * m * (j + 1 / (4 * (m + 1 / 2))) * (z1.im - z2.im) + π * k * (z1.im - z2.im) ≤
        4 * π * m * |z1.im - z2.im| * |(j : ℝ)| +
          2 * π * m / (4 * (m + 1 / 2)) * |z1.im - z2.im| := by
    have hexp :
        -2 * π * m * (j + 1 / (4 * (m + 1 / 2))) * (z1.im - z2.im) + π * k * (z1.im - z2.im) =
          -(2 * π * m * (j : ℝ) * (z1.im - z2.im)) +
            (-(2 * π * m / (4 * (m + 1 / 2)) * (z1.im - z2.im))) +
            π * (k : ℝ) * (z1.im - z2.im) := by
      ring
    have h1 : -(2 * π * m * (j : ℝ) * (z1.im - z2.im)) ≤
        2 * π * m * |(j : ℝ)| * |z1.im - z2.im| := by
      calc
        -(2 * π * m * (j : ℝ) * (z1.im - z2.im)) ≤ |-(2 * π * m * (j : ℝ) * (z1.im - z2.im))| :=
          le_abs_self _
        _ = 2 * π * m * |(j : ℝ)| * |z1.im - z2.im| := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hm]
    have h2 : -(2 * π * m / (4 * (m + 1 / 2)) * (z1.im - z2.im)) ≤
        2 * π * m / (4 * (m + 1 / 2)) * |z1.im - z2.im| := by
      calc
        -(2 * π * m / (4 * (m + 1 / 2)) * (z1.im - z2.im))
          ≤ |-(2 * π * m / (4 * (m + 1 / 2)) * (z1.im - z2.im))| := le_abs_self _
        _ = 2 * π * m / (4 * (m + 1 / 2)) * |z1.im - z2.im| := by
          rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
    have h3 : π * (k : ℝ) * (z1.im - z2.im) ≤ 2 * π * m * |(j : ℝ)| * |z1.im - z2.im| := by
      calc
        π * (k : ℝ) * (z1.im - z2.im) ≤ |π * (k : ℝ) * (z1.im - z2.im)| := le_abs_self _
        _ = π * |(k : ℝ)| * |z1.im - z2.im| := by
          rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        _ ≤ π * (2 * m * |(j : ℝ)|) * |z1.im - z2.im| := by gcongr
        _ = 2 * π * m * |(j : ℝ)| * |z1.im - z2.im| := by ring
    rw [hexp]
    linarith
  rw [hnorm]
  calc
    Real.exp (-2 * π * τ.im * ((m + 1 / 2) * (j + 1 / (4 * (m + 1 / 2))) ^ 2 -
          (k : ℝ) ^ 2 / (4 * m))) *
        Real.exp (-2 * π * m * (j + 1 / (4 * (m + 1 / 2))) * (z1.im - z2.im) +
          π * k * (z1.im - z2.im)) *
        ‖thetaPlus k m τ (z1 + z2) + thetaPlus (-k) m τ (z1 + z2)‖
      ≤ Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + (π * τ.im) * |(j : ℝ)| -
            2 * π * τ.im / (16 * (m + 1 / 2))) *
          Real.exp (4 * π * m * |z1.im - z2.im| * |(j : ℝ)| +
            2 * π * m / (4 * (m + 1 / 2)) * |z1.im - z2.im|) * Cθ := by
        gcongr
        exact hθ k
    _ = C0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
        dsimp only [C0, B]
        rw [← Real.exp_add, mul_assoc (Real.exp _), mul_comm Cθ, ← mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma summable_nat_add_one_mul_exp_neg_quad {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Summable fun j : ℤ ↦
      ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
  let c : ℝ := a / 2
  have hc : 0 < c := half_pos ha
  have hbase : Summable fun j : ℤ ↦ (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) :=
    (summable_exp_neg_quad_abs hc B).mul_left (1 / c + 2)
  refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  have hjabs : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 : (j.natAbs : ℝ) + 1 ≤ (j : ℝ) ^ 2 + 2 := by
    rw [hjabs]
    nlinarith [sq_abs (j : ℝ), sq_nonneg (|(j : ℝ)| - 1 / 2)]
  have h2 : (j : ℝ) ^ 2 ≤ Real.exp (c * (j : ℝ) ^ 2) / c := by
    have := Real.add_one_le_exp (c * (j : ℝ) ^ 2)
    rw [le_div_iff₀ hc]
    linarith
  have h3 : (1 : ℝ) ≤ Real.exp (c * (j : ℝ) ^ 2) := Real.one_le_exp (by positivity)
  have h4 : ((j.natAbs + 1 : ℕ) : ℝ) ≤ (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by
    calc
      ((j.natAbs + 1 : ℕ) : ℝ) = (j.natAbs : ℝ) + 1 := by push_cast; ring
      _ ≤ (j : ℝ) ^ 2 + 2 := h1
      _ ≤ Real.exp (c * (j : ℝ) ^ 2) / c + 2 * Real.exp (c * (j : ℝ) ^ 2) := by gcongr; linarith
      _ = (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by ring
  calc
    ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|)
      ≤ ((1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2)) *
          Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
        gcongr
    _ = (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [c]; ring

private lemma summable_block_of_bound {M : ℕ} {τ : ℂ} (hτ : 0 < τ.im)
    (D B : ℝ) (Rpos Rneg : ℤ → Finset ℤ) (S : Finset ℤ) (hS : S.card ≤ M + 1)
    (term : ℤ → ℤ → ℤ → ℂ)
    (hcard_pos : ∀ j : ℤ, 0 ≤ j → (Rpos j).card ≤ j.natAbs + 1 ∧ Rneg j = ∅)
    (hcard_neg : ∀ j : ℤ, j < 0 → (Rneg j).card ≤ j.natAbs + 1 ∧ Rpos j = ∅)
    (hb : ∀ j r s : ℤ, (r ∈ Rpos j ∨ r ∈ Rneg j) → s ∈ S →
      ‖term j r s‖ ≤ max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Rpos j, ∑ s ∈ S, term j r s) - ∑ r ∈ Rneg j, ∑ s ∈ S, term j r s := by
  have hbase := (summable_nat_add_one_mul_exp_neg_quad
    (a := π * τ.im) (by positivity) B).mul_left (max D 0 * (M + 1))
  refine Summable.of_norm ?_
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have hsum_le (R : Finset ℤ) (hR : ∀ r ∈ R, ∀ s ∈ S,
      ‖term j r s‖ ≤ max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) :
      ‖∑ r ∈ R, ∑ s ∈ S, term j r s‖ ≤
        (R.card : ℝ) * (S.card : ℝ) *
          (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r ∈ R, ‖∑ s ∈ S, term j r s‖
        ≤ ∑ r ∈ R, ∑ s ∈ S, ‖term j r s‖ := by gcongr with r _; exact norm_sum_le _ _
      _ ≤ ∑ r ∈ R, ∑ s ∈ S, (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
          gcongr with r hr s hs; exact hR r hr s hs
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hSR : (S.card : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast hS
  by_cases hj : 0 ≤ j
  · obtain ⟨hc, he⟩ := hcard_pos j hj
    rw [he, Finset.sum_empty, sub_zero]
    have hcR : (Rpos j).card ≤ j.natAbs + 1 := hc
    have hcR' : ((Rpos j).card : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast hcR
    refine (hsum_le (Rpos j) fun r hr s hs ↦ hb j r s (Or.inl hr) hs).trans ?_
    calc
      ((Rpos j).card : ℝ) * (S.card : ℝ) *
          (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|))
        ≤ ((j.natAbs + 1 : ℕ) : ℝ) * (M + 1 : ℝ) *
            (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by gcongr
      _ = _ := by ring
  · obtain ⟨hc, he⟩ := hcard_neg j (not_le.mp hj)
    rw [he, Finset.sum_empty, zero_sub, norm_neg]
    have hcR' : ((Rneg j).card : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    refine (hsum_le (Rneg j) fun r hr s hs ↦ hb j r s (Or.inr hr) hs).trans ?_
    calc
      ((Rneg j).card : ℝ) * (S.card : ℝ) *
          (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|))
        ≤ ((j.natAbs + 1 : ℕ) : ℝ) * (M + 1 : ℝ) *
            (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by gcongr
      _ = _ := by ring

/-- Outer $j$-summability of the first residue-class block in Note 3.1 and Proposition 3.2. -/
theorem summable_prop32Part1 {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im) (z1 z2 : ℂ) :
    let m : ℝ := (M : ℝ) / 2
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Ioc (0 : ℤ) j, ∑ s ∈ Finset.Icc (0 : ℤ) ((M / 2 : ℕ) : ℤ),
          prop32Part1Term m τ z1 z2 j r s) -
        ∑ r ∈ Finset.Ioc j (0 : ℤ), ∑ s ∈ Finset.Icc (0 : ℤ) ((M / 2 : ℕ) : ℤ),
          prop32Part1Term m τ z1 z2 j r s := by
  intro m
  obtain ⟨D, B, hD⟩ := norm_prop31Summand_le hM hτ z1 z2
  refine summable_block_of_bound (M := M) hτ D B
    (fun j ↦ Finset.Ioc 0 j) (fun j ↦ Finset.Ioc j 0)
    (Finset.Icc 0 ((M / 2 : ℕ) : ℤ))
    (by rw [Int.card_Icc]; exact Int.toNat_le.mpr (by omega)) (prop32Part1Term m τ z1 z2)
    (fun j hj ↦ ⟨by rw [Int.card_Ioc]; exact Int.toNat_le.mpr (by omega),
      Finset.Ioc_eq_empty (by omega)⟩)
    (fun j hj ↦ ⟨by rw [Int.card_Ioc]; exact Int.toNat_le.mpr (by omega),
      Finset.Ioc_eq_empty (by omega)⟩) ?_
  intro j r s hr hs
  rw [← prop31Summand_sub_eq_prop32Part1Term hM τ z1 z2 j r s]
  simp only [Finset.mem_Ioc, Finset.mem_Icc] at hr hs
  have hM2 : (2 : ℤ) * (M / 2 : ℕ) ≤ M := by omega
  have hk : |r * M - s| ≤ |j| * M := by
    rw [abs_le]
    rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · have hj0 : 0 ≤ j := by omega
      rw [abs_of_nonneg hj0]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hj0 : j < 0 := by omega
      rw [abs_of_neg hj0]
      exact ⟨by nlinarith, by nlinarith⟩
  exact (hD j (r * M - s) hk).trans
    (mul_le_mul_of_nonneg_right (le_max_left D 0) (Real.exp_pos _).le)

/-- Outer $j$-summability of the second residue-class block in Note 3.1 and Proposition 3.2. -/
theorem summable_prop32Part2 {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im) (z1 z2 : ℂ) :
    let m : ℝ := (M : ℝ) / 2
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Ico (0 : ℤ) j,
          ∑ s ∈ Finset.Ioo (0 : ℤ) (((M + 1) / 2 : ℕ) : ℤ),
            prop32Part2Term m τ z1 z2 j r s) -
        ∑ r ∈ Finset.Ico j (0 : ℤ),
          ∑ s ∈ Finset.Ioo (0 : ℤ) (((M + 1) / 2 : ℕ) : ℤ),
            prop32Part2Term m τ z1 z2 j r s := by
  intro m
  obtain ⟨D, B, hD⟩ := norm_prop31Summand_le hM hτ z1 z2
  refine summable_block_of_bound (M := M) hτ D B
    (fun j ↦ Finset.Ico 0 j) (fun j ↦ Finset.Ico j 0)
    (Finset.Ioo 0 (((M + 1) / 2 : ℕ) : ℤ))
    (by rw [Int.card_Ioo]; exact Int.toNat_le.mpr (by omega)) (prop32Part2Term m τ z1 z2)
    (fun j hj ↦ ⟨by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega),
      Finset.Ico_eq_empty (by omega)⟩)
    (fun j hj ↦ ⟨by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega),
      Finset.Ico_eq_empty (by omega)⟩) ?_
  intro j r s hr hs
  rw [← prop31Summand_add_eq_prop32Part2Term hM τ z1 z2 j r s]
  simp only [Finset.mem_Ico, Finset.mem_Ioo] at hr hs
  have hMs : 2 * s < M := by omega
  have hk : |r * M + s| ≤ |j| * M := by
    rw [abs_le]
    rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · have hj0 : 0 ≤ j := by omega
      rw [abs_of_nonneg hj0]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hj0 : j < 0 := by omega
      rw [abs_of_neg hj0]
      exact ⟨by nlinarith, by nlinarith⟩
  exact (hD j (r * M + s) hk).trans
    (mul_le_mul_of_nonneg_right (le_max_left D 0) (Real.exp_pos _).le)

/-- **Note 3.1** (`\label{m1:note:2022-917a}`, Eq. `\label{m1:eqn:2022-917h}`): for
$m = M/2 \in \frac12\mathbb{N}_+$ and $\mathrm{Im}\,\tau > 0$, the finite-difference sum
in Proposition 3.1 decomposes into residue-class sums over $0 \le s \le m$ and $0 < s < m$. -/
theorem note_3_1 {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im) (z1 z2 : ℂ) :
    let m : ℝ := (M : ℝ) / 2
    (∑' j : ℤ,
        ((∑ k ∈ Finset.Ioc (0 : ℤ) (j * M), prop31Summand m τ z1 z2 j k) -
          ∑ k ∈ Finset.Ioc (j * M) (0 : ℤ), prop31Summand m τ z1 z2 j k)) =
      (∑' j : ℤ,
          ((∑ r ∈ Finset.Ioc (0 : ℤ) j, ∑ s ∈ Finset.Icc (0 : ℤ) ((M / 2 : ℕ) : ℤ),
              prop32Part1Term m τ z1 z2 j r s) -
            ∑ r ∈ Finset.Ioc j (0 : ℤ), ∑ s ∈ Finset.Icc (0 : ℤ) ((M / 2 : ℕ) : ℤ),
              prop32Part1Term m τ z1 z2 j r s)) +
        ∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j,
              ∑ s ∈ Finset.Ioo (0 : ℤ) (((M + 1) / 2 : ℕ) : ℤ),
                prop32Part2Term m τ z1 z2 j r s) -
            ∑ r ∈ Finset.Ico j (0 : ℤ),
              ∑ s ∈ Finset.Ioo (0 : ℤ) (((M + 1) / 2 : ℕ) : ℤ),
                prop32Part2Term m τ z1 z2 j r s) := by
  intro m
  have hs1 := summable_prop32Part1 hM hτ z1 z2
  have hs2 := summable_prop32Part2 hM hτ z1 z2
  rw [← hs1.tsum_add hs2]
  exact tsum_congr fun j ↦ note_3_1_finset_eq hM τ z1 z2 j

/-- **Proposition 3.2** (`\label{m1:prop:2022-917b}`, Eq. `\label{m1:eqn:2022-917k}`):
rewritten expansion of
$\theta_{\frac12, m+\frac12}^{(-)}(\tau, \frac{m(z_1-z_2)}{m+\frac12})
\Phi^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$ in the variables $(j, r, s)$ for
$m = M/2 \in \frac12\mathbb{N}_+$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem thetaMinus_mul_phiAst_eq_split {M : ℕ} (hM : 0 < M) {τ : ℂ} (hτ : 0 < τ.im)
    {z1 z2 : ℂ} (hz1 : z1 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz2 : z2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    let m : ℝ := (M : ℝ) / 2
    thetaMinus (1 / 2) (m + 1 / 2) τ (m * (z1 - z2) / (m + 1 / 2)) *
        phiAst 1 m 0 τ z1 z2 0 =
      I * ModularForm.eta τ ^ 3 *
          (-(thetaMinus (-(1 / 2)) (m + 1 / 2) τ (z1 + z2 + (z1 - z2) / (2 * m + 1)) /
              vartheta11 τ z1) +
            thetaMinus (1 / 2) (m + 1 / 2) τ (z1 + z2 - (z1 - z2) / (2 * m + 1)) /
              vartheta11 τ z2) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Ioc (0 : ℤ) j, ∑ s ∈ Finset.Icc (0 : ℤ) ((M / 2 : ℕ) : ℤ),
              prop32Part1Term m τ z1 z2 j r s) -
            ∑ r ∈ Finset.Ioc j (0 : ℤ), ∑ s ∈ Finset.Icc (0 : ℤ) ((M / 2 : ℕ) : ℤ),
              prop32Part1Term m τ z1 z2 j r s)) -
        ∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j,
              ∑ s ∈ Finset.Ioo (0 : ℤ) (((M + 1) / 2 : ℕ) : ℤ),
                prop32Part2Term m τ z1 z2 j r s) -
            ∑ r ∈ Finset.Ico j (0 : ℤ),
              ∑ s ∈ Finset.Ioo (0 : ℤ) (((M + 1) / 2 : ℕ) : ℤ),
                prop32Part2Term m τ z1 z2 j r s) := by
  intro m
  rw [thetaMinus_mul_phiAst_eq hM hτ hz1 hz2, note_3_1 hM hτ z1 z2]
  ring

end Papers.arxiv_2210_02280
