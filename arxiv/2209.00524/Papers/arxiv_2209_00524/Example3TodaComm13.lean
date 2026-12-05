module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.Example3TodaComm
import Mathlib.Tactic.FieldSimp

/-!
# Example 3: Toda Symmetry Commutators `[todaSym1, todaSym3]` and `[todaSym2, todaSym3]`

Continuation of `Papers.arxiv_2209_00524.Example3TodaComm`, proving `[todaSym1, todaSym3] = 0`
and `[todaSym2, todaSym3] = 0` on regular jets `IsTodaSymmRegJet` (Section 3.2.2, line 676 of
`arXiv:2209.00524v1`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_00524

open scoped BigOperators

section Commutativity

private lemma sum_five_stencil (f : ℤ × ℤ → ℝ) :
    ∑ p ∈ ({(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} : Finset (ℤ × ℤ)), f p =
      f (-2, 0) + f (-1, 0) + f (0, 0) + f (1, 0) + f (2, 0) := by
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Finset.sum_singleton, and_true, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, zero_ne_one,
    one_ne_zero, neg_eq_zero, or_self, not_false_eq_true, Int.reduceNeg, Int.reduceEq]
  ring

private lemma stencil_union_subset_five {s1 s2 : Finset (ℤ × ℤ)}
    (h1 : s1 ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)})
    (h2 : s2 ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)}) :
    s1 ∪ s2 ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} :=
  Finset.union_subset h1 h2

private lemma five_buckets_zero {d1 dm1 A B C D E : ℝ}
    (hA : A = 0) (hB : B = 0) (hC : C = 0) (hD : D = 0) (hE : E = 0) :
    A / d1 ^ 2 + B / d1 + C / dm1 ^ 2 + D / dm1 + E = 0 := by
  rw [hA, hB, hC, hD, hE]
  simp only [zero_div, add_zero]

private lemma bracket_g13_eq_zero {am2 am1 a0 a1 a2 bm1 b0 b1 : ℝ}
    (cm cp rm1 r0 r1 s0 : ℝ)
    (hcm : am2 - bm1 = cm) (hcp : a2 - b1 = cp) (hrm1 : am1 = rm1)
    (hr0 : a0 = r0) (hr1 : a1 = r1) (hs0 : -b0 = s0)
    (hsum : cm + cp + rm1 + r0 + r1 + s0 = 0) :
    am2 + am1 + a0 + a1 + a2 - (bm1 + b0 + b1) = 0 := by
  linarith

private lemma sub_sub_self_eq (a d : ℝ) : a - (a - d) = d := by ring
private lemma sub_self_sub_eq (a d : ℝ) : a - d - a = -d := by ring
private lemma add_sub_self_eq (a d : ℝ) : a + d - a = d := by ring
private lemma sub_add_self_eq (a d : ℝ) : a - (a + d) = -d := by ring
private lemma add_sub_add_eq (a b c : ℝ) : a + b - (a + c) = b - c := by ring
private lemma add_sub_sub_eq (a b c : ℝ) : a + b - (a - c) = b + c := by ring
private lemma sub_sub_add_eq (a b c : ℝ) : a - b - (a + c) = -(b + c) := by ring
private lemma add_sub_sub_self_eq (a b c : ℝ) : a + b - c - a = b - c := by ring
private lemma add_add_sub_self_eq (a b c : ℝ) : a + b + c - a = b + c := by ring
private lemma add_sub_sub_sub_eq (a b c d : ℝ) : a + b - c - (a - d) = b - c + d := by ring
private lemma add_add_sub_sub_eq (a b c d : ℝ) : a + b + c - (a - d) = b + c + d := by ring
private lemma add_add_sub_add_eq (a b c d : ℝ) : a + b + c - (a + d) = b + c - d := by ring
private lemma add_sub_add_sub_eq (a b c d : ℝ) : a + b - (a + c - d) = b - c + d := by ring
private lemma add_sub_add_add_eq (a b c d : ℝ) : a + b - (a + c + d) = b - c - d := by ring
private lemma two_add_sub_sub_eq (a b c : ℝ) : 2 * (a + b) - a - (a - c) = 2 * b + c := by ring

private lemma bracket_g23_eq_zero {am2 am1 a0 a1 a2 b0 b1 : ℝ}
    (rm2 rm1 r0 r1 r2 s0 s1 : ℝ)
    (hrm2 : am2 = rm2) (hrm1 : am1 = rm1) (hr0 : a0 = r0) (hr1 : a1 = r1) (hr2 : a2 = r2)
    (hs0 : -b0 = s0) (hs1 : -b1 = s1)
    (hsum : rm2 + rm1 + r0 + r1 + r2 + s0 + s1 = 0) :
    am2 + am1 + a0 + a1 + a2 - (b0 + b1) = 0 := by
  linarith

/-- Commutator `[todaSym1, todaSym3] = 0` on regular jets (Section 3.2.2, line 676). -/
theorem toda_comm_1_3 (nm : ℤ × ℤ) {J : ℤ × ℤ → Fin 2 → ℝ} (hJ : IsTodaSymmRegJet J) :
    (todaSym1.symmBracket todaSym3).toFun nm J = 0 := by
  have hd_m2 := hJ (-2) (by omega) (by omega)
  have hd_m1 := hJ (-1) (by omega) (by omega)
  have hd0 := hJ 0 (by omega) (by omega)
  have hd1 := hJ 1 (by omega) (by omega)
  have hd2 := hJ 2 (by omega) (by omega)
  rw [show (-2 : ℤ) - 1 = -3 by ring, show (-2 : ℤ) + 1 = -1 by ring] at hd_m2
  rw [show (-1 : ℤ) - 1 = -2 by ring, show (-1 : ℤ) + 1 = 0 by ring] at hd_m1
  rw [zero_sub, zero_add] at hd0
  rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring] at hd1
  rw [show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) + 1 = 3 by ring] at hd2
  have h20 : J (2, 0) 1 - J (0, 0) 0 ≠ 0 := fun h ↦ hd1 (by linarith)
  have hm20 : J (0, 0) 1 - J (-2, 0) 0 ≠ 0 := fun h ↦ hd_m1 (by linarith)
  have hsub : todaSym1.stencil ∪ todaSym3.stencil ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} :=
    stencil_union_subset_five
      (by
        intro p hp
        simp only [todaSym1_stencil, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        tauto)
      (by simp [todaSym3_stencil])
  apply symmBracket_eq_zero_of_components
  · rw [symmBracket_eq_sum_of_stencil todaSym1 todaSym3 0 hsub, sum_five_stencil, sum_five_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym3_0 nm J hd0 h20 hm20, partialDeriv_todaSym1_0 nm J hd0,
      JetFn.shift_toFun, todaSym1_toFun_zero, todaSym1_toFun_one,
      todaSym3_toFun_zero, todaSym3_toFun_one, zero_add]
    norm_num
    generalize J (-3, 0) 0 = um3 at *; generalize J (-2, 0) 0 = um2 at *
    generalize J (-1, 0) 0 = um1 at *; generalize J (-1, 0) 1 = vm1 at *
    generalize J (0, 0) 0 = u0 at *; generalize J (0, 0) 1 = v0 at *
    generalize J (1, 0) 0 = u1 at *; generalize J (1, 0) 1 = v1 at *
    generalize J (2, 0) 1 = v2 at *; generalize J (3, 0) 1 = v3 at *
    obtain ⟨d0, rfl⟩ : ∃ d0, v1 = um1 - d0 := ⟨um1 - v1, by ring⟩
    obtain ⟨d1, rfl⟩ : ∃ d1, v2 = u0 - d1 := ⟨u0 - v2, by ring⟩
    obtain ⟨dm1, rfl⟩ : ∃ dm1, um2 = v0 + dm1 := ⟨um2 - v0, by ring⟩
    obtain ⟨d2, rfl⟩ : ∃ d2, v3 = u1 - d2 := ⟨u1 - v3, by ring⟩
    obtain ⟨dm2, rfl⟩ : ∃ dm2, um3 = vm1 + dm2 := ⟨um3 - vm1, by ring⟩
    simp only [sub_sub_self_eq, sub_self_sub_eq, add_sub_self_eq, sub_add_self_eq,
      neg_sq, div_neg] at hd0 hd1 hd_m1 hd2 hd_m2 ⊢
    obtain ⟨x0, rfl⟩ : ∃ x0, u0 = um1 + x0 := ⟨u0 - um1, by ring⟩
    obtain ⟨y0, rfl⟩ : ∃ y0, v0 = um1 + y0 := ⟨v0 - um1, by ring⟩
    obtain ⟨x1, rfl⟩ : ∃ x1, u1 = um1 + x1 := ⟨u1 - um1, by ring⟩
    obtain ⟨ym1, rfl⟩ : ∃ ym1, vm1 = um1 + ym1 := ⟨vm1 - um1, by ring⟩
    simp only [add_sub_self_eq, sub_add_self_eq, add_sub_sub_eq, sub_sub_add_eq,
      add_sub_sub_self_eq, add_add_sub_self_eq, add_sub_sub_sub_eq,
      add_add_sub_add_eq, add_sub_add_sub_eq, two_add_sub_sub_eq]
    refine bracket_g13_eq_zero
      (
        (-(x0 + d0) * y0 * (y0 + d0) / d0 ^ 3) / dm1 ^ 2 +
        (-(x0 + d0) * y0 / d0 ^ 3) / dm1
      )
      (
        (x0 ^ 2 * (x0 + d0) / d0 ^ 3) / d1 ^ 2 +
        (-x0 * (x0 + d0) / d0 ^ 3) / d1
      )
      (
        (-(x0 + d0) * y0 * (2 * x0 + d0) / (dm1 * d0 ^ 3)) / d1 +
        ((x0 + d0) * y0 * (2 * y0 + d0) / d0 ^ 3) / dm1 ^ 2 +
        (2 * (x0 + d0) * y0 / d0 ^ 3) / dm1
      )
      (
        ((x0 + d0) ^ 2 * x0 / d0 ^ 3) / d1 ^ 2 +
        (-(x0 + d0) * (2 * x0 + d0) / d0 ^ 3) / d1 +
        (-y0 ^ 2 * (x0 + d0) / d0 ^ 3) / dm1 ^ 2 +
        ((x0 + d0) / d0 ^ 3)
      )
      (
        (-x0 * (x0 + d0) * (2 * x0 + d0) / d0 ^ 3) / d1 ^ 2 +
        ((x0 + d0) * (y0 + dm1) * (2 * x0 + d0) / (dm1 * d0 ^ 3)) / d1
      )
      (
        (x0 * (x0 + d0) / d0 ^ 3) / d1 +
        (-(x0 + d0) * y0 / d0 ^ 3) / dm1 +
        (-(x0 + d0) / d0 ^ 3)
      )
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · field_simp [hd0, hd_m1, hd_m2]; ring
    · field_simp [hd0, hd1, hd2]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · have hD1_2 :
        (x0 ^ 2 * (x0 + d0) / d0 ^ 3) +
        ((x0 + d0) ^ 2 * x0 / d0 ^ 3) +
        (-x0 * (x0 + d0) * (2 * x0 + d0) / d0 ^ 3) = 0 := by ring
      have hD1_1 :
        (-x0 * (x0 + d0) / d0 ^ 3) +
        (-(x0 + d0) * y0 * (2 * x0 + d0) / (dm1 * d0 ^ 3)) +
        (-(x0 + d0) * (2 * x0 + d0) / d0 ^ 3) +
        ((x0 + d0) * (y0 + dm1) * (2 * x0 + d0) / (dm1 * d0 ^ 3)) +
        (x0 * (x0 + d0) / d0 ^ 3) = 0 := by
        field_simp [hd0, hd_m1]; ring
      have hDm1_2 :
        (-(x0 + d0) * y0 * (y0 + d0) / d0 ^ 3) +
        ((x0 + d0) * y0 * (2 * y0 + d0) / d0 ^ 3) +
        (-y0 ^ 2 * (x0 + d0) / d0 ^ 3) = 0 := by ring
      have hDm1_1 :
        (-(x0 + d0) * y0 / d0 ^ 3) +
        (2 * (x0 + d0) * y0 / d0 ^ 3) +
        (-(x0 + d0) * y0 / d0 ^ 3) = 0 := by ring
      have hRest : ((x0 + d0) / d0 ^ 3) + (-(x0 + d0) / d0 ^ 3) = 0 := by ring
      have h5 := five_buckets_zero (d1 := d1) (dm1 := dm1) hD1_2 hD1_1 hDm1_2 hDm1_1 hRest
      simp only [add_div] at h5 ⊢
      rw [← h5]
      abel
  · rw [symmBracket_eq_sum_of_stencil todaSym1 todaSym3 1 hsub, sum_five_stencil, sum_five_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym3_1 nm J hd0 h20 hm20, partialDeriv_todaSym1_1 nm J hd0,
      JetFn.shift_toFun, todaSym1_toFun_zero, todaSym1_toFun_one,
      todaSym3_toFun_zero, todaSym3_toFun_one, zero_add]
    norm_num
    generalize J (-3, 0) 0 = um3 at *; generalize J (-2, 0) 0 = um2 at *
    generalize J (-1, 0) 0 = um1 at *; generalize J (-1, 0) 1 = vm1 at *
    generalize J (0, 0) 0 = u0 at *; generalize J (0, 0) 1 = v0 at *
    generalize J (1, 0) 0 = u1 at *; generalize J (1, 0) 1 = v1 at *
    generalize J (2, 0) 1 = v2 at *; generalize J (3, 0) 1 = v3 at *
    obtain ⟨d0, rfl⟩ : ∃ d0, v1 = um1 - d0 := ⟨um1 - v1, by ring⟩
    obtain ⟨d1, rfl⟩ : ∃ d1, v2 = u0 - d1 := ⟨u0 - v2, by ring⟩
    obtain ⟨dm1, rfl⟩ : ∃ dm1, um2 = v0 + dm1 := ⟨um2 - v0, by ring⟩
    obtain ⟨d2, rfl⟩ : ∃ d2, v3 = u1 - d2 := ⟨u1 - v3, by ring⟩
    obtain ⟨dm2, rfl⟩ : ∃ dm2, um3 = vm1 + dm2 := ⟨um3 - vm1, by ring⟩
    simp only [sub_sub_self_eq, sub_self_sub_eq, add_sub_self_eq, sub_add_self_eq,
      neg_sq, div_neg] at hd0 hd1 hd_m1 hd2 hd_m2 ⊢
    obtain ⟨x0, rfl⟩ : ∃ x0, u0 = um1 + x0 := ⟨u0 - um1, by ring⟩
    obtain ⟨y0, rfl⟩ : ∃ y0, v0 = um1 + y0 := ⟨v0 - um1, by ring⟩
    obtain ⟨x1, rfl⟩ : ∃ x1, u1 = um1 + x1 := ⟨u1 - um1, by ring⟩
    obtain ⟨ym1, rfl⟩ : ∃ ym1, vm1 = um1 + ym1 := ⟨vm1 - um1, by ring⟩
    simp only [sub_add_self_eq, add_sub_sub_eq, sub_sub_add_eq,
      add_sub_sub_sub_eq, add_add_sub_sub_eq,
      add_add_sub_add_eq, add_sub_add_sub_eq, two_add_sub_sub_eq]
    refine bracket_g13_eq_zero
      (
        ((y0 + d0) ^ 2 * y0 / d0 ^ 3) / dm1 ^ 2 +
        (y0 * (y0 + d0) / d0 ^ 3) / dm1
      )
      (
        (-x0 * (x0 + d0) * y0 / d0 ^ 3) / d1 ^ 2 +
        ((x0 + d0) * y0 / d0 ^ 3) / d1
      )
      (
        ((x0 + d0) * y0 * (2 * y0 + d0) / (dm1 * d0 ^ 3)) / d1 +
        (-y0 * (y0 + d0) * (2 * y0 + d0) / d0 ^ 3) / dm1 ^ 2 +
        (-y0 * (2 * y0 + d0) / d0 ^ 3) / dm1
      )
      (
        (-(x0 + d0) ^ 2 * y0 / d0 ^ 3) / d1 ^ 2 +
        (y0 ^ 2 * (y0 + d0) / d0 ^ 3) / dm1 ^ 2 +
        (y0 * (2 * y0 + d0) / d0 ^ 3) / dm1 +
        (y0 / d0 ^ 3)
      )
      (
        ((x0 + d0) * y0 * (2 * x0 + d0) / d0 ^ 3) / d1 ^ 2 +
        ((x0 + d0) * y0 * (-d0 - 2 * y0 - 2 * dm1) / (dm1 * d0 ^ 3)) / d1
      )
      (
        ((x0 + d0) * y0 / d0 ^ 3) / d1 +
        (-y0 * (y0 + d0) / d0 ^ 3) / dm1 +
        (-y0 / d0 ^ 3)
      )
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · field_simp [hd0, hd_m1, hd_m2]; ring
    · field_simp [hd0, hd1, hd2]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · have hD1_2 :
        (-x0 * (x0 + d0) * y0 / d0 ^ 3) +
        (-(x0 + d0) ^ 2 * y0 / d0 ^ 3) +
        ((x0 + d0) * y0 * (2 * x0 + d0) / d0 ^ 3) = 0 := by ring
      have hD1_1 :
        ((x0 + d0) * y0 / d0 ^ 3) +
        ((x0 + d0) * y0 * (2 * y0 + d0) / (dm1 * d0 ^ 3)) +
        ((x0 + d0) * y0 * (-d0 - 2 * y0 - 2 * dm1) / (dm1 * d0 ^ 3)) +
        ((x0 + d0) * y0 / d0 ^ 3) = 0 := by
        field_simp [hd0, hd_m1]; ring
      have hDm1_2 :
        ((y0 + d0) ^ 2 * y0 / d0 ^ 3) +
        (-y0 * (y0 + d0) * (2 * y0 + d0) / d0 ^ 3) +
        (y0 ^ 2 * (y0 + d0) / d0 ^ 3) = 0 := by ring
      have hDm1_1 :
        (y0 * (y0 + d0) / d0 ^ 3) +
        (-y0 * (2 * y0 + d0) / d0 ^ 3) +
        (y0 * (2 * y0 + d0) / d0 ^ 3) +
        (-y0 * (y0 + d0) / d0 ^ 3) = 0 := by ring
      have hRest : (y0 / d0 ^ 3) + (-y0 / d0 ^ 3) = 0 := by ring
      have h5 := five_buckets_zero (d1 := d1) (dm1 := dm1) hD1_2 hD1_1 hDm1_2 hDm1_1 hRest
      simp only [add_div] at h5
      rw [← h5]
      abel

/-- Commutator `[todaSym2, todaSym3] = 0` on regular jets (Section 3.2.2, line 676). -/
theorem toda_comm_2_3 (nm : ℤ × ℤ) {J : ℤ × ℤ → Fin 2 → ℝ} (hJ : IsTodaSymmRegJet J) :
    (todaSym2.symmBracket todaSym3).toFun nm J = 0 := by
  have hd_m2 := hJ (-2) (by omega) (by omega)
  have hd_m1 := hJ (-1) (by omega) (by omega)
  have hd0 := hJ 0 (by omega) (by omega)
  have hd1 := hJ 1 (by omega) (by omega)
  have hd2 := hJ 2 (by omega) (by omega)
  rw [show (-2 : ℤ) - 1 = -3 by ring, show (-2 : ℤ) + 1 = -1 by ring] at hd_m2
  rw [show (-1 : ℤ) - 1 = -2 by ring, show (-1 : ℤ) + 1 = 0 by ring] at hd_m1
  rw [zero_sub, zero_add] at hd0
  rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring] at hd1
  rw [show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) + 1 = 3 by ring] at hd2
  have h20 : J (2, 0) 1 - J (0, 0) 0 ≠ 0 := fun h ↦ hd1 (by linarith)
  have hm20 : J (0, 0) 1 - J (-2, 0) 0 ≠ 0 := fun h ↦ hd_m1 (by linarith)
  have hsub : todaSym2.stencil ∪ todaSym3.stencil ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} :=
    stencil_union_subset_five
      (by
        intro p hp
        simp only [todaSym3a_stencil, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        tauto)
      (by simp [todaSym3_stencil])
  apply symmBracket_eq_zero_of_components
  · rw [symmBracket_eq_sum_of_stencil todaSym2 todaSym3 0 hsub, sum_five_stencil, sum_five_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym3_0 nm J hd0 h20 hm20, partialDeriv_todaSym2_0,
      JetFn.shift_toFun, todaSym3a_toFun_zero, todaSym3a_toFun_one,
      todaSym3_toFun_zero, todaSym3_toFun_one, zero_add]
    norm_num
    generalize J (-2, 0) 0 = um2 at *
    generalize J (-1, 0) 0 = um1 at *; generalize J (-1, 0) 1 = vm1 at *
    generalize J (0, 0) 0 = u0 at *; generalize J (0, 0) 1 = v0 at *
    generalize J (1, 0) 0 = u1 at *; generalize J (1, 0) 1 = v1 at *
    generalize J (2, 0) 1 = v2 at *; generalize J (3, 0) 1 = v3 at *
    obtain ⟨d0, rfl⟩ : ∃ d0, v1 = um1 - d0 := ⟨um1 - v1, by ring⟩
    obtain ⟨d1, rfl⟩ : ∃ d1, v2 = u0 - d1 := ⟨u0 - v2, by ring⟩
    obtain ⟨dm1, rfl⟩ : ∃ dm1, um2 = v0 + dm1 := ⟨um2 - v0, by ring⟩
    obtain ⟨d2, rfl⟩ : ∃ d2, v3 = u1 - d2 := ⟨u1 - v3, by ring⟩
    simp only [sub_sub_self_eq, sub_self_sub_eq, add_sub_self_eq, sub_add_self_eq,
      neg_sq, div_neg] at hd0 hd1 hd_m1 hd2 ⊢
    obtain ⟨x0, rfl⟩ : ∃ x0, u0 = um1 + x0 := ⟨u0 - um1, by ring⟩
    obtain ⟨y0, rfl⟩ : ∃ y0, v0 = um1 + y0 := ⟨v0 - um1, by ring⟩
    obtain ⟨x1, rfl⟩ : ∃ x1, u1 = um1 + x1 := ⟨u1 - um1, by ring⟩
    obtain ⟨ym1, rfl⟩ : ∃ ym1, vm1 = um1 + ym1 := ⟨vm1 - um1, by ring⟩
    simp only [add_sub_self_eq, sub_add_self_eq, add_sub_add_eq, add_sub_sub_eq, sub_sub_add_eq,
      add_sub_sub_self_eq, add_add_sub_self_eq, add_sub_sub_sub_eq,
      add_sub_add_sub_eq, add_sub_add_add_eq, two_add_sub_sub_eq]
    refine bracket_g23_eq_zero
      (
        (-y0 ^ 2 * (x0 + d0) * (y0 - ym1) / d0 ^ 2) / dm1 ^ 2 +
        (-(x0 + d0) * y0 * (2 * y0 - ym1) / d0 ^ 2) / dm1 +
        (-(x0 + d0) * y0 / d0 ^ 2)
      )
      (
        (x0 * (x0 + d0) * y0 * (2 * x0 + d0) / d0 ^ 3) / d1 +
        (-x0 * (x0 + d0) * y0 * (2 * y0 + d0) / d0 ^ 3) / dm1 +
        (-2 * x0 * (x0 + d0) * y0 / d0 ^ 3)
      )
      (
        ((x0 + d0) ^ 2 * (x0 - x1) * x0 / d0 ^ 2) / d1 ^ 2 +
        (-(x0 - x1) * (x0 + d0) * (2 * x0 + d0) / d0 ^ 2) / d1 +
        (y0 ^ 2 * (x0 + d0) * (y0 - ym1) / d0 ^ 2) / dm1 ^ 2 +
        ((x0 + d0) * y0 * (x0 + y0 - x1 - ym1) / d0 ^ 2) / dm1 +
        ((x0 - x1) * (x0 + d0) / d0 ^ 2)
      )
      (
        (-x0 * (x0 + d0) * (y0 + d0) * (2 * x0 + d0) / d0 ^ 3) / d1 +
        ((x0 + d0) * y0 * (y0 + d0) * (2 * x0 + d0) / d0 ^ 3) / dm1 +
        ((x0 + d0) * (y0 + d0) * (2 * x0 + d0) / d0 ^ 3)
      )
      (
        (-(x0 + d0) ^ 2 * (x0 - x1) * x0 / d0 ^ 2) / d1 ^ 2 +
        (x0 * (x0 + d0) * (2 * x0 - x1 + d0) / d0 ^ 2) / d1 +
        (-x0 * (x0 + d0) / d0 ^ 2)
      )
      (
        (x0 * (x0 + d0) * (2 * x0 - x1 + d0) / d0 ^ 2) / d1 +
        (-(x0 + d0) * y0 * (2 * x0 - x1 + d0) / d0 ^ 2) / dm1 +
        (-(x0 + d0) * (2 * x0 - x1 + d0) / d0 ^ 2)
      )
      (
        (-(x0 + d0) * x1 / d0) / d1
      )
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · field_simp [hd0, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]
    · field_simp [hd0, hd1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd2]; ring
    · have hD1_2 :
        ((x0 + d0) ^ 2 * (x0 - x1) * x0 / d0 ^ 2) +
        (-(x0 + d0) ^ 2 * (x0 - x1) * x0 / d0 ^ 2) = 0 := by ring
      have hD1_1 :
        (x0 * (x0 + d0) * y0 * (2 * x0 + d0) / d0 ^ 3) +
        (-(x0 - x1) * (x0 + d0) * (2 * x0 + d0) / d0 ^ 2) +
        (-x0 * (x0 + d0) * (y0 + d0) * (2 * x0 + d0) / d0 ^ 3) +
        (x0 * (x0 + d0) * (2 * x0 - x1 + d0) / d0 ^ 2) +
        (x0 * (x0 + d0) * (2 * x0 - x1 + d0) / d0 ^ 2) +
        (-(x0 + d0) * x1 / d0) = 0 := by
        field_simp [hd0]; ring
      have hDm1_2 :
        (-y0 ^ 2 * (x0 + d0) * (y0 - ym1) / d0 ^ 2) +
        (y0 ^ 2 * (x0 + d0) * (y0 - ym1) / d0 ^ 2) = 0 := by ring
      have hDm1_1 :
        (-(x0 + d0) * y0 * (2 * y0 - ym1) / d0 ^ 2) +
        (-x0 * (x0 + d0) * y0 * (2 * y0 + d0) / d0 ^ 3) +
        ((x0 + d0) * y0 * (x0 + y0 - x1 - ym1) / d0 ^ 2) +
        ((x0 + d0) * y0 * (y0 + d0) * (2 * x0 + d0) / d0 ^ 3) +
        (-(x0 + d0) * y0 * (2 * x0 - x1 + d0) / d0 ^ 2) = 0 := by
        field_simp [hd0]; ring
      have hRest :
        (-(x0 + d0) * y0 / d0 ^ 2) +
        (-2 * x0 * (x0 + d0) * y0 / d0 ^ 3) +
        ((x0 - x1) * (x0 + d0) / d0 ^ 2) +
        ((x0 + d0) * (y0 + d0) * (2 * x0 + d0) / d0 ^ 3) +
        (-x0 * (x0 + d0) / d0 ^ 2) +
        (-(x0 + d0) * (2 * x0 - x1 + d0) / d0 ^ 2) = 0 := by
        field_simp [hd0]; ring
      have h5 := five_buckets_zero (d1 := d1) (dm1 := dm1) hD1_2 hD1_1 hDm1_2 hDm1_1 hRest
      simp only [add_div] at h5
      rw [← h5]
      abel
  · rw [symmBracket_eq_sum_of_stencil todaSym2 todaSym3 1 hsub, sum_five_stencil, sum_five_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym3_1 nm J hd0 h20 hm20, partialDeriv_todaSym2_1,
      JetFn.shift_toFun, todaSym3a_toFun_zero, todaSym3a_toFun_one,
      todaSym3_toFun_zero, todaSym3_toFun_one, zero_add]
    norm_num
    generalize J (-3, 0) 0 = um3 at *; generalize J (-2, 0) 0 = um2 at *
    generalize J (-1, 0) 0 = um1 at *; generalize J (-1, 0) 1 = vm1 at *
    generalize J (0, 0) 0 = u0 at *; generalize J (0, 0) 1 = v0 at *
    generalize J (1, 0) 0 = u1 at *; generalize J (1, 0) 1 = v1 at *
    generalize J (2, 0) 1 = v2 at *
    obtain ⟨d0, rfl⟩ : ∃ d0, v1 = um1 - d0 := ⟨um1 - v1, by ring⟩
    obtain ⟨d1, rfl⟩ : ∃ d1, v2 = u0 - d1 := ⟨u0 - v2, by ring⟩
    obtain ⟨dm1, rfl⟩ : ∃ dm1, um2 = v0 + dm1 := ⟨um2 - v0, by ring⟩
    obtain ⟨dm2, rfl⟩ : ∃ dm2, um3 = vm1 + dm2 := ⟨um3 - vm1, by ring⟩
    simp only [sub_sub_self_eq, sub_self_sub_eq, add_sub_self_eq, sub_add_self_eq,
      neg_sq, div_neg] at hd0 hd1 hd_m1 hd_m2 ⊢
    obtain ⟨x0, rfl⟩ : ∃ x0, u0 = um1 + x0 := ⟨u0 - um1, by ring⟩
    obtain ⟨y0, rfl⟩ : ∃ y0, v0 = um1 + y0 := ⟨v0 - um1, by ring⟩
    obtain ⟨x1, rfl⟩ : ∃ x1, u1 = um1 + x1 := ⟨u1 - um1, by ring⟩
    obtain ⟨ym1, rfl⟩ : ∃ ym1, vm1 = um1 + ym1 := ⟨vm1 - um1, by ring⟩
    simp only [add_sub_self_eq, sub_add_self_eq, add_sub_add_eq, add_sub_sub_eq, sub_sub_add_eq,
      add_sub_sub_sub_eq, add_add_sub_sub_eq,
      add_add_sub_add_eq, add_sub_add_sub_eq, add_sub_add_add_eq, two_add_sub_sub_eq]
    refine bracket_g23_eq_zero
      (
        (y0 ^ 2 * (y0 + d0) * (y0 - ym1) / d0 ^ 2) / dm1 ^ 2 +
        (y0 * (y0 + d0) * (2 * y0 - ym1) / d0 ^ 2) / dm1 +
        (y0 * (y0 + d0) / d0 ^ 2)
      )
      (
        (-x0 * (x0 + d0) * y0 * (2 * y0 + d0) / d0 ^ 3) / d1 +
        (x0 * y0 * (y0 + d0) * (2 * y0 + d0) / d0 ^ 3) / dm1 +
        (x0 * y0 * (2 * y0 + d0) / d0 ^ 3)
      )
      (
        (-(x0 + d0) ^ 2 * (x0 - x1) * y0 / d0 ^ 2) / d1 ^ 2 +
        ((x0 + d0) * y0 * (x0 + y0 - x1 - ym1) / d0 ^ 2) / d1 +
        (-y0 ^ 2 * (y0 + d0) * (y0 - ym1) / d0 ^ 2) / dm1 ^ 2 +
        (-y0 * (y0 - ym1) * (2 * y0 + d0) / d0 ^ 2) / dm1 +
        (-y0 * (y0 - ym1) / d0 ^ 2)
      )
      (
        ((x0 + d0) * y0 * (y0 + d0) * (2 * x0 + d0) / d0 ^ 3) / d1 +
        (-(x0 + d0) * y0 * (y0 + d0) * (2 * y0 + d0) / d0 ^ 3) / dm1 +
        (-2 * (x0 + d0) * y0 * (y0 + d0) / d0 ^ 3)
      )
      (
        ((x0 + d0) ^ 2 * (x0 - x1) * y0 / d0 ^ 2) / d1 ^ 2 +
        (-(x0 + d0) * y0 * (2 * x0 - x1 + d0) / d0 ^ 2) / d1 +
        ((x0 + d0) * y0 / d0 ^ 2)
      )
      (
        (y0 * (d0 + ym1) / d0) / dm1
      )
      (
        (-(x0 + d0) * y0 * (2 * y0 - ym1) / d0 ^ 2) / d1 +
        (y0 * (y0 + d0) * (2 * y0 - ym1) / d0 ^ 2) / dm1 +
        (y0 * (2 * y0 - ym1) / d0 ^ 2)
      )
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · field_simp [hd0, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · field_simp [hd0, hd1]; ring
    · field_simp [hd0, hd_m1, hd_m2]; ring
    · field_simp [hd0, hd1, hd_m1]; ring
    · have hD1_2 :
        (-(x0 + d0) ^ 2 * (x0 - x1) * y0 / d0 ^ 2) +
        ((x0 + d0) ^ 2 * (x0 - x1) * y0 / d0 ^ 2) = 0 := by ring
      have hD1_1 :
        (-x0 * (x0 + d0) * y0 * (2 * y0 + d0) / d0 ^ 3) +
        ((x0 + d0) * y0 * (x0 + y0 - x1 - ym1) / d0 ^ 2) +
        ((x0 + d0) * y0 * (y0 + d0) * (2 * x0 + d0) / d0 ^ 3) +
        (-(x0 + d0) * y0 * (2 * x0 - x1 + d0) / d0 ^ 2) +
        (-(x0 + d0) * y0 * (2 * y0 - ym1) / d0 ^ 2) = 0 := by
        field_simp [hd0]; ring
      have hDm1_2 :
        (y0 ^ 2 * (y0 + d0) * (y0 - ym1) / d0 ^ 2) +
        (-y0 ^ 2 * (y0 + d0) * (y0 - ym1) / d0 ^ 2) = 0 := by ring
      have hDm1_1 :
        (y0 * (y0 + d0) * (2 * y0 - ym1) / d0 ^ 2) +
        (x0 * y0 * (y0 + d0) * (2 * y0 + d0) / d0 ^ 3) +
        (-y0 * (y0 - ym1) * (2 * y0 + d0) / d0 ^ 2) +
        (-(x0 + d0) * y0 * (y0 + d0) * (2 * y0 + d0) / d0 ^ 3) +
        (y0 * (d0 + ym1) / d0) +
        (y0 * (y0 + d0) * (2 * y0 - ym1) / d0 ^ 2) = 0 := by
        field_simp [hd0]; ring
      have hRest :
        (y0 * (y0 + d0) / d0 ^ 2) +
        (x0 * y0 * (2 * y0 + d0) / d0 ^ 3) +
        (-y0 * (y0 - ym1) / d0 ^ 2) +
        (-2 * (x0 + d0) * y0 * (y0 + d0) / d0 ^ 3) +
        ((x0 + d0) * y0 / d0 ^ 2) +
        (y0 * (2 * y0 - ym1) / d0 ^ 2) = 0 := by
        field_simp [hd0]; ring
      have h5 := five_buckets_zero (d1 := d1) (dm1 := dm1) hD1_2 hD1_1 hDm1_2 hDm1_1 hRest
      simp only [add_div] at h5
      rw [← h5]
      abel

end Commutativity

end Papers.arxiv_2209_00524
