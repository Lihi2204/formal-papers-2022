module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Witte Morris,
   "Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product",
   arXiv:2204.02391 (v1), https://arxiv.org/abs/2204.02391v1.
   Original paper copyright (c) 2022 Dave Witte Morris, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2204_02391.SmallCases
public import Papers.arxiv_2204_02391.WuCharacterization

import Mathlib.Tactic.Ring

/-!
# Main Hamiltonicity Results for Pushed Directed Tori (`arXiv:2204.02391v1`)

This module proves the Section 4 direct characterization of directed Hamilton cycles in
`puncturedTorus m n 2 2` (Corollary 2.5), establishes the main theorem for pushed directed tori
`(torus m n).pushed` (Proposition 1.1) together with the SageMath inequality equivalence
(Figure 1), proves the Klerlein–Carr conjecture (Corollary 1.2), collects the small-parameter and
`m = 3` specializations (Remarks 1.3), proves uniqueness of Hamiltonian cycle covers in punctured
tori and the exact count of two Hamiltonian cycle covers in pushed tori (Remark 2.4(1)), and
provides sharpness witnesses showing each clause of Proposition 1.1 is essential. All declarations
live in `namespace Papers.arxiv_2204_02391` under standard Lean axioms.

## Main declarations

- **Section 4 direct proof of Corollary 2.5**: `wuThm2_direct`, `wuThm2`.
- **Proposition 1.1 and SageMath form**:
  `pushedTorus_hamiltonian_iff_cond`, `pushedTorus_hamiltonian_iff`,
  `min_crt_ne_min_crt_of_coprime`, `pushedTorus_hamiltonian_iff_le`.
- **Corollary 1.2 (`\label{HamNotHam}`, Klerlein–Carr conjecture)**:
  `not_pushedTorus_hamiltonian_of_torus_hamiltonian`.
- **Remarks 1.3 and Figure 1**:
  `remark_small_m_two_classification`, `remark_two_two_both_hamiltonian`,
  `pushedTorus_three_hamiltonian_iff_of_three_le`, `pushedTorus_three_hamiltonian_iff`,
  `pushedTorus_three_five_hamiltonian`.
- **Remark 2.4(1) (uniqueness and exact count of two Hamilton cycles)**:
  `existsUnique_hamiltonCycleCover_puncturedTorus`,
  `exists_unique_pair_hamiltonCycleCovers_pushedTorus`.
- **Sharpness witnesses for Proposition 1.1**:
  `not_pushedTorus_three_six_hamiltonian`, `not_pushedTorus_three_four_hamiltonian`,
  `not_pushedTorus_five_eight_hamiltonian`.

## Source correspondence

- Proposition 1.1 (`\label{main}`,
  `HCPushedVertex.tex`, lines 151–162) and Figure 1 (`\label{code}`, lines 195–217):
  `pushedTorus_hamiltonian_iff_cond`, `pushedTorus_hamiltonian_iff`,
  `min_crt_ne_min_crt_of_coprime`, `pushedTorus_hamiltonian_iff_le`,
  `pushedTorus_three_five_hamiltonian`.
- Corollary 1.2 (`\label{HamNotHam}`, `HCPushedVertex.tex`, lines 176–178):
  `not_pushedTorus_hamiltonian_of_torus_hamiltonian`.
- Remarks 1.3 (`\label{mainRems}`, `HCPushedVertex.tex`, lines 180–190):
  `remark_small_m_two_classification`, `remark_two_two_both_hamiltonian`,
  `pushedTorus_three_hamiltonian_iff_of_three_le`, `pushedTorus_three_hamiltonian_iff`.
- Remark 2.4(1) (`HCPushedVertex.tex`, lines 403–406):
  `existsUnique_hamiltonCycleCover_puncturedTorus`,
  `exists_unique_pair_hamiltonCycleCovers_pushedTorus`.
- Corollary 2.5 (`\label{WuThm2}`, `HCPushedVertex.tex`, lines 414–425) and Section 4 direct
  proof (`HCPushedVertex.tex`, lines 676–704): `wuThm2_direct`, `wuThm2`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2204_02391

/-! ### Section 4 Direct Proof of Corollary 2.5 -/

section DirectProof

private lemma compl_rectSet_two_two_nonempty {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) :
    ((rectSet m n 2 2)ᶜ : Set (Fin m × Fin n)).Nonempty :=
  ⟨((-1 : Fin m), (0 : Fin n)), fun h ↦
    fin_neg_one_not_lt (by omega : 2 < m) (mem_rectSet_iff.mp h).1⟩

private lemma not_hamiltonian_of_gcd_eq_two_of_lt {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hgcd2 : Nat.gcd m n = 2)
    {H : Digraph ↥((rectSet m n 2 2)ᶜ)}
    (hH : (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H)
    (hlt : crtRep m n 0 (-2) < crtRep m n (-2) 0) :
    ¬ H.HasDirectedHamiltonCycle := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have hgcd_z : Int.gcd (m : ℤ) (n : ℤ) = 2 := by rw [Int.gcd_natCast_natCast, hgcd2]
  have hdvd2 : (Int.gcd (m : ℤ) (n : ℤ) : ℤ) ∣ 2 := by rw [hgcd_z]; decide
  have h2m : (2 : ℤ) ∣ (m : ℤ) := by
    exact_mod_cast (hgcd2 ▸ Nat.gcd_dvd_left m n : 2 ∣ m)
  obtain ⟨hright, hup⟩ := travelCount_puncturedTorus_two_two_of_lt hm hn hH hlt
  have hmod02 : (0 : ℤ) ≡ -2 [ZMOD (Int.gcd (m : ℤ) (n : ℤ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simpa using hdvd2)
  have hmdvd : (m : ℤ) ∣ crtRep m n 0 (-2) :=
    Int.modEq_zero_iff_dvd.mp (isCrtRep_crtRep hm0 hn0 hmod02).modEq_left
  have h2_x : (2 : ℤ) ∣ (travelRightCount H / m : ℕ) := by
    rw [Int.natCast_ediv, hright, Int.mul_ediv_assoc 2 hmdvd]
    exact dvd_mul_right 2 _
  have h20_eq : crtRep m n 2 0 = crtRep m n 0 (-2) + 2 :=
    crtRep_two_zero_eq (by lia) (by lia) hdvd2 hlt
  have hmod20 : (2 : ℤ) ≡ 0 [ZMOD (Int.gcd (m : ℤ) (n : ℤ) : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr hdvd2
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ crtRep m n 2 0 :=
    Int.modEq_zero_iff_dvd.mp (isCrtRep_crtRep hm0 hn0 hmod20).modEq_right
  have hup' : (travelUpCount H : ℤ) = (n : ℤ) * ((m : ℤ) - 2 * q) := by
    have hc : crtRep m n 0 (-2) = (n : ℤ) * q - 2 := by lia
    rw [hup, hc]; ring
  have h2_y : (2 : ℤ) ∣ (travelUpCount H / n : ℕ) := by
    rw [Int.natCast_ediv, hup', Int.mul_ediv_cancel_left _ hn0]
    exact dvd_sub h2m (dvd_mul_right 2 q)
  rw [hasDirectedHamiltonCycle_iff_gcd_knotClass_eq_one (by omega) (by omega)
    (compl_rectSet_two_two_nonempty hm) (by rwa [puncturedTorus_def] at hH)]
  intro hgcd1
  have h2_nat : 2 ∣ Nat.gcd (travelRightCount H / m) (travelUpCount H / n) :=
    Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h2_x) (Int.natCast_dvd_natCast.mp h2_y)
  rw [hgcd1] at h2_nat
  exact absurd (Nat.le_of_dvd (by decide) h2_nat) (by decide)

private lemma not_hamiltonian_of_gcd_eq_two {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hgcd2 : Nat.gcd m n = 2)
    {H : Digraph ↥((rectSet m n 2 2)ᶜ)}
    (hH : (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H) :
    ¬ H.HasDirectedHamiltonCycle := by
  rcases travelCount_puncturedTorus_two_two hm hn hH with ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩
  · exact not_hamiltonian_of_gcd_eq_two_of_lt hm hn hgcd2 hH hlt
  · let φ := puncturedTorusCommIso m n 2 2
    let H' : Digraph ↥((rectSet n m 2 2)ᶜ) := ⟨fun x y ↦ H.Adj (φ.symm x) (φ.symm y)⟩
    have hH_iso : ∀ u v : ↥((rectSet m n 2 2)ᶜ), H.Adj u v ↔ H'.Adj (φ u) (φ v) :=
      fun u v ↦ by simp [H']
    have hH' : (puncturedTorus n m 2 2).IsVertexDisjointCycleCover H' :=
      (φ.isVertexDisjointCycleCover_iff hH_iso).mp hH
    let ψ : H.Iso H' :=
      { toEquiv := φ.toEquiv, map_rel_iff' := fun {u v} ↦ (hH_iso u v).symm }
    have hlt' : crtRep n m 0 (-2) < crtRep n m (-2) 0 := by
      rwa [crtRep_swap m n (-2) 0, crtRep_swap m n 0 (-2)]
    intro hham
    exact not_hamiltonian_of_gcd_eq_two_of_lt hn hm (Nat.gcd_comm m n ▸ hgcd2) hH' hlt'
      (ψ.hasDirectedHamiltonCycle_iff.mp hham)

private lemma one_le_travelRightCount_and_travelUpCount {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {H : Digraph ↥((rectSet m n 2 2)ᶜ)}
    (hH : (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H) :
    1 ≤ travelRightCount H ∧ 1 ≤ travelUpCount H := by
  classical
  have hH' : ((torus m n).induce (rectSet m n 2 2)ᶜ).IsVertexDisjointCycleCover H := by
    rwa [← puncturedTorus_def]
  have hu1_not : ((1 : Fin m), (-1 : Fin n)) ∉ rectSet m n 2 2 := fun h ↦
    fin_neg_one_not_lt (by omega : 2 < n) (mem_rectSet_iff.mp h).2
  have hu1_R : travelsRight H ⟨((1 : Fin m), (-1 : Fin n)), hu1_not⟩ := by
    rw [travelsRight_iff_not_travelsUp (by omega : 2 ≤ m) hH']
    intro hU
    refine hU.mem (mem_rectSet_iff.mpr ?_)
    have h1 : (((1 : Fin m), (-1 : Fin n)) + (0, 1)).1.val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
    have h2 : (((1 : Fin m), (-1 : Fin n)) + (0, 1)).2.val = 0 := by simp
    rw [h1, h2]; exact ⟨by decide, by decide⟩
  have hu2_not : ((-1 : Fin m), (1 : Fin n)) ∉ rectSet m n 2 2 := fun h ↦
    fin_neg_one_not_lt (by omega : 2 < m) (mem_rectSet_iff.mp h).1
  have hu2_U : travelsUp H ⟨((-1 : Fin m), (1 : Fin n)), hu2_not⟩ := by
    rw [travelsUp_iff_not_travelsRight (by omega : 2 ≤ m) hH']
    intro hR
    refine hR.mem (mem_rectSet_iff.mpr ?_)
    have h1 : (((-1 : Fin m), (1 : Fin n)) + (1, 0)).1.val = 0 := by simp
    have h2 : (((-1 : Fin m), (1 : Fin n)) + (1, 0)).2.val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [h1, h2]; exact ⟨by decide, by decide⟩
  refine ⟨?_, ?_⟩
  · rw [travelRightCount_eq_card_filter]
    exact Finset.card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hu1_R⟩⟩
  · rw [travelUpCount_eq_card_filter]
    exact Finset.card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hu2_U⟩⟩

private lemma travelCounts_eq_crtRep_of_coprime {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : m.Coprime n)
    {H : Digraph ↥((rectSet m n 2 2)ᶜ)}
    (hH : (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H) :
    (travelRightCount H : ℤ) = crtRep m n 0 (-4) ∧
      (travelUpCount H : ℤ) = crtRep m n (-4) 0 := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have hH' : ((torus m n).induce (rectSet m n 2 2)ᶜ).IsVertexDisjointCycleCover H := by
    rwa [← puncturedTorus_def]
  have hmdvd : (m : ℤ) ∣ (travelRightCount H : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_travelRightCount (by omega : 2 ≤ m) hH')
  have hndvd : (n : ℤ) ∣ (travelUpCount H : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_travelUpCount (by omega : 2 ≤ m) hH')
  have hsum_nat : travelRightCount H + travelUpCount H = m * n - 4 := by
    rw [← card_compl_rectSet (by omega : 2 ≤ m) (by omega : 2 ≤ n)]
    exact travelRightCount_add_travelUpCount (by omega : 2 ≤ m) hH'
  have h4le : 4 ≤ m * n := by
    have := Nat.mul_le_mul hm hn; omega
  have hsum : (travelRightCount H : ℤ) + (travelUpCount H : ℤ) = (m : ℤ) * (n : ℤ) - 4 := by
    exact_mod_cast (by rw [hsum_nat, Int.ofNat_sub h4le]; push_cast; rfl :
      ((travelRightCount H + travelUpCount H : ℕ) : ℤ) = (m : ℤ) * (n : ℤ) - 4)
  have hlcm : (Int.lcm (m : ℤ) (n : ℤ) : ℤ) = (m : ℤ) * (n : ℤ) := by
    rw [Int.lcm_natCast_natCast, hcop.lcm_eq_mul, Nat.cast_mul]
  obtain ⟨hR1, hU1⟩ := one_le_travelRightCount_and_travelUpCount hm hn hH
  have hR_mod_n : (travelRightCount H : ℤ) ≡ -4 [ZMOD (n : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨k, hk⟩ := hndvd
    exact ⟨k - (m : ℤ), by lia⟩
  have hU_mod_m : (travelUpCount H : ℤ) ≡ -4 [ZMOD (m : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨k, hk⟩ := hmdvd
    exact ⟨k - (n : ℤ), by lia⟩
  have hR_rep : IsCrtRep m n 0 (-4) (travelRightCount H : ℤ) :=
    isCrtRep_iff.mpr ⟨Int.modEq_zero_iff_dvd.mpr hmdvd, hR_mod_n, by lia, by lia⟩
  have hU_rep : IsCrtRep m n (-4) 0 (travelUpCount H : ℤ) :=
    isCrtRep_iff.mpr ⟨hU_mod_m, Int.modEq_zero_iff_dvd.mpr hndvd, by lia, by lia⟩
  exact ⟨(crtRep_eq_of_isCrtRep hm0 hn0 hR_rep).symm,
    (crtRep_eq_of_isCrtRep hm0 hn0 hU_rep).symm⟩

private lemma hasDirectedHamiltonCycle_cycleCover_iff_gcd_crtRep {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : m.Coprime n)
    {H : Digraph ↥((rectSet m n 2 2)ᶜ)}
    (hH : (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H) :
    H.HasDirectedHamiltonCycle ↔
      Int.gcd (crtRep m n 0 (-4) / (m : ℤ)) (crtRep m n (-4) 0 / (n : ℤ)) = 1 := by
  rw [hasDirectedHamiltonCycle_iff_gcd_knotClass_eq_one (by omega) (by omega)
    (compl_rectSet_two_two_nonempty hm) (by rwa [puncturedTorus_def] at hH)]
  obtain ⟨hR, hU⟩ := travelCounts_eq_crtRep_of_coprime hm hn hcop hH
  rw [← Int.gcd_natCast_natCast, Int.natCast_ediv, Int.natCast_ediv, hR, hU]

/-- Direct characterization of directed Hamiltonicity of `puncturedTorus m n 2 2` for `3 ≤ m` and
`3 ≤ n`: `puncturedTorus m n 2 2` has a directed Hamilton cycle iff `PushedArithCond m n`.
Proved directly via spanning cycle-cover existence, parity exclusion for `gcd(m, n) = 2`, and
Curran–Witte's knot-class gcd criterion. -/
theorem wuThm2_direct {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (puncturedTorus m n 2 2).HasDirectedHamiltonCycle ↔ PushedArithCond m n := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [Digraph.hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover, pushedArithCond_iff]
  constructor
  · rintro ⟨H, hH, hH_ham⟩
    have hsp : SpanCycleCoverCond m n :=
      (exists_cycleCover_puncturedTorus_two_two_iff hm hn).mp ⟨H, hH⟩
    rcases (spanCycleCoverCond_iff_gcd hm hn).mp hsp with ⟨h1, hmin⟩ | h2
    · have hcop : m.Coprime n := h1
      refine ⟨hcop, by rwa [min_comm] at hmin,
        (hasDirectedHamiltonCycle_cycleCover_iff_gcd_crtRep hm hn hcop hH).mp hH_ham⟩
    · exact absurd hH_ham (not_hamiltonian_of_gcd_eq_two hm hn h2 hH)
  · rintro ⟨hcop, hmin, hgcd⟩
    have hsp : SpanCycleCoverCond m n :=
      (spanCycleCoverCond_iff_gcd hm hn).mpr (.inl ⟨hcop.gcd_eq_one, by rwa [min_comm]⟩)
    obtain ⟨H, hH⟩ := (exists_cycleCover_puncturedTorus_two_two_iff hm hn).mpr hsp
    exact ⟨H, hH, (hasDirectedHamiltonCycle_cycleCover_iff_gcd_crtRep hm hn hcop hH).mpr hgcd⟩

/-- Explicit three-condition characterization of directed Hamiltonicity of `puncturedTorus m n 2 2`
for `3 ≤ m` and `3 ≤ n`. -/
theorem wuThm2 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (puncturedTorus m n 2 2).HasDirectedHamiltonCycle ↔
      m.Coprime n ∧
      min (crtRep m n 0 (-2)) (crtRep m n (-2) 0) <
        min (crtRep m n 0 (-1)) (crtRep m n (-1) 0) ∧
      Int.gcd (crtRep m n 0 (-4) / (m : ℤ)) (crtRep m n (-4) 0 / (n : ℤ)) = 1 :=
  (wuThm2_direct hm hn).trans pushedArithCond_iff

end DirectProof

/-! ### Main Pushed-Torus Characterization, Non-Strict Form, and Klerlein–Carr Conjecture -/

section MainResults

/-- Compact characterization of directed Hamiltonicity of pushed directed tori: for `3 ≤ m` and
`3 ≤ n`, `(torus m n).pushed` has a directed Hamilton cycle if and only if `PushedArithCond m n`. -/
theorem pushedTorus_hamiltonian_iff_cond {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (torus m n).pushed.HasDirectedHamiltonCycle ↔ PushedArithCond m n :=
  (pushedIffDeleted hm hn).trans (wuThm2_direct hm hn)

/-- Explicit three-condition characterization of directed Hamiltonicity of pushed directed tori:
for `3 ≤ m` and `3 ≤ n`, `(torus m n).pushed` has a directed Hamilton cycle if and only if
`m.Coprime n`,
`min (crtRep m n 0 (-2)) (crtRep m n (-2) 0) < min (crtRep m n 0 (-1)) (crtRep m n (-1) 0)`, and
`Int.gcd (crtRep m n 0 (-4) / m) (crtRep m n (-4) 0 / n) = 1`. -/
theorem pushedTorus_hamiltonian_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (torus m n).pushed.HasDirectedHamiltonCycle ↔
      m.Coprime n ∧
      min (crtRep m n 0 (-2)) (crtRep m n (-2) 0) <
        min (crtRep m n 0 (-1)) (crtRep m n (-1) 0) ∧
      Int.gcd (crtRep m n 0 (-4) / (m : ℤ)) (crtRep m n (-4) 0 / (n : ℤ)) = 1 :=
  (pushedTorus_hamiltonian_iff_cond hm hn).trans pushedArithCond_iff

/-- When `3 ≤ m`, `3 ≤ n`, and `m.Coprime n`, the two Chinese remainder minima
`min (crtRep m n 0 (-2)) (crtRep m n (-2) 0)` and `min (crtRep m n 0 (-1)) (crtRep m n (-1) 0)` are
never equal. -/
theorem min_crt_ne_min_crt_of_coprime {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : m.Coprime n) :
    min (crtRep m n 0 (-2)) (crtRep m n (-2) 0) ≠
      min (crtRep m n 0 (-1)) (crtRep m n (-1) 0) := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have hgcd1 : Int.gcd (m : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast, hcop.gcd_eq_one]
  have hrep (i j : ℤ) := isCrtRep_crtRep hm0 hn0
    (by rw [hgcd1, Nat.cast_one]; exact Int.modEq_one : i ≡ j [ZMOD (Int.gcd (m : ℤ) (n : ℤ) : ℤ)])
  have h02 := hrep 0 (-2); have h20 := hrep (-2) 0
  have h01 := hrep 0 (-1); have h10 := hrep (-1) 0
  intro heq
  rcases min_choice (crtRep m n 0 (-2)) (crtRep m n (-2) 0) with hl | hl <;>
    rcases min_choice (crtRep m n 0 (-1)) (crtRep m n (-1) 0) with hr | hr <;>
    rw [hl, hr] at heq
  · have hd : (n : ℤ) ∣ 1 := by
      have hmod := Int.modEq_iff_dvd.mp (h02.modEq_right.symm.trans (heq ▸ h01.modEq_right))
      simpa using hmod
    have := Int.le_of_dvd (by decide) hd; lia
  · have hd : (m : ℤ) ∣ 1 := by
      have hmod := Int.modEq_iff_dvd.mp (h10.modEq_left.symm.trans (heq ▸ h02.modEq_left))
      simpa using hmod
    have := Int.le_of_dvd (by decide) hd; lia
  · have hd : (m : ℤ) ∣ 2 := by
      have hmod := Int.modEq_iff_dvd.mp (h20.modEq_left.symm.trans (heq ▸ h01.modEq_left))
      simpa using hmod
    have := Int.le_of_dvd (by decide) hd; lia
  · have hd : (m : ℤ) ∣ 1 := by
      have hmod := Int.modEq_iff_dvd.mp (h20.modEq_left.symm.trans (heq ▸ h10.modEq_left))
      simpa using hmod
    have := Int.le_of_dvd (by decide) hd; lia

/-- Non-strict inequality form of the pushed-torus Hamiltonicity criterion for `3 ≤ m` and `3 ≤ n`,
matching the SageMath check `min(a(0, -2), a(-2, 0)) ≤ min(a(0, -1), a(-1, 0))`. -/
theorem pushedTorus_hamiltonian_iff_le {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (torus m n).pushed.HasDirectedHamiltonCycle ↔
      m.Coprime n ∧
      min (crtRep m n 0 (-2)) (crtRep m n (-2) 0) ≤
        min (crtRep m n 0 (-1)) (crtRep m n (-1) 0) ∧
      Int.gcd (crtRep m n 0 (-4) / (m : ℤ)) (crtRep m n (-4) 0 / (n : ℤ)) = 1 := by
  rw [pushedTorus_hamiltonian_iff hm hn]
  refine and_congr_right fun hcop ↦ and_congr_left fun _ ↦ ?_
  exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (min_crt_ne_min_crt_of_coprime hm hn hcop)⟩

/-- Klerlein–Carr conjecture: for `3 ≤ m` and `3 ≤ n`, if the unpushed directed torus `torus m n`
has a directed Hamilton cycle, then `(torus m n).pushed` does not have a directed Hamilton cycle. -/
theorem not_pushedTorus_hamiltonian_of_torus_hamiltonian {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hham : (torus m n).HasDirectedHamiltonCycle) :
    ¬ (torus m n).pushed.HasDirectedHamiltonCycle := by
  intro hp
  have hcop : m.Coprime n := ((pushedTorus_hamiltonian_iff hm hn).mp hp).1
  exact not_hasDirectedHamiltonCycle_torus_of_coprime (by omega) (by omega) hcop hham

end MainResults

/-! ### Small-Parameter Specializations and Concrete Positive Example -/

section Remarks

/-- Klerlein–Carr `m = 2` classification: for `2 ≤ n`, `(torus 2 n).pushed` has a directed
Hamilton cycle if and only if `n = 2 ∨ n = 3`. -/
theorem remark_small_m_two_classification {n : ℕ} (hn : 2 ≤ n) :
    (torus 2 n).pushed.HasDirectedHamiltonCycle ↔ n = 2 ∨ n = 3 :=
  pushedTorus_two_hamiltonian_iff hn

/-- Small-torus obstruction at `m = n = 2`: both `torus 2 2` and `(torus 2 2).pushed` have
directed Hamilton cycles, showing that the `3 ≤ m, n` hypothesis in
`not_pushedTorus_hamiltonian_of_torus_hamiltonian` is sharp. -/
theorem remark_two_two_both_hamiltonian :
    (torus 2 2).HasDirectedHamiltonCycle ∧ (torus 2 2).pushed.HasDirectedHamiltonCycle :=
  torus_two_two_and_pushed_hamiltonian

/-- Concrete `m = 3` classification for `3 ≤ n`: `(torus 3 n).pushed` has a directed Hamilton
cycle if and only if `n % 3 = 2`. -/
theorem pushedTorus_three_hamiltonian_iff_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (torus 3 n).pushed.HasDirectedHamiltonCycle ↔ n % 3 = 2 :=
  (pushedTorus_hamiltonian_iff_cond le_rfl hn).trans (pushedArithCond_three_iff hn)

/-- Concrete `m = 3` classification for all `2 ≤ n`: `(torus 3 n).pushed` has a directed Hamilton
cycle if and only if `n % 3 = 2`. -/
theorem pushedTorus_three_hamiltonian_iff {n : ℕ} (hn : 2 ≤ n) :
    (torus 3 n).pushed.HasDirectedHamiltonCycle ↔ n % 3 = 2 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h3
  · refine iff_of_true ?_ rfl
    rw [hasDirectedHamiltonCycle_torus_pushed_iff 3 2 (0, 0)]
    have h23 : ((torus 2 3).pushVertex ((0 : Fin 2), (0 : Fin 3))).HasDirectedHamiltonCycle :=
      (hasDirectedHamiltonCycle_torus_pushed_iff 2 3 (0, 0)).mp pushedTorus_two_three_hamiltonian
    exact (((torusSwapIso 3 2).pushVertex ((0 : Fin 3),
      (0 : Fin 2))).hasDirectedHamiltonCycle_iff).mpr (by simpa using h23)
  · exact pushedTorus_three_hamiltonian_iff_of_three_le h3

/-- Concrete positive example at `(m, n) = (3, 5)`: `torus 3 5` is not Hamiltonian, whereas
`(torus 3 5).pushed` is Hamiltonian. -/
theorem pushedTorus_three_five_hamiltonian :
    ¬ (torus 3 5).HasDirectedHamiltonCycle ∧ (torus 3 5).pushed.HasDirectedHamiltonCycle :=
  ⟨not_hasDirectedHamiltonCycle_torus_of_coprime (by decide) (by decide) (by decide),
    (pushedTorus_three_hamiltonian_iff_of_three_le (by decide)).mpr rfl⟩

end Remarks

/-! ### Uniqueness in Punctured Tori and Exact Two Hamilton Cycles in Pushed Tori -/

section CycleCounts

/-- Punctured-torus Hamilton-cycle uniqueness: for `2 ≤ m`, `2 ≤ n`, `1 ≤ a`, `1 ≤ b`, if
`puncturedTorus m n a b` is Hamiltonian, then it has a unique Hamiltonian spanning cycle cover. -/
theorem existsUnique_hamiltonCycleCover_puncturedTorus {m n a b : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hham : (puncturedTorus m n a b).HasDirectedHamiltonCycle) :
    ∃! H : Digraph ↥((rectSet m n a b)ᶜ),
      (puncturedTorus m n a b).IsVertexDisjointCycleCover H ∧ H.HasDirectedHamiltonCycle := by
  obtain ⟨H₀, hH₀, hH₀_ham⟩ :=
    Digraph.hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover.mp hham
  exact ⟨H₀, ⟨hH₀, hH₀_ham⟩, fun H' ⟨hH', _⟩ ↦
    uniqueCycleCover_puncturedTorus hm hn ha hb hH' hH₀⟩

/-- Exact count of two Hamilton cycles in pushed directed tori: for `3 ≤ m` and `3 ≤ n`, if
`(torus m n).pushed` is Hamiltonian, then it has exactly two distinct Hamiltonian spanning cycle
covers `H₁ ≠ H₂`. -/
theorem exists_unique_pair_hamiltonCycleCovers_pushedTorus {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hham : (torus m n).pushed.HasDirectedHamiltonCycle) :
    ∃ H₁ H₂ : Digraph (Fin m × Fin n),
      H₁ ≠ H₂ ∧
      (torus m n).pushed.IsVertexDisjointCycleCover H₁ ∧ H₁.HasDirectedHamiltonCycle ∧
      (torus m n).pushed.IsVertexDisjointCycleCover H₂ ∧ H₂.HasDirectedHamiltonCycle ∧
      ∀ H : Digraph (Fin m × Fin n),
        (torus m n).pushed.IsVertexDisjointCycleCover H →
        H.HasDirectedHamiltonCycle → H = H₁ ∨ H = H₂ := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨H₀, hH₀, hH₀_ham⟩ :=
    Digraph.hasDirectedHamiltonCycle_iff_exists_isVertexDisjointCycleCover.mp
      ((pushedIffDeleted hm hn).mp hham)
  obtain ⟨K₁, K₂, hne, hK₁, hK₁_ham, hK₂, hK₂_ham, hK_uniq⟩ :=
    exists_unique_pair_hamiltonCycleCovers_pushedVertex hm hn hH₀ hH₀_ham
      fun H₀' hH₀' _ ↦ uniqueCycleCover_puncturedTorus_two_two (by omega) (by omega) hH₀' hH₀
  obtain ⟨φ⟩ := (isVertexTransitive_torus m n).pushed_iso_pushVertex ((0 : Fin m), (1 : Fin n))
  let pull (K : Digraph (Fin m × Fin n)) : Digraph (Fin m × Fin n) :=
    ⟨fun u v ↦ K.Adj (φ u) (φ v)⟩
  have hpull_iso (K : Digraph (Fin m × Fin n)) : (pull K).Iso K :=
    { toEquiv := φ.toEquiv, map_rel_iff' := Iff.rfl }
  have hpull_cc (K : Digraph (Fin m × Fin n)) :
      (torus m n).pushed.IsVertexDisjointCycleCover (pull K) ↔
        ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsVertexDisjointCycleCover K :=
    φ.isVertexDisjointCycleCover_iff fun _ _ ↦ Iff.rfl
  refine ⟨pull K₁, pull K₂, fun heq ↦ hne ?_, (hpull_cc K₁).mpr hK₁,
    (hpull_iso K₁).hasDirectedHamiltonCycle_iff.mpr hK₁_ham, (hpull_cc K₂).mpr hK₂,
    (hpull_iso K₂).hasDirectedHamiltonCycle_iff.mpr hK₂_ham, fun H hH hH_ham ↦ ?_⟩
  · ext x y
    have hxy : (pull K₁).Adj (φ.symm x) (φ.symm y) ↔ (pull K₂).Adj (φ.symm x) (φ.symm y) := by
      rw [heq]
    simpa [pull] using hxy
  · let K : Digraph (Fin m × Fin n) := ⟨fun x y ↦ H.Adj (φ.symm x) (φ.symm y)⟩
    have hHK : ∀ u v : Fin m × Fin n, H.Adj u v ↔ K.Adj (φ u) (φ v) := fun u v ↦ by simp [K]
    have hK_cc : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsVertexDisjointCycleCover K :=
      (φ.isVertexDisjointCycleCover_iff hHK).mp hH
    let ψ : H.Iso K := { toEquiv := φ.toEquiv, map_rel_iff' := fun {u v} ↦ (hHK u v).symm }
    have hH_eq : H = pull K := by ext u v; exact hHK u v
    rcases hK_uniq K hK_cc (ψ.hasDirectedHamiltonCycle_iff.mp hH_ham) with rfl | rfl
    · exact .inl hH_eq
    · exact .inr hH_eq

end CycleCounts

/-! ### Sharpness Witnesses for the Pushed-Torus Criterion (`(3, 6)`, `(3, 4)`, `(5, 8)`) -/

section SharpnessWitnesses

/-- Sharpness witness failing the coprimality clause (`gcd(3, 6) = 3 ≠ 1`):
`(torus 3 6).pushed` has no directed Hamilton cycle. -/
theorem not_pushedTorus_three_six_hamiltonian :
    ¬ (torus 3 6).pushed.HasDirectedHamiltonCycle := by
  rw [pushedTorus_hamiltonian_iff_cond (by decide) (by decide)]
  exact not_pushedArithCond_three_six

/-- Sharpness witness failing the minimum-inequality clause despite `Nat.Coprime 3 4`:
`(torus 3 4).pushed` has no directed Hamilton cycle. -/
theorem not_pushedTorus_three_four_hamiltonian :
    (3).Coprime 4 ∧ ¬ (torus 3 4).pushed.HasDirectedHamiltonCycle :=
  ⟨by decide, by
    rw [pushedTorus_hamiltonian_iff_cond (by decide) (by decide)]
    exact not_pushedArithCond_three_four⟩

/-- Sharpness witness failing the quotient-gcd clause despite coprimality and the minimum
inequality holding: `(torus 5 8).pushed` has no directed Hamilton cycle. -/
theorem not_pushedTorus_five_eight_hamiltonian :
    (5).Coprime 8 ∧
      min (crtRep 5 8 0 (-2)) (crtRep 5 8 (-2) 0) <
        min (crtRep 5 8 0 (-1)) (crtRep 5 8 (-1) 0) ∧
      ¬ (torus 5 8).pushed.HasDirectedHamiltonCycle :=
  ⟨pushedArithCond_five_eight_gcd_eq_two.1, pushedArithCond_five_eight_gcd_eq_two.2.1, by
    rw [pushedTorus_hamiltonian_iff_cond (by decide) (by decide)]
    exact not_pushedArithCond_five_eight⟩

end SharpnessWitnesses

end Papers.arxiv_2204_02391

end
