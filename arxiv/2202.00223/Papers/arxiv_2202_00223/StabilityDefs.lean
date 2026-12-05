module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.StabilityBase

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Wandering Benchmarks and Stability Lemmas 0–4

This module completes Section 6 of `arXiv:2202.00223` on top of
`Papers.arxiv_2202_00223.StabilityBase`:
wandering benchmarks $w^{\mathtt{B}}, w^{\mathtt{A}}, v^{\mathtt{B}}, v^{\mathtt{A}}$
(with uniform variants `wBUniform`, `vAUniform`) and Stability Lemmas 0–4.

## Main declarations

* `wB`, `wA`, `vB`, `vA`, `wBUniform`, `vAUniform`, `wA_lt_wB`, `vA_lt_vB`,
  `LSet_disjoint_wA`, `RSet_disjoint_vB`
* `lem_stability0`, `lem_stability4`, `lem_stability`, `lem_stability2`, `lem_stability2_sub`,
  `l1Dist_addOneAnti_not_mem_XSet`, `l1Dist_subOneAnti_not_mem_XSet`,
  `lem_stability3`, `lem_stability3_sub`
-/

@[expose] public section

namespace Papers.arxiv_2202_00223

section Benchmarks

variable {P : Population}

/-- Uniform wandering index $w^{\mathtt{B}}_{\mathrm{unif}}(\mathbf{z})$: least $i \in (p, q)$
with $0 < z_i$ and $\tau_i < A(\mathbf{z})$, or `q`. -/
noncomputable def wBUniform (P : Population) (p q : ℕ) (z : State P) : ℕ := by
  classical
  let S := (Finset.Ico (p + 1) q).filter fun i ↦
    ∃ h : i - 1 < P.b, 0 < z.xAnti ⟨i - 1, h⟩ ∧ P.tauAnti ⟨i - 1, h⟩ < z.numA
  exact if h : S.Nonempty then S.min' h else q

/-- Wandering index $w^{\mathtt{B}}(\mathbf{z})$: $w^{\mathtt{B}}_{\mathrm{unif}}(\mathbf{z})$
when $z_{\mathcal{W}} < n_{\mathcal{W}}$, and `q` when $z_{\mathcal{W}} = n_{\mathcal{W}}$. -/
noncomputable def wB (P : Population) (p q : ℕ) (z : State P) : ℕ :=
  if zW P p q z < nW P p q then wBUniform P p q z else q

/-- Wandering index $w^{\mathtt{A}}(\mathbf{z})$: greatest $i \in (p, q)$ with $z_i < n_i$ and
$A(\mathbf{z}) \le \tau_i - 1$, or `p`. -/
noncomputable def wA (P : Population) (p q : ℕ) (z : State P) : ℕ := by
  classical
  let S := (Finset.Ico (p + 1) q).filter fun i ↦
    ∃ h : i - 1 < P.b, z.xAnti ⟨i - 1, h⟩ < P.nAnti ⟨i - 1, h⟩ ∧
      (z.numA : ℝ) ≤ P.tauAnti ⟨i - 1, h⟩ - 1
  exact if h : S.Nonempty then S.max' h else p

/-- Wandering index $v^{\mathtt{B}}(\mathbf{z})$: least $i \in (p, q)$ with $0 < z_i$ and
$\tau_i + 2 < A(\mathbf{z})$, or `q`. -/
noncomputable def vB (P : Population) (p q : ℕ) (z : State P) : ℕ := by
  classical
  let S := (Finset.Ico (p + 1) q).filter fun i ↦
    ∃ h : i - 1 < P.b, 0 < z.xAnti ⟨i - 1, h⟩ ∧ P.tauAnti ⟨i - 1, h⟩ + 2 < (z.numA : ℝ)
  exact if h : S.Nonempty then S.min' h else q

/-- Uniform wandering index $v^{\mathtt{A}}_{\mathrm{unif}}(\mathbf{z})$: greatest $i \in (p, q)$
with $z_i < n_i$ and $A(\mathbf{z}) \le \tau_i + 1$, or `p`. -/
noncomputable def vAUniform (P : Population) (p q : ℕ) (z : State P) : ℕ := by
  classical
  let S := (Finset.Ico (p + 1) q).filter fun i ↦
    ∃ h : i - 1 < P.b, z.xAnti ⟨i - 1, h⟩ < P.nAnti ⟨i - 1, h⟩ ∧
      (z.numA : ℝ) ≤ P.tauAnti ⟨i - 1, h⟩ + 1
  exact if h : S.Nonempty then S.max' h else p

/-- Wandering index $v^{\mathtt{A}}(\mathbf{z})$: $v^{\mathtt{A}}_{\mathrm{unif}}(\mathbf{z})$
when $0 < z_{\mathcal{W}}$, and `p` when $z_{\mathcal{W}} = 0$. -/
noncomputable def vA (P : Population) (p q : ℕ) (z : State P) : ℕ :=
  if 0 < zW P p q z then vAUniform P p q z else p

theorem wBUniform_gt {p q : ℕ} (hpq : p < q) (z : State P) : p < wBUniform P p q z := by
  classical
  exact icoMin_gt hpq fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
theorem wBUniform_le (P : Population) (p q : ℕ) (z : State P) : wBUniform P p q z ≤ q := by
  classical
  exact icoMin_le fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
theorem wB_gt {p q : ℕ} (hpq : p < q) (z : State P) : p < wB P p q z := by
  by_cases h : zW P p q z < nW P p q <;> simp [wB, h, wBUniform_gt hpq z, hpq]
theorem wB_le (P : Population) (p q : ℕ) (z : State P) : wB P p q z ≤ q := by
  by_cases h : zW P p q z < nW P p q <;> simp [wB, h, wBUniform_le P p q z]
@[simp] theorem wB_eq_wBUniform_of_lt {p q : ℕ} {z : State P} (h : zW P p q z < nW P p q) :
    wB P p q z = wBUniform P p q z := by simp [wB, h]
theorem wBUniform_le_wB (P : Population) (p q : ℕ) (z : State P) :
    wBUniform P p q z ≤ wB P p q z := by
  by_cases h : zW P p q z < nW P p q <;> simp [wB, h, wBUniform_le]

theorem wBUniform_mem {p q : ℕ} {z : State P} (hlt : wBUniform P p q z < q) :
    p + 1 ≤ wBUniform P p q z ∧ ∃ h : wBUniform P p q z - 1 < P.b,
      0 < z.xAnti ⟨wBUniform P p q z - 1, h⟩ ∧ P.tauAnti ⟨wBUniform P p q z - 1, h⟩ < z.numA := by
  classical
  have hm := Finset.mem_filter.mp (icoMin_mem hlt)
  exact ⟨(Finset.mem_Ico.mp hm.1).1, hm.2⟩

theorem wBUniform_le_of_mem {p q v : ℕ} {z : State P} (hpv : p < v) (hvq : v < q)
    (hvb : v - 1 < P.b) (hz : 0 < z.xAnti ⟨v - 1, hvb⟩) (ht : P.tauAnti ⟨v - 1, hvb⟩ < z.numA) :
    wBUniform P p q z ≤ v := by
  classical
  exact icoMin_le_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpv, hvq⟩, hvb, hz, ht⟩)

theorem tauAnti_ge_of_lt_wBUniform {p q v : ℕ} {z : State P} (hpv : p < v)
    (hvw : v < wBUniform P p q z) (hvb : v - 1 < P.b) (hz : 0 < z.xAnti ⟨v - 1, hvb⟩) :
    (z.numA : ℝ) ≤ P.tauAnti ⟨v - 1, hvb⟩ := by
  by_contra hlt; rw [not_le] at hlt
  have := wBUniform_le_of_mem hpv (lt_of_lt_of_le hvw (wBUniform_le P p q z)) hvb hz hlt; omega

theorem wA_ge (P : Population) (p q : ℕ) (z : State P) : p ≤ wA P p q z := by
  classical
  exact icoMax_ge fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
theorem wA_lt {p q : ℕ} (hpq : p < q) (z : State P) : wA P p q z < q := by
  classical
  exact icoMax_lt hpq fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2

theorem wA_mem {p q : ℕ} {z : State P} (hgt : p < wA P p q z) :
    wA P p q z < q ∧ ∃ h : wA P p q z - 1 < P.b,
      z.xAnti ⟨wA P p q z - 1, h⟩ < P.nAnti ⟨wA P p q z - 1, h⟩ ∧
        (z.numA : ℝ) ≤ P.tauAnti ⟨wA P p q z - 1, h⟩ - 1 := by
  classical
  have hm := Finset.mem_filter.mp (icoMax_mem hgt)
  exact ⟨(Finset.mem_Ico.mp hm.1).2, hm.2⟩

theorem le_wA_of_mem {p q v : ℕ} {z : State P} (hpv : p < v) (hvq : v < q)
    (hvb : v - 1 < P.b) (hz : z.xAnti ⟨v - 1, hvb⟩ < P.nAnti ⟨v - 1, hvb⟩)
    (ht : (z.numA : ℝ) ≤ P.tauAnti ⟨v - 1, hvb⟩ - 1) : v ≤ wA P p q z := by
  classical
  exact le_icoMax_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpv, hvq⟩, hvb, hz, ht⟩)

theorem tauAnti_sub_one_lt_of_wA_lt {p q v : ℕ} {z : State P} (hwv : wA P p q z < v)
    (hvq : v < q) (hvb : v - 1 < P.b) (hz : z.xAnti ⟨v - 1, hvb⟩ < P.nAnti ⟨v - 1, hvb⟩) :
    P.tauAnti ⟨v - 1, hvb⟩ - 1 < (z.numA : ℝ) := by
  by_contra hle; rw [not_lt] at hle
  have := le_wA_of_mem (lt_of_le_of_lt (wA_ge P p q z) hwv) hvq hvb hz hle; omega

theorem vB_gt {p q : ℕ} (hpq : p < q) (z : State P) : p < vB P p q z := by
  classical
  exact icoMin_gt hpq fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
theorem vB_le (P : Population) (p q : ℕ) (z : State P) : vB P p q z ≤ q := by
  classical
  exact icoMin_le fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2

theorem vB_mem {p q : ℕ} {z : State P} (hlt : vB P p q z < q) :
    p + 1 ≤ vB P p q z ∧ ∃ h : vB P p q z - 1 < P.b,
      0 < z.xAnti ⟨vB P p q z - 1, h⟩ ∧ P.tauAnti ⟨vB P p q z - 1, h⟩ + 2 < (z.numA : ℝ) := by
  classical
  have hm := Finset.mem_filter.mp (icoMin_mem hlt)
  exact ⟨(Finset.mem_Ico.mp hm.1).1, hm.2⟩

theorem vB_le_of_mem {p q v : ℕ} {z : State P} (hpv : p < v) (hvq : v < q)
    (hvb : v - 1 < P.b) (hz : 0 < z.xAnti ⟨v - 1, hvb⟩)
    (ht : P.tauAnti ⟨v - 1, hvb⟩ + 2 < (z.numA : ℝ)) : vB P p q z ≤ v := by
  classical
  exact icoMin_le_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpv, hvq⟩, hvb, hz, ht⟩)

theorem tauAnti_add_two_ge_of_lt_vB {p q v : ℕ} {z : State P} (hpv : p < v)
    (hvv : v < vB P p q z) (hvb : v - 1 < P.b) (hz : 0 < z.xAnti ⟨v - 1, hvb⟩) :
    (z.numA : ℝ) ≤ P.tauAnti ⟨v - 1, hvb⟩ + 2 := by
  by_contra hlt; rw [not_le] at hlt
  have := vB_le_of_mem hpv (lt_of_lt_of_le hvv (vB_le P p q z)) hvb hz hlt; omega

theorem vAUniform_ge (P : Population) (p q : ℕ) (z : State P) : p ≤ vAUniform P p q z := by
  classical
  exact icoMax_ge fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
theorem vAUniform_lt {p q : ℕ} (hpq : p < q) (z : State P) : vAUniform P p q z < q := by
  classical
  exact icoMax_lt hpq fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
theorem vA_ge (P : Population) (p q : ℕ) (z : State P) : p ≤ vA P p q z := by
  by_cases h : 0 < zW P p q z <;> simp [vA, h, vAUniform_ge P p q z]
theorem vA_lt {p q : ℕ} (hpq : p < q) (z : State P) : vA P p q z < q := by
  by_cases h : 0 < zW P p q z <;> simp [vA, h, vAUniform_lt hpq z, hpq]
@[simp] theorem vA_eq_vAUniform_of_pos {p q : ℕ} {z : State P} (h : 0 < zW P p q z) :
    vA P p q z = vAUniform P p q z := by simp [vA, h]
theorem vA_le_vAUniform (P : Population) (p q : ℕ) (z : State P) :
    vA P p q z ≤ vAUniform P p q z := by
  by_cases h : 0 < zW P p q z <;> simp [vA, h, vAUniform_ge]

theorem vAUniform_mem {p q : ℕ} {z : State P} (hgt : p < vAUniform P p q z) :
    vAUniform P p q z < q ∧ ∃ h : vAUniform P p q z - 1 < P.b,
      z.xAnti ⟨vAUniform P p q z - 1, h⟩ < P.nAnti ⟨vAUniform P p q z - 1, h⟩ ∧
        (z.numA : ℝ) ≤ P.tauAnti ⟨vAUniform P p q z - 1, h⟩ + 1 := by
  classical
  have hm := Finset.mem_filter.mp (icoMax_mem hgt)
  exact ⟨(Finset.mem_Ico.mp hm.1).2, hm.2⟩

theorem le_vAUniform_of_mem {p q v : ℕ} {z : State P} (hpv : p < v) (hvq : v < q)
    (hvb : v - 1 < P.b) (hz : z.xAnti ⟨v - 1, hvb⟩ < P.nAnti ⟨v - 1, hvb⟩)
    (ht : (z.numA : ℝ) ≤ P.tauAnti ⟨v - 1, hvb⟩ + 1) : v ≤ vAUniform P p q z := by
  classical
  exact le_icoMax_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpv, hvq⟩, hvb, hz, ht⟩)

theorem tauAnti_add_one_lt_of_vAUniform_lt {p q v : ℕ} {z : State P} (hwv : vAUniform P p q z < v)
    (hvq : v < q) (hvb : v - 1 < P.b) (hz : z.xAnti ⟨v - 1, hvb⟩ < P.nAnti ⟨v - 1, hvb⟩) :
    P.tauAnti ⟨v - 1, hvb⟩ + 1 < (z.numA : ℝ) := by
  by_contra hle; rw [not_lt] at hle
  have := le_vAUniform_of_mem (lt_of_le_of_lt (vAUniform_ge P p q z) hwv) hvq hvb hz hle; omega

private lemma nat_lt_of_tauAnti_lt {P : Population} {a b : ℕ} (ha : a - 1 < P.b) (hb : b - 1 < P.b)
    (ha1 : 1 ≤ a) (ht : P.tauAnti ⟨b - 1, hb⟩ < P.tauAnti ⟨a - 1, ha⟩) : a < b := by
  have hidx : (⟨a - 1, ha⟩ : Fin P.b) < ⟨b - 1, hb⟩ := by
    by_contra hle; rw [not_lt] at hle
    exact absurd ht (not_lt.mpr (P.tauAnti_strictAnti.antitone hle))
  have hval : a - 1 < b - 1 := hidx; omega

theorem wA_lt_wBUniform {p q : ℕ} (hpq : p < q) (z : State P) :
    wA P p q z < wBUniform P p q z := by
  by_cases hA : wA P p q z = p
  · rw [hA]; exact wBUniform_gt hpq z
  · by_cases hB : wBUniform P p q z = q
    · rw [hB]; exact wA_lt hpq z
    · obtain ⟨_, haB, _, _⟩ := wA_mem (lt_of_le_of_ne (wA_ge P p q z) (Ne.symm hA))
      obtain ⟨_, hbB, _, _⟩ := wBUniform_mem (lt_of_le_of_ne (wBUniform_le P p q z) hB)
      exact nat_lt_of_tauAnti_lt haB hbB (by have := wA_ge P p q z; omega) (by linarith)

theorem wA_lt_wB {p q : ℕ} (hpq : p < q) (z : State P) : wA P p q z < wB P p q z :=
  lt_of_lt_of_le (wA_lt_wBUniform hpq z) (wBUniform_le_wB P p q z)

theorem vAUniform_lt_vB {p q : ℕ} (hpq : p < q) (z : State P) :
    vAUniform P p q z < vB P p q z := by
  by_cases hA : vAUniform P p q z = p
  · rw [hA]; exact vB_gt hpq z
  · by_cases hB : vB P p q z = q
    · rw [hB]; exact vAUniform_lt hpq z
    · obtain ⟨_, haB, _, _⟩ := vAUniform_mem (lt_of_le_of_ne (vAUniform_ge P p q z) (Ne.symm hA))
      obtain ⟨_, hbB, _, _⟩ := vB_mem (lt_of_le_of_ne (vB_le P p q z) hB)
      exact nat_lt_of_tauAnti_lt haB hbB (by have := vAUniform_ge P p q z; omega) (by linarith)

theorem vA_lt_vB {p q : ℕ} (hpq : p < q) (z : State P) : vA P p q z < vB P p q z :=
  lt_of_le_of_lt (vA_le_vAUniform P p q z) (vAUniform_lt_vB hpq z)

theorem wA_le_vAUniform (P : Population) (p q : ℕ) (z : State P) :
    wA P p q z ≤ vAUniform P p q z := by
  by_cases hA : wA P p q z = p
  · rw [hA]; exact vAUniform_ge P p q z
  · obtain ⟨hltq, hb, hzx, htau⟩ := wA_mem (lt_of_le_of_ne (wA_ge P p q z) (Ne.symm hA))
    exact le_vAUniform_of_mem (lt_of_le_of_ne (wA_ge P p q z) (Ne.symm hA)) hltq hb hzx
      (by linarith)
theorem wA_le_vA_of_pos {p q : ℕ} {z : State P} (h : 0 < zW P p q z) :
    wA P p q z ≤ vA P p q z := by rw [vA_eq_vAUniform_of_pos h]; exact wA_le_vAUniform P p q z

theorem wBUniform_le_vB (P : Population) (p q : ℕ) (z : State P) :
    wBUniform P p q z ≤ vB P p q z := by
  by_cases hB : vB P p q z = q
  · rw [hB]; exact wBUniform_le P p q z
  · obtain ⟨_, hb, hzx, htau⟩ := vB_mem (lt_of_le_of_ne (vB_le P p q z) hB)
    exact wBUniform_le_of_mem (by omega) (lt_of_le_of_ne (vB_le P p q z) hB) hb hzx
      (by linarith)
theorem wB_le_vB_of_lt {p q : ℕ} {z : State P} (h : zW P p q z < nW P p q) :
    wB P p q z ≤ vB P p q z := by rw [wB_eq_wBUniform_of_lt h]; exact wBUniform_le_vB P p q z

theorem wA_le_benchE (P : Population) (p q : ℕ) (z : State P) : wA P p q z ≤ benchE P p q z := by
  by_cases hA : wA P p q z = p
  · rw [hA]; exact benchE_ge P p q z
  · obtain ⟨hltq, hb, hzx, _⟩ := wA_mem (lt_of_le_of_ne (wA_ge P p q z) (Ne.symm hA))
    exact le_benchE_of_lt (lt_of_le_of_ne (wA_ge P p q z) (Ne.symm hA)) hltq hb hzx
theorem benchF_le_vB (P : Population) (p q : ℕ) (z : State P) : benchF P p q z ≤ vB P p q z := by
  by_cases hB : vB P p q z = q
  · rw [hB]; exact benchF_le P p q z
  · obtain ⟨_, hb, hzx, _⟩ := vB_mem (lt_of_le_of_ne (vB_le P p q z) hB)
    exact benchF_le_of_pos (by omega) (lt_of_le_of_ne (vB_le P p q z) hB) hb hzx

private lemma sumNCoordLt_add_sumNAntiLt_add_sumXAntiIcc_le_numA {p q q' p' : ℕ}
    {z : State P} (hz : z ∈ XSet P p q q' p') {i : ℕ} (hi1 : p + 1 ≤ i) :
    P.sumNCoordLt p' + P.sumNAntiLt p + sumXAntiIcc z i (q - 1) ≤ z.numA := by
  rcases hz with ⟨h1, _, h3, _⟩
  have hC : P.sumNCoordLt p' ≤ ∑ j : Fin P.b', z.xCoord j := by
    rw [show P.sumNCoordLt p' = ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < p'),
      z.xCoord j from Finset.sum_congr rfl fun j hj ↦ (h3 j (Finset.mem_filter.mp hj).2).symm]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hA1 : P.sumNAntiLt p =
      ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < p), z.xAnti k :=
    Finset.sum_congr rfl fun k hk ↦ (h1 k (Finset.mem_filter.mp hk).2).symm
  let S1 := Finset.univ.filter (fun k : Fin P.b ↦ k.val < p)
  let S2 := Finset.univ.filter (fun k : Fin P.b ↦ i ≤ k.val + 1 ∧ k.val + 1 ≤ q - 1)
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
  have hA : P.sumNAntiLt p + sumXAntiIcc z i (q - 1) ≤ ∑ k : Fin P.b, z.xAnti k := by
    change P.sumNAntiLt p + ∑ k ∈ S2, z.xAnti k ≤ ∑ k : Fin P.b, z.xAnti k
    rw [hA1, ← Finset.sum_union hdisj]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [State.numA_def]; omega

private lemma numA_le_condR_rhs {p q q' p' : ℕ} {z : State P} (hz : z ∈ XSet P p q q' p') {i : ℕ} :
    z.numA ≤ P.sumNCoordLt (q' - 1) + P.sumNAntiLt p +
      sumXAntiIcc z (p + 1) i + P.sumNAntiIcc (i + 1) (q - 1) := by
  rcases hz with ⟨_, h2, _, h4⟩
  let SC := Finset.univ.filter (fun j : Fin P.b' ↦ j.val < q' - 1)
  have hC : ∑ j : Fin P.b', z.xCoord j ≤ P.sumNCoordLt (q' - 1) :=
    calc ∑ j : Fin P.b', z.xCoord j
        ≤ ∑ j : Fin P.b', (if j ∈ SC then P.nCoord j else 0) := Finset.sum_le_sum fun j _ ↦ by
          by_cases hj : j ∈ SC
          · simp [hj, z.hxCoord j]
          · simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [h4 j (by omega)]
      _ = P.sumNCoordLt (q' - 1) := by rw [Finset.sum_ite_mem, Finset.univ_inter]; rfl
  let S1 := Finset.univ.filter (fun k : Fin P.b ↦ k.val < p)
  let S2 := Finset.univ.filter (fun k : Fin P.b ↦ p + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ i)
  let S3 := Finset.univ.filter (fun k : Fin P.b ↦ i + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ q - 1)
  have hA : ∑ k : Fin P.b, z.xAnti k ≤
      P.sumNAntiLt p + sumXAntiIcc z (p + 1) i + P.sumNAntiIcc (i + 1) (q - 1) :=
    calc ∑ k : Fin P.b, z.xAnti k
        ≤ ∑ k : Fin P.b, ((if k ∈ S1 then P.nAnti k else 0) +
            (if k ∈ S2 then z.xAnti k else 0) + (if k ∈ S3 then P.nAnti k else 0)) :=
          Finset.sum_le_sum fun k _ ↦ by
            have := z.hxAnti k
            by_cases hk1 : k.val < p
            · simp [show k ∈ S1 from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩]; omega
            · by_cases hk2 : k.val + 1 ≤ i
              · simp [show k ∈ S2 from Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩]; omega
              · by_cases hk3 : k.val + 1 ≤ q - 1
                · simp [show k ∈ S3 from Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩]; omega
                · simp [h2 k (by omega)]
      _ = P.sumNAntiLt p + sumXAntiIcc z (p + 1) i + P.sumNAntiIcc (i + 1) (q - 1) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]; rfl
  rw [State.numA_def]; omega

theorem wA_lt_of_mem_LSet {p q q' p' i : ℕ} (hquad : IsQuadruple P p q q' p')
    {z : State P} (hz : z ∈ XSet P p q q' p') (hi : i ∈ LSet P p q p' z) : wA P p q z < i := by
  rw [mem_LSet_iff] at hi
  have hle := sumNCoordLt_add_sumNAntiLt_add_sumXAntiIcc_le_numA hz hi.1
  have hib : i - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  have heq_tau : P.tauAntiExt i = P.tauAnti ⟨i - 1, hib⟩ := by
    simpa [show i - 1 + 1 = i by omega] using P.tauAntiExt_succ ⟨i - 1, hib⟩
  have hfl := Int.lt_floor_add_one (P.tauAntiExt i)
  have hfl' : (⌊P.tauAntiExt i⌋ : ℝ) + 1 ≤ (z.numA : ℝ) := by
    exact_mod_cast (by omega : (⌊P.tauAntiExt i⌋ + 1 : ℤ) ≤ (z.numA : ℤ))
  by_contra hnot; rw [not_lt] at hnot
  obtain ⟨_, haB, _, htauA⟩ := wA_mem (by omega : p < wA P p q z)
  have := P.tauAnti_strictAnti.antitone
    (Fin.mk_le_mk.mpr (by omega) : (⟨i - 1, hib⟩ : Fin P.b) ≤ ⟨wA P p q z - 1, haB⟩)
  linarith

theorem LSet_disjoint_wA {p q q' p' : ℕ} (hquad : IsQuadruple P p q q' p')
    {z : State P} (hz : z ∈ XSet P p q q' p') :
    Disjoint (LSet P p q p' z) (Finset.Ioc p (wA P p q z)) :=
  Finset.disjoint_left.mpr fun _ hi hmem ↦
    not_le_of_gt (wA_lt_of_mem_LSet hquad hz hi) (Finset.mem_Ioc.mp hmem).2

theorem lt_vB_of_mem_RSet {p q q' p' i : ℕ} (hquad : IsQuadruple P p q q' p')
    {z : State P} (hz : z ∈ XSet P p q q' p') (hi : i ∈ RSet P p q q' z) : i < vB P p q z := by
  rw [mem_RSet_iff] at hi
  have hle := numA_le_condR_rhs (i := i) hz
  have hib : i - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  have heq_tau : P.tauAntiExt i = P.tauAnti ⟨i - 1, hib⟩ := by
    simpa [show i - 1 + 1 = i by omega] using P.tauAntiExt_succ ⟨i - 1, hib⟩
  have hfl := Int.floor_le (P.tauAntiExt i)
  have hfl' : (z.numA : ℝ) ≤ (⌊P.tauAntiExt i⌋ : ℝ) + 1 := by
    exact_mod_cast (by omega : (z.numA : ℤ) ≤ ⌊P.tauAntiExt i⌋ + 1)
  by_contra hnot; rw [not_lt] at hnot
  obtain ⟨_, hbB, _, htauB⟩ := vB_mem (by omega : vB P p q z < q)
  have := P.tauAnti_strictAnti.antitone
    (Fin.mk_le_mk.mpr (by omega) : (⟨vB P p q z - 1, hbB⟩ : Fin P.b) ≤ ⟨i - 1, hib⟩)
  linarith

theorem RSet_disjoint_vB {p q q' p' : ℕ} (hquad : IsQuadruple P p q q' p')
    {z : State P} (hz : z ∈ XSet P p q q' p') :
    Disjoint (RSet P p q q' z) (Finset.Ico (vB P p q z) q) :=
  Finset.disjoint_left.mpr fun _ hi hmem ↦
    not_le_of_gt (lt_vB_of_mem_RSet hquad hz hi) (Finset.mem_Ico.mp hmem).1

end Benchmarks

section StabilityLemmas

variable {P : Population}

private lemma sumXAntiIcc_L_pointwise (z : State P) {p q l r : ℕ} (hl : p + 1 ≤ l)
    (k : Fin P.b) :
    (if k ∈ Finset.univ.filter (fun k : Fin P.b ↦ l ≤ k.val + 1 ∧ k.val + 1 ≤ q - 1)
      then z.xAnti k else 0) ≤
    (if k ∈ Finset.univ.filter (fun k : Fin P.b ↦ p + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ r)
      then z.xAnti k else 0) +
    (if k ∈ Finset.univ.filter (fun k : Fin P.b ↦ r + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ q - 1)
      then P.nAnti k else 0) := by
  have := z.hxAnti k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

private lemma sumXAntiIcc_L_split (z : State P) {p q l r : ℕ} (hl : p + 1 ≤ l) :
    sumXAntiIcc z l (q - 1) ≤ sumXAntiIcc z (p + 1) r + P.sumNAntiIcc (r + 1) (q - 1) ∧
    (∀ (k0 : Fin P.b),
      (if k0 ∈ Finset.univ.filter (fun k : Fin P.b ↦ l ≤ k.val + 1 ∧ k.val + 1 ≤ q - 1)
        then z.xAnti k0 else 0) <
      (if k0 ∈ Finset.univ.filter (fun k : Fin P.b ↦ p + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ r)
        then z.xAnti k0 else 0) +
      (if k0 ∈ Finset.univ.filter (fun k : Fin P.b ↦ r + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ q - 1)
        then P.nAnti k0 else 0) →
      sumXAntiIcc z l (q - 1) < sumXAntiIcc z (p + 1) r + P.sumNAntiIcc (r + 1) (q - 1)) := by
  let SL := Finset.univ.filter (fun k : Fin P.b ↦ l ≤ k.val + 1 ∧ k.val + 1 ≤ q - 1)
  let S1 := Finset.univ.filter (fun k : Fin P.b ↦ p + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ r)
  let S2 := Finset.univ.filter (fun k : Fin P.b ↦ r + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ q - 1)
  have heqL : sumXAntiIcc z l (q - 1) = ∑ k : Fin P.b, (if k ∈ SL then z.xAnti k else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]; rfl
  have heqR : sumXAntiIcc z (p + 1) r + P.sumNAntiIcc (r + 1) (q - 1) =
      ∑ k : Fin P.b, ((if k ∈ S1 then z.xAnti k else 0) + (if k ∈ S2 then P.nAnti k else 0)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]; rfl
  rw [heqL, heqR]
  exact ⟨Finset.sum_le_sum fun k _ ↦ sumXAntiIcc_L_pointwise z hl k,
    fun k0 hk0 ↦ Finset.sum_lt_sum (fun k _ ↦ sumXAntiIcc_L_pointwise z hl k)
      ⟨k0, Finset.mem_univ k0, hk0⟩⟩

private lemma sumNCoordLt_le_of_quad {p q q' p' : ℕ} (hquad : IsQuadruple P p q q' p') :
    P.sumNCoordLt p' ≤ P.sumNCoordLt (q' - 1) :=
  Finset.sum_le_sum_of_subset fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hquad with ⟨_, _, _, _, hp'q', _⟩; omega

/-- Ordering between the $\mathfrak{R}$-equality and $\mathfrak{L}$-equality sets:
$\max \mathcal{R}(\mathbf{z}) \le \min \mathcal{L}(\mathbf{z})$ (generalizes
 by holding for any `z : State P` without requiring
`z ∈ ISet P p q q' p'`). -/
theorem lem_stability0 {p q q' p' : ℕ} {z : State P}
    (hTau : TauFloorStrictAnti P) (hquad : IsQuadruple P p q q' p')
    (hR : (RSet P p q q' z).Nonempty) (hL : (LSet P p q p' z).Nonempty) :
    (RSet P p q q' z).max' hR ≤ (LSet P p q p' z).min' hL := by
  let r := (RSet P p q q' z).max' hR; let l := (LSet P p q p' z).min' hL
  obtain ⟨_, hr2, hr_eq⟩ := (mem_RSet_iff P p q q' z r).mp (Finset.max'_mem _ hR)
  obtain ⟨hl1, hl2, hl_eq⟩ := (mem_LSet_iff P p q p' z l).mp (Finset.min'_mem _ hL)
  by_contra hnot; rw [not_le] at hnot
  have hlt_fl : ⌊P.tauAntiExt r⌋ < ⌊P.tauAntiExt l⌋ := by
    rcases hquad with ⟨_, _, hq, _, _, _⟩; exact tauAntiExt_floor_strictAntiOn hTau hnot (by omega)
  have hC := sumNCoordLt_le_of_quad hquad
  have hsum := (sumXAntiIcc_L_split z (p := p) (q := q) (r := r) hl1).1
  omega

/-- Moving one $\mathtt{A}$-player from `v` to `s` (`p < s < v < q`) preserves
membership in $\mathcal{I}_{p,q,q',p'}$. -/
theorem lem_stability4 {p q q' p' s v : ℕ} {z : State P}
    (hquad : IsQuadruple P p q q' p') (hz : z ∈ ISet P p q q' p')
    (hps : p < s) (hsv : s < v) (hvq : v < q)
    (hs : z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩ <
      P.nAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩)
    (hv : 0 < z.xAnti ⟨v - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩) :
    (z.addOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs).subOneAnti v
      (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega)
      (by
        rcases hquad with ⟨_, _, hq, _, _, _⟩
        rw [State.addOneAnti_xAnti_ne z (by omega) hs (by dsimp; omega)]; exact hv) ∈
      ISet P p q q' p' := by
  rcases hquad with ⟨_, _, hq, _, _, _⟩
  set z1 := z.addOneAnti s (by omega) hs
  have hv1 : 0 < z1.xAnti ⟨v - 1, by omega⟩ := by
    rw [State.addOneAnti_xAnti_ne z (by omega) hs (by dsimp; omega)]; exact hv
  set x := z1.subOneAnti v (by omega) hv1
  have hz1X : z1 ∈ XSet P p q q' p' :=
    (addOneAnti_mem_XSet_iff hz.1 (by omega) hs).mpr ⟨hps, by omega⟩
  refine ⟨(subOneAnti_mem_XSet_iff hz1X (by omega) hv1).mpr ⟨by omega, hvq⟩,
    fun i hi1 hi2 ↦ ⟨?_, ?_⟩⟩
  · have hzi := (hz.2 i hi1 hi2).1
    by_cases hiv : i ≤ v
    · have hv_s : sumXAntiIcc x i (q - 1) = sumXAntiIcc z1 i (q - 1) - 1 :=
        (sumXAntiIcc_subOneAnti_of_mem (a := i) (b := q - 1) z1 (by omega) hv1 hiv (by omega)).2
      by_cases his : i ≤ s
      · have hs_s : sumXAntiIcc z1 i (q - 1) = sumXAntiIcc z i (q - 1) + 1 :=
          sumXAntiIcc_addOneAnti_of_mem (a := i) (b := q - 1) z (by omega) hs his (by omega)
        simp only [condL_iff] at hzi ⊢; omega
      · have hs_s : sumXAntiIcc z1 i (q - 1) = sumXAntiIcc z i (q - 1) :=
          sumXAntiIcc_addOneAnti_of_not_mem (a := i) (b := q - 1) z (by omega) hs (by omega)
        simp only [condL_iff] at hzi ⊢; omega
    · rw [condL_iff, sumXAntiIcc_subOneAnti_of_not_mem z1 (by omega) hv1 (by omega),
        sumXAntiIcc_addOneAnti_of_not_mem z (by omega) hs (by omega)]
      exact (condL_iff _ _ _ _ _ _).mp hzi
  · have hzi := (hz.2 i hi1 hi2).2
    by_cases his : s ≤ i
    · have hs_s : sumXAntiIcc z1 (p + 1) i = sumXAntiIcc z (p + 1) i + 1 :=
        sumXAntiIcc_addOneAnti_of_mem (a := p + 1) (b := i) z (by omega) hs (by omega) his
      by_cases hiv : v ≤ i
      · have hv_s : sumXAntiIcc x (p + 1) i = sumXAntiIcc z1 (p + 1) i - 1 :=
          (sumXAntiIcc_subOneAnti_of_mem (a := p + 1) (b := i) z1 (by omega) hv1
            (by omega) hiv).2
        simp only [condR_iff] at hzi ⊢; omega
      · have hv_s : sumXAntiIcc x (p + 1) i = sumXAntiIcc z1 (p + 1) i :=
          sumXAntiIcc_subOneAnti_of_not_mem (a := p + 1) (b := i) z1 (by omega) hv1 (by omega)
        simp only [condR_iff] at hzi ⊢; omega
    · rw [condR_iff, sumXAntiIcc_subOneAnti_of_not_mem z1 (by omega) hv1 (by omega),
        sumXAntiIcc_addOneAnti_of_not_mem z (by omega) hs (by omega)]
      exact (condR_iff _ _ _ _ _ _).mp hzi

/-- Characterization of $\|\mathbf{z} + \mathbf{1}_s - \mathbf{1}_v\|_{\mathcal{I}} \le 1$
and $= 1$ for $p < v < s < q$ (holds without `TauFloorStrictAnti P`, generalizing
`\eqref{assumption_tauOrdering}`). -/
theorem lem_stability {p q q' p' v s : ℕ} {z : State P}
    (hquad : IsQuadruple P p q q' p')
    (hz : z ∈ ISet P p q q' p') (hpv : p < v) (hvs : v < s) (hsq : s < q)
    (hs : z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩ <
      P.nAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩)
    (hv : 0 < z.xAnti ⟨v - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩) :
    let x :=
      (z.addOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs).subOneAnti v
        (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega)
        (by
          rcases hquad with ⟨_, _, hq, _, _, _⟩
          rw [State.addOneAnti_xAnti_ne z (by omega) hs (by dsimp; omega)]; exact hv)
    ((RSet P p q q' z ∩ Finset.Ico v s).card *
        (LSet P p q p' z ∩ Finset.Ioc v s).card = 0 ↔
      distToSet x (ISet P p q q' p') ≤ 1) ∧
    (((RSet P p q q' z ∩ Finset.Ico v s = ∅ ∧
        (LSet P p q p' z ∩ Finset.Ioc v s).Nonempty) ∨
      ((RSet P p q q' z ∩ Finset.Ico v s).Nonempty ∧
        LSet P p q p' z ∩ Finset.Ioc v s = ∅)) ↔
      distToSet x (ISet P p q q' p') = 1) := by
  have hsb : s - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  have hvb : v - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  have hq : q ≤ P.b + 1 := hquad.2.2.1
  set z1 := z.addOneAnti s (by omega) hs
  have hv1 : 0 < z1.xAnti ⟨v - 1, hvb⟩ := by
    rw [State.addOneAnti_xAnti_ne z (by omega) hs (by dsimp; omega)]; exact hv
  set x := z1.subOneAnti v (by omega) hv1
  have hz1X : z1 ∈ XSet P p q q' p' :=
    (addOneAnti_mem_XSet_iff hz.1 (by omega) hs).mpr ⟨by omega, hsq⟩
  have hxX : x ∈ XSet P p q q' p' :=
    (subOneAnti_mem_XSet_iff hz1X (by omega) hv1).mpr ⟨hpv, by omega⟩
  have hx_condL : ∀ i, p + 1 ≤ i → i ≤ q - 1 →
      (condL P p q p' x i ↔ i ∉ LSet P p q p' z ∩ Finset.Ioc v s) := by
    intro i hi1 hi2; have hzi := (hz.2 i hi1 hi2).1
    by_cases his : i ≤ s
    · have hs_s : sumXAntiIcc z1 i (q - 1) = sumXAntiIcc z i (q - 1) + 1 :=
        sumXAntiIcc_addOneAnti_of_mem (a := i) (b := q - 1) z (by omega) hs his (by omega)
      by_cases hiv : i ≤ v
      · have hv_s : sumXAntiIcc x i (q - 1) = sumXAntiIcc z1 i (q - 1) - 1 :=
          (sumXAntiIcc_subOneAnti_of_mem (a := i) (b := q - 1) z1 (by omega)
            hv1 hiv (by omega)).2
        have hok : condL P p q p' x i := by simp only [condL_iff] at hzi ⊢; omega
        simp [hok]; omega
      · have hv_s : sumXAntiIcc x i (q - 1) = sumXAntiIcc z1 i (q - 1) :=
          sumXAntiIcc_subOneAnti_of_not_mem (a := i) (b := q - 1) z1 (by omega) hv1 (by omega)
        simp only [condL_iff, Finset.mem_inter, Finset.mem_Ioc, mem_LSet_iff] at hzi ⊢; omega
    · have hs_s : sumXAntiIcc z1 i (q - 1) = sumXAntiIcc z i (q - 1) :=
        sumXAntiIcc_addOneAnti_of_not_mem (a := i) (b := q - 1) z (by omega) hs (by omega)
      have hv_s : sumXAntiIcc x i (q - 1) = sumXAntiIcc z1 i (q - 1) :=
        sumXAntiIcc_subOneAnti_of_not_mem (a := i) (b := q - 1) z1 (by omega) hv1 (by omega)
      have hok : condL P p q p' x i := by
        rw [condL_iff, hv_s, hs_s]; exact (condL_iff _ _ _ _ _ _).mp hzi
      simp [hok]; omega
  have hx_condR : ∀ i, p + 1 ≤ i → i ≤ q - 1 →
      (condR P p q q' x i ↔ i ∉ RSet P p q q' z ∩ Finset.Ico v s) := by
    intro i hi1 hi2; have hzi := (hz.2 i hi1 hi2).2
    by_cases hvi : v ≤ i
    · have hv_s := sumXAntiIcc_subOneAnti_of_mem (a := p + 1) (b := i) z1 (by omega)
        hv1 (by omega) hvi
      have hv_s2 : sumXAntiIcc x (p + 1) i = sumXAntiIcc z1 (p + 1) i - 1 := hv_s.2
      by_cases hsi : s ≤ i
      · have hs_s : sumXAntiIcc z1 (p + 1) i = sumXAntiIcc z (p + 1) i + 1 :=
          sumXAntiIcc_addOneAnti_of_mem (a := p + 1) (b := i) z (by omega) hs (by omega) hsi
        have hok : condR P p q q' x i := by simp only [condR_iff] at hzi ⊢; omega
        simp [hok]; omega
      · have hs_s : sumXAntiIcc z1 (p + 1) i = sumXAntiIcc z (p + 1) i :=
          sumXAntiIcc_addOneAnti_of_not_mem (a := p + 1) (b := i) z (by omega) hs (by omega)
        have hposz : 1 ≤ sumXAntiIcc z (p + 1) i := by rw [← hs_s]; exact hv_s.1
        simp only [condR_iff, Finset.mem_inter, Finset.mem_Ico, mem_RSet_iff] at hzi ⊢; omega
    · have hs_s : sumXAntiIcc z1 (p + 1) i = sumXAntiIcc z (p + 1) i :=
        sumXAntiIcc_addOneAnti_of_not_mem (a := p + 1) (b := i) z (by omega) hs (by omega)
      have hv_s : sumXAntiIcc x (p + 1) i = sumXAntiIcc z1 (p + 1) i :=
        sumXAntiIcc_subOneAnti_of_not_mem (a := p + 1) (b := i) z1 (by omega) hv1 (by omega)
      have hok : condR P p q q' x i := by
        rw [condR_iff, hv_s, hs_s]; exact (condR_iff _ _ _ _ _ _).mp hzi
      simp [hok]; omega
  have hx_mem_iff : x ∈ ISet P p q q' p' ↔
      RSet P p q q' z ∩ Finset.Ico v s = ∅ ∧ LSet P p q p' z ∩ Finset.Ioc v s = ∅ := by
    rw [mem_ISet_iff]; constructor
    · intro h
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_,
        Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_⟩
      · have hiR := (mem_RSet_iff P p q q' z i).mp (Finset.mem_inter.mp hi).1
        exact ((hx_condR i hiR.1 (by omega)).mp (h.2 i hiR.1 (by omega)).2) hi
      · have hiL := (mem_LSet_iff P p q p' z i).mp (Finset.mem_inter.mp hi).1
        exact ((hx_condL i hiL.1 (by omega)).mp (h.2 i hiL.1 (by omega)).1) hi
    · rintro ⟨hRe, hLe⟩
      exact ⟨hxX, fun i hi1 hi2 ↦ ⟨(hx_condL i hi1 hi2).mpr (by simp [hLe]),
        (hx_condR i hi1 hi2).mpr (by simp [hRe])⟩⟩
  have hcaseRL : RSet P p q q' z ∩ Finset.Ico v s = ∅ →
      (LSet P p q p' z ∩ Finset.Ioc v s).Nonempty → distToSet x (ISet P p q q' p') = 1 := by
    intro hRe ⟨l, hl⟩; have hlL := (Finset.mem_inter.mp hl).1
    have hl_rng := Finset.mem_Ioc.mp (Finset.mem_inter.mp hl).2
    have hxnot : x ∉ ISet P p q q' p' := fun hm ↦ by rw [(hx_mem_iff.mp hm).2] at hl; simp at hl
    have hxs_pos : 0 < x.xAnti ⟨s - 1, hsb⟩ := by
      rw [State.subOneAnti_xAnti_ne z1 (by omega) hv1 (by dsimp; omega),
        State.addOneAnti_xAnti_same]; omega
    let y := x.subOneAnti s (by omega) hxs_pos
    have hy_eq : y = z.subOneAnti v (by omega) hv :=
      addOneAnti_subOneAnti_subOneAnti z (by omega) (by omega) hvs.ne' hs hv hv1 hxs_pos
    have hyI : y ∈ ISet P p q q' p' := by
      rw [hy_eq, subOneAnti_mem_ISet_iff hquad hz hpv (by omega) hvb hv]
      intro r hr ⟨hvr, hrq⟩
      by_cases hrs : r < s
      · have hm : r ∈ RSet P p q q' z ∩ Finset.Ico v s :=
          Finset.mem_inter.mpr ⟨hr, Finset.mem_Ico.mpr ⟨hvr, hrs⟩⟩
        rw [hRe] at hm; simp at hm
      · have hC := sumNCoordLt_le_of_quad hquad
        have hlt_sum := (sumXAntiIcc_L_split z (p := p) (q := q) (r := r)
          (by omega : p + 1 ≤ l)).2 ⟨v - 1, hvb⟩ (by
          have h1 : (⟨v - 1, hvb⟩ : Fin P.b).val + 1 = v := by simp; omega
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]; split_ifs <;> omega)
        have hlL' := (mem_LSet_iff P p q p' z l).mp hlL
        have hrR' := (mem_RSet_iff P p q q' z r).mp hr
        have hfl_le : ⌊P.tauAntiExt r⌋ ≤ ⌊P.tauAntiExt l⌋ :=
          Int.floor_mono (P.tauAntiExt_antiOn (by omega) (by omega))
        omega
    exact (distToSet_eq_one_iff x (ISet P p q q' p')).mpr ⟨hxnot, y, hyI, by simp [y]⟩
  have hcaseLR : (RSet P p q q' z ∩ Finset.Ico v s).Nonempty →
      LSet P p q p' z ∩ Finset.Ioc v s = ∅ → distToSet x (ISet P p q q' p') = 1 := by
    intro ⟨r, hr⟩ hLe; have hrR := (Finset.mem_inter.mp hr).1
    have hr_rng := Finset.mem_Ico.mp (Finset.mem_inter.mp hr).2
    have hxnot : x ∉ ISet P p q q' p' := fun hm ↦ by rw [(hx_mem_iff.mp hm).1] at hr; simp at hr
    have hxv_lt : x.xAnti ⟨v - 1, hvb⟩ < P.nAnti ⟨v - 1, hvb⟩ := by
      rw [State.subOneAnti_xAnti_same]; have := z1.hxAnti ⟨v - 1, hvb⟩; omega
    let y := x.addOneAnti v (by omega) hxv_lt
    have hy_eq : y = z1 := subOneAnti_addOneAnti_cancel z1 (by omega) hv1 hxv_lt
    have hyI : y ∈ ISet P p q q' p' := by
      rw [hy_eq, addOneAnti_mem_ISet_iff hquad hz (by omega) hsq hsb hs]
      intro l hl ⟨_, hls⟩
      by_cases hvl : v < l
      · have hm : l ∈ LSet P p q p' z ∩ Finset.Ioc v s :=
          Finset.mem_inter.mpr ⟨hl, Finset.mem_Ioc.mpr ⟨hvl, hls⟩⟩
        rw [hLe] at hm; simp at hm
      · have hC := sumNCoordLt_le_of_quad hquad
        have hlL' := (mem_LSet_iff P p q p' z l).mp hl
        have hlt_sum := (sumXAntiIcc_L_split z (p := p) (q := q) (r := r) hlL'.1).2
          ⟨s - 1, hsb⟩ (by
            have h1 : (⟨s - 1, hsb⟩ : Fin P.b).val + 1 = s := by simp; omega
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]; split_ifs <;> omega)
        have hrR' := (mem_RSet_iff P p q q' z r).mp hrR
        have hfl_le : ⌊P.tauAntiExt r⌋ ≤ ⌊P.tauAntiExt l⌋ :=
          Int.floor_mono (P.tauAntiExt_antiOn (by omega) (by omega))
        omega
    exact (distToSet_eq_one_iff x (ISet P p q q' p')).mpr ⟨hxnot, y, hyI, by simp [y]⟩
  have hcaseBoth : (RSet P p q q' z ∩ Finset.Ico v s).Nonempty →
      (LSet P p q p' z ∩ Finset.Ioc v s).Nonempty → 2 ≤ distToSet x (ISet P p q q' p') := by
    intro ⟨r, hr⟩ ⟨l, hl⟩
    have hr_rng := Finset.mem_Ico.mp (Finset.mem_inter.mp hr).2
    have hl_rng := Finset.mem_Ioc.mp (Finset.mem_inter.mp hl).2
    rw [two_le_distToSet_iff]; intro y hy; by_contra hlt2
    rcases l1Dist_le_one_anti_monotone_dichotomy (by omega : l1Dist x y ≤ 1) with hle | hge
    · have hsum : sumXAntiIcc x l (q - 1) ≤ sumXAntiIcc y l (q - 1) :=
        Finset.sum_le_sum fun k _ ↦ hle k
      have hnotL := (hx_condL l (by omega) (by omega)).not.mpr (by push Not; exact hl)
      have hyL := (hy.2 l (by omega) (by omega)).1
      simp only [condL_iff] at hnotL hyL; omega
    · have hsum : sumXAntiIcc y (p + 1) r ≤ sumXAntiIcc x (p + 1) r :=
        Finset.sum_le_sum fun k _ ↦ hge k
      have hnotR := (hx_condR r (by omega) (by omega)).not.mpr (by push Not; exact hr)
      have hyR := (hy.2 r (by omega) (by omega)).2
      simp only [condR_iff] at hnotR hyR; omega
  dsimp only
  by_cases hR : (RSet P p q q' z ∩ Finset.Ico v s).Nonempty <;>
    by_cases hL : (LSet P p q p' z ∩ Finset.Ioc v s).Nonempty
  · have h2 := hcaseBoth hR hL
    have hmul := Nat.mul_ne_zero (Finset.card_ne_zero.mpr hR) (Finset.card_ne_zero.mpr hL)
    have hnot1 : ¬ distToSet x (ISet P p q q' p') ≤ 1 :=
      fun hle ↦ absurd (le_trans h2 hle) (by decide)
    have hne1 : distToSet x (ISet P p q q' p') ≠ 1 :=
      fun heq ↦ by rw [heq] at h2; exact absurd h2 (by decide)
    exact ⟨by simp [hmul, hnot1], by simp [hR.ne_empty, hL.ne_empty, hne1]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    have h1 := hcaseLR hR hL; exact ⟨by simp [hL, h1], by simp [hR, hL, h1]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hR
    have h1 := hcaseRL hR hL; exact ⟨by simp [hR, h1], by simp [hR, hL, h1]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hR hL
    have h0 := (distToSet_eq_zero_iff x (ISet P p q q' p')).mpr (hx_mem_iff.mpr ⟨hR, hL⟩)
    exact ⟨by simp [hR, h0], by simp [hR, hL, h0]⟩

/-- For $p < s, v < q$, $\|\mathbf{z} + \mathbf{1}_s + \mathbf{1}_v\|_{\mathcal{I}} \le 1$ iff
$\mathcal{L}(\mathbf{z}) \cap (p, \min\{v, s\}] = \emptyset$. -/
theorem lem_stability2 {p q q' p' s v : ℕ} {z : State P}
    (hquad : IsQuadruple P p q q' p') (hz : z ∈ ISet P p q q' p')
    (hps : p < s) (hsq : s < q) (hpv : p < v) (hvq : v < q)
    (hsv : s = v → z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩ + 2 ≤
      P.nAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩)
    (hs : z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩ <
      P.nAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩)
    (hv : z.xAnti ⟨v - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩ <
      P.nAnti ⟨v - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩) :
    let hsb : s - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
    let hvb : v - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
    let z1 := z.addOneAnti s (by omega) hs
    let hv1 : z1.xAnti ⟨v - 1, hvb⟩ < P.nAnti ⟨v - 1, hvb⟩ := by
      by_cases h : s = v
      · subst h; have h2 := hsv rfl; rw [State.addOneAnti_xAnti_same]; omega
      · rw [State.addOneAnti_xAnti_ne z (by omega) hs (by dsimp; omega)]; exact hv
    (∀ i ∈ LSet P p q p' z, ¬ (p < i ∧ i ≤ min v s)) ↔
      distToSet (z1.addOneAnti v (by omega) hv1) (ISet P p q q' p') ≤ 1 := by
  have hsb : s - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  have hvb : v - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  have hq : q ≤ P.b + 1 := hquad.2.2.1
  set z1 := z.addOneAnti s (by omega) hs
  have hv1 : z1.xAnti ⟨v - 1, hvb⟩ < P.nAnti ⟨v - 1, hvb⟩ := by
    by_cases h : s = v
    · subst h; have h2 := hsv rfl; rw [State.addOneAnti_xAnti_same]; omega
    · rw [State.addOneAnti_xAnti_ne z (by omega) hs (by dsimp; omega)]; exact hv
  set x := z1.addOneAnti v (by omega) hv1
  constructor
  · intro hnoL
    by_cases hle : v ≤ s
    · have hxs : 0 < x.xAnti ⟨s - 1, hsb⟩ := by
        by_cases hsv' : s = v
        · subst hsv'; rw [State.addOneAnti_xAnti_same]; omega
        · rw [State.addOneAnti_xAnti_ne z1 (by omega) hv1 (by dsimp; omega),
            State.addOneAnti_xAnti_same]; omega
      let y := x.subOneAnti s (by omega) hxs
      have hy_eq : y = z.addOneAnti v (by omega) hv := by
        by_cases hsv' : s = v
        · subst hsv'; exact addOneAnti_subOneAnti_cancel z1 (by omega) hv1 hxs
        · exact addOneAnti_addOneAnti_subOneAnti z (by omega) (by omega) hsv' hs hv hv1 hxs
      refine (distToSet_le_one_iff x (ISet P p q q' p')).mpr ⟨y, ?_, by simp [y]⟩
      rw [hy_eq, addOneAnti_mem_ISet_iff hquad hz hpv hvq hvb hv]
      exact fun i hi ⟨hpi, him⟩ ↦ hnoL i hi ⟨hpi, by rwa [min_eq_left hle]⟩
    · have hxv : 0 < x.xAnti ⟨v - 1, hvb⟩ := by rw [State.addOneAnti_xAnti_same]; omega
      let y := x.subOneAnti v (by omega) hxv
      have hy_eq : y = z1 := addOneAnti_subOneAnti_cancel z1 (by omega) hv1 hxv
      refine (distToSet_le_one_iff x (ISet P p q q' p')).mpr ⟨y, ?_, by simp [y]⟩
      rw [hy_eq, addOneAnti_mem_ISet_iff hquad hz hps hsq hsb hs]
      exact fun i hi ⟨hpi, him⟩ ↦ hnoL i hi ⟨hpi, by rwa [min_eq_right (le_of_not_ge hle)]⟩
  · intro hdist l hlL ⟨_, hlmin⟩
    obtain ⟨y, hyI, hy1⟩ := (distToSet_le_one_iff x (ISet P p q q' p')).mp hdist
    have hlL' := (mem_LSet_iff P p q p' z l).mp hlL
    have hsum1 : sumXAntiIcc z1 l (q - 1) = sumXAntiIcc z l (q - 1) + 1 :=
      sumXAntiIcc_addOneAnti_of_mem z (by omega) hs
        (le_trans hlmin (min_le_right _ _)) (by omega : s ≤ q - 1)
    have hsum2 : sumXAntiIcc x l (q - 1) = sumXAntiIcc z1 l (q - 1) + 1 :=
      sumXAntiIcc_addOneAnti_of_mem z1 (by omega) hv1
        (le_trans hlmin (min_le_left _ _)) (by omega : v ≤ q - 1)
    have hyL := (hyI.2 l hlL'.1 (by omega)).1
    have htri := sumXAntiIcc_le_add_l1Dist x y l (q - 1)
    simp only [condL_iff] at hyL; omega

/-- Symmetric counterpart to `lem_stability2` for $\mathbf{z} - \mathbf{1}_s - \mathbf{1}_v$. -/
theorem lem_stability2_sub {p q q' p' s v : ℕ} {z : State P}
    (hquad : IsQuadruple P p q q' p') (hz : z ∈ ISet P p q q' p')
    (hps : p < s) (hsq : s < q) (hpv : p < v) (hvq : v < q)
    (hsv : s = v → 2 ≤ z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩)
    (hs : 0 < z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩)
    (hv : 0 < z.xAnti ⟨v - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩) :
    let hsb : s - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
    let hvb : v - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
    let z1 := z.subOneAnti s (by omega) hs
    let hv1 : 0 < z1.xAnti ⟨v - 1, hvb⟩ := by
      by_cases h : s = v
      · subst h; have h2 := hsv rfl; rw [State.subOneAnti_xAnti_same]; omega
      · rw [State.subOneAnti_xAnti_ne z (by omega) hs (by dsimp; omega)]; exact hv
    (∀ i ∈ RSet P p q q' z, ¬ (max v s ≤ i ∧ i < q)) ↔
      distToSet (z1.subOneAnti v (by omega) hv1) (ISet P p q q' p') ≤ 1 := by
  have hsb : s - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  have hvb : v - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  have hq : q ≤ P.b + 1 := hquad.2.2.1
  set z1 := z.subOneAnti s (by omega) hs
  have hv1 : 0 < z1.xAnti ⟨v - 1, hvb⟩ := by
    by_cases h : s = v
    · subst h; have h2 := hsv rfl; rw [State.subOneAnti_xAnti_same]; omega
    · rw [State.subOneAnti_xAnti_ne z (by omega) hs (by dsimp; omega)]; exact hv
  set x := z1.subOneAnti v (by omega) hv1
  constructor
  · intro hnoR
    by_cases hle : s ≤ v
    · have hxs : x.xAnti ⟨s - 1, hsb⟩ < P.nAnti ⟨s - 1, hsb⟩ := by
        have := z.hxAnti ⟨s - 1, hsb⟩
        by_cases hsv' : s = v
        · subst hsv'; rw [State.subOneAnti_xAnti_same, State.subOneAnti_xAnti_same]; omega
        · rw [State.subOneAnti_xAnti_ne z1 (by omega) hv1 (by dsimp; omega),
            State.subOneAnti_xAnti_same]; omega
      let y := x.addOneAnti s (by omega) hxs
      have hy_eq : y = z.subOneAnti v (by omega) hv := by
        by_cases hsv' : s = v
        · subst hsv'; exact subOneAnti_addOneAnti_cancel z1 (by omega) hv1 hxs
        · exact subOneAnti_subOneAnti_addOneAnti z (by omega) (by omega) hsv' hs hv hv1 hxs
      refine (distToSet_le_one_iff x (ISet P p q q' p')).mpr ⟨y, ?_, by simp [y]⟩
      rw [hy_eq, subOneAnti_mem_ISet_iff hquad hz hpv hvq hvb hv]
      exact fun i hi ⟨hmi, hiq⟩ ↦ hnoR i hi ⟨by rwa [max_eq_left hle], hiq⟩
    · have hxv : x.xAnti ⟨v - 1, hvb⟩ < P.nAnti ⟨v - 1, hvb⟩ := by
        have := z1.hxAnti ⟨v - 1, hvb⟩; rw [State.subOneAnti_xAnti_same]; omega
      let y := x.addOneAnti v (by omega) hxv
      have hy_eq : y = z1 := subOneAnti_addOneAnti_cancel z1 (by omega) hv1 hxv
      refine (distToSet_le_one_iff x (ISet P p q q' p')).mpr ⟨y, ?_, by simp [y]⟩
      rw [hy_eq, subOneAnti_mem_ISet_iff hquad hz hps hsq hsb hs]
      exact fun i hi ⟨hmi, hiq⟩ ↦ hnoR i hi ⟨by rwa [max_eq_right (le_of_not_ge hle)], hiq⟩
  · intro hdist r hrR ⟨hmaxr, _⟩
    obtain ⟨y, hyI, hy1⟩ := (distToSet_le_one_iff x (ISet P p q q' p')).mp hdist
    have hrR' := (mem_RSet_iff P p q q' z r).mp hrR
    have h1 := sumXAntiIcc_subOneAnti_of_mem (a := p + 1) (b := r) z
      (by omega) hs (by omega) (le_trans (le_max_right _ _) hmaxr)
    have h2 := sumXAntiIcc_subOneAnti_of_mem (a := p + 1) (b := r) z1
      (by omega) hv1 (by omega) (le_trans (le_max_left _ _) hmaxr)
    have hsum1 : sumXAntiIcc z1 (p + 1) r = sumXAntiIcc z (p + 1) r - 1 := h1.2
    have hsum2 : sumXAntiIcc x (p + 1) r = sumXAntiIcc z1 (p + 1) r - 1 := h2.2
    have hyR := (hyI.2 r hrR'.1 (by omega)).2
    have htri := sumXAntiIcc_le_add_l1Dist y x (p + 1) r
    rw [l1Dist_comm] at htri; simp only [condR_iff] at hyR; omega

private lemma eq_of_l1Dist_mem_XSet_of_l1Dist_one {p q q' p' : ℕ} {z' x y : State P}
    (hz' : z' ∈ XSet P p q q' p') (hxnot : x ∉ XSet P p q q' p')
    (hzx : l1Dist z' x = 1) (hy : y ∈ XSet P p q q' p') (hxy : l1Dist x y ≤ 1) : y = z' := by
  have hanti : ∀ (i : Fin P.b) (hrest : ∀ k ≠ i, x.xAnti k = z'.xAnti k)
      (hc : x.xCoord = z'.xCoord) (hdiff : Int.natAbs ((x.xAnti i : ℤ) - z'.xAnti i) = 1),
      y = z' := by
    intro i hrest hc hdiff
    have h_not_wand : i.val < p ∨ q ≤ i.val + 1 := by
      by_contra hwand; apply hxnot
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, hc ▸ hz'.2.2.1, hc ▸ hz'.2.2.2⟩
      · rw [hrest k fun heq ↦ hwand (Or.inl (heq ▸ hk))]; exact hz'.1 k hk
      · rw [hrest k fun heq ↦ hwand (Or.inr (heq ▸ hk))]; exact hz'.2.1 k hk
    have hyeq : y.xAnti i = z'.xAnti i := by
      rcases h_not_wand with hlt | hge
      · rw [hy.1 i hlt, hz'.1 i hlt]
      · rw [hy.2.1 i hge, hz'.2.1 i hge]
    have hl1 : l1Dist x y = 1 := by
      have hge : 1 ≤ l1Dist x y := by
        rw [l1Dist_def]
        have h1 := Finset.single_le_sum
          (f := fun k : Fin P.b ↦ Int.natAbs ((x.xAnti k : ℤ) - y.xAnti k))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        rw [hyeq] at h1; omega
      omega
    rw [l1Dist_def, ← Finset.add_sum_erase Finset.univ
      (fun m : Fin P.b ↦ Int.natAbs ((x.xAnti m : ℤ) - y.xAnti m)) (Finset.mem_univ i)] at hl1
    rw [hyeq] at hl1
    have h0 : ∑ m ∈ Finset.univ.erase i, Int.natAbs ((x.xAnti m : ℤ) - y.xAnti m) = 0 := by omega
    have hC0 : ∑ m : Fin P.b', Int.natAbs ((x.xCoord m : ℤ) - y.xCoord m) = 0 := by omega
    ext k
    · by_cases hk : k = i
      · subst hk; exact hyeq
      · have h0k := Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
        have hxk := hrest k hk; omega
    · have hck := Finset.sum_eq_zero_iff.mp hC0 k (Finset.mem_univ k)
      have hxk := congrFun hc k; omega
  have hcoord : ∀ (j : Fin P.b') (hrest : ∀ l ≠ j, x.xCoord l = z'.xCoord l)
      (ha : x.xAnti = z'.xAnti) (hdiff : Int.natAbs ((x.xCoord j : ℤ) - z'.xCoord j) = 1),
      y = z' := by
    intro j hrest ha hdiff
    have h_not_wand : j.val < p' ∨ q' ≤ j.val + 1 := by
      by_contra hwand; apply hxnot
      refine ⟨ha ▸ hz'.1, ha ▸ hz'.2.1, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      · rw [hrest l fun heq ↦ hwand (Or.inl (heq ▸ hl))]; exact hz'.2.2.1 l hl
      · rw [hrest l fun heq ↦ hwand (Or.inr (heq ▸ hl))]; exact hz'.2.2.2 l hl
    have hyeq : y.xCoord j = z'.xCoord j := by
      rcases h_not_wand with hlt | hge
      · rw [hy.2.2.1 j hlt, hz'.2.2.1 j hlt]
      · rw [hy.2.2.2 j hge, hz'.2.2.2 j hge]
    have hl1 : l1Dist x y = 1 := by
      have hge : 1 ≤ l1Dist x y := by
        rw [l1Dist_def]
        have h1 := Finset.single_le_sum
          (f := fun l : Fin P.b' ↦ Int.natAbs ((x.xCoord l : ℤ) - y.xCoord l))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        rw [hyeq] at h1; omega
      omega
    rw [l1Dist_def, ← Finset.add_sum_erase Finset.univ
      (fun m : Fin P.b' ↦ Int.natAbs ((x.xCoord m : ℤ) - y.xCoord m)) (Finset.mem_univ j)] at hl1
    rw [hyeq] at hl1
    have h0 : ∑ m ∈ Finset.univ.erase j, Int.natAbs ((x.xCoord m : ℤ) - y.xCoord m) = 0 := by omega
    have hA0 : ∑ m : Fin P.b, Int.natAbs ((x.xAnti m : ℤ) - y.xAnti m) = 0 := by omega
    ext k
    · have hak := Finset.sum_eq_zero_iff.mp hA0 k (Finset.mem_univ k)
      have hxk := congrFun ha k; omega
    · by_cases hk : k = j
      · subst hk; exact hyeq
      · have h0k := Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
        have hxk := hrest k hk; omega
  rcases (l1Dist_eq_one_iff z' x).mp hzx with
    ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · exact hanti i (fun k hk ↦ by simp [hk]) rfl (by simp)
  · exact hanti i (fun k hk ↦ by simp [hk]) rfl (by simp; omega)
  · exact hcoord j (fun l hl ↦ by simp [hl]) rfl (by simp)
  · exact hcoord j (fun l hl ↦ by simp [hl]) rfl (by simp; omega)

/-- General unit-distance criterion outside $\mathcal{X}_{p,q,q',p'}$ (`+ 1_s` form). -/
theorem l1Dist_addOneAnti_not_mem_XSet {p q q' p' s : ℕ} {z x : State P}
    (hquad : IsQuadruple P p q q' p') (hz : z ∈ ISet P p q q' p') (hps : p < s) (hsq : s < q)
    (hs : z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩ <
      P.nAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩)
    (hl1 : l1Dist (z.addOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs) x = 1)
    (hxnot : x ∉ XSet P p q q' p') :
    (∀ i ∈ LSet P p q p' z, ¬ (p < i ∧ i ≤ s)) ↔ distToSet x (ISet P p q q' p') ≤ 1 := by
  have hsb : s - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  set z1 := z.addOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs
  have hz1X : z1 ∈ XSet P p q q' p' := (addOneAnti_mem_XSet_iff hz.1 (by omega) hs).mpr ⟨hps, hsq⟩
  rw [← addOneAnti_mem_ISet_iff hquad hz hps hsq hsb hs, distToSet_le_one_iff]
  refine ⟨fun hz1I ↦ ⟨z1, hz1I, by rw [l1Dist_comm]; exact hl1.le⟩, fun ⟨y, hyI, hxy⟩ ↦ ?_⟩
  have hz1I : z1 ∈ ISet P p q q' p' :=
    eq_of_l1Dist_mem_XSet_of_l1Dist_one hz1X hxnot hl1 hyI.1 hxy ▸ hyI
  exact hz1I

/-- General symmetric unit-distance criterion outside $\mathcal{X}_{p,q,q',p'}$ (`- 1_s` form). -/
theorem l1Dist_subOneAnti_not_mem_XSet {p q q' p' s : ℕ} {z x : State P}
    (hquad : IsQuadruple P p q q' p') (hz : z ∈ ISet P p q q' p') (hps : p < s) (hsq : s < q)
    (hs : 0 < z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩)
    (hl1 : l1Dist (z.subOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs) x = 1)
    (hxnot : x ∉ XSet P p q q' p') :
    (∀ i ∈ RSet P p q q' z, ¬ (s ≤ i ∧ i < q)) ↔ distToSet x (ISet P p q q' p') ≤ 1 := by
  have hsb : s - 1 < P.b := by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega
  set z1 := z.subOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs
  have hz1X : z1 ∈ XSet P p q q' p' := (subOneAnti_mem_XSet_iff hz.1 (by omega) hs).mpr ⟨hps, hsq⟩
  rw [← subOneAnti_mem_ISet_iff hquad hz hps hsq hsb hs, distToSet_le_one_iff]
  refine ⟨fun hz1I ↦ ⟨z1, hz1I, by rw [l1Dist_comm]; exact hl1.le⟩, fun ⟨y, hyI, hxy⟩ ↦ ?_⟩
  have hz1I : z1 ∈ ISet P p q q' p' :=
    eq_of_l1Dist_mem_XSet_of_l1Dist_one hz1X hxnot hl1 hyI.1 hxy ▸ hyI
  exact hz1I

/-- All four fixed-type unit perturbations of $\mathbf{z} + \mathbf{1}_s$ satisfy
$\|\mathbf{x}\|_{\mathcal{I}} \le 1$ iff $\mathcal{L}(\mathbf{z}) \cap (p, s] = \emptyset$. -/
theorem lem_stability3 {p q q' p' s : ℕ} {z : State P}
    (hquad : IsQuadruple P p q q' p') (hz : z ∈ ISet P p q q' p') (hps : p < s) (hsq : s < q)
    (hs : z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩ <
      P.nAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩) :
    let z1 := z.addOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs
    (∀ α (h1 : 1 ≤ α) (h2 : α ≤ p),
      (∀ i ∈ LSet P p q p' z, ¬ (p < i ∧ i ≤ s)) ↔
        distToSet (z1.subOneAnti α ⟨h1, by rcases hquad with ⟨hp, _⟩; omega⟩ (by
          rw [State.addOneAnti_xAnti_ne z (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs
            (by dsimp; omega), hz.1.1 ⟨α - 1, _⟩ (by dsimp; omega)]; exact P.hnAnti _))
          (ISet P p q q' p') ≤ 1) ∧
    (∀ α' (h1 : 1 ≤ α') (h2 : α' ≤ p'),
      (∀ i ∈ LSet P p q p' z, ¬ (p < i ∧ i ≤ s)) ↔
        distToSet (z1.subOneCoord α' ⟨h1, by rcases hquad with ⟨_, _, _, hp', _⟩; omega⟩ (by
          rw [State.addOneAnti_xCoord, hz.1.2.2.1 ⟨α' - 1, _⟩ (by dsimp; omega)]
          exact P.hnCoord _)) (ISet P p q q' p') ≤ 1) ∧
    (∀ β (h1 : q ≤ β) (h2 : β ≤ P.b),
      (∀ i ∈ LSet P p q p' z, ¬ (p < i ∧ i ≤ s)) ↔
        distToSet (z1.addOneAnti β ⟨by rcases hquad with ⟨_, hpq, _⟩; omega, h2⟩ (by
          rw [State.addOneAnti_xAnti_ne z (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs
            (by dsimp; omega), hz.1.2.1 ⟨β - 1, _⟩ (by dsimp; omega)]; exact P.hnAnti _))
          (ISet P p q q' p') ≤ 1) ∧
    (∀ β' (h1 : q' ≤ β') (h2 : β' ≤ P.b'),
      (∀ i ∈ LSet P p q p' z, ¬ (p < i ∧ i ≤ s)) ↔
        distToSet (z1.addOneCoord β' ⟨by rcases hquad with ⟨_, _, _, _, hp'q', _⟩; omega, h2⟩ (by
          rw [State.addOneAnti_xCoord, hz.1.2.2.2 ⟨β' - 1, _⟩ (by dsimp; omega)]
          exact P.hnCoord _)) (ISet P p q q' p') ≤ 1) := by
  have hq : q ≤ P.b + 1 := hquad.2.2.1
  set z1 := z.addOneAnti s (by omega) hs
  have hz1X : z1 ∈ XSet P p q q' p' := (addOneAnti_mem_XSet_iff hz.1 (by omega) hs).mpr ⟨hps, hsq⟩
  exact ⟨fun α h1 h2 ↦ l1Dist_addOneAnti_not_mem_XSet hquad hz hps hsq hs (by simp)
      (by rw [subOneAnti_mem_XSet_iff hz1X]; omega),
    fun α' h1 h2 ↦ l1Dist_addOneAnti_not_mem_XSet hquad hz hps hsq hs (by simp)
      (by rw [subOneCoord_mem_XSet_iff hz1X]; omega),
    fun β h1 h2 ↦ l1Dist_addOneAnti_not_mem_XSet hquad hz hps hsq hs (by simp)
      (by rw [addOneAnti_mem_XSet_iff hz1X]; omega),
    fun β' h1 h2 ↦ l1Dist_addOneAnti_not_mem_XSet hquad hz hps hsq hs (by simp)
      (by rw [addOneCoord_mem_XSet_iff hz1X]; omega)⟩

/-- All four fixed-type unit perturbations of $\mathbf{z} - \mathbf{1}_s$ satisfy
$\|\mathbf{x}\|_{\mathcal{I}} \le 1$ iff $\mathcal{R}(\mathbf{z}) \cap [s, q) = \emptyset$. -/
theorem lem_stability3_sub {p q q' p' s : ℕ} {z : State P}
    (hquad : IsQuadruple P p q q' p') (hz : z ∈ ISet P p q q' p') (hps : p < s) (hsq : s < q)
    (hs : 0 < z.xAnti ⟨s - 1, by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega⟩) :
    let z1 := z.subOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs
    (∀ α (h1 : 1 ≤ α) (h2 : α ≤ p),
      (∀ i ∈ RSet P p q q' z, ¬ (s ≤ i ∧ i < q)) ↔
        distToSet (z1.subOneAnti α ⟨h1, by rcases hquad with ⟨hp, _⟩; omega⟩ (by
          rw [State.subOneAnti_xAnti_ne z (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs
            (by dsimp; omega), hz.1.1 ⟨α - 1, _⟩ (by dsimp; omega)]; exact P.hnAnti _))
          (ISet P p q q' p') ≤ 1) ∧
    (∀ α' (h1 : 1 ≤ α') (h2 : α' ≤ p'),
      (∀ i ∈ RSet P p q q' z, ¬ (s ≤ i ∧ i < q)) ↔
        distToSet (z1.subOneCoord α' ⟨h1, by rcases hquad with ⟨_, _, _, hp', _⟩; omega⟩ (by
          rw [State.subOneAnti_xCoord, hz.1.2.2.1 ⟨α' - 1, _⟩ (by dsimp; omega)]
          exact P.hnCoord _)) (ISet P p q q' p') ≤ 1) ∧
    (∀ β (h1 : q ≤ β) (h2 : β ≤ P.b),
      (∀ i ∈ RSet P p q q' z, ¬ (s ≤ i ∧ i < q)) ↔
        distToSet (z1.addOneAnti β ⟨by rcases hquad with ⟨_, hpq, _⟩; omega, h2⟩ (by
          rw [State.subOneAnti_xAnti_ne z (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs
            (by dsimp; omega), hz.1.2.1 ⟨β - 1, _⟩ (by dsimp; omega)]; exact P.hnAnti _))
          (ISet P p q q' p') ≤ 1) ∧
    (∀ β' (h1 : q' ≤ β') (h2 : β' ≤ P.b'),
      (∀ i ∈ RSet P p q q' z, ¬ (s ≤ i ∧ i < q)) ↔
        distToSet (z1.addOneCoord β' ⟨by rcases hquad with ⟨_, _, _, _, hp'q', _⟩; omega, h2⟩ (by
          rw [State.subOneAnti_xCoord, hz.1.2.2.2 ⟨β' - 1, _⟩ (by dsimp; omega)]
          exact P.hnCoord _)) (ISet P p q q' p') ≤ 1) := by
  have hq : q ≤ P.b + 1 := hquad.2.2.1
  set z1 := z.subOneAnti s (by omega) hs
  have hz1X : z1 ∈ XSet P p q q' p' := (subOneAnti_mem_XSet_iff hz.1 (by omega) hs).mpr ⟨hps, hsq⟩
  exact ⟨fun α h1 h2 ↦ l1Dist_subOneAnti_not_mem_XSet hquad hz hps hsq hs (by simp)
      (by rw [subOneAnti_mem_XSet_iff hz1X]; omega),
    fun α' h1 h2 ↦ l1Dist_subOneAnti_not_mem_XSet hquad hz hps hsq hs (by simp)
      (by rw [subOneCoord_mem_XSet_iff hz1X]; omega),
    fun β h1 h2 ↦ l1Dist_subOneAnti_not_mem_XSet hquad hz hps hsq hs (by simp)
      (by rw [addOneAnti_mem_XSet_iff hz1X]; omega),
    fun β' h1 h2 ↦ l1Dist_subOneAnti_not_mem_XSet hquad hz hps hsq hs (by simp)
      (by rw [addOneCoord_mem_XSet_iff hz1X]; omega)⟩

end StabilityLemmas

end Papers.arxiv_2202_00223
