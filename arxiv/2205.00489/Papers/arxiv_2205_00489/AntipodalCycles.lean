module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dominique Désérable, "Arrowhead and Diamond Diameters", arXiv:2205.00489 (v1),
https://arxiv.org/abs/2205.00489. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_00489.NonOriented

import Mathlib.Tactic.LinearCombination

/-!
# Antipodal 3-Cycles $\Omega_n$, Symmetric Cycles $\overline{\Omega}_n$, and Coordinate Formulas

This module formalizes the recursive construction and coordinate properties of the antipodal
$3$-cycles $\Omega_n = (A_n, B_n, C_n)$ and their symmetric counterparts $\overline{\Omega}_n =
(\overline{A}_n, \overline{B}_n, \overline{C}_n)$ from Section 3.2 of Dominique Désérable,
*Arrowhead and Diamond Diameters* (`arXiv:2205.00489v1`,
`ADD_arXiv.tex`).

## Main declarations

- `omegaTriple`, `omegaA`, `omegaB`, `omegaC`, `omegaSet`, `omegaSet1`, `omegaSet2`,
  `omegaBarA`, `omegaBarB`, `omegaBarC`, `omegaBarSet`, `omegaBarSet1`, `omegaBarSet2`,
  `omegaSet_zero`, `omegaA_one`, `omegaB_one`, `omegaC_one`, `omegaSet_one`,
  `omegaSet2_eq_dilation_omegaSet1`, `omega_isThreeCycle`.
- `omegaA_eq_odd`, `omegaB_eq_odd`, `omegaC_eq_odd`, `omegaA_eq_even`, `omegaB_eq_even`,
  `omegaC_eq_even`, `omegaBarB_eq_odd`, `omegaBarC_eq_even`, `omegaBarA_eq_swap`,
  `omegaBarB_eq_swap`, `omegaBarC_eq_swap`, `omegaBarSet_eq_swap_image`,
  `omegaBarSet_eq_neg_image`.
- `omegaSet_fst_lt_snd`, `omegaBarSet_one_eq`, `ncard_omegaSet`, `ncard_omegaBarSet`,
  `disjoint_omegaSet_omegaBarSet`, `ncard_omegaSet_union_omegaBarSet`.

## Source correspondence

- `ADD_arXiv.tex`:
  - : `omegaTriple`, `omegaA`, `omegaB`,
    `omegaC`, `omegaSet`, `omegaSet1`, `omegaSet2`, `omegaSet_zero`, `omegaA_one`, `omegaB_one`,
    `omegaC_one`, `omegaSet_one`, `omegaSet2_eq_dilation_omegaSet1`, `omega_isThreeCycle`.
  - : `omegaA_eq_odd`, `omegaB_eq_odd`,
    `omegaC_eq_odd`, `omegaA_eq_even`, `omegaB_eq_even`, `omegaC_eq_even`.
  - : `omegaBarB_eq_odd`, `omegaBarC_eq_even`.
  - : `omegaBarA_eq_swap`, `omegaBarB_eq_swap`,
    `omegaBarC_eq_swap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00489

/-! ### Antipodal 3-cycles $\Omega_n$, $\Omega_{n,1}$, $\Omega_{n,2}$ and their inverses -/

/-- Recursive construction of the ordered antipodal triple $\Omega_n = (A_n, B_n, C_n) \in G_n^3$:
$\Omega_0 = ((0, 0), (0, 0), (0, 0))$, and for $n = k + 1$, letting
$(A_{n,1}, B_{n,1}, C_{n,1}) = 2 \cdot \Omega_k$,
$\Omega_n = (C_{n,1} + s_1, A_{n,1} + s_2, B_{n,1} + s_3)$ when $n$ is odd and
$\Omega_n = (B_{n,1} + s_1, C_{n,1} + s_2, A_{n,1} + s_3)$ when $n$ is even. -/
def omegaTriple : (n : ℕ) → Vertex n × Vertex n × Vertex n
  | 0 => (0, 0, 0)
  | k + 1 =>
    let t := omegaTriple k
    let A1 := dilationHom (k + 1) 1 (Nat.succ_pos k) t.1
    let B1 := dilationHom (k + 1) 1 (Nat.succ_pos k) t.2.1
    let C1 := dilationHom (k + 1) 1 (Nat.succ_pos k) t.2.2
    if Odd (k + 1) then
      (C1 + s1 (k + 1), A1 + s2 (k + 1), B1 + s3 (k + 1))
    else
      (B1 + s1 (k + 1), C1 + s2 (k + 1), A1 + s3 (k + 1))

/-- The vertex $A_n \in \Omega_n$ for $n \ge 1$ (and $(0, 0)$ for $n = 0$). -/
def omegaA (n : ℕ) : Vertex n := (omegaTriple n).1

/-- The vertex $B_n \in \Omega_n$ for $n \ge 1$ (and $(0, 0)$ for $n = 0$). -/
def omegaB (n : ℕ) : Vertex n := (omegaTriple n).2.1

/-- The vertex $C_n \in \Omega_n$ for $n \ge 1$ (and $(0, 0)$ for $n = 0$). -/
def omegaC (n : ℕ) : Vertex n := (omegaTriple n).2.2

/-- The antipodal triple subset $\Omega_n \subseteq G_n$: $\Omega_0 = \{(0, 0)\}$ and
$\Omega_n = \{A_n, B_n, C_n\}$ for $n > 0$. -/
def omegaSet (n : ℕ) : Set (Vertex n) := {omegaA n, omegaB n, omegaC n}

/-- The first dilated antipodal image $\Omega_{n,1} = 2 \cdot \Omega_{n-1} \subseteq G_{n,1}$
($n > 0$). -/
def omegaSet1 (n : ℕ) (hn : 1 ≤ n) : Set (Vertex n) :=
  dilationHom n 1 hn '' omegaSet (n - 1)

/-- The second dilated antipodal image $\Omega_{n,2} = 4 \cdot \Omega_{n-2} \subseteq G_{n,2}$
($n > 1$). -/
def omegaSet2 (n : ℕ) (hn : 2 ≤ n) : Set (Vertex n) :=
  dilationHom n 2 hn '' omegaSet (n - 2)

/-- Symmetric antipodal vertex $\overline{A}_n = -A_n$. -/
def omegaBarA (n : ℕ) : Vertex n := -omegaA n

/-- Symmetric antipodal vertex $\overline{B}_n = -B_n$. -/
def omegaBarB (n : ℕ) : Vertex n := -omegaB n

/-- Symmetric antipodal vertex $\overline{C}_n = -C_n$. -/
def omegaBarC (n : ℕ) : Vertex n := -omegaC n

/-- The symmetric antipodal subset $\overline{\Omega}_n = -\Omega_n = \{\overline{A}_n,
\overline{B}_n, \overline{C}_n\}$. -/
def omegaBarSet (n : ℕ) : Set (Vertex n) := {omegaBarA n, omegaBarB n, omegaBarC n}

/-- The first dilated symmetric antipodal image $\overline{\Omega}_{n,1} = -\Omega_{n,1}$. -/
def omegaBarSet1 (n : ℕ) (hn : 1 ≤ n) : Set (Vertex n) :=
  Neg.neg '' omegaSet1 n hn

/-- The second dilated symmetric antipodal image $\overline{\Omega}_{n,2} = -\Omega_{n,2}$. -/
def omegaBarSet2 (n : ℕ) (hn : 2 ≤ n) : Set (Vertex n) :=
  Neg.neg '' omegaSet2 n hn

lemma omegaA_def (n : ℕ) : omegaA n = (omegaTriple n).1 := rfl
lemma omegaB_def (n : ℕ) : omegaB n = (omegaTriple n).2.1 := rfl
lemma omegaC_def (n : ℕ) : omegaC n = (omegaTriple n).2.2 := rfl
lemma omegaSet_def (n : ℕ) : omegaSet n = {omegaA n, omegaB n, omegaC n} := rfl
lemma omegaSet1_def (n : ℕ) (hn : 1 ≤ n) :
    omegaSet1 n hn = dilationHom n 1 hn '' omegaSet (n - 1) := rfl
lemma omegaSet2_def (n : ℕ) (hn : 2 ≤ n) :
    omegaSet2 n hn = dilationHom n 2 hn '' omegaSet (n - 2) := rfl
lemma omegaBarA_def (n : ℕ) : omegaBarA n = -omegaA n := rfl
lemma omegaBarB_def (n : ℕ) : omegaBarB n = -omegaB n := rfl
lemma omegaBarC_def (n : ℕ) : omegaBarC n = -omegaC n := rfl
lemma omegaBarSet_def (n : ℕ) : omegaBarSet n = {omegaBarA n, omegaBarB n, omegaBarC n} := rfl
lemma omegaBarSet1_def (n : ℕ) (hn : 1 ≤ n) : omegaBarSet1 n hn = Neg.neg '' omegaSet1 n hn := rfl
lemma omegaBarSet2_def (n : ℕ) (hn : 2 ≤ n) : omegaBarSet2 n hn = Neg.neg '' omegaSet2 n hn := rfl

@[simp, grind =] lemma mem_omegaSet_iff {n : ℕ} {v : Vertex n} :
    v ∈ omegaSet n ↔ v = omegaA n ∨ v = omegaB n ∨ v = omegaC n := by
  simp [omegaSet]

@[simp, grind =] lemma mem_omegaSet1_iff {n : ℕ} {hn : 1 ≤ n} {v : Vertex n} :
    v ∈ omegaSet1 n hn ↔ ∃ u ∈ omegaSet (n - 1), dilationHom n 1 hn u = v := Iff.rfl

@[simp, grind =] lemma mem_omegaSet2_iff {n : ℕ} {hn : 2 ≤ n} {v : Vertex n} :
    v ∈ omegaSet2 n hn ↔ ∃ u ∈ omegaSet (n - 2), dilationHom n 2 hn u = v := Iff.rfl

@[simp, grind =] lemma mem_omegaBarSet_iff {n : ℕ} {v : Vertex n} :
    v ∈ omegaBarSet n ↔ v = omegaBarA n ∨ v = omegaBarB n ∨ v = omegaBarC n := by
  simp [omegaBarSet]

@[simp, grind =] lemma mem_omegaBarSet1_iff {n : ℕ} {hn : 1 ≤ n} {v : Vertex n} :
    v ∈ omegaBarSet1 n hn ↔ -v ∈ omegaSet1 n hn := by
  simp only [omegaBarSet1_def, Set.mem_image]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by simpa [← h] using hu, fun h ↦ ⟨-v, h, neg_neg v⟩⟩

@[simp, grind =] lemma mem_omegaBarSet2_iff {n : ℕ} {hn : 2 ≤ n} {v : Vertex n} :
    v ∈ omegaBarSet2 n hn ↔ -v ∈ omegaSet2 n hn := by
  simp only [omegaBarSet2_def, Set.mem_image]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by simpa [← h] using hu, fun h ↦ ⟨-v, h, neg_neg v⟩⟩

@[simp] lemma omegaA_zero : omegaA 0 = 0 := rfl
@[simp] lemma omegaB_zero : omegaB 0 = 0 := rfl
@[simp] lemma omegaC_zero : omegaC 0 = 0 := rfl

/-- Odd-level recursive step for $\Omega_{k+1} = (A_{k+1}, B_{k+1}, C_{k+1})$ from
$2 \cdot \Omega_k$ and $S^+$. -/
theorem omegaTriple_succ_odd {k : ℕ} (hodd : Odd (k + 1)) :
    omegaA (k + 1) = dilationHom (k + 1) 1 (Nat.succ_pos k) (omegaC k) + s1 (k + 1) ∧
    omegaB (k + 1) = dilationHom (k + 1) 1 (Nat.succ_pos k) (omegaA k) + s2 (k + 1) ∧
    omegaC (k + 1) = dilationHom (k + 1) 1 (Nat.succ_pos k) (omegaB k) + s3 (k + 1) := by
  simp [omegaA_def, omegaB_def, omegaC_def, omegaTriple, hodd]

/-- Even-level recursive step for $\Omega_{k+1} = (A_{k+1}, B_{k+1}, C_{k+1})$ from
$2 \cdot \Omega_k$ and $S^+$. -/
theorem omegaTriple_succ_even {k : ℕ} (heven : Even (k + 1)) :
    omegaA (k + 1) = dilationHom (k + 1) 1 (Nat.succ_pos k) (omegaB k) + s1 (k + 1) ∧
    omegaB (k + 1) = dilationHom (k + 1) 1 (Nat.succ_pos k) (omegaC k) + s2 (k + 1) ∧
    omegaC (k + 1) = dilationHom (k + 1) 1 (Nat.succ_pos k) (omegaA k) + s3 (k + 1) := by
  have hno : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr heven
  simp [omegaA_def, omegaB_def, omegaC_def, omegaTriple, hno]

private lemma omega_coords_both : ∀ n : ℕ,
    (Odd n →
      omegaA n = (((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)),
        ((torusDiamSeq n : ℕ) : ZMod (2 ^ n))) ∧
      omegaB n = (((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)),
        ((torusDiamSeq n + 1 : ℕ) : ZMod (2 ^ n))) ∧
      omegaC n = (((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)),
        ((torusDiamSeq n : ℕ) : ZMod (2 ^ n)))) ∧
    (0 < n → Even n →
      omegaA n = (((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)),
        ((torusDiamSeq n + 1 : ℕ) : ZMod (2 ^ n))) ∧
      omegaB n = (((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)),
        ((torusDiamSeq n : ℕ) : ZMod (2 ^ n))) ∧
      omegaC n = (((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)),
        ((torusDiamSeq n + 1 : ℕ) : ZMod (2 ^ n)))) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun h ↦ absurd h (by decide), fun h _ ↦ absurd h (by omega)⟩
  | succ k ih =>
    refine ⟨fun hodd ↦ ?_, fun _ heven ↦ ?_⟩
    · obtain ⟨hA, hB, hC⟩ := omegaTriple_succ_odd hodd
      simp only [Nat.add_sub_cancel]
      rcases k with _ | m
      · rw [hA, hB, hC]
        simp only [omegaA_zero, omegaB_zero, omegaC_zero, map_zero, zero_add,
          torusDiamSeq_zero, torusDiamSeq_one]
        refine ⟨?_, ?_, ?_⟩ <;> ext <;>
          simp only [s1_fst, s1_snd, s2_fst, s2_snd, s3_fst, s3_snd, Nat.cast_add, Nat.cast_zero,
            Nat.cast_one] <;>
          decide
      · have hke : Even (m + 1) := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        obtain ⟨ihA, ihB, ihC⟩ := ih.2 (Nat.succ_pos m) hke
        simp only [Nat.add_sub_cancel] at ihA ihB ihC
        have hd1 : torusDiamSeq (m + 1) = 2 * torusDiamSeq m := torusDiamSeq_succ_even hke
        have hd2 : torusDiamSeq (m + 2) = 2 * torusDiamSeq (m + 1) + 1 :=
          torusDiamSeq_succ_odd hodd
        have hz (x y : ℕ) :=
          dilationHom_natCast (n := m + 2) (k := 1) (Nat.succ_pos (m + 1)) x y
        rw [hA, hB, hC, ihA, ihB, ihC]
        simp only [hz]
        refine ⟨?_, ?_, ?_⟩
        · ext
          · simp only [Prod.fst_add, s1_fst, hd1]
            push_cast; ring
          · simp only [Prod.snd_add, s1_snd, hd2]
            push_cast; ring
        · ext
          · simp only [Prod.fst_add, s2_fst, hd1]
            push_cast; ring
          · simp only [Prod.snd_add, s2_snd, hd2]
            push_cast; ring
        · ext
          · simp only [Prod.fst_add, s3_fst, hd1]
            push_cast; ring
          · simp only [Prod.snd_add, s3_snd, hd2]
            push_cast; ring
    · obtain ⟨hA, hB, hC⟩ := omegaTriple_succ_even heven
      have hko : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hkpos : 0 < k := by rcases hko with ⟨m, rfl⟩; omega
      obtain ⟨ihA, ihB, ihC⟩ := ih.1 hko
      have hd1 : torusDiamSeq k = 2 * torusDiamSeq (k - 1) + 1 := by
        rcases k with _ | m
        · omega
        · simpa using torusDiamSeq_succ_odd hko
      have hd2 : torusDiamSeq (k + 1) = 2 * torusDiamSeq k := torusDiamSeq_succ_even heven
      have hz (x y : ℕ) :=
        dilationHom_natCast (n := k + 1) (k := 1) (Nat.succ_pos k) x y
      simp only [Nat.add_sub_cancel]
      rw [hA, hB, hC, ihA, ihB, ihC]
      simp only [hz]
      refine ⟨?_, ?_, ?_⟩
      · ext
        · simp only [Prod.fst_add, s1_fst, hd1]
          push_cast; ring
        · simp only [Prod.snd_add, s1_snd, hd2]
          push_cast; ring
      · ext
        · simp only [Prod.fst_add, s2_fst, hd1]
          push_cast; ring
        · simp only [Prod.snd_add, s2_snd, hd2]
          push_cast; ring
      · ext
        · simp only [Prod.fst_add, s3_fst, hd1]
          push_cast; ring
        · simp only [Prod.snd_add, s3_snd, hd2]
          push_cast; ring

lemma omegaA_odd {n : ℕ} (hodd : Odd n) :
    omegaA n = (((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)),
      ((torusDiamSeq n : ℕ) : ZMod (2 ^ n))) :=
  ((omega_coords_both n).1 hodd).1

lemma omegaB_odd {n : ℕ} (hodd : Odd n) :
    omegaB n = (((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)),
      ((torusDiamSeq n + 1 : ℕ) : ZMod (2 ^ n))) :=
  ((omega_coords_both n).1 hodd).2.1

lemma omegaC_odd {n : ℕ} (hodd : Odd n) :
    omegaC n = (((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)),
      ((torusDiamSeq n : ℕ) : ZMod (2 ^ n))) :=
  ((omega_coords_both n).1 hodd).2.2

lemma omegaA_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    omegaA n = (((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)),
      ((torusDiamSeq n + 1 : ℕ) : ZMod (2 ^ n))) :=
  ((omega_coords_both n).2 hn heven).1

lemma omegaB_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    omegaB n = (((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)),
      ((torusDiamSeq n : ℕ) : ZMod (2 ^ n))) :=
  ((omega_coords_both n).2 hn heven).2.1

lemma omegaC_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    omegaC n = (((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)),
      ((torusDiamSeq n + 1 : ℕ) : ZMod (2 ^ n))) :=
  ((omega_coords_both n).2 hn heven).2.2

/-- At level $n = 0$, $\Omega_0 = \{(0, 0)\}$. -/
theorem omegaSet_zero : omegaSet 0 = {(0, 0)} := by
  ext v; simp [omegaSet, Prod.mk_zero_zero]

/-- At level $n = 1$, $A_1 = (1, 1)$. -/
theorem omegaA_one : omegaA 1 = (1, 1) := by
  rw [(omegaTriple_succ_odd (by decide : Odd (0 + 1))).1]
  ext <;> simp

/-- At level $n = 1$, $B_1 = (1, 0)$. -/
theorem omegaB_one : omegaB 1 = (1, 0) := by
  rw [(omegaTriple_succ_odd (by decide : Odd (0 + 1))).2.1]
  ext <;> simp

/-- At level $n = 1$, $C_1 = (0, 1)$. -/
theorem omegaC_one : omegaC 1 = (0, 1) := by
  rw [(omegaTriple_succ_odd (by decide : Odd (0 + 1))).2.2]
  ext <;> simp

/-- At level $n = 1$, $\Omega_1 = \{(1, 1), (1, 0), (0, 1)\}$. -/
theorem omegaSet_one : omegaSet 1 = {(1, 1), (1, 0), (0, 1)} := by
  rw [omegaSet, omegaA_one, omegaB_one, omegaC_one]

/-- $\Omega_{n,2} = 2 \cdot \Omega_{n-1,1}$ for $n \ge 2$. -/
theorem omegaSet2_eq_dilation_omegaSet1 {n : ℕ} (hn : 2 ≤ n) :
    omegaSet2 n hn = dilationHom n 1 (by omega) '' omegaSet1 (n - 1) (by omega) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  ext v
  simp only [omegaSet2, omegaSet1, Set.mem_image]
  have hcomp : ∀ u : Vertex m,
      dilationHom (m + 2) 1 (by omega) (dilationHom (m + 1) 1 (by omega) u) =
        dilationHom (m + 2) 2 hn u := by
    intro u
    ext
    · rw [dilationHom_fst, ZMod.cast_eq_val, dilationHom_fst_val]
      simp only [dilationHom_fst, ZMod.cast_eq_val]
      push_cast; ring
    · rw [dilationHom_snd, ZMod.cast_eq_val, dilationHom_snd_val]
      simp only [dilationHom_snd, ZMod.cast_eq_val]
      push_cast; ring
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨dilationHom (m + 1) 1 (by omega) u, ⟨u, hu, rfl⟩, hcomp u⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (hcomp u).symm⟩

/-- $\Omega_n$ forms a $3$-cycle (triangle) in $\mathcal{T}_n$ for every $n \ge 1$. -/
theorem omega_isThreeCycle {n : ℕ} (hn : 1 ≤ n) :
    (torusGraph n).Adj (omegaA n) (omegaB n) ∧
    (torusGraph n).Adj (omegaB n) (omegaC n) ∧
    (torusGraph n).Adj (omegaC n) (omegaA n) := by
  have h10 : (1 : ZMod (2 ^ n)) ≠ 0 := by
    have : Fact (1 < 2 ^ n) := ⟨Nat.one_lt_two_pow (by omega)⟩
    exact one_ne_zero
  rcases Nat.even_or_odd n with heven | hodd
  · have hA := omegaA_even (by omega) heven
    have hB := omegaB_even (by omega) heven
    have hC := omegaC_even (by omega) heven
    refine ⟨?_, ?_, ?_⟩
    · rw [torusGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        have hsnd : ((torusDiamSeq n + 1 : ℕ) : ZMod (2 ^ n)) =
            ((torusDiamSeq n : ℕ) : ZMod (2 ^ n)) := by
          simpa [hA, hB] using congrArg Prod.snd h
        rw [Nat.cast_add, Nat.cast_one] at hsnd
        exact h10 (by linear_combination hsnd)
      · simp [hA, hB, mem_arrowheadGen]
    · rw [torusGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        have hfst : ((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)) =
            ((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)) := by
          simpa [hB, hC] using congrArg Prod.fst h
        rw [Nat.cast_add, Nat.cast_one] at hfst
        exact h10 (by linear_combination -hfst)
      · simp [hB, hC, mem_arrowheadGen]
    · rw [torusGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        have hfst : ((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)) =
            ((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)) := by
          simpa [hC, hA] using congrArg Prod.fst h
        rw [Nat.cast_add, Nat.cast_one] at hfst
        exact h10 (by linear_combination hfst)
      · simp [hC, hA, mem_arrowheadGen]
  · have hA := omegaA_odd hodd
    have hB := omegaB_odd hodd
    have hC := omegaC_odd hodd
    refine ⟨?_, ?_, ?_⟩
    · rw [torusGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        have hsnd : ((torusDiamSeq n : ℕ) : ZMod (2 ^ n)) =
            ((torusDiamSeq n + 1 : ℕ) : ZMod (2 ^ n)) := by
          simpa [hA, hB] using congrArg Prod.snd h
        rw [Nat.cast_add, Nat.cast_one] at hsnd
        exact h10 (by linear_combination -hsnd)
      · simp [hA, hB, mem_arrowheadGen]
    · rw [torusGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        have hfst : ((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)) =
            ((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)) := by
          simpa [hB, hC] using congrArg Prod.fst h
        rw [Nat.cast_add, Nat.cast_one] at hfst
        exact h10 (by linear_combination hfst)
      · simp [hB, hC, mem_arrowheadGen]
    · rw [torusGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        have hfst : ((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)) =
            ((torusDiamSeq (n - 1) + 1 : ℕ) : ZMod (2 ^ n)) := by
          simpa [hC, hA] using congrArg Prod.fst h
        rw [Nat.cast_add, Nat.cast_one] at hfst
        exact h10 (by linear_combination -hfst)
      · simp [hC, hA, mem_arrowheadGen]

/-- Helper identity in $\mathbb{Z}_{2^n}$: $D_{n-1} + D_n + 1 = 0$ for $n > 0$. -/
private lemma diam_sum_add_one_zmod {n : ℕ} (hn : 0 < n) :
    ((torusDiamSeq (n - 1) : ℕ) : ZMod (2 ^ n)) +
      ((torusDiamSeq n : ℕ) : ZMod (2 ^ n)) + 1 = 0 := by
  have hrel := torusDiamSeq_add_pred hn
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hnat : torusDiamSeq (n - 1) + torusDiamSeq n + 1 = 2 ^ n := by omega
  have hcast : ((torusDiamSeq (n - 1) + torusDiamSeq n + 1 : ℕ) : ZMod (2 ^ n)) = 0 := by
    rw [hnat, ZMod.natCast_self]
  simpa [Nat.cast_add] using hcast

/-- For $n$ odd, the antipodal vertex $A_n \in \Omega_n$ has coordinates $(D_{n-1} + 1, D_n)$ in
$G_n$. -/
theorem omegaA_eq_odd {n : ℕ} (hodd : Odd n) :
    omegaA n = ((((torusGraph (n - 1)).diam + 1 : ℕ) : ZMod (2 ^ n)),
      ((torusGraph n).diam : ZMod (2 ^ n))) := by
  rw [omegaA_odd hodd, diam_torusGraph_eq_seq, diam_torusGraph_eq_seq]

/-- For $n$ odd, the antipodal vertex $B_n \in \Omega_n$ has coordinates $(D_{n-1} + 1, D_n + 1)$
in $G_n$. -/
theorem omegaB_eq_odd {n : ℕ} (hodd : Odd n) :
    omegaB n = ((((torusGraph (n - 1)).diam + 1 : ℕ) : ZMod (2 ^ n)),
      (((torusGraph n).diam + 1 : ℕ) : ZMod (2 ^ n))) := by
  rw [omegaB_odd hodd, diam_torusGraph_eq_seq, diam_torusGraph_eq_seq]

/-- For $n$ odd, the antipodal vertex $C_n \in \Omega_n$ has coordinates $(D_{n-1}, D_n)$ in
$G_n$. -/
theorem omegaC_eq_odd {n : ℕ} (hodd : Odd n) :
    omegaC n = (((torusGraph (n - 1)).diam : ZMod (2 ^ n)),
      ((torusGraph n).diam : ZMod (2 ^ n))) := by
  rw [omegaC_odd hodd, diam_torusGraph_eq_seq, diam_torusGraph_eq_seq]

/-- For $n > 0$ even, the antipodal vertex $A_n \in \Omega_n$ has coordinates $(D_{n-1}, D_n + 1)$
in $G_n$. -/
theorem omegaA_eq_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    omegaA n = (((torusGraph (n - 1)).diam : ZMod (2 ^ n)),
      (((torusGraph n).diam + 1 : ℕ) : ZMod (2 ^ n))) := by
  rw [omegaA_even hn heven, diam_torusGraph_eq_seq, diam_torusGraph_eq_seq]

/-- For $n > 0$ even, the antipodal vertex $B_n \in \Omega_n$ has coordinates $(D_{n-1}, D_n)$ in
$G_n$. -/
theorem omegaB_eq_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    omegaB n = (((torusGraph (n - 1)).diam : ZMod (2 ^ n)),
      ((torusGraph n).diam : ZMod (2 ^ n))) := by
  rw [omegaB_even hn heven, diam_torusGraph_eq_seq, diam_torusGraph_eq_seq]

/-- For $n > 0$ even, the antipodal vertex $C_n \in \Omega_n$ has coordinates
$(D_{n-1} + 1, D_n + 1)$ in $G_n$. -/
theorem omegaC_eq_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    omegaC n = ((((torusGraph (n - 1)).diam + 1 : ℕ) : ZMod (2 ^ n)),
      (((torusGraph n).diam + 1 : ℕ) : ZMod (2 ^ n))) := by
  rw [omegaC_even hn heven, diam_torusGraph_eq_seq, diam_torusGraph_eq_seq]

/-- For $n$ odd, the inverse antipodal vertex $\overline{B}_n \in \overline{\Omega}_n$ has
coordinates $(D_n, D_{n-1})$ in $G_n$. -/
theorem omegaBarB_eq_odd {n : ℕ} (hodd : Odd n) :
    omegaBarB n = (((torusGraph n).diam : ZMod (2 ^ n)),
      ((torusGraph (n - 1)).diam : ZMod (2 ^ n))) := by
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have hsumZ := diam_sum_add_one_zmod hn
  rw [omegaBarB_def, omegaB_odd hodd, diam_torusGraph_eq_seq, diam_torusGraph_eq_seq]
  ext
  · simp only [Prod.fst_neg, Nat.cast_add, Nat.cast_one]
    linear_combination -hsumZ
  · simp only [Prod.snd_neg, Nat.cast_add, Nat.cast_one]
    linear_combination -hsumZ

/-- For $n > 0$ even, the inverse antipodal vertex $\overline{C}_n \in \overline{\Omega}_n$ has
coordinates $(D_n, D_{n-1})$ in $G_n$. -/
theorem omegaBarC_eq_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    omegaBarC n = (((torusGraph n).diam : ZMod (2 ^ n)),
      ((torusGraph (n - 1)).diam : ZMod (2 ^ n))) := by
  have hsumZ := diam_sum_add_one_zmod hn
  rw [omegaBarC_def, omegaC_even hn heven, diam_torusGraph_eq_seq, diam_torusGraph_eq_seq]
  ext
  · simp only [Prod.fst_neg, Nat.cast_add, Nat.cast_one]
    linear_combination -hsumZ
  · simp only [Prod.snd_neg, Nat.cast_add, Nat.cast_one]
    linear_combination -hsumZ

/-- For every $n \in \mathbb{N}$, $\overline{A}_n = (y_{A_n}, x_{A_n})$. -/
theorem omegaBarA_eq_swap (n : ℕ) : omegaBarA n = (omegaA n).swap := by
  rcases n with _ | k
  · ext <;> simp [omegaBarA_def]
  · have hsumZ := diam_sum_add_one_zmod (n := k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hsumZ
    rcases Nat.even_or_odd (k + 1) with heven | hodd
    · rw [omegaBarA_def, omegaA_even (n := k + 1) (Nat.succ_pos k) heven]
      ext
      · simp only [Nat.add_sub_cancel, Prod.fst_neg, Prod.fst_swap, Nat.cast_add, Nat.cast_one]
        linear_combination -hsumZ
      · simp only [Nat.add_sub_cancel, Prod.snd_neg, Prod.snd_swap, Nat.cast_add, Nat.cast_one]
        linear_combination -hsumZ
    · rw [omegaBarA_def, omegaA_odd hodd]
      ext
      · simp only [Nat.add_sub_cancel, Prod.fst_neg, Prod.fst_swap, Nat.cast_add, Nat.cast_one]
        linear_combination -hsumZ
      · simp only [Nat.add_sub_cancel, Prod.snd_neg, Prod.snd_swap, Nat.cast_add, Nat.cast_one]
        linear_combination -hsumZ

/-- For every $n \in \mathbb{N}$, $\overline{B}_n = (y_{C_n}, x_{C_n})$. -/
theorem omegaBarB_eq_swap (n : ℕ) : omegaBarB n = (omegaC n).swap := by
  rcases n with _ | k
  · ext <;> simp [omegaBarB_def]
  · have hsumZ := diam_sum_add_one_zmod (n := k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hsumZ
    rcases Nat.even_or_odd (k + 1) with heven | hodd
    · rw [omegaBarB_def, omegaB_even (n := k + 1) (Nat.succ_pos k) heven,
        omegaC_even (n := k + 1) (Nat.succ_pos k) heven]
      ext
      · simp only [Nat.add_sub_cancel, Prod.fst_neg, Prod.fst_swap, Nat.cast_add, Nat.cast_one]
        linear_combination -hsumZ
      · simp only [Nat.add_sub_cancel, Prod.snd_neg, Prod.snd_swap, Nat.cast_add, Nat.cast_one]
        linear_combination -hsumZ
    · rw [omegaBarB_def, omegaB_odd hodd, omegaC_odd hodd]
      ext
      · simp only [Nat.add_sub_cancel, Prod.fst_neg, Prod.fst_swap, Nat.cast_add, Nat.cast_one]
        linear_combination -hsumZ
      · simp only [Nat.add_sub_cancel, Prod.snd_neg, Prod.snd_swap, Nat.cast_add, Nat.cast_one]
        linear_combination -hsumZ

/-- For every $n \in \mathbb{N}$, $\overline{C}_n = (y_{B_n}, x_{B_n})$. -/
theorem omegaBarC_eq_swap (n : ℕ) : omegaBarC n = (omegaB n).swap := by
  have h := congrArg (fun v : Vertex n ↦ (-v).swap) (omegaBarB_eq_swap n)
  simpa [omegaBarB_def, omegaBarC_def] using h.symm

/-- The symmetric set $\overline{\Omega}_n$ equals the coordinate-swap image of $\Omega_n$. -/
theorem omegaBarSet_eq_swap_image (n : ℕ) :
    omegaBarSet n = Prod.swap '' omegaSet n := by
  ext v
  simp only [omegaBarSet, omegaSet, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
    omegaBarA_eq_swap, omegaBarB_eq_swap, omegaBarC_eq_swap]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨omegaA n, Or.inl rfl, rfl⟩
    · exact ⟨omegaC n, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨omegaB n, Or.inr (Or.inl rfl), rfl⟩
  · rintro ⟨u, rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

/-- $\overline{\Omega}_n$ equals the negation image of $\Omega_n$. -/
theorem omegaBarSet_eq_neg_image (n : ℕ) :
    omegaBarSet n = Neg.neg '' omegaSet n := by
  ext v
  simp only [omegaBarSet, omegaSet, omegaBarA, omegaBarB, omegaBarC,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨omegaA n, Or.inl rfl, rfl⟩
    · exact ⟨omegaB n, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨omegaC n, Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨u, rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-! ### Coordinate ordering, base symmetry, and cardinalities -/

/-- For $n \ge 2$, every vertex $u \in \Omega_n$ satisfies $u.1.\mathrm{val} < u.2.\mathrm{val}$. -/
theorem omegaSet_fst_lt_snd {n : ℕ} (hn : 2 ≤ n) {u : Vertex n} (hu : u ∈ omegaSet n) :
    u.1.val < u.2.val := by
  have hN4 : 4 ≤ 2 ^ n := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  have hrel := torusDiamSeq_add_pred (n := n) (by omega)
  rw [mem_omegaSet_iff] at hu
  rcases Nat.even_or_odd n with heven | hodd
  · have h3 := three_mul_torusDiamSeq_even heven
    rw [omegaA_even (by omega) heven, omegaB_even (by omega) heven,
      omegaC_even (by omega) heven] at hu
    have hlt1 : torusDiamSeq (n - 1) < 2 ^ n := by omega
    have hlt2 : torusDiamSeq (n - 1) + 1 < 2 ^ n := by omega
    have hlt3 : torusDiamSeq n < 2 ^ n := by omega
    have hlt4 : torusDiamSeq n + 1 < 2 ^ n := by omega
    rcases hu with rfl | rfl | rfl
    · rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt4]; omega
    · rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt3]; omega
    · rw [ZMod.val_natCast_of_lt hlt2, ZMod.val_natCast_of_lt hlt4]; omega
  · have h3 := three_mul_torusDiamSeq_odd hodd
    have hN8 : 8 ≤ 2 ^ n := by
      have hn3 : 3 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
      have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn3
      simpa using this
    rw [omegaA_odd hodd, omegaB_odd hodd, omegaC_odd hodd] at hu
    have hlt1 : torusDiamSeq (n - 1) < 2 ^ n := by omega
    have hlt2 : torusDiamSeq (n - 1) + 1 < 2 ^ n := by omega
    have hlt3 : torusDiamSeq n < 2 ^ n := by omega
    have hlt4 : torusDiamSeq n + 1 < 2 ^ n := by omega
    rcases hu with rfl | rfl | rfl
    · rw [ZMod.val_natCast_of_lt hlt2, ZMod.val_natCast_of_lt hlt3]; omega
    · rw [ZMod.val_natCast_of_lt hlt2, ZMod.val_natCast_of_lt hlt4]; omega
    · rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt3]; omega

/-- For $n = 1$, $\Omega_1 = \overline{\Omega}_1$. -/
theorem omegaBarSet_one_eq : omegaBarSet 1 = omegaSet 1 := by
  rw [omegaBarSet_eq_swap_image, omegaSet_one]
  ext v
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨(1, 1), Or.inl rfl, rfl⟩
    · exact ⟨(0, 1), Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨(1, 0), Or.inr (Or.inl rfl), rfl⟩

/-- For every $n \ge 1$, $|\Omega_n| = 3$. -/
theorem ncard_omegaSet {n : ℕ} (hn : 1 ≤ n) : (omegaSet n).ncard = 3 := by
  obtain ⟨hAB, hBC, hCA⟩ := omega_isThreeCycle hn
  have h1 : omegaA n ∉ ({omegaB n, omegaC n} : Set (Vertex n)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hAB.ne, hCA.ne.symm⟩
  have h2 : omegaB n ∉ ({omegaC n} : Set (Vertex n)) := by
    simp only [Set.mem_singleton_iff]; exact hBC.ne
  rw [omegaSet, Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2, Set.ncard_singleton]

/-- For every $n \ge 1$, $|\overline{\Omega}_n| = 3$. -/
theorem ncard_omegaBarSet {n : ℕ} (hn : 1 ≤ n) : (omegaBarSet n).ncard = 3 := by
  rw [omegaBarSet_eq_neg_image, Set.ncard_image_of_injective _ neg_injective, ncard_omegaSet hn]

/-- For every $n \ge 2$, $\Omega_n$ and $\overline{\Omega}_n$ are disjoint. -/
theorem disjoint_omegaSet_omegaBarSet {n : ℕ} (hn : 2 ≤ n) :
    Disjoint (omegaSet n) (omegaBarSet n) := by
  rw [Set.disjoint_left]
  intro v hv hvbar
  have h1 := omegaSet_fst_lt_snd hn hv
  rw [omegaBarSet_eq_swap_image] at hvbar
  rcases hvbar with ⟨u, hu, rfl⟩
  have h2 := omegaSet_fst_lt_snd hn hu
  simp only [Prod.fst_swap, Prod.snd_swap] at h1
  omega

/-- For every $n \ge 2$, $|\Omega_n \cup \overline{\Omega}_n| = 6$. -/
theorem ncard_omegaSet_union_omegaBarSet {n : ℕ} (hn : 2 ≤ n) :
    (omegaSet n ∪ omegaBarSet n).ncard = 6 := by
  rw [Set.ncard_union_eq (disjoint_omegaSet_omegaBarSet hn), ncard_omegaSet (by omega),
    ncard_omegaBarSet (by omega)]

end Papers.arxiv_2205_00489
