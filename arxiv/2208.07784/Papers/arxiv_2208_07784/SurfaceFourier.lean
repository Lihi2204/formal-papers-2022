module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Restriction estimates for the
   flat disks over finite fields", arXiv:2208.07784, https://arxiv.org/abs/2208.07784, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126714. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07784.Defs

import PaperLib.Analysis.FiniteFieldRestriction.VarietyRestriction
import Mathlib.Tactic.Positivity

/-!
# Surface Fourier Transform on the Flat Disk (`arXiv:2208.07784`)

Computation of the inverse Fourier transform $(d\sigma)^\vee$ of the flat-disk surface measure
across the six-region partition $\Omega_0, \dots, \Omega_5 \subset F^{2d}$, optimal off-origin
Fourier decay, Stein--Tomas exponent comparison, and explicit finite-field witnesses.

## Main declarations

- Partition: `omegaPiece`, `omega0`–`omega5`, `omegaPiece_pairwise_disjoint`, `omegaPiece_cover`,
  `sum_indicatorC_omegaPiece_eq_one`.
- Surface Fourier formulas: `flatDiskExt_one_factorized`, `flatDisk_surfaceFourier_omega0`–`omega5`,
  `flatDisk_surfaceFourier_omega4_odd`, `norm_flatDisk_surfaceFourier_omega2`,
  `norm_flatDisk_surfaceFourier_omega4`, `norm_flatDisk_surfaceFourier_omega5`.
- Decay & comparison: `norm_flatDisk_surfaceFourier_ne_zero_le`,
  `exists_norm_flatDisk_surfaceFourier_eq`, `flatDisk_stein_tomas_exponent`.
- Witnesses & erratum counterexample: `F27`, `stdGaussSum_zmod3_eq`, `stdGaussSum_F27_eq`,
  `erratum_promain_omega4_even_dim_counterexample`, `flatDisk_surfaceFourier_eval_zmod3`.

## Source correspondence

Formalizes `arXiv:2208.07784v1` (`main.tex`): Sec. 3 (`main.tex:366-439`, partition
$\Omega_0, \dots, \Omega_5$ and `Proposition \ref{Promain}` / `\ref{ProF}`); Sec. 1
(`main.tex:160-163`, off-origin Fourier decay and suboptimal Stein--Tomas comparison).

## Formalization Notes

`Proposition \ref{Promain}` / `\ref{ProF}` (`main.tex:379-387, 422-425`) states an $\Omega_4$
sign/branch formula with $\eta(-1)^{(d-1)/2}$ across all $d$, which fails in even dimensions $d$
when $q \equiv 3 \pmod{4}$ because $\mathcal{G}(\eta, \chi_F)^{d-1}$ depends on the extension
degree $[F:\mathbb{F}_p]$: `erratum_promain_omega4_even_dim_counterexample` compares $\mathbb{F}_3$
and $\mathbb{F}_{27}$ at $d = 2$. Verified repairs are `flatDisk_surfaceFourier_omega4` (all
$d \ge 1$), `flatDisk_surfaceFourier_omega4_odd` (odd $d$), and
`norm_flatDisk_surfaceFourier_omega4` (exact modulus for all $d \ge 1$); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_07784

open FiniteFieldRestriction
open scoped BigOperators ENNReal NNReal

/-! ### 1. Six-Region Partition $\Omega_0, \dots, \Omega_5 \subset F^{2d}$ -/

section Partition

/-- Six-piece partition $\Omega_0, \dots, \Omega_5 \subset F^{2d}$ for $d \ge 1$. -/
def omegaPiece (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (d : ℕ) (hd : 1 ≤ d) :
    Fin 6 → Finset (Fin (2 * d) → F)
  | 0 => {0}
  | 1 => Finset.univ.filter fun m ↦ m ⟨d - 1, by omega⟩ = 0 ∧ m ⟨2 * d - 1, by omega⟩ = 0 ∧ m ≠ 0
  | 2 => Finset.univ.filter fun m ↦ m ⟨d - 1, by omega⟩ = 0 ∧ m ⟨2 * d - 1, by omega⟩ ≠ 0
  | 3 => Finset.univ.filter fun m ↦ m ⟨d - 1, by omega⟩ ≠ 0 ∧ m ⟨2 * d - 1, by omega⟩ = 0 ∧
      ∃ i : Fin (d - 1), m ⟨d + i.1, by omega⟩ ≠ 0
  | 4 => Finset.univ.filter fun m ↦ m ⟨d - 1, by omega⟩ ≠ 0 ∧ m ⟨2 * d - 1, by omega⟩ = 0 ∧
      ∀ i : Fin (d - 1), m ⟨d + i.1, by omega⟩ = 0
  | 5 => Finset.univ.filter fun m ↦ m ⟨d - 1, by omega⟩ ≠ 0 ∧ m ⟨2 * d - 1, by omega⟩ ≠ 0

/-- Origin piece $\Omega_0 = \{\mathbf{0}\} \subset F^{2d}$. -/
def omega0 (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (d : ℕ) (hd : 1 ≤ d) :
    Finset (Fin (2 * d) → F) := omegaPiece F d hd 0

/-- Vanishing-axis off-origin piece $\Omega_1 = \{m : m_d = 0 = m_{2d}, m \ne \mathbf{0}\}$. -/
def omega1 (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (d : ℕ) (hd : 1 ≤ d) :
    Finset (Fin (2 * d) → F) := omegaPiece F d hd 1

/-- Piece $\Omega_2 = \{m : m_d = 0, m_{2d} \ne 0\}$. -/
def omega2 (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (d : ℕ) (hd : 1 ≤ d) :
    Finset (Fin (2 * d) → F) := omegaPiece F d hd 2

/-- Piece $\Omega_3 = \{m : m_d \ne 0, m_{2d} = 0, (m_{d+1}, \dots, m_{2d-1}) \ne \mathbf{0}\}$. -/
def omega3 (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (d : ℕ) (hd : 1 ≤ d) :
    Finset (Fin (2 * d) → F) := omegaPiece F d hd 3

/-- Piece $\Omega_4 = \{m : m_d \ne 0, m_{2d} = 0, (m_{d+1}, \dots, m_{2d-1}) = \mathbf{0}\}$. -/
def omega4 (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (d : ℕ) (hd : 1 ≤ d) :
    Finset (Fin (2 * d) → F) := omegaPiece F d hd 4

/-- Piece $\Omega_5 = \{m : m_d \ne 0, m_{2d} \ne 0\}$. -/
def omega5 (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (d : ℕ) (hd : 1 ≤ d) :
    Finset (Fin (2 * d) → F) := omegaPiece F d hd 5

@[simp] theorem omegaPiece_zero (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    (d : ℕ) (hd : 1 ≤ d) : omegaPiece F d hd 0 = omega0 F d hd := by rfl

@[simp] theorem omegaPiece_one (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    (d : ℕ) (hd : 1 ≤ d) : omegaPiece F d hd 1 = omega1 F d hd := by rfl

@[simp] theorem omegaPiece_two (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    (d : ℕ) (hd : 1 ≤ d) : omegaPiece F d hd 2 = omega2 F d hd := by rfl

@[simp] theorem omegaPiece_three (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    (d : ℕ) (hd : 1 ≤ d) : omegaPiece F d hd 3 = omega3 F d hd := by rfl

@[simp] theorem omegaPiece_four (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    (d : ℕ) (hd : 1 ≤ d) : omegaPiece F d hd 4 = omega4 F d hd := by rfl

@[simp] theorem omegaPiece_five (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    (d : ℕ) (hd : 1 ≤ d) : omegaPiece F d hd 5 = omega5 F d hd := by rfl

@[simp] theorem mem_omega0_iff {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) : m ∈ omega0 F d hd ↔ m = 0 := by
  simp [omega0, omegaPiece]

@[simp] theorem mem_omega1_iff {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    m ∈ omega1 F d hd ↔ m ⟨d - 1, by omega⟩ = 0 ∧ m ⟨2 * d - 1, by omega⟩ = 0 ∧ m ≠ 0 := by
  simp [omega1, omegaPiece]

@[simp] theorem mem_omega2_iff {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    m ∈ omega2 F d hd ↔ m ⟨d - 1, by omega⟩ = 0 ∧ m ⟨2 * d - 1, by omega⟩ ≠ 0 := by
  simp [omega2, omegaPiece]

@[simp] theorem mem_omega3_iff {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    m ∈ omega3 F d hd ↔
      m ⟨d - 1, by omega⟩ ≠ 0 ∧ m ⟨2 * d - 1, by omega⟩ = 0 ∧
        ∃ i : Fin (d - 1), m ⟨d + i.1, by omega⟩ ≠ 0 := by
  simp [omega3, omegaPiece]

@[simp] theorem mem_omega4_iff {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    m ∈ omega4 F d hd ↔
      m ⟨d - 1, by omega⟩ ≠ 0 ∧ m ⟨2 * d - 1, by omega⟩ = 0 ∧
        ∀ i : Fin (d - 1), m ⟨d + i.1, by omega⟩ = 0 := by
  simp [omega4, omegaPiece]

@[simp] theorem mem_omega5_iff {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    m ∈ omega5 F d hd ↔ m ⟨d - 1, by omega⟩ ≠ 0 ∧ m ⟨2 * d - 1, by omega⟩ ≠ 0 := by
  simp [omega5, omegaPiece]

private def whichOmegaPiece {F : Type*} [DecidableEq F] [Zero F] {d : ℕ} (hd : 1 ≤ d)
    (m : Fin (2 * d) → F) : Fin 6 :=
  if m = 0 then 0
  else if m ⟨d - 1, by omega⟩ = 0 then if m ⟨2 * d - 1, by omega⟩ = 0 then 1 else 2
  else if m ⟨2 * d - 1, by omega⟩ = 0 then
    if ∀ i : Fin (d - 1), m ⟨d + i.1, by omega⟩ = 0 then 4 else 3
  else 5

private lemma whichOmegaPiece_eq_of_mem {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d : ℕ} (hd : 1 ≤ d) {m : Fin (2 * d) → F} {i : Fin 6}
    (hm : m ∈ omegaPiece F d hd i) : whichOmegaPiece hd m = i := by
  fin_cases i <;> dsimp at hm
  · change m ∈ omega0 F d hd at hm; rw [mem_omega0_iff] at hm; simp [whichOmegaPiece, hm]
  · change m ∈ omega1 F d hd at hm; rw [mem_omega1_iff] at hm
    simp [whichOmegaPiece, hm.1, hm.2.1, hm.2.2]
  · change m ∈ omega2 F d hd at hm; rw [mem_omega2_iff] at hm
    have hm0 : m ≠ 0 := fun h ↦ hm.2 (by simp [h])
    simp [whichOmegaPiece, hm0, hm.1, hm.2]
  · change m ∈ omega3 F d hd at hm; rw [mem_omega3_iff] at hm
    have hm0 : m ≠ 0 := fun h ↦ hm.1 (by simp [h])
    obtain ⟨k, hk⟩ := hm.2.2
    have hnot : ¬∀ i : Fin (d - 1), m ⟨d + i.1, by omega⟩ = 0 := fun h ↦ hk (h k)
    simp [whichOmegaPiece, hm0, hm.1, hm.2.1, hnot]
  · change m ∈ omega4 F d hd at hm; rw [mem_omega4_iff] at hm
    have hm0 : m ≠ 0 := fun h ↦ hm.1 (by simp [h])
    simp [whichOmegaPiece, hm0, hm.1, hm.2.1, hm.2.2]
  · change m ∈ omega5 F d hd at hm; rw [mem_omega5_iff] at hm
    have hm0 : m ≠ 0 := fun h ↦ hm.1 (by simp [h])
    simp [whichOmegaPiece, hm0, hm.1, hm.2]

/-- The six regions $\Omega_0, \dots, \Omega_5$ are pairwise disjoint. -/
theorem omegaPiece_pairwise_disjoint (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    (d : ℕ) (hd : 1 ≤ d) :
    Pairwise fun i j : Fin 6 ↦ Disjoint (omegaPiece F d hd i) (omegaPiece F d hd j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro m hi hj
  exact hij ((whichOmegaPiece_eq_of_mem hd hi).symm.trans (whichOmegaPiece_eq_of_mem hd hj))

/-- The six regions $\Omega_0, \dots, \Omega_5$ cover $F^{2d}$. -/
theorem omegaPiece_cover (F : Type*) [Fintype F] [DecidableEq F] [Zero F]
    (d : ℕ) (hd : 1 ≤ d) :
    (Finset.univ : Finset (Fin (2 * d) → F)) = Finset.univ.biUnion (omegaPiece F d hd) := by
  ext m
  simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
  by_cases hmd : m ⟨d - 1, by omega⟩ = 0
  · by_cases hm2d : m ⟨2 * d - 1, by omega⟩ = 0
    · by_cases hm0 : m = 0
      · exact ⟨0, by simp [hm0]⟩
      · exact ⟨1, by simp [hmd, hm2d, hm0]⟩
    · exact ⟨2, by simp [hmd, hm2d]⟩
  · by_cases hm2d : m ⟨2 * d - 1, by omega⟩ = 0
    · by_cases hβ : ∃ i : Fin (d - 1), m ⟨d + i.1, by omega⟩ ≠ 0
      · exact ⟨3, by simp [hmd, hm2d, hβ]⟩
      · push Not at hβ
        exact ⟨4, by simp [hmd, hm2d, hβ]⟩
    · exact ⟨5, by simp [hmd, hm2d]⟩

/-- Sum of complex indicator functions across the partition equals $1$ everywhere on $F^{2d}$. -/
theorem sum_indicatorC_omegaPiece_eq_one {F : Type*} [Fintype F] [DecidableEq F] [Zero F]
    {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    ∑ j : Fin 6, indicatorC (omegaPiece F d hd j) m = 1 := by
  have hmem : m ∈ Finset.univ.biUnion (omegaPiece F d hd) := by
    rw [← omegaPiece_cover F d hd]; exact Finset.mem_univ m
  obtain ⟨j₀, -, hj₀⟩ := Finset.mem_biUnion.mp hmem
  rw [Finset.sum_eq_single j₀]
  · exact indicatorC_of_mem hj₀
  · intro j _ hjj₀
    exact indicatorC_of_notMem
      (Finset.disjoint_left.mp (omegaPiece_pairwise_disjoint F d hd hjj₀.symm) hj₀)
  · intro h; exact absurd (Finset.mem_univ j₀) h

end Partition

/-! ### 2. Surface Fourier Transform and Off-Origin Decay -/

section SurfaceFourier

private lemma addChar_map_sum_eq_prod {A ι : Type*} [AddCommMonoid A]
    (e : AddChar A ℂ) (s : Finset ι) (f : ι → A) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, Finset.prod_insert hat, e.map_add_eq_mul, ih]

/-- Fubini factorization of $(d\sigma)^\vee(m)$ on `flatDisk F d` for $d \ge 1$. -/
theorem flatDiskExt_one_factorized {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) (m : Fin (2 * d) → F) :
    flatDiskExt e d 1 m =
      (Fintype.card F : ℂ) ^ (2 - 2 * (d : ℤ)) *
        ∑ x₂ : Fin (d - 1) → F,
          e (dotProd (flatDiskCoordEquiv F hd m).2.1 x₂) *
            ∏ i : Fin (d - 1), ∑ t : F,
              e ((flatDiskCoordEquiv F hd m).1.2 * t ^ 2 +
                ((flatDiskCoordEquiv F hd m).1.1 i +
                  (flatDiskCoordEquiv F hd m).2.2 * x₂ i) * t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [flatDiskExt_eq_sum_lift]
  have hdot : ∀ x₁ x₂ : Fin k → F,
      dotProd m (flatDiskLift x₁ x₂) =
        dotProd (flatDiskCoordEquiv F hd m).2.1 x₂ +
          ∑ i : Fin k, ((flatDiskCoordEquiv F hd m).1.2 * x₁ i ^ 2 +
            ((flatDiskCoordEquiv F hd m).1.1 i +
              (flatDiskCoordEquiv F hd m).2.2 * x₂ i) * x₁ i) := fun x₁ x₂ ↦ by
    rw [dotProd_flatDiskCoordEquiv hd m (flatDiskLift x₁ x₂),
      flatDiskCoordEquiv_flatDiskLift hd x₁ x₂]
    dsimp only
    simp_rw [dotProd_def]
    rw [Finset.mul_sum, Finset.mul_sum]
    calc
      ∑ i : Fin k, (flatDiskCoordEquiv F hd m).1.1 i * x₁ i +
          ∑ i : Fin k, (flatDiskCoordEquiv F hd m).1.2 * (x₁ i * x₁ i) +
          ∑ i : Fin k, (flatDiskCoordEquiv F hd m).2.1 i * x₂ i +
          ∑ i : Fin k, (flatDiskCoordEquiv F hd m).2.2 * (x₁ i * x₂ i)
        = ∑ i : Fin k, (flatDiskCoordEquiv F hd m).2.1 i * x₂ i +
            (∑ i : Fin k, (flatDiskCoordEquiv F hd m).1.1 i * x₁ i +
              ∑ i : Fin k, (flatDiskCoordEquiv F hd m).1.2 * (x₁ i * x₁ i) +
              ∑ i : Fin k, (flatDiskCoordEquiv F hd m).2.2 * (x₁ i * x₂ i)) := by abel
      _ = _ := by
          congr 1
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hswap :
      (∑ x₁ : Fin k → F, ∑ x₂ : Fin k → F,
          (1 : (Fin (2 * (k + 1)) → F) → ℂ) (flatDiskLift x₁ x₂) *
            e (dotProd m (flatDiskLift x₁ x₂))) =
        ∑ x₂ : Fin k → F,
          e (dotProd (flatDiskCoordEquiv F hd m).2.1 x₂) *
            ∏ i : Fin k, ∑ t : F,
              e ((flatDiskCoordEquiv F hd m).1.2 * t ^ 2 +
                ((flatDiskCoordEquiv F hd m).1.1 i +
                  (flatDiskCoordEquiv F hd m).2.2 * x₂ i) * t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    simp only [Pi.one_apply, one_mul, hdot, e.map_add_eq_mul, addChar_map_sum_eq_prod,
      ← Finset.mul_sum, Fintype.prod_sum]
  rw [hswap]
  congr 2
  simp; omega

/-- Case $m \in \Omega_0$: $(d\sigma)^\vee(\mathbf{0}) = 1$. -/
theorem flatDisk_surfaceFourier_omega0 {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) {d : ℕ} (hd : 1 ≤ d) {m : Fin (2 * d) → F} (hm : m ∈ omega0 F d hd) :
    flatDiskExt e d 1 m = 1 := by
  rw [mem_omega0_iff] at hm; subst hm; rw [flatDiskExt_apply]
  exact varietyExt_one_zero e (flatDisk_nonempty F d)

/-- Case $m \in \Omega_1$: $(d\sigma)^\vee(m) = 0$. -/
theorem flatDisk_surfaceFourier_omega1 {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) {m : Fin (2 * d) → F}
    (hm : m ∈ omega1 F d hd) : flatDiskExt e d 1 m = 0 := by
  rw [mem_omega1_iff] at hm
  rcases hm with ⟨hmd, hm2d, hm0⟩
  rw [flatDiskExt_one_factorized e hd m]
  have hmd' : (flatDiskCoordEquiv F hd m).1.2 = 0 := by simpa using hmd
  have hm2d' : (flatDiskCoordEquiv F hd m).2.2 = 0 := by simpa using hm2d
  simp_rw [hmd', hm2d', zero_mul, zero_add, add_zero, addChar_orthog_sum he]
  by_cases hα : (flatDiskCoordEquiv F hd m).1.1 = 0
  · have hβ : (flatDiskCoordEquiv F hd m).2.1 ≠ 0 := by
      intro hβ0
      apply hm0
      ext ⟨j, hj⟩
      by_cases hj1 : j < d - 1
      · have := congrFun hα ⟨j, hj1⟩
        simpa using this
      · by_cases hj2 : j = d - 1
        · have : (⟨j, hj⟩ : Fin (2 * d)) = ⟨d - 1, by omega⟩ := Fin.ext hj2
          rw [this, hmd, Pi.zero_apply]
        · by_cases hj3 : j < 2 * d - 1
          · have := congrFun hβ0 ⟨j - d, by omega⟩
            simpa [show d + (j - d) = j by omega] using this
          · have : (⟨j, hj⟩ : Fin (2 * d)) = ⟨2 * d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, hm2d, Pi.zero_apply]
    have hα_i : ∀ i : Fin (d - 1), (flatDiskCoordEquiv F hd m).1.1 i = 0 := congrFun hα
    have hprod :
        (∏ i : Fin (d - 1), if (flatDiskCoordEquiv F hd m).1.1 i = 0
          then (Fintype.card F : ℂ) else 0) = (Fintype.card F : ℂ) ^ (d - 1) := by
      simp [hα_i]
    simp_rw [hprod, ← Finset.sum_mul, dotProd_comm (flatDiskCoordEquiv F hd m).2.1,
      sum_addChar_dotProd_eq_ite he, ite_eq_right_iff.mpr fun h ↦ absurd h hβ, zero_mul, mul_zero]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
    have hprod : ∏ i : Fin (d - 1),
        (if (flatDiskCoordEquiv F hd m).1.1 i = 0 then (Fintype.card F : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
    simp_rw [hprod, mul_zero, Finset.sum_const_zero, mul_zero]

/-- Case $m \in \Omega_2$:
$(d\sigma)^\vee(m) = q^{1-d} e\bigl(-(\alpha' \cdot \beta') / m_{2d}\bigr)$. -/
theorem flatDisk_surfaceFourier_omega2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) {m : Fin (2 * d) → F}
    (hm : m ∈ omega2 F d hd) :
    flatDiskExt e d 1 m =
      (Fintype.card F : ℂ) ^ (1 - (d : ℤ)) *
        e (-(dotProd (flatDiskCoordEquiv F hd m).1.1 (flatDiskCoordEquiv F hd m).2.1 /
          (flatDiskCoordEquiv F hd m).2.2)) := by
  rw [mem_omega2_iff] at hm
  rcases hm with ⟨hmd, hm2d⟩
  rw [flatDiskExt_one_factorized e hd m]
  have hmd' : (flatDiskCoordEquiv F hd m).1.2 = 0 := by simpa using hmd
  have hm2d' : (flatDiskCoordEquiv F hd m).2.2 ≠ 0 := by simpa using hm2d
  let α' := (flatDiskCoordEquiv F hd m).1.1
  let β' := (flatDiskCoordEquiv F hd m).2.1
  let m2d := (flatDiskCoordEquiv F hd m).2.2
  let x₂₀ : Fin (d - 1) → F := fun i ↦ -(α' i / m2d)
  have hprod : ∀ x₂ : Fin (d - 1) → F,
      (∏ i : Fin (d - 1), ∑ t : F,
          e (0 * t ^ 2 + (α' i + m2d * x₂ i) * t)) =
        if x₂ = x₂₀ then (Fintype.card F : ℂ) ^ (d - 1) else 0 := fun x₂ ↦ by
    simp_rw [zero_mul, zero_add, addChar_orthog_sum he]
    by_cases hx : x₂ = x₂₀
    · subst hx
      have harg : ∀ i : Fin (d - 1), α' i + m2d * x₂₀ i = 0 := fun i ↦ by
        dsimp only [x₂₀]; rw [mul_neg, mul_div_cancel₀ _ hm2d', add_neg_cancel]
      simp [harg]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have hne0 : α' i₀ + m2d * x₂ i₀ ≠ 0 := by
        intro h0
        apply hi₀
        have hmul : x₂ i₀ * m2d = -α' i₀ := by
          rw [mul_comm]; exact eq_neg_of_add_eq_zero_right h0
        rw [← eq_div_iff hm2d', neg_div] at hmul
        exact hmul
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hne0])
  have hsum : ∑ x₂ : Fin (d - 1) → F, e (dotProd β' x₂) *
        ∏ i : Fin (d - 1), ∑ t : F,
          e ((flatDiskCoordEquiv F hd m).1.2 * t ^ 2 + (α' i + m2d * x₂ i) * t) =
      e (-(dotProd α' β' / m2d)) * (Fintype.card F : ℂ) ^ (d - 1) := by
    have hprod' : ∀ x₂ : Fin (d - 1) → F,
        (∏ i : Fin (d - 1), ∑ t : F,
          e ((flatDiskCoordEquiv F hd m).1.2 * t ^ 2 + (α' i + m2d * x₂ i) * t)) =
          if x₂ = x₂₀ then (Fintype.card F : ℂ) ^ (d - 1) else 0 := fun x₂ ↦ by
      simpa only [hmd'] using hprod x₂
    simp_rw [hprod']
    rw [Finset.sum_eq_single x₂₀ (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [↓reduceIte]
    congr 2
    rw [dotProd_def, dotProd_def]
    calc
      ∑ i : Fin (d - 1), β' i * x₂₀ i
        = ∑ i : Fin (d - 1), -(α' i * β' i / m2d) :=
            Finset.sum_congr rfl fun i _ ↦ by dsimp only [x₂₀]; ring
      _ = -(∑ i : Fin (d - 1), α' i * β' i) / m2d := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
      _ = -((∑ i : Fin (d - 1), α' i * β' i) / m2d) := neg_div _ _
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, mul_comm (e _), ← mul_assoc, ← zpow_natCast (Fintype.card F : ℂ) (d - 1),
    ← zpow_add₀ hq]
  congr 2; omega

/-- Case $m \in \Omega_3$: $(d\sigma)^\vee(m) = 0$. -/
theorem flatDisk_surfaceFourier_omega3 {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) {m : Fin (2 * d) → F}
    (hm : m ∈ omega3 F d hd) : flatDiskExt e d 1 m = 0 := by
  rw [mem_omega3_iff] at hm
  rcases hm with ⟨_, hm2d, i₀, hi₀⟩
  rw [flatDiskExt_one_factorized e hd m]
  have hm2d' : (flatDiskCoordEquiv F hd m).2.2 = 0 := by simpa using hm2d
  have hβ : (flatDiskCoordEquiv F hd m).2.1 ≠ 0 := by
    intro h0
    apply hi₀
    have := congrFun h0 i₀
    simpa using this
  simp_rw [hm2d', zero_mul, add_zero, ← Finset.sum_mul,
    dotProd_comm (flatDiskCoordEquiv F hd m).2.1, sum_addChar_dotProd_eq_ite he,
    ite_eq_right_iff.mpr fun h ↦ absurd h hβ, zero_mul, mul_zero]

/-- Case $m \in \Omega_4$ (unconditional for all $d \ge 1$):
$(d\sigma)^\vee(m) = q^{1-d}\,\eta(m_d)^{d-1}\,\mathcal{G}(\eta, e)^{d-1}\,
e\bigl(-(\alpha' \cdot \alpha') / (4 m_d)\bigr)$. -/
theorem flatDisk_surfaceFourier_omega4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    {m : Fin (2 * d) → F} (hm : m ∈ omega4 F d hd) :
    flatDiskExt e d 1 m =
      (Fintype.card F : ℂ) ^ (1 - (d : ℤ)) *
        (quadChar F (flatDiskCoordEquiv F hd m).1.2 : ℂ) ^ (d - 1) *
        stdGaussSum e ^ (d - 1) *
        e (-(dotProd (flatDiskCoordEquiv F hd m).1.1 (flatDiskCoordEquiv F hd m).1.1 /
          (4 * (flatDiskCoordEquiv F hd m).1.2))) := by
  rw [mem_omega4_iff] at hm
  rcases hm with ⟨hmd, hm2d, hβ⟩
  rw [flatDiskExt_one_factorized e hd m]
  have hmd' : (flatDiskCoordEquiv F hd m).1.2 ≠ 0 := by simpa using hmd
  have hm2d' : (flatDiskCoordEquiv F hd m).2.2 = 0 := by simpa using hm2d
  have hβ' : (flatDiskCoordEquiv F hd m).2.1 = 0 := by
    ext i; simpa using hβ i
  have hgauss : ∀ i : Fin (d - 1),
      ∑ t : F, e ((flatDiskCoordEquiv F hd m).1.2 * t ^ 2 +
          (flatDiskCoordEquiv F hd m).1.1 i * t) =
        (quadChar F (flatDiskCoordEquiv F hd m).1.2 : ℂ) * stdGaussSum e *
          e ((flatDiskCoordEquiv F hd m).1.1 i ^ 2 /
            (-(4 * (flatDiskCoordEquiv F hd m).1.2))) := fun i ↦ by
    have h := sum_addChar_quad_complete_sq hF he hmd' ((flatDiskCoordEquiv F hd m).1.1 i)
    rwa [← quadChar_apply] at h
  simp_rw [hm2d', hβ', dotProd_zero_left, e.map_zero_eq_one, zero_mul, add_zero, one_mul,
    hgauss, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  have hesum : ∏ i : Fin (d - 1),
        e ((flatDiskCoordEquiv F hd m).1.1 i ^ 2 / (-(4 * (flatDiskCoordEquiv F hd m).1.2))) =
      e (-(dotProd (flatDiskCoordEquiv F hd m).1.1 (flatDiskCoordEquiv F hd m).1.1 /
        (4 * (flatDiskCoordEquiv F hd m).1.2))) := by
    rw [← addChar_map_sum_eq_prod]
    congr 1
    rw [dotProd_def, ← Finset.sum_div, div_neg]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ sq _
  rw [hesum]
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqpow : (Fintype.card F : ℂ) ^ (2 - 2 * (d : ℤ)) *
      ((Fintype.card F : ℂ) ^ (d - 1) : ℂ) = (Fintype.card F : ℂ) ^ (1 - (d : ℤ)) := by
    rw [← zpow_natCast (Fintype.card F : ℂ) (d - 1), ← zpow_add₀ hq]
    congr 1; omega
  calc
    (Fintype.card F : ℂ) ^ (2 - 2 * (d : ℤ)) *
        ((Fintype.card F : ℂ) ^ (d - 1) *
          ((quadChar F (flatDiskCoordEquiv F hd m).1.2 : ℂ) ^ (d - 1) *
            stdGaussSum e ^ (d - 1) *
            e (-(dotProd (flatDiskCoordEquiv F hd m).1.1 (flatDiskCoordEquiv F hd m).1.1 /
              (4 * (flatDiskCoordEquiv F hd m).1.2)))))
      = ((Fintype.card F : ℂ) ^ (2 - 2 * (d : ℤ)) * (Fintype.card F : ℂ) ^ (d - 1)) *
          (quadChar F (flatDiskCoordEquiv F hd m).1.2 : ℂ) ^ (d - 1) *
          stdGaussSum e ^ (d - 1) *
          e (-(dotProd (flatDiskCoordEquiv F hd m).1.1 (flatDiskCoordEquiv F hd m).1.1 /
            (4 * (flatDiskCoordEquiv F hd m).1.2))) := by ring
    _ = _ := by rw [hqpow]

/-- Odd-dimensional surface Fourier formula on $\Omega_4$:
$(d\sigma)^\vee(m) = q^{(1-d)/2}\,\eta(m_d)^{d-1}\,\eta(-1)^{(d-1)/2}\,
e\bigl(-(\alpha' \cdot \alpha') / (4 m_d)\bigr)$. -/
theorem flatDisk_surfaceFourier_omega4_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    (hd_odd : Odd d) {m : Fin (2 * d) → F} (hm : m ∈ omega4 F d hd) :
    flatDiskExt e d 1 m =
      (((Fintype.card F : ℝ) ^ ((1 - (d : ℝ)) / 2) : ℝ) : ℂ) *
        (quadChar F (flatDiskCoordEquiv F hd m).1.2 : ℂ) ^ (d - 1) *
        (quadChar F (-1) : ℂ) ^ ((d - 1) / 2) *
        e (-(dotProd (flatDiskCoordEquiv F hd m).1.1 (flatDiskCoordEquiv F hd m).1.1 /
          (4 * (flatDiskCoordEquiv F hd m).1.2))) := by
  rcases hd_odd with ⟨k, hdk⟩
  rw [flatDisk_surfaceFourier_omega4 hF he hd hm]
  have hd1 : d - 1 = 2 * k := by omega
  have hpow : stdGaussSum e ^ (d - 1) =
      (quadChar F (-1) : ℂ) ^ ((d - 1) / 2) * (Fintype.card F : ℂ) ^ k := by
    rw [hd1, Nat.mul_div_right k (by decide), pow_mul, stdGaussSum_sq hF he, mul_pow,
      quadChar_apply]
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqr : (Fintype.card F : ℂ) ^ (1 - (d : ℤ)) * (Fintype.card F : ℂ) ^ k =
      (((Fintype.card F : ℝ) ^ ((1 - (d : ℝ)) / 2) : ℝ) : ℂ) := by
    have hdR : (d : ℝ) = 2 * k + 1 := by exact_mod_cast hdk
    have hdZ : (d : ℤ) = 2 * k + 1 := by exact_mod_cast hdk
    rw [← zpow_natCast (Fintype.card F : ℂ) k, ← zpow_add₀ hq,
      show (1 - (d : ℤ)) + (k : ℤ) = -(k : ℤ) by rw [hdZ]; ring,
      show (1 - (d : ℝ)) / 2 = ((-(k : ℤ) : ℤ) : ℝ) by rw [hdR]; push_cast; ring,
      Real.rpow_intCast]
    push_cast; rfl
  rw [hpow]
  calc
    (Fintype.card F : ℂ) ^ (1 - (d : ℤ)) *
        (quadChar F (flatDiskCoordEquiv F hd m).1.2 : ℂ) ^ (d - 1) *
        ((quadChar F (-1) : ℂ) ^ ((d - 1) / 2) * (Fintype.card F : ℂ) ^ k) *
        e (-(dotProd (flatDiskCoordEquiv F hd m).1.1 (flatDiskCoordEquiv F hd m).1.1 /
          (4 * (flatDiskCoordEquiv F hd m).1.2)))
      = ((Fintype.card F : ℂ) ^ (1 - (d : ℤ)) * (Fintype.card F : ℂ) ^ k) *
          (quadChar F (flatDiskCoordEquiv F hd m).1.2 : ℂ) ^ (d - 1) *
          (quadChar F (-1) : ℂ) ^ ((d - 1) / 2) *
          e (-(dotProd (flatDiskCoordEquiv F hd m).1.1 (flatDiskCoordEquiv F hd m).1.1 /
            (4 * (flatDiskCoordEquiv F hd m).1.2))) := by ring
    _ = _ := by rw [hqr]

private lemma quadChar_four_mul_inv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    quadChar F (-(4 * a))⁻¹ = quadChar F (-1) * quadChar F a := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hneg4a : -(4 * a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h4 ha)
  have hmul : quadraticChar F (-(4 * a)) * quadraticChar F (-(4 * a))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hneg4a, map_one]
  have hsq1 : quadraticChar F (-(4 * a)) ^ 2 = 1 := quadraticChar_sq_one hneg4a
  have hinv : quadraticChar F (-(4 * a))⁻¹ = quadraticChar F (-(4 * a)) := by
    rcases sq_eq_one_iff.mp hsq1 with h | h <;> rw [h] at hmul <;> linarith
  have hsq : quadChar F (4 : F) = 1 := quadChar_apply_of_isSquare h4 ⟨2, by ring⟩
  simp only [quadChar_apply] at hsq ⊢
  rw [hinv, show -(4 * a) = (-1) * (4 * a) by ring, map_mul, map_mul, hsq, one_mul]

private lemma omega5_outer_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {m_d m2d : F} (hmd : m_d ≠ 0) (hm2d : m2d ≠ 0) (a b : F) :
    ∑ s : F, e (b * s + (a + m2d * s) ^ 2 / (-(4 * m_d))) =
      (quadChar F (-(4 * m_d))⁻¹ : ℂ) * stdGaussSum e *
        e (m_d * b ^ 2 / m2d ^ 2 - a * b / m2d) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  let a₂ : F := (-(4 * m_d))⁻¹
  have ha₂ : a₂ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr (mul_ne_zero h4 hmd))
  let σ : F ≃ F := (Equiv.mulLeft₀ m2d hm2d).trans (Equiv.addLeft a)
  have hσ : ∀ s : F, σ s = a + m2d * s := fun _ ↦ rfl
  have hcov : ∀ s : F, b * s + (a + m2d * s) ^ 2 / (-(4 * m_d)) =
      a₂ * (σ s) ^ 2 + (b / m2d) * (σ s) + (-(a * b / m2d)) := fun s ↦ by
    rw [hσ s]
    dsimp only [a₂]
    field_simp [h4, hmd, hm2d]
    ring
  calc
    ∑ s : F, e (b * s + (a + m2d * s) ^ 2 / (-(4 * m_d)))
      = e (-(a * b / m2d)) * ∑ s : F, e (a₂ * (σ s) ^ 2 + (b / m2d) * (σ s)) := by
        simp_rw [hcov, e.map_add_eq_mul, ← Finset.sum_mul, mul_comm]
    _ = e (-(a * b / m2d)) * ∑ y : F, e (a₂ * y ^ 2 + (b / m2d) * y) := by
        rw [Fintype.sum_equiv σ _ (fun y ↦ e (a₂ * y ^ 2 + (b / m2d) * y)) fun _ ↦ rfl]
    _ = e (-(a * b / m2d)) *
          ((quadChar F a₂ : ℂ) * stdGaussSum e * e ((b / m2d) ^ 2 / (-(4 * a₂)))) := by
        rw [sum_addChar_quad_complete_sq hF he ha₂ (b / m2d), quadChar_apply]
    _ = (quadChar F a₂ : ℂ) * stdGaussSum e * e (m_d * b ^ 2 / m2d ^ 2 - a * b / m2d) := by
        have hexp : (b / m2d) ^ 2 / (-(4 * a₂)) + (-(a * b / m2d)) =
            m_d * b ^ 2 / m2d ^ 2 - a * b / m2d := by
          dsimp only [a₂]
          field_simp [h4, hmd, hm2d]
          ring
        rw [← hexp, e.map_add_eq_mul]; ring

/-- Case $m \in \Omega_5$:
$(d\sigma)^\vee(m) = q^{1-d}\,e\bigl(m_d(\beta' \cdot \beta')/m_{2d}^2 -
(\alpha' \cdot \beta')/m_{2d}\bigr)$. -/
theorem flatDisk_surfaceFourier_omega5 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    {m : Fin (2 * d) → F} (hm : m ∈ omega5 F d hd) :
    flatDiskExt e d 1 m =
      (Fintype.card F : ℂ) ^ (1 - (d : ℤ)) *
        e ((flatDiskCoordEquiv F hd m).1.2 *
            dotProd (flatDiskCoordEquiv F hd m).2.1 (flatDiskCoordEquiv F hd m).2.1 /
            (flatDiskCoordEquiv F hd m).2.2 ^ 2 -
          dotProd (flatDiskCoordEquiv F hd m).1.1 (flatDiskCoordEquiv F hd m).2.1 /
            (flatDiskCoordEquiv F hd m).2.2) := by
  rw [mem_omega5_iff] at hm
  rcases hm with ⟨hmd, hm2d⟩
  rw [flatDiskExt_one_factorized e hd m]
  have hmd' : (flatDiskCoordEquiv F hd m).1.2 ≠ 0 := by simpa using hmd
  have hm2d' : (flatDiskCoordEquiv F hd m).2.2 ≠ 0 := by simpa using hm2d
  let α' := (flatDiskCoordEquiv F hd m).1.1
  let m_d := (flatDiskCoordEquiv F hd m).1.2
  let β' := (flatDiskCoordEquiv F hd m).2.1
  let m2d := (flatDiskCoordEquiv F hd m).2.2
  have hinner : ∀ (x₂ : Fin (d - 1) → F) (i : Fin (d - 1)),
      ∑ t : F, e (m_d * t ^ 2 + (α' i + m2d * x₂ i) * t) =
        (quadChar F m_d : ℂ) * stdGaussSum e *
          e ((α' i + m2d * x₂ i) ^ 2 / (-(4 * m_d))) := fun x₂ i ↦ by
    have h := sum_addChar_quad_complete_sq hF he hmd' (α' i + m2d * x₂ i)
    rwa [← quadChar_apply] at h
  have hstep1 : ∀ x₂ : Fin (d - 1) → F,
      e (dotProd β' x₂) *
          ∏ i : Fin (d - 1), ∑ t : F, e (m_d * t ^ 2 + (α' i + m2d * x₂ i) * t) =
        (quadChar F m_d : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1) *
          ∏ i : Fin (d - 1), e (β' i * x₂ i + (α' i + m2d * x₂ i) ^ 2 / (-(4 * m_d))) :=
    fun x₂ ↦ by
      simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, dotProd_def, addChar_map_sum_eq_prod]
      calc
        (∏ i : Fin (d - 1), e (β' i * x₂ i)) *
            ((quadChar F m_d : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1) *
              ∏ i : Fin (d - 1), e ((α' i + m2d * x₂ i) ^ 2 / (-(4 * m_d))))
          = (quadChar F m_d : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1) *
              ((∏ i : Fin (d - 1), e (β' i * x₂ i)) *
                ∏ i : Fin (d - 1), e ((α' i + m2d * x₂ i) ^ 2 / (-(4 * m_d)))) := by ring
        _ = (quadChar F m_d : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1) *
              ∏ i : Fin (d - 1), e (β' i * x₂ i + (α' i + m2d * x₂ i) ^ 2 / (-(4 * m_d))) := by
            rw [← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← e.map_add_eq_mul]
  have hprod_sum :
      (∑ x₂ : Fin (d - 1) → F,
          ∏ i : Fin (d - 1), e (β' i * x₂ i + (α' i + m2d * x₂ i) ^ 2 / (-(4 * m_d)))) =
        ∏ i : Fin (d - 1), ∑ s : F, e (β' i * s + (α' i + m2d * s) ^ 2 / (-(4 * m_d))) :=
    (Fintype.prod_sum fun i s ↦ e (β' i * s + (α' i + m2d * s) ^ 2 / (-(4 * m_d)))).symm
  have hcoeff :
      (quadChar F m_d : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1) *
          ((quadChar F (-(4 * m_d))⁻¹ : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1)) =
        (Fintype.card F : ℂ) ^ (d - 1) := by
    have hq1 : quadChar F m_d * quadChar F (-(4 * m_d))⁻¹ = quadChar F (-1) := by
      rw [quadChar_four_mul_inv hF hmd']
      simp only [quadChar_apply]
      rw [← mul_assoc, mul_comm (quadraticChar F m_d), mul_assoc, ← sq,
        quadraticChar_sq_one hmd', mul_one]
    have hneg1_sq : (quadChar F (-1) : ℂ) ^ 2 = 1 := by
      rw [quadChar_apply]
      exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero' F))
    calc
      (quadChar F m_d : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1) *
          ((quadChar F (-(4 * m_d))⁻¹ : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1))
        = ((quadChar F m_d * quadChar F (-(4 * m_d))⁻¹ : ℤ) : ℂ) ^ (d - 1) *
            (stdGaussSum e ^ 2) ^ (d - 1) := by push_cast; ring
      _ = ((quadChar F (-1) : ℂ) ^ 2 * (Fintype.card F : ℂ)) ^ (d - 1) := by
            rw [hq1, stdGaussSum_sq hF he, ← quadChar_apply]; ring
      _ = (Fintype.card F : ℂ) ^ (d - 1) := by rw [hneg1_sq, one_mul]
  have hexp : ∏ i : Fin (d - 1), e (m_d * β' i ^ 2 / m2d ^ 2 - α' i * β' i / m2d) =
      e (m_d * dotProd β' β' / m2d ^ 2 - dotProd α' β' / m2d) := by
    rw [← addChar_map_sum_eq_prod]
    congr 1
    simp only [dotProd_def, sq, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  have hsum :
      (∑ x₂ : Fin (d - 1) → F, e (dotProd β' x₂) *
          ∏ i : Fin (d - 1), ∑ t : F, e (m_d * t ^ 2 + (α' i + m2d * x₂ i) * t)) =
        (Fintype.card F : ℂ) ^ (d - 1) *
          e (m_d * dotProd β' β' / m2d ^ 2 - dotProd α' β' / m2d) := by
    simp_rw [hstep1, ← Finset.mul_sum]
    rw [hprod_sum]
    have houter : (∏ i : Fin (d - 1), ∑ s : F,
          e (β' i * s + (α' i + m2d * s) ^ 2 / (-(4 * m_d)))) =
        ∏ i : Fin (d - 1),
          ((quadChar F (-(4 * m_d))⁻¹ : ℂ) * stdGaussSum e *
            e (m_d * β' i ^ 2 / m2d ^ 2 - α' i * β' i / m2d)) :=
      Finset.prod_congr rfl fun i _ ↦ omega5_outer_sum hF he hmd' hm2d' (α' i) (β' i)
    rw [houter, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      (quadChar F m_d : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1) *
          ((quadChar F (-(4 * m_d))⁻¹ : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1) *
            ∏ i : Fin (d - 1), e (m_d * β' i ^ 2 / m2d ^ 2 - α' i * β' i / m2d))
        = ((quadChar F m_d : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1) *
            ((quadChar F (-(4 * m_d))⁻¹ : ℂ) ^ (d - 1) * stdGaussSum e ^ (d - 1))) *
            ∏ i : Fin (d - 1), e (m_d * β' i ^ 2 / m2d ^ 2 - α' i * β' i / m2d) := by ring
      _ = (Fintype.card F : ℂ) ^ (d - 1) *
            e (m_d * dotProd β' β' / m2d ^ 2 - dotProd α' β' / m2d) := by rw [hcoeff, hexp]
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card F : ℂ) ^ (2 - 2 * (d : ℤ)) *
      (∑ x₂ : Fin (d - 1) → F, e (dotProd β' x₂) *
        ∏ i : Fin (d - 1), ∑ t : F, e (m_d * t ^ 2 + (α' i + m2d * x₂ i) * t)) = _
  rw [hsum, ← mul_assoc, ← zpow_natCast (Fintype.card F : ℂ) (d - 1), ← zpow_add₀ hq]
  congr 2; omega

/-- Exact norm on $\Omega_2$: $|(d\sigma)^\vee(m)| = q^{1-d}$. -/
theorem norm_flatDisk_surfaceFourier_omega2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) {m : Fin (2 * d) → F}
    (hm : m ∈ omega2 F d hd) : ‖flatDiskExt e d 1 m‖ = (Fintype.card F : ℝ) ^ (1 - (d : ℝ)) := by
  rw [flatDisk_surfaceFourier_omega2 he hd hm, norm_mul, norm_addChar_eq_one, mul_one, norm_zpow,
    Complex.norm_natCast, ← Real.rpow_intCast]
  congr 1; push_cast; ring

/-- Exact norm on $\Omega_4$: $|(d\sigma)^\vee(m)| = q^{(1-d)/2}$. -/
theorem norm_flatDisk_surfaceFourier_omega4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    {m : Fin (2 * d) → F} (hm : m ∈ omega4 F d hd) :
    ‖flatDiskExt e d 1 m‖ = (Fintype.card F : ℝ) ^ ((1 - (d : ℝ)) / 2) := by
  have hm' := hm
  rw [mem_omega4_iff] at hm'
  have hmd : (flatDiskCoordEquiv F hd m).1.2 ≠ 0 := by simpa using hm'.1
  have hη : ‖(quadChar F (flatDiskCoordEquiv F hd m).1.2 : ℂ)‖ = 1 := by
    have hsq : quadChar F (flatDiskCoordEquiv F hd m).1.2 ^ 2 = 1 := by
      rw [quadChar_apply]; exact quadraticChar_sq_one hmd
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> simp
  have hG : ‖stdGaussSum e‖ = (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_stdGaussSum_sq hF he, Real.sqrt_eq_rpow]
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [flatDisk_surfaceFourier_omega4 hF he hd hm, norm_mul, norm_mul, norm_mul,
    norm_addChar_eq_one, mul_one, norm_pow, hη, one_pow, mul_one, norm_pow, hG, norm_zpow,
    Complex.norm_natCast, ← Real.rpow_intCast, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
  congr 1
  rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, Nat.cast_sub hd, Nat.cast_one]
  ring

/-- Exact norm on $\Omega_5$: $|(d\sigma)^\vee(m)| = q^{1-d}$. -/
theorem norm_flatDisk_surfaceFourier_omega5 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    {m : Fin (2 * d) → F} (hm : m ∈ omega5 F d hd) :
    ‖flatDiskExt e d 1 m‖ = (Fintype.card F : ℝ) ^ (1 - (d : ℝ)) := by
  rw [flatDisk_surfaceFourier_omega5 hF he hd hm, norm_mul, norm_addChar_eq_one, mul_one,
    norm_zpow, Complex.norm_natCast, ← Real.rpow_intCast]
  congr 1; push_cast; ring

/-- Optimal off-origin Fourier decay bound:
$\max_{m \ne \mathbf{0}} |(d\sigma)^\vee(m)| \le q^{(1-d)/2}$. -/
theorem norm_flatDisk_surfaceFourier_ne_zero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d)
    {m : Fin (2 * d) → F} (hm : m ≠ 0) :
    ‖flatDiskExt e d 1 m‖ ≤ (Fintype.card F : ℝ) ^ ((1 - (d : ℝ)) / 2) := by
  have hmem : m ∈ Finset.univ.biUnion (omegaPiece F d hd) := by
    rw [← omegaPiece_cover F d hd]; exact Finset.mem_univ m
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hmem
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hexp : 1 - (d : ℝ) ≤ (1 - (d : ℝ)) / 2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  fin_cases j <;> dsimp at hj
  · exact absurd ((mem_omega0_iff hd m).mp hj) hm
  · change m ∈ omega1 F d hd at hj
    rw [flatDisk_surfaceFourier_omega1 he hd hj, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · change m ∈ omega2 F d hd at hj
    rw [norm_flatDisk_surfaceFourier_omega2 he hd hj]
    exact Real.rpow_le_rpow_of_exponent_le hq1 hexp
  · change m ∈ omega3 F d hd at hj
    rw [flatDisk_surfaceFourier_omega3 he hd hj, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · change m ∈ omega4 F d hd at hj
    exact (norm_flatDisk_surfaceFourier_omega4 hF he hd hj).le
  · change m ∈ omega5 F d hd at hj
    rw [norm_flatDisk_surfaceFourier_omega5 hF he hd hj]
    exact Real.rpow_le_rpow_of_exponent_le hq1 hexp

/-- Sharpness of the off-origin decay exponent: there exists $m \ne \mathbf{0}$ with
$|(d\sigma)^\vee(m)| = q^{(1-d)/2}$. -/
theorem exists_norm_flatDisk_surfaceFourier_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 1 ≤ d) :
    ∃ m : Fin (2 * d) → F, m ≠ 0 ∧
      ‖flatDiskExt e d 1 m‖ = (Fintype.card F : ℝ) ^ ((1 - (d : ℝ)) / 2) := by
  let m : Fin (2 * d) → F := (flatDiskCoordEquiv F hd).symm ((0, 1), (0, 0))
  have hm0 : m ≠ 0 := by
    intro h
    have h1 := congrArg (fun x ↦ (flatDiskCoordEquiv F hd x).1.2) h
    dsimp only [m] at h1
    rw [Equiv.apply_symm_apply] at h1
    simp only [flatDiskCoordEquiv_apply_fst_snd, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hm4 : m ∈ omega4 F d hd := by
    rw [mem_omega4_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [m]
      rw [← flatDiskCoordEquiv_apply_fst_snd hd ((flatDiskCoordEquiv F hd).symm _),
        Equiv.apply_symm_apply]
      exact one_ne_zero
    · dsimp only [m]
      rw [← flatDiskCoordEquiv_apply_snd_snd hd ((flatDiskCoordEquiv F hd).symm _),
        Equiv.apply_symm_apply]
    · intro i
      dsimp only [m]
      rw [← flatDiskCoordEquiv_apply_snd_fst hd ((flatDiskCoordEquiv F hd).symm _) i,
        Equiv.apply_symm_apply]
      rfl
  exact ⟨m, hm0, norm_flatDisk_surfaceFourier_omega4 hF he hd hm4⟩

end SurfaceFourier

/-! ### 3. Suboptimal Stein--Tomas Comparison -/

section SteinTomasComparison

/-- Direct Stein--Tomas comparison: applying `extensionBestConst_two_le_stein_tomas` with
$n = 2d$, $s = 2d - 2$, and $k = d - 1$ yields
$R^*_{\mathcal{F}}(2 \to \frac{2n+12}{n-2}) \le \sqrt{2}$, which is strictly weaker than the
sharp exponent $\frac{2n+4}{n-2}$. -/
theorem flatDisk_stein_tomas_exponent {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d) :
    flatDiskRStar e d 2 (ENNReal.ofReal ((2 * (2 * d : ℝ) + 12) / (2 * d - 2))) ≤ Real.sqrt 2 ∧
      (2 * (2 * d : ℝ) + 4) / (2 * d - 2) < (2 * (2 * d : ℝ) + 12) / (2 * d - 2) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) - 2 := by linarith
  have hk_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hcard : (1 : ℝ) * (Fintype.card F : ℝ) ^ (2 * (d : ℝ) - 2) ≤ (flatDisk F d).card := by
    refine le_of_eq ?_
    rw [one_mul, card_flatDisk F hd1, Nat.cast_pow, ← Real.rpow_natCast,
      Nat.cast_sub (by omega : 2 ≤ 2 * d), Nat.cast_mul, Nat.cast_two]
  have hK : ∀ m : Fin (2 * d) → F, m ≠ 0 →
      ‖varietyExt e (flatDisk F d) 1 m‖ ≤ 1 * (Fintype.card F : ℝ) ^ (-((d : ℝ) - 1) / 2) :=
    fun m hm ↦ by
      rw [one_mul, ← flatDiskExt_apply, show -((d : ℝ) - 1) / 2 = (1 - (d : ℝ)) / 2 by ring]
      exact norm_flatDisk_surfaceFourier_ne_zero_le hF he hd1 hm
  have hexp : 2 + 4 * (((2 * d : ℕ) : ℝ) - (2 * (d : ℝ) - 2)) / ((d : ℝ) - 1) =
      (2 * (2 * d : ℝ) + 12) / (2 * d - 2) := by
    push_cast; field_simp [hk_pos.ne', hden_pos.ne']; ring
  have hst := extensionBestConst_two_le_stein_tomas (n := 2 * d) he (flatDisk_nonempty F d)
    (s := 2 * (d : ℝ) - 2) (k := (d : ℝ) - 1) (cV := 1) (CK := 1)
    (by push_cast; linarith) hk_pos one_pos one_pos hcard hK
    (r := ENNReal.ofReal ((2 * (2 * d : ℝ) + 12) / (2 * d - 2)))
    (by rw [hexp])
  rw [inv_one, max_self, show (1 : ℝ) + 1 = 2 by norm_num, ← flatDiskRStar_def] at hst
  exact ⟨hst, div_lt_div_of_pos_right (by linarith) hden_pos⟩

end SteinTomasComparison

/-! ### 4. Explicit `F27` Field, Erratum Counterexample, and `ZMod 3` Witnesses -/

section ErratumAndWitnesses

/-- Explicit 27-element field $\mathbb{F}_{27} \cong \mathbb{F}_3[\alpha]/(\alpha^3-\alpha+1)$
used to exhibit the even-$d$ failure of the naive odd-dimensional sign formula on $\Omega_4$. -/
structure F27 where
  /-- Constant coefficient in $\mathbb{F}_3$. -/
  c₀ : ZMod 3
  /-- Coefficient of $\alpha$ in $\mathbb{F}_3$. -/
  c₁ : ZMod 3
  /-- Coefficient of $\alpha^2$ in $\mathbb{F}_3$. -/
  c₂ : ZMod 3
  deriving DecidableEq

/-- Coordinate equivalence between `F27` and `ZMod 3 × ZMod 3 × ZMod 3`. -/
def f27Equiv : F27 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.c₀, x.c₁, x.c₂)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `F27` induced by `f27Equiv`. -/
instance instFintypeF27 : Fintype F27 := Fintype.ofEquiv _ f27Equiv.symm

@[ext] private theorem f27_ext {x y : F27}
    (h₀ : x.c₀ = y.c₀) (h₁ : x.c₁ = y.c₁) (h₂ : x.c₂ = y.c₂) : x = y := by
  cases x; cases y; simp_all

section F27Setup

/-- Zero element on `F27`. -/
local instance instZeroF27 : Zero F27 := ⟨⟨0, 0, 0⟩⟩
/-- Multiplicative identity on `F27`. -/
local instance instOneF27 : One F27 := ⟨⟨1, 0, 0⟩⟩
/-- Coordinatewise addition on `F27`. -/
local instance instAddF27 : Add F27 := ⟨fun a b ↦ ⟨a.c₀ + b.c₀, a.c₁ + b.c₁, a.c₂ + b.c₂⟩⟩
/-- Coordinatewise negation on `F27`. -/
local instance instNegF27 : Neg F27 := ⟨fun a ↦ ⟨-a.c₀, -a.c₁, -a.c₂⟩⟩
/-- Coordinatewise subtraction on `F27`. -/
local instance instSubF27 : Sub F27 := ⟨fun a b ↦ ⟨a.c₀ - b.c₀, a.c₁ - b.c₁, a.c₂ - b.c₂⟩⟩
/-- Polynomial multiplication modulo $\alpha^3 - \alpha + 1$ on `F27`. -/
local instance instMulF27 : Mul F27 :=
  ⟨fun a b ↦
    ⟨a.c₀ * b.c₀ - a.c₁ * b.c₂ - a.c₂ * b.c₁,
     a.c₀ * b.c₁ + a.c₁ * b.c₀ + a.c₁ * b.c₂ + a.c₂ * b.c₁ - a.c₂ * b.c₂,
     a.c₀ * b.c₂ + a.c₁ * b.c₁ + a.c₂ * b.c₀ + a.c₂ * b.c₂⟩⟩
/-- Natural scalar multiplication on `F27`. -/
local instance instNSMulF27 : SMul ℕ F27 := ⟨fun n a ↦ ⟨n * a.c₀, n * a.c₁, n * a.c₂⟩⟩
/-- Integer scalar multiplication on `F27`. -/
local instance instZSMulF27 : SMul ℤ F27 := ⟨fun n a ↦ ⟨n * a.c₀, n * a.c₁, n * a.c₂⟩⟩
/-- Natural cast into `F27`. -/
local instance instNatCastF27 : NatCast F27 := ⟨fun n ↦ ⟨n, 0, 0⟩⟩
/-- Integer cast into `F27`. -/
local instance instIntCastF27 : IntCast F27 := ⟨fun n ↦ ⟨n, 0, 0⟩⟩

@[simp] private lemma f27_zero_c₀ : (0 : F27).c₀ = 0 := rfl
@[simp] private lemma f27_zero_c₁ : (0 : F27).c₁ = 0 := rfl
@[simp] private lemma f27_zero_c₂ : (0 : F27).c₂ = 0 := rfl
@[simp] private lemma f27_one_c₀ : (1 : F27).c₀ = 1 := rfl
@[simp] private lemma f27_one_c₁ : (1 : F27).c₁ = 0 := rfl
@[simp] private lemma f27_one_c₂ : (1 : F27).c₂ = 0 := rfl
@[simp] private lemma f27_add_c₀ (a b : F27) : (a + b).c₀ = a.c₀ + b.c₀ := rfl
@[simp] private lemma f27_add_c₁ (a b : F27) : (a + b).c₁ = a.c₁ + b.c₁ := rfl
@[simp] private lemma f27_add_c₂ (a b : F27) : (a + b).c₂ = a.c₂ + b.c₂ := rfl
@[simp] private lemma f27_neg_c₀ (a : F27) : (-a).c₀ = -a.c₀ := rfl
@[simp] private lemma f27_neg_c₁ (a : F27) : (-a).c₁ = -a.c₁ := rfl
@[simp] private lemma f27_neg_c₂ (a : F27) : (-a).c₂ = -a.c₂ := rfl
@[simp] private lemma f27_sub_c₀ (a b : F27) : (a - b).c₀ = a.c₀ - b.c₀ := rfl
@[simp] private lemma f27_sub_c₁ (a b : F27) : (a - b).c₁ = a.c₁ - b.c₁ := rfl
@[simp] private lemma f27_sub_c₂ (a b : F27) : (a - b).c₂ = a.c₂ - b.c₂ := rfl
@[simp] private lemma f27_mul_c₀_local (a b : F27) :
    (a * b).c₀ = a.c₀ * b.c₀ - a.c₁ * b.c₂ - a.c₂ * b.c₁ := rfl
@[simp] private lemma f27_mul_c₁_local (a b : F27) :
    (a * b).c₁ = a.c₀ * b.c₁ + a.c₁ * b.c₀ + a.c₁ * b.c₂ + a.c₂ * b.c₁ - a.c₂ * b.c₂ := rfl
@[simp] private lemma f27_mul_c₂_local (a b : F27) :
    (a * b).c₂ = a.c₀ * b.c₂ + a.c₁ * b.c₁ + a.c₂ * b.c₀ + a.c₂ * b.c₂ := rfl
@[simp] private lemma f27_nsmul_c₀ (n : ℕ) (a : F27) : (n • a).c₀ = n * a.c₀ := rfl
@[simp] private lemma f27_nsmul_c₁ (n : ℕ) (a : F27) : (n • a).c₁ = n * a.c₁ := rfl
@[simp] private lemma f27_nsmul_c₂ (n : ℕ) (a : F27) : (n • a).c₂ = n * a.c₂ := rfl
@[simp] private lemma f27_zsmul_c₀ (n : ℤ) (a : F27) : (n • a).c₀ = n * a.c₀ := rfl
@[simp] private lemma f27_zsmul_c₁ (n : ℤ) (a : F27) : (n • a).c₁ = n * a.c₁ := rfl
@[simp] private lemma f27_zsmul_c₂ (n : ℤ) (a : F27) : (n • a).c₂ = n * a.c₂ := rfl
@[simp] private lemma f27_natCast_c₀_local (n : ℕ) : (n : F27).c₀ = n := rfl
@[simp] private lemma f27_natCast_c₁_local (n : ℕ) : (n : F27).c₁ = 0 := rfl
@[simp] private lemma f27_natCast_c₂_local (n : ℕ) : (n : F27).c₂ = 0 := rfl
@[simp] private lemma f27_intCast_c₀ (n : ℤ) : (n : F27).c₀ = n := rfl
@[simp] private lemma f27_intCast_c₁ (n : ℤ) : (n : F27).c₁ = 0 := rfl
@[simp] private lemma f27_intCast_c₂ (n : ℤ) : (n : F27).c₂ = 0 := rfl

local instance instNontrivialF27_local : Nontrivial F27 :=
  ⟨⟨1, 0, fun h ↦ by injection h with h0; exact one_ne_zero h0⟩⟩

/-- Commutative ring structure on `F27`. -/
local instance instCommRingF27 : CommRing F27 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp <;> ring
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  natCast n := ⟨n, 0, 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp <;> ring
  zsmul_neg' n a := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  intCast n := ⟨n, 0, 0⟩
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Cubic norm $N_{\mathbb{F}_{27}/\mathbb{F}_3}(a)$ of `a : F27`. -/
def f27Norm (a : F27) : ZMod 3 :=
  let b₀ := (a.c₀ + a.c₂) ^ 2 - a.c₁ * (a.c₁ - a.c₂)
  let b₁ := a.c₂ * (a.c₁ - a.c₂) - a.c₁ * (a.c₀ + a.c₂)
  let b₂ := a.c₁ ^ 2 - a.c₂ * (a.c₀ + a.c₂)
  a.c₀ * b₀ - a.c₁ * b₂ - a.c₂ * b₁

/-- Multiplicative inverse $a \mapsto N(a) \cdot \mathrm{adj}(a)$ on `F27`. -/
def f27Inv (a : F27) : F27 :=
  let n := f27Norm a
  let b₀ := (a.c₀ + a.c₂) ^ 2 - a.c₁ * (a.c₁ - a.c₂)
  let b₁ := a.c₂ * (a.c₁ - a.c₂) - a.c₁ * (a.c₀ + a.c₂)
  let b₂ := a.c₁ ^ 2 - a.c₂ * (a.c₀ + a.c₂)
  ⟨n * b₀, n * b₁, n * b₂⟩

private lemma f27_mul_f27Inv (a : F27) : a * f27Inv a = ⟨f27Norm a ^ 2, 0, 0⟩ := by
  ext <;> simp [f27Inv, f27Norm] <;> ring

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 :=
  match z with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma f27Norm_ne_zero {a : F27} (ha : a ≠ 0) : f27Norm a ≠ 0 := by
  rcases a with ⟨c₀, c₁, c₂⟩
  rcases zmod3_cases c₀ with rfl | rfl | rfl <;>
    rcases zmod3_cases c₁ with rfl | rfl | rfl <;>
    rcases zmod3_cases c₂ with rfl | rfl | rfl
  · exact absurd rfl ha
  all_goals decide

/-- Field structure on `F27` modulo $\alpha^3 - \alpha + 1$. -/
instance instFieldF27 : Field F27 where
  toCommRing := instCommRingF27
  exists_pair_ne := ⟨1, 0, one_ne_zero⟩
  inv := f27Inv
  mul_inv_cancel a ha := by
    change a * f27Inv a = 1
    rw [f27_mul_f27Inv]
    have hne : f27Norm a ≠ 0 := f27Norm_ne_zero ha
    have hsq : f27Norm a ^ 2 = 1 := by
      rcases zmod3_cases (f27Norm a) with h | h | h
      · exact absurd h hne
      · rw [h]; decide
      · rw [h]; decide
    rw [hsq]; rfl
  inv_zero := by
    change f27Inv ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩
    simp [f27Inv, f27Norm]
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

end F27Setup

@[simp] private lemma f27_mul_c₀ (a b : F27) :
    (a * b).c₀ = a.c₀ * b.c₀ - a.c₁ * b.c₂ - a.c₂ * b.c₁ := rfl
@[simp] private lemma f27_mul_c₁ (a b : F27) :
    (a * b).c₁ = a.c₀ * b.c₁ + a.c₁ * b.c₀ + a.c₁ * b.c₂ + a.c₂ * b.c₁ - a.c₂ * b.c₂ := rfl
@[simp] private lemma f27_mul_c₂ (a b : F27) :
    (a * b).c₂ = a.c₀ * b.c₂ + a.c₁ * b.c₁ + a.c₂ * b.c₀ + a.c₂ * b.c₂ := rfl
@[simp] private lemma f27_zero_c₀_pub : (0 : F27).c₀ = 0 := rfl
@[simp] private lemma f27_zero_c₁_pub : (0 : F27).c₁ = 0 := rfl
@[simp] private lemma f27_zero_c₂_pub : (0 : F27).c₂ = 0 := rfl
@[simp] private lemma f27_natCast_c₀ (n : ℕ) : (n : F27).c₀ = n := rfl
@[simp] private lemma f27_natCast_c₁ (n : ℕ) : (n : F27).c₁ = 0 := rfl
@[simp] private lemma f27_natCast_c₂ (n : ℕ) : (n : F27).c₂ = 0 := rfl

/-- Cardinality of `F27` is $27$. -/
theorem card_F27 : Fintype.card F27 = 27 := by
  rw [Fintype.card_congr f27Equiv, Fintype.card_prod, Fintype.card_prod, ZMod.card]

/-- `F27` has characteristic $3$. -/
instance instCharPF27 : CharP F27 3 where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have h0 : (n : F27).c₀ = (0 : F27).c₀ := congrArg F27.c₀ h
      simp only [f27_natCast_c₀, f27_zero_c₀_pub] at h0
      exact (ZMod.natCast_eq_zero_iff n 3).mp h0
    · intro hdvd
      ext
      · simp [(ZMod.natCast_eq_zero_iff n 3).mpr hdvd]
      · simp
      · simp

/-- Canonical $\mathbb{F}_3$-algebra structure on `F27`. -/
instance instAlgebraZMod3F27 : Algebra (ZMod 3) F27 := ZMod.algebra F27 3

/-- `ringChar F27 = 3`. -/
theorem ringChar_F27 : ringChar F27 = 3 :=
  ringChar.eq_iff.mpr instCharPF27

/-- Over both $\mathbb{F}_3$ and $\mathbb{F}_{27}$, $-1$ is a non-square ($\eta(-1) = -1$). -/
theorem quadChar_neg_one_zmod3_and_F27 :
    quadChar (ZMod 3) (-1) = -1 ∧ quadChar F27 (-1) = -1 := by
  refine ⟨?_, ?_⟩
  · exact (quadChar_neg_one_eq_neg_one_iff_mod_four).mpr (by rw [ZMod.card])
  · exact (quadChar_neg_one_eq_neg_one_iff_mod_four).mpr (by rw [card_F27])

private lemma zmod3_stdAddChar_one :
    ZMod.stdAddChar (1 : ZMod 3) = -1 / 2 + Real.sqrt 3 / 2 * Complex.I := by
  have h := ZMod.stdAddChar_coe (N := 3) 1
  simp only [Int.cast_one, mul_one] at h
  rw [h, show 2 * (Real.pi : ℂ) * Complex.I / (3 : ℕ) =
      (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin]; push_cast; ring

private lemma zmod3_stdAddChar_two :
    ZMod.stdAddChar (2 : ZMod 3) = -1 / 2 - Real.sqrt 3 / 2 * Complex.I := by
  have h := ZMod.stdAddChar_coe (N := 3) (-1)
  have h2 : ((-1 : ℤ) : ZMod 3) = 2 := by decide
  rw [h2] at h
  rw [h, show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) / (3 : ℕ) =
      (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin]; push_cast; ring

/-- Exact trace of $x = c_0 + c_1 \alpha + c_2 \alpha^2 \in \mathbb{F}_{27}$ to $\mathbb{F}_3$:
$\mathrm{Tr}_{\mathbb{F}_{27}/\mathbb{F}_3}(x) = -c_2$. -/
private lemma trace_F27_eq (x : F27) :
    Algebra.trace (ZMod 3) F27 x = -x.c₂ := by
  have halg : ∀ c : ZMod 3, algebraMap (ZMod 3) F27 c = ⟨c, 0, 0⟩ := fun c ↦ by
    have hc : c = 0 ∨ c = 1 ∨ c = 2 :=
      match c with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => Or.inr (Or.inr rfl)
    rcases hc with rfl | rfl | rfl
    · rw [map_zero]; rfl
    · rw [map_one]; rfl
    · rw [show (2 : ZMod 3) = 1 + 1 from rfl, map_add, map_one]; ext <;> rfl
  let e : F27 ≃ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
    { toFun := fun y i ↦ match i with | 0 => y.c₀ | 1 => y.c₁ | 2 => y.c₂
      invFun := fun v ↦ ⟨v 0, v 1, v 2⟩
      left_inv := fun y ↦ by ext <;> rfl
      right_inv := fun v ↦ by ext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
      map_add' := fun a b ↦ by ext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
      map_smul' := fun c a ↦ by
        rw [Algebra.smul_def, halg c]
        ext i; match i with
        | 0 => change (⟨c, 0, 0⟩ * a).c₀ = c * a.c₀; simp
        | 1 => change (⟨c, 0, 0⟩ * a).c₁ = c * a.c₁; simp
        | 2 => change (⟨c, 0, 0⟩ * a).c₂ = c * a.c₂; simp }
  let b : Module.Basis (Fin 3) (ZMod 3) F27 := (Pi.basisFun (ZMod 3) (Fin 3)).map e.symm
  rw [Algebra.trace_eq_matrix_trace b x, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', b, Module.Basis.map_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_apply,
    Pi.basisFun_repr]
  have hb0 : e.symm (Pi.single 0 1) = (⟨1, 0, 0⟩ : F27) := rfl
  have hb1 : e.symm (Pi.single 1 1) = (⟨0, 1, 0⟩ : F27) := rfl
  have hb2 : e.symm (Pi.single 2 1) = (⟨0, 0, 1⟩ : F27) := rfl
  rw [hb0, hb1, hb2]
  change (x * ⟨1, 0, 0⟩).c₀ + (x * ⟨0, 1, 0⟩).c₁ + (x * ⟨0, 0, 1⟩).c₂ = -x.c₂
  simp only [f27_mul_c₀, f27_mul_c₁, f27_mul_c₂]
  rw [show x.c₀ * 1 - x.c₁ * 0 - x.c₂ * 0 +
      (x.c₀ * 1 + x.c₁ * 0 + x.c₁ * 0 + x.c₂ * 1 - x.c₂ * 0) +
      (x.c₀ * 1 + x.c₁ * 0 + x.c₂ * 0 + x.c₂ * 1) =
      (3 : ZMod 3) * x.c₀ + (2 : ZMod 3) * x.c₂ by ring,
    show (3 : ZMod 3) = 0 from rfl, show (2 : ZMod 3) = -1 from rfl]
  ring

private lemma canonicalAddChar_F27_apply (x : F27) :
    canonicalAddChar F27 x = ZMod.stdAddChar (-x.c₂) := by
  have hrc : ringChar F27 = 3 := ringChar_F27
  let _ : CharP F27 (ringChar F27) := ringChar.charP F27
  have hprime : (ringChar F27).Prime := hrc.symm ▸ (by decide : Nat.Prime 3)
  let _ : NeZero (ringChar F27) := ⟨hprime.ne_zero⟩
  let _ : Algebra (ZMod (ringChar F27)) F27 := ZMod.algebra F27 (ringChar F27)
  rw [canonicalAddChar_apply, AddChar.FiniteField.stdAddChar_apply]
  have hcast : ∀ (n : ℕ) [NeZero n] (instA : Algebra (ZMod n) F27), n = 3 →
      ZMod.stdAddChar (@Algebra.trace (ZMod n) F27 _ _ instA x) = ZMod.stdAddChar (-x.c₂) := by
    intro n _ instA hn3
    subst hn3
    have hA : instA = instAlgebraZMod3F27 := Subsingleton.elim _ _
    subst hA
    rw [trace_F27_eq]
  exact hcast (ringChar F27) _ hrc

/-- Exact evaluation of the standard Gauss sum over $\mathbb{F}_3$:
$\mathcal{G}(\eta, \chi_{\mathbb{F}_3}) = i \sqrt{3}$, with imaginary part $\sqrt{3} > 0$. -/
theorem stdGaussSum_zmod3_eq :
    stdGaussSum (canonicalAddChar (ZMod 3)) = Complex.I * Real.sqrt 3 ∧
      (stdGaussSum (canonicalAddChar (ZMod 3))).im = Real.sqrt 3 := by
  have hrc : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have hsum := sum_addChar_quad_mul hrc (isPrimitive_canonicalAddChar (ZMod 3))
    (a := (1 : ZMod 3)) one_ne_zero
  have h1 : quadChar (ZMod 3) 1 = 1 := quadChar_apply_of_isSquare one_ne_zero IsSquare.one
  rw [← quadChar_apply, h1, Int.cast_one, one_mul] at hsum
  have heq : stdGaussSum (canonicalAddChar (ZMod 3)) =
      ZMod.stdAddChar ((0 : ZMod 3) ^ 2) + ZMod.stdAddChar ((1 : ZMod 3) ^ 2) +
        ZMod.stdAddChar ((2 : ZMod 3) ^ 2) := by
    rw [← hsum]
    have hs : ∑ t : ZMod 3, canonicalAddChar (ZMod 3) (1 * t ^ 2) =
        ∑ t : ZMod 3, ZMod.stdAddChar (t ^ 2) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [one_mul, canonicalAddChar_apply, AddChar.FiniteField.stdAddChar_zmod_apply]
    rw [hs]
    exact Fin.sum_univ_three (fun t : ZMod 3 ↦ ZMod.stdAddChar (t ^ 2))
  have ht0 : ((0 : ZMod 3) ^ 2) = 0 := by decide
  have ht1 : ((1 : ZMod 3) ^ 2) = 1 := by decide
  have ht2 : ((2 : ZMod 3) ^ 2) = 1 := by decide
  rw [ht0, ht1, ht2, AddChar.map_zero_eq_one, zmod3_stdAddChar_one] at heq
  have hval : stdGaussSum (canonicalAddChar (ZMod 3)) = Complex.I * Real.sqrt 3 := by
    rw [heq]; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  simp

/-- Exact evaluation of the standard Gauss sum over $\mathbb{F}_{27}$:
$\mathcal{G}(\eta, \chi_{\mathbb{F}_{27}}) = -i \sqrt{27}$, with imaginary part $-\sqrt{27} < 0$. -/
theorem stdGaussSum_F27_eq :
    stdGaussSum (canonicalAddChar F27) = -Complex.I * Real.sqrt 27 ∧
      (stdGaussSum (canonicalAddChar F27)).im = -Real.sqrt 27 := by
  have hrc : ringChar F27 ≠ 2 := by rw [ringChar_F27]; norm_num
  have hsum := sum_addChar_quad_mul hrc (isPrimitive_canonicalAddChar F27)
    (a := (1 : F27)) one_ne_zero
  have h1 : quadChar F27 1 = 1 := quadChar_apply_of_isSquare one_ne_zero IsSquare.one
  rw [← quadChar_apply, h1, Int.cast_one, one_mul] at hsum
  have hc2_sq : ∀ x : F27, -(x ^ 2).c₂ = -(2 * x.c₀ * x.c₂ + x.c₁ ^ 2 + x.c₂ ^ 2) := fun x ↦ by
    rw [sq, f27_mul_c₂]; ring
  have heq : stdGaussSum (canonicalAddChar F27) =
      ∑ p : ZMod 3 × ZMod 3 × ZMod 3,
        ZMod.stdAddChar (-(2 * p.1 * p.2.2 + p.2.1 ^ 2 + p.2.2 ^ 2)) := by
    rw [← hsum]
    refine Fintype.sum_equiv f27Equiv
      (fun x : F27 ↦ canonicalAddChar F27 (1 * x ^ 2))
      (fun p : ZMod 3 × ZMod 3 × ZMod 3 ↦
        ZMod.stdAddChar (-(2 * p.1 * p.2.2 + p.2.1 ^ 2 + p.2.2 ^ 2)))
      fun x ↦ ?_
    rw [one_mul, canonicalAddChar_F27_apply, hc2_sq]
    rfl
  simp_rw [Fintype.sum_prod_type] at heq
  have hsum3 : ∀ g : ZMod 3 → ℂ, ∑ a : ZMod 3, g a = g 0 + g 1 + g 2 :=
    fun g ↦ Fin.sum_univ_three g
  simp only [hsum3] at heq
  have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hval : stdGaussSum (canonicalAddChar F27) = -Complex.I * Real.sqrt 27 := by
    rw [heq]
    simp only [mul_zero, zero_mul, add_zero, zero_add, zero_pow (by decide : 2 ≠ 0), one_pow,
      mul_one, one_mul, show (2 : ZMod 3) * 2 = 1 from rfl, show (2 : ZMod 3) ^ 2 = 1 from rfl,
      show (1 : ZMod 3) + 1 = 2 from rfl, show (2 : ZMod 3) + 1 = 0 from rfl,
      show -(0 : ZMod 3) = 0 from rfl, show -(1 : ZMod 3) = 2 from rfl,
      show -(2 : ZMod 3) = 1 from rfl, AddChar.map_zero_eq_one, zmod3_stdAddChar_one,
      zmod3_stdAddChar_two]
    rw [h27, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  simp

/-- Counterexample on $\Omega_4$ in even dimension $d = 2$ refuting any uniform sign/branch
formula in terms of $\eta(-1)^{(d-1)/2}$: both $\mathbb{F}_3$ and $\mathbb{F}_{27}$ satisfy
$\mathrm{char}\,F = 3 \ne 2$, $|F| \equiv 3 \pmod{4}$, and $\eta(-1) = -1$, yet at
$m = (0, 1, 0, 0) \in \Omega_4$, $(d\sigma)^\vee(m)$ has strictly positive imaginary part over
$\mathbb{F}_3$ and strictly negative imaginary part over $\mathbb{F}_{27}$. -/
theorem erratum_promain_omega4_even_dim_counterexample :
    let m3 : Fin (2 * 2) → ZMod 3 := ![0, 1, 0, 0]
    let m27 : Fin (2 * 2) → F27 := ![0, 1, 0, 0]
    ringChar (ZMod 3) ≠ 2 ∧ ringChar F27 ≠ 2 ∧
      Fintype.card (ZMod 3) % 4 = 3 ∧ Fintype.card F27 % 4 = 3 ∧
      quadChar (ZMod 3) (-1) = -1 ∧ quadChar F27 (-1) = -1 ∧
      m3 ∈ omega4 (ZMod 3) 2 (by decide) ∧ m27 ∈ omega4 F27 2 (by decide) ∧
      0 < (flatDiskExt (canonicalAddChar (ZMod 3)) 2 1 m3).im ∧
      (flatDiskExt (canonicalAddChar F27) 2 1 m27).im < 0 := by
  intro m3 m27
  have hrc3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have hrc27 : ringChar F27 ≠ 2 := by rw [ringChar_F27]; norm_num
  have hm3 : m3 ∈ omega4 (ZMod 3) 2 (by decide) := by
    rw [mem_omega4_iff]; decide
  have hm27 : m27 ∈ omega4 F27 2 (by decide) := by
    rw [mem_omega4_iff]
    refine ⟨by decide, by decide, fun i ↦ ?_⟩
    fin_cases i; decide
  have heval3 : flatDiskExt (canonicalAddChar (ZMod 3)) 2 1 m3 =
      (3 : ℂ)⁻¹ * (Complex.I * Real.sqrt 3) := by
    have h4 := flatDisk_surfaceFourier_omega4 hrc3 (isPrimitive_canonicalAddChar (ZMod 3)) _ hm3
    have hmd : (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m3).1.2 = 1 := by
      rw [flatDiskCoordEquiv_apply_fst_snd]; rfl
    have hα : (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m3).1.1 = 0 := by
      ext i; fin_cases i; rw [flatDiskCoordEquiv_apply_fst_fst]; rfl
    have hη : quadChar (ZMod 3) 1 = 1 := quadChar_apply_of_isSquare one_ne_zero IsSquare.one
    rw [hmd, hα, hη, dotProd_zero_left, zero_div, neg_zero, AddChar.map_zero_eq_one, mul_one,
      Int.cast_one, pow_one, mul_one, ZMod.card, stdGaussSum_zmod3_eq.1] at h4
    simpa using h4
  have heval27 : flatDiskExt (canonicalAddChar F27) 2 1 m27 =
      (27 : ℂ)⁻¹ * (-Complex.I * Real.sqrt 27) := by
    have h4 := flatDisk_surfaceFourier_omega4 hrc27 (isPrimitive_canonicalAddChar F27) _ hm27
    have hmd : (flatDiskCoordEquiv F27 (by decide : 1 ≤ 2) m27).1.2 = 1 := by
      rw [flatDiskCoordEquiv_apply_fst_snd]; rfl
    have hα : (flatDiskCoordEquiv F27 (by decide : 1 ≤ 2) m27).1.1 = 0 := by
      funext i; fin_cases i; rw [flatDiskCoordEquiv_apply_fst_fst]; rfl
    have hη : quadChar F27 1 = 1 := quadChar_apply_of_isSquare one_ne_zero IsSquare.one
    rw [hmd, hα, hη, dotProd_zero_left, zero_div, neg_zero, AddChar.map_zero_eq_one, mul_one,
      Int.cast_one, pow_one, mul_one, card_F27, stdGaussSum_F27_eq.1] at h4
    simpa using h4
  have him3 : 0 < (flatDiskExt (canonicalAddChar (ZMod 3)) 2 1 m3).im := by
    rw [heval3, show (3 : ℂ)⁻¹ = ((3⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have him27 : (flatDiskExt (canonicalAddChar F27) 2 1 m27).im < 0 := by
    rw [heval27, show (27 : ℂ)⁻¹ = ((27⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_add]
    have hs : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  refine ⟨hrc3, hrc27, by rw [ZMod.card], by rw [card_F27],
    quadChar_neg_one_zmod3_and_F27.1, quadChar_neg_one_zmod3_and_F27.2, hm3, hm27, him3, him27⟩

/-- Concrete evaluation witness over $\mathbb{F}_3$ ($d = 2$) across all six partition regions
$\Omega_0, \dots, \Omega_5$. -/
theorem flatDisk_surfaceFourier_eval_zmod3 :
    let e := canonicalAddChar (ZMod 3)
    let m0 : Fin (2 * 2) → ZMod 3 := ![0, 0, 0, 0]
    let m1 : Fin (2 * 2) → ZMod 3 := ![1, 0, 0, 0]
    let m2 : Fin (2 * 2) → ZMod 3 := ![1, 0, 1, 1]
    let m3 : Fin (2 * 2) → ZMod 3 := ![0, 1, 1, 0]
    let m4 : Fin (2 * 2) → ZMod 3 := ![0, 1, 0, 0]
    let m5 : Fin (2 * 2) → ZMod 3 := ![1, 1, 1, 1]
    m0 ∈ omega0 (ZMod 3) 2 (by decide) ∧ flatDiskExt e 2 1 m0 = 1 ∧
      m1 ∈ omega1 (ZMod 3) 2 (by decide) ∧ flatDiskExt e 2 1 m1 = 0 ∧
      m2 ∈ omega2 (ZMod 3) 2 (by decide) ∧
        flatDiskExt e 2 1 m2 = (3 : ℂ)⁻¹ * e 2 ∧
      m3 ∈ omega3 (ZMod 3) 2 (by decide) ∧ flatDiskExt e 2 1 m3 = 0 ∧
      m4 ∈ omega4 (ZMod 3) 2 (by decide) ∧
        flatDiskExt e 2 1 m4 = (3 : ℂ)⁻¹ * stdGaussSum e ∧
      m5 ∈ omega5 (ZMod 3) 2 (by decide) ∧
        flatDiskExt e 2 1 m5 = (3 : ℂ)⁻¹ := by
  intro e m0 m1 m2 m3 m4 m5
  have hrc : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have he : e.IsPrimitive := isPrimitive_canonicalAddChar (ZMod 3)
  have hm0 : m0 ∈ omega0 (ZMod 3) 2 (by decide) := by rw [mem_omega0_iff]; decide
  have hm1 : m1 ∈ omega1 (ZMod 3) 2 (by decide) := by rw [mem_omega1_iff]; decide
  have hm2 : m2 ∈ omega2 (ZMod 3) 2 (by decide) := by rw [mem_omega2_iff]; decide
  have hm3 : m3 ∈ omega3 (ZMod 3) 2 (by decide) := by rw [mem_omega3_iff]; decide
  have hm4 : m4 ∈ omega4 (ZMod 3) 2 (by decide) := by rw [mem_omega4_iff]; decide
  have hm5 : m5 ∈ omega5 (ZMod 3) 2 (by decide) := by rw [mem_omega5_iff]; decide
  have he0 : flatDiskExt e 2 1 m0 = 1 := flatDisk_surfaceFourier_omega0 e (by decide) hm0
  have he1 : flatDiskExt e 2 1 m1 = 0 := flatDisk_surfaceFourier_omega1 he (by decide) hm1
  have he2 : flatDiskExt e 2 1 m2 = (3 : ℂ)⁻¹ * e 2 := by
    have h := flatDisk_surfaceFourier_omega2 he (by decide : 1 ≤ 2) hm2
    have harg : -(dotProd (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m2).1.1
          (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m2).2.1 /
        (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m2).2.2) = 2 := by
      simp only [dotProd_def, flatDiskCoordEquiv_apply_fst_fst,
        flatDiskCoordEquiv_apply_snd_fst, flatDiskCoordEquiv_apply_snd_snd]
      change -(m2 0 * m2 2 / m2 3) = 2
      rw [show m2 0 = 1 from rfl, show m2 2 = 1 from rfl, show m2 3 = 1 from rfl,
        mul_one, div_one]
      rfl
    rw [harg, ZMod.card] at h
    simpa using h
  have he3 : flatDiskExt e 2 1 m3 = 0 := flatDisk_surfaceFourier_omega3 he (by decide) hm3
  have he4 : flatDiskExt e 2 1 m4 = (3 : ℂ)⁻¹ * stdGaussSum e := by
    have h := flatDisk_surfaceFourier_omega4 hrc he (by decide : 1 ≤ 2) hm4
    have hmd : (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m4).1.2 = 1 := by
      rw [flatDiskCoordEquiv_apply_fst_snd]; rfl
    have hα : (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m4).1.1 = 0 := by
      ext i; fin_cases i; rw [flatDiskCoordEquiv_apply_fst_fst]; rfl
    have hη : quadChar (ZMod 3) 1 = 1 := quadChar_apply_of_isSquare one_ne_zero IsSquare.one
    rw [hmd, hα, hη, dotProd_zero_left, zero_div, neg_zero, AddChar.map_zero_eq_one, mul_one,
      Int.cast_one, pow_one, mul_one, ZMod.card] at h
    simpa using h
  have he5 : flatDiskExt e 2 1 m5 = (3 : ℂ)⁻¹ := by
    have h := flatDisk_surfaceFourier_omega5 hrc he (by decide : 1 ≤ 2) hm5
    have harg : (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m5).1.2 *
          dotProd (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m5).2.1
            (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m5).2.1 /
          (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m5).2.2 ^ 2 -
        dotProd (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m5).1.1
          (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m5).2.1 /
          (flatDiskCoordEquiv (ZMod 3) (by decide : 1 ≤ 2) m5).2.2 = 0 := by
      simp only [dotProd_def, flatDiskCoordEquiv_apply_fst_fst,
        flatDiskCoordEquiv_apply_fst_snd, flatDiskCoordEquiv_apply_snd_fst,
        flatDiskCoordEquiv_apply_snd_snd]
      change m5 1 * (m5 2 * m5 2) / m5 3 ^ 2 - m5 0 * m5 2 / m5 3 = 0
      rw [show m5 0 = 1 from rfl, show m5 1 = 1 from rfl, show m5 2 = 1 from rfl,
        show m5 3 = 1 from rfl]
      ring
    rw [harg, AddChar.map_zero_eq_one, mul_one, ZMod.card] at h
    simpa using h
  exact ⟨hm0, he0, hm1, he1, hm2, he2, hm3, he3, hm4, he4, hm5, he5⟩

end ErratumAndWitnesses

end Papers.arxiv_2208_07784
