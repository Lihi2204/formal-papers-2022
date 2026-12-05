module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Martinian, Andrés R. Vindas-Meléndez,
   "On the critical group of hinge graphs", arXiv:2210.01793, https://arxiv.org/abs/2210.01793.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01793.HingeGraph

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Matrix Cokernel Equivalence, Determinant, and Spanning Tree Formulas

This module reduces the critical group of any hinge graph `hingeGraph k` (`∀ i, 3 ≤ k i`) to the
integer cokernel of the `n × n` matrix `hingeCoreMatrix k = diag(k_0 - 1, …, k_{n-1} - 1) + J`,
computes its closed-form determinant, and derives the general and same-base spanning tree counts
and cycle-attachment recurrence for *On the critical group of hinge graphs* (`arXiv:2210.01793v3`)
by Aren Martinian and Andrés R. Vindas-Meléndez, under standard Lean axioms:

1. **Core matrix and cycle-sweep reduction (`hingeCoreMatrix`, `hingeSweepVec`,
   `hingeSweepVec_lapMatrix_mulVec`, `mem_range_lapMatrix_hingeGraph_iff`,
   `divisorEquiv_zero_iff_hingeSweepVec`)**:
   the telescoping Laplacian sweep identity and exact characterization of the integer Laplacian
   column space via Dirichlet potentials along internal cycle paths.
2. **Core determinant (`det_diagonal_add_ones`, `det_hingeCoreMatrix`,
   `det_hingeCoreMatrix_pos`)**:
   closed-form determinant `(∏ i, (k i - 1)) + ∑ i, ∏_{j ≠ i} (k j - 1)`.
3. **Critical group isomorphism (`hingeCokernelLinearEquiv`, `hingeCriticalGroupEquiv`)**:
   explicit additive isomorphism `(hingeGraph k).criticalGroup ≃+ (hingeCoreMatrix k).intCokernel`
   and images of `hingeDeltaDiv`, `hingeEpsilonDiv`, `hingeEtaDiv`, and `hingeEtaAdjDiv`.
4. **Spanning tree counts and attachment recurrence (`spanningTreeCount_hingeGraph`,
   `spanningTreeCount_hingeGraph_snoc`, `spanningTreeCount_sameBaseHingeGraph`)**.

## Main declarations

* `Papers.«arxiv-2210.01793».hingeCoreMatrix`, `Papers.«arxiv-2210.01793».hingeSweepVec`,
  `Papers.«arxiv-2210.01793».divisorEquiv_zero_iff_hingeSweepVec`.
* `Papers.«arxiv-2210.01793».det_diagonal_add_ones`,
  `Papers.«arxiv-2210.01793».det_hingeCoreMatrix`.
* `Papers.«arxiv-2210.01793».hingeCokernelLinearEquiv`,
  `Papers.«arxiv-2210.01793».hingeCriticalGroupEquiv`,
  `Papers.«arxiv-2210.01793».hingeCriticalGroupEquiv_toCriticalGroup`.
* `Papers.«arxiv-2210.01793».spanningTreeCount_hingeGraph`,
  `Papers.«arxiv-2210.01793».spanningTreeCount_hingeGraph_snoc`,
  `Papers.«arxiv-2210.01793».spanningTreeCount_sameBaseHingeGraph`.

## Source correspondence

* Section 3 (Theorem 3.1, `\label{thm:order}`, `arxiv.tex:391-453`, Figures 2–3) and Section 4
  (Theorem 4.1, `\label{thm:general_order}`, `arxiv.tex:704-732`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_01793

open Finset Matrix SimpleGraph

/-! ### 1. Core Matrix and Cycle-Sweep Exactness -/

/-- The core `n × n` integer matrix `diag(k_0 - 1, …, k_{n-1} - 1) + J` governing the critical
group of `hingeGraph k`. -/
def hingeCoreMatrix {n : ℕ} (k : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun i ↦ (k i - 1 : ℤ)) + Matrix.of fun _ _ ↦ 1

/-- Definitional equation for `hingeCoreMatrix`. -/
theorem hingeCoreMatrix_def {n : ℕ} (k : Fin n → ℕ) :
    hingeCoreMatrix k = Matrix.diagonal (fun i ↦ (k i - 1 : ℤ)) + Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `hingeCoreMatrix`. -/
@[simp] theorem hingeCoreMatrix_apply {n : ℕ} (k : Fin n → ℕ) (i j : Fin n) :
    hingeCoreMatrix k i j = (if i = j then (k i - 1 : ℤ) else 0) + 1 := by
  simp [hingeCoreMatrix_def, Matrix.diagonal_apply]

/-- `hingeCoreMatrix k` is symmetric. -/
theorem isSymm_hingeCoreMatrix {n : ℕ} (k : Fin n → ℕ) : (hingeCoreMatrix k).IsSymm := by
  ext i j; simp only [transpose_apply, hingeCoreMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp [hij, hij.symm]

/-- Cycle-sweep map sending a divisor `D : HingeVertex k → ℤ` to the vector in `Fin n → ℤ` whose
`i`-th entry weights internal vertices on cycle `i` by `(k i - 2 - s)` and subtracts `D hingeX`. -/
def hingeSweepVec {n : ℕ} (k : Fin n → ℕ) (D : HingeVertex k → ℤ) : Fin n → ℤ :=
  fun i ↦ (∑ s : Fin (k i - 2), (k i - 2 - s.val : ℤ) * D (cycleInternal i s)) - D hingeX

/-- Definitional equation for `hingeSweepVec`. -/
theorem hingeSweepVec_def {n : ℕ} (k : Fin n → ℕ) (D : HingeVertex k → ℤ) :
    hingeSweepVec k D =
      fun i ↦ (∑ s : Fin (k i - 2), (k i - 2 - s.val : ℤ) * D (cycleInternal i s)) - D hingeX := by
  rfl

/-- Coordinatewise evaluation of `hingeSweepVec`. -/
@[simp] theorem hingeSweepVec_apply {n : ℕ} (k : Fin n → ℕ) (D : HingeVertex k → ℤ) (i : Fin n) :
    hingeSweepVec k D i =
      (∑ s : Fin (k i - 2), (k i - 2 - s.val : ℤ) * D (cycleInternal i s)) - D hingeX := by rfl

/-- `hingeSweepVec` maps the zero divisor to `0`. -/
@[simp] theorem hingeSweepVec_zero {n : ℕ} (k : Fin n → ℕ) : hingeSweepVec k 0 = 0 := by ext i; simp

/-- `hingeSweepVec` preserves divisor addition. -/
theorem hingeSweepVec_add {n : ℕ} (k : Fin n → ℕ) (D₁ D₂ : HingeVertex k → ℤ) :
    hingeSweepVec k (D₁ + D₂) = hingeSweepVec k D₁ + hingeSweepVec k D₂ := by
  ext i; simp only [hingeSweepVec_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- `hingeSweepVec` preserves divisor subtraction. -/
theorem hingeSweepVec_sub {n : ℕ} (k : Fin n → ℕ) (D₁ D₂ : HingeVertex k → ℤ) :
    hingeSweepVec k (D₁ - D₂) = hingeSweepVec k D₁ - hingeSweepVec k D₂ := by
  ext i; simp only [hingeSweepVec_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring

/-- `hingeSweepVec` commutes with negation. -/
theorem hingeSweepVec_neg {n : ℕ} (k : Fin n → ℕ) (D : HingeVertex k → ℤ) :
    hingeSweepVec k (-D) = -hingeSweepVec k D := by
  ext i; simp only [hingeSweepVec_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring

/-- `hingeSweepVec` commutes with `ℤ`-scalar multiplication. -/
theorem hingeSweepVec_smul {n : ℕ} (k : Fin n → ℕ) (c : ℤ) (D : HingeVertex k → ℤ) :
    hingeSweepVec k (c • D) = c • hingeSweepVec k D := by
  ext i; simp only [hingeSweepVec_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ by ring

private theorem dotProduct_consecutiveFiringVec {n : ℕ} (k : Fin n → ℕ) (i : Fin n)
    (D : HingeVertex k → ℤ) :
    consecutiveFiringVec k i ⬝ᵥ D =
      ∑ s : Fin (k i - 2), (k i - 2 - s.val : ℤ) * D (cycleInternal i s) := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sigma]
  simp only [consecutiveFiringVec_inl, zero_mul, add_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun s _ ↦ by simp
  · intro j _ hji; exact Finset.sum_eq_zero fun s _ ↦ by simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Telescoping Laplacian sweep identity: for every integer potential `r : HingeVertex k → ℤ`,
`hingeSweepVec k` transforms `(hingeGraph k).lapMatrix ℤ *ᵥ r` into
`hingeCoreMatrix k *ᵥ (fun j ↦ r (firstInternal j (hk j)) - r hingeX)`. -/
theorem hingeSweepVec_lapMatrix_mulVec {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i)
    (r : HingeVertex k → ℤ) :
    hingeSweepVec k ((hingeGraph k).lapMatrix ℤ *ᵥ r) =
      hingeCoreMatrix k *ᵥ (fun j ↦ r (firstInternal j (hk j)) - r hingeX) := by
  ext i; rw [hingeSweepVec_apply, ← dotProduct_consecutiveFiringVec]
  have hsymm : consecutiveFiringVec k i ⬝ᵥ ((hingeGraph k).lapMatrix ℤ *ᵥ r) =
      ((hingeGraph k).lapMatrix ℤ *ᵥ consecutiveFiringVec k i) ⬝ᵥ r := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hingeGraph k).isSymm_lapMatrix ℤ]
  have hdot : ((hingeGraph k).lapMatrix ℤ *ᵥ consecutiveFiringVec k i) ⬝ᵥ r =
      ((k i : ℤ) - 1) * r (firstInternal i (hk i)) -
        ((k i : ℤ) - 2) * r hingeX - r hingeY := by
    rw [lapMatrix_mulVec_consecutiveFiringVec k i (hk i)]
    simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
  have hlapX : ((hingeGraph k).lapMatrix ℤ *ᵥ r) hingeX =
      (n + 1 : ℤ) * r hingeX - r hingeY - ∑ j : Fin n, r (firstInternal j (hk j)) := by
    rw [SimpleGraph.lapMatrix_mulVec_apply, degree_hingeX hk, neighborFinset_hingeX hk,
      Finset.sum_insert (by simp),
      Finset.sum_image (fun a _ b _ h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1)]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (∑ x : Fin n, r (cycleInternal x ⟨0, by have := hk x; omega⟩)) =
        ∑ j : Fin n, r (firstInternal j (hk j)) from
      Finset.sum_congr rfl fun j _ ↦ by rw [firstInternal_def]]; ring
  have hcore : (hingeCoreMatrix k *ᵥ (fun j ↦ r (firstInternal j (hk j)) - r hingeX)) i =
      ((k i : ℤ) - 1) * (r (firstInternal i (hk i)) - r hingeX) +
        (∑ j : Fin n, r (firstInternal j (hk j)) - (n : ℤ) * r hingeX) := by
    rw [hingeCoreMatrix_def, add_mulVec, Pi.add_apply, mulVec_diagonal]
    simp [mulVec, dotProduct, Finset.sum_sub_distrib]
  rw [hsymm, hdot, hlapX, hcore]; ring

/-- Given any target vector `w : Fin n → ℤ` and total degree `c : ℤ`, there exists a divisor
`D : HingeVertex k → ℤ` with `∑ v, D v = c` and `hingeSweepVec k D = w`. -/
theorem exists_sum_and_hingeSweepVec_eq {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    (c : ℤ) (w : Fin n → ℤ) :
    ∃ D : HingeVertex k → ℤ, (∑ v : HingeVertex k, D v = c) ∧ hingeSweepVec k D = w := by
  let lastVert : Fin n → HingeVertex k := fun i ↦
    cycleInternal i ⟨k i - 3, by have := hk i; omega⟩
  let D : HingeVertex k → ℤ :=
    (∑ i : Fin n, w i • (Pi.single (lastVert i) (1 : ℤ) : HingeVertex k → ℤ)) +
      (c - ∑ i : Fin n, w i) • (Pi.single hingeY (1 : ℤ) : HingeVertex k → ℤ)
  refine ⟨D, ?_, ?_⟩
  · simp only [D, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]; simp [← Finset.mul_sum]
  · ext i; rw [hingeSweepVec_apply]
    have hX : D hingeX = 0 := by simp [D, lastVert, Finset.sum_apply]
    rw [hX, sub_zero]
    have hinternal : ∀ s : Fin (k i - 2),
        D (cycleInternal i s) = if s = ⟨k i - 3, by have := hk i; omega⟩ then w i else 0 := by
      intro s
      simp only [D, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (show cycleInternal (k := k) i s ≠ hingeY by simp), mul_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · simp only [lastVert, Pi.single_apply, Sum.inr.injEq, Sigma.mk.inj_iff, true_and,
          heq_eq_eq, mul_ite, mul_one, mul_zero]
      · intro j _ hji
        simp [Pi.single_eq_of_ne (show cycleInternal (k := k) i s ≠ lastVert j by
          simp [lastVert, hji.symm])]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hinternal, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have := hk i; rw [show (k i - 2 - (k i - 3 : ℕ) : ℤ) = 1 by omega, one_mul]

/-- Surjectivity of `hingeSweepVec k` restricted to degree-zero divisors. -/
theorem exists_deg_zero_and_hingeSweepVec_eq {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    (w : Fin n → ℤ) :
    ∃ D : HingeVertex k → ℤ, (∑ v : HingeVertex k, D v = 0) ∧ hingeSweepVec k D = w :=
  exists_sum_and_hingeSweepVec_eq hk 0 w

private def dirichletCyclePotential {n : ℕ} (k : Fin n → ℕ) (D : HingeVertex k → ℤ) :
    HingeVertex k → ℤ
  | Sum.inl _ => 0
  | Sum.inr ⟨i, s⟩ =>
    -∑ t : Fin (k i - 2),
      if t.val < s.val then ((s.val : ℤ) - t.val) * D (cycleInternal i t) else 0

private theorem dirichletCyclePotential_step {m : ℕ} (g : Fin m → ℤ) (s : ℕ) :
    (∑ t : Fin m, if t.val < s + 1 then (((s + 1 : ℕ) : ℤ) - t.val) * g t else 0) -
      (∑ t : Fin m, if t.val < s then ((s : ℤ) - t.val) * g t else 0) =
      ∑ t : Fin m, if t.val ≤ s then g t else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hlt : t.val < s
  · simp only [hlt, show t.val < s + 1 by omega, show t.val ≤ s by omega, ↓reduceIte,
      Nat.cast_add, Nat.cast_one]; ring
  · by_cases heq : t.val = s
    · subst heq; simp
    · simp [hlt, show ¬ t.val < s + 1 by omega, show ¬ t.val ≤ s by omega]

private theorem lapMatrix_mulVec_dirichletCyclePotential {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 3 ≤ k i) {D : HingeVertex k → ℤ} (hsum : ∑ v : HingeVertex k, D v = 0)
    (hX : D hingeX = 0) (hsweep : hingeSweepVec k D = 0) :
    (hingeGraph k).lapMatrix ℤ *ᵥ dirichletCyclePotential k D = D := by
  let r := dirichletCyclePotential k D
  have hnonY : ∀ v : HingeVertex k, v ≠ hingeY → ((hingeGraph k).lapMatrix ℤ *ᵥ r) v = D v := by
    rintro ((_ | _) | ⟨i, s⟩) hv
    · rw [SimpleGraph.lapMatrix_mulVec_apply, neighborFinset_hingeX hk,
        Finset.sum_insert (by simp),
        Finset.sum_image (fun a _ b _ h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1)]
      have hrX : r hingeX = 0 := rfl
      have hrY : r hingeY = 0 := rfl
      have hr0 : ∑ j : Fin n, r (cycleInternal j ⟨0, by have := hk j; omega⟩) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [r, dirichletCyclePotential]
      rw [hrX, hrY, hr0, hX]; ring
    · exact absurd rfl hv
    · rw [lapMatrix_mulVec_cycleInternal r i s]
      let F : ℕ → ℤ := fun u ↦
        -∑ t : Fin (k i - 2),
          if t.val < u then ((u : ℤ) - t.val) * D (cycleInternal i t) else 0
      have hrs : r (cycleInternal i s) = F s.val := rfl
      have hnext :
          (if h : s.val + 1 = k i - 2 then r hingeY
           else r (cycleInternal i ⟨s.val + 1, by have := s.isLt; omega⟩)) = F (s.val + 1) := by
        split_ifs with hlast
        · have hFm : F (s.val + 1) = 0 := by
            rw [hlast]; dsimp [F]
            have hsweep_i : hingeSweepVec k D i = 0 := congrFun hsweep i
            rw [hingeSweepVec_apply, hX, sub_zero] at hsweep_i
            have hconv : (∑ t : Fin (k i - 2),
                if t.val < k i - 2 then (((k i - 2 : ℕ) : ℤ) - t.val) * D (cycleInternal i t)
                else 0) =
                ∑ t : Fin (k i - 2), (k i - 2 - t.val : ℤ) * D (cycleInternal i t) :=
              Finset.sum_congr rfl fun t _ ↦ by
                have ht := t.isLt; have := hk i
                simp only [ht, ↓reduceIte, show ((k i - 2 : ℕ) : ℤ) = (k i : ℤ) - 2 by omega]
            rw [hconv, hsweep_i, neg_zero]
          rw [hFm]; rfl
        · rfl
      rw [hrs, hnext]
      by_cases hs0 : s.val = 0
      · have hF0 : F 0 = 0 := by simp [F]
        have hstep := dirichletCyclePotential_step (fun t ↦ D (cycleInternal i t)) 0
        have hF1 : F 1 = -D (cycleInternal i s) := by
          dsimp [F]; congr 1
          have hstep' : (∑ t : Fin (k i - 2),
              if t.val < 1 then ((1 : ℤ) - t.val) * D (cycleInternal i t) else 0) =
              ∑ t : Fin (k i - 2), if t.val ≤ 0 then D (cycleInternal i t) else 0 := by
            simpa using hstep
          rw [hstep', Finset.sum_eq_single s]
          · simp [hs0]
          · intro t _ hts; simp [show ¬ t.val ≤ 0 from fun ht ↦ hts (Fin.ext (by omega))]
          · intro hs_mem; exact absurd (Finset.mem_univ s) hs_mem
        simp [hs0, r, dirichletCyclePotential, hF0, hF1]
      · obtain ⟨u, hu⟩ : ∃ u : ℕ, s.val = u + 1 := ⟨s.val - 1, by omega⟩
        have hprev :
            (if s.val = 0 then r hingeX else r (cycleInternal i ⟨s.val - 1, by omega⟩)) = F u := by
          simp [r, dirichletCyclePotential, hu]; rfl
        rw [hprev, hu]
        have h1 := dirichletCyclePotential_step (fun t ↦ D (cycleInternal i t)) u
        have h2 := dirichletCyclePotential_step (fun t ↦ D (cycleInternal i t)) (u + 1)
        have hdiff1 : F (u + 1) - F u =
            -∑ t : Fin (k i - 2), if t.val ≤ u then D (cycleInternal i t) else 0 := by
          dsimp only [F]; linarith
        have hdiff2 : F (u + 2) - F (u + 1) =
            -∑ t : Fin (k i - 2), if t.val ≤ u + 1 then D (cycleInternal i t) else 0 := by
          dsimp only [F]; linarith
        have hsecond : (∑ t : Fin (k i - 2), if t.val ≤ u + 1 then D (cycleInternal i t) else 0) -
            (∑ t : Fin (k i - 2), if t.val ≤ u then D (cycleInternal i t) else 0) =
            D (cycleInternal i s) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
          · simp [hu]
          · intro t _ hts
            by_cases htu : t.val ≤ u
            · simp [htu, show t.val ≤ u + 1 by omega]
            · simp [htu, show ¬ t.val ≤ u + 1 from fun hle ↦ hts (Fin.ext (by omega))]
          · intro hs_mem; exact absurd (Finset.mem_univ s) hs_mem
        linarith
  ext v; by_cases hv : v = hingeY
  · subst hv
    have hsumL := (hingeGraph k).sum_lapMatrix_mulVec_eq_zero r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hingeY)] at hsumL hsum
    have herase : ∑ u ∈ Finset.univ.erase hingeY, ((hingeGraph k).lapMatrix ℤ *ᵥ r) u =
        ∑ u ∈ Finset.univ.erase hingeY, D u :=
      Finset.sum_congr rfl fun u hu ↦ hnonY u (Finset.ne_of_mem_erase hu)
    linarith
  · exact hnonY v hv

/-- Exact characterization of the integer Laplacian image on `hingeGraph k` via degree zero and
`hingeCoreMatrix k`. -/
theorem mem_range_lapMatrix_hingeGraph_iff {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    (D : HingeVertex k → ℤ) :
    D ∈ LinearMap.range ((hingeGraph k).lapMatrix ℤ).mulVecLin ↔
      (∑ v : HingeVertex k, D v = 0) ∧
        hingeSweepVec k D ∈ LinearMap.range (hingeCoreMatrix k).mulVecLin := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨(hingeGraph k).sum_lapMatrix_mulVec_eq_zero r,
      ⟨fun j ↦ r (firstInternal j (hk j)) - r hingeX,
        (hingeSweepVec_lapMatrix_mulVec k hk r).symm⟩⟩
  · rintro ⟨hsum, ⟨p, hp⟩⟩; rw [mulVecLin_apply] at hp
    let rA : HingeVertex k → ℤ :=
      ∑ j : Fin n, p j • (Pi.single (firstInternal j (hk j)) (1 : ℤ) : HingeVertex k → ℤ)
    have hrA_X : rA hingeX = 0 := by simp [rA, Finset.sum_apply]
    have hrA_first : ∀ j : Fin n, rA (firstInternal j (hk j)) = p j := fun j ↦ by
      simp only [rA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hmj
        simp [Pi.single_eq_of_ne (show firstInternal (k := k) j (hk j) ≠ firstInternal m (hk m) by
          simp [hmj.symm])]
      · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
    let DA : HingeVertex k → ℤ := D - (hingeGraph k).lapMatrix ℤ *ᵥ rA
    have hsweepA : hingeSweepVec k DA = 0 := by
      rw [hingeSweepVec_sub, hingeSweepVec_lapMatrix_mulVec k hk rA, ← hp]
      rw [show (fun j ↦ rA (firstInternal j (hk j)) - rA hingeX) = p from
        funext fun j ↦ by rw [hrA_first j, hrA_X, sub_zero], sub_self]
    have hsumA : ∑ v : HingeVertex k, DA v = 0 := by
      simp [DA, Finset.sum_sub_distrib, hsum, (hingeGraph k).sum_lapMatrix_mulVec_eq_zero]
    let rB : HingeVertex k → ℤ := -(DA hingeX) • Pi.single hingeY 1
    have hlapB_X : ((hingeGraph k).lapMatrix ℤ *ᵥ rB) hingeX = DA hingeX := by
      rw [SimpleGraph.lapMatrix_mulVec_apply, neighborFinset_hingeX hk,
        Finset.sum_insert (by simp),
        Finset.sum_image (fun a _ b _ h ↦ (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1)]
      simp [rB]
    have hsweepB : hingeSweepVec k ((hingeGraph k).lapMatrix ℤ *ᵥ rB) = 0 := by
      rw [hingeSweepVec_lapMatrix_mulVec k hk rB]
      rw [show (fun j ↦ rB (firstInternal j (hk j)) - rB hingeX) = 0 by ext j; simp [rB],
        mulVec_zero]
    let D₁ : HingeVertex k → ℤ := DA - (hingeGraph k).lapMatrix ℤ *ᵥ rB
    have hsum1 : ∑ v : HingeVertex k, D₁ v = 0 := by
      simp [D₁, Finset.sum_sub_distrib, hsumA, (hingeGraph k).sum_lapMatrix_mulVec_eq_zero]
    have hX1 : D₁ hingeX = 0 := by simp [D₁, hlapB_X]
    have hsweep1 : hingeSweepVec k D₁ = 0 := by rw [hingeSweepVec_sub, hsweepA, hsweepB, sub_self]
    have hC := lapMatrix_mulVec_dirichletCyclePotential hk hsum1 hX1 hsweep1
    refine ⟨rA + rB + dirichletCyclePotential k D₁, ?_⟩
    rw [mulVecLin_apply, mulVec_add, mulVec_add, hC]; dsimp [D₁, DA]; abel

/-- A degree-zero divisor `D` is chip-firing equivalent to `0` on `hingeGraph k` iff
`hingeSweepVec k D` lies in the column space of `hingeCoreMatrix k`. -/
theorem divisorEquiv_zero_iff_hingeSweepVec {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    {D : HingeVertex k → ℤ} (hsum : ∑ v : HingeVertex k, D v = 0) :
    (hingeGraph k).DivisorEquiv D 0 ↔
      hingeSweepVec k D ∈ LinearMap.range (hingeCoreMatrix k).mulVecLin := by
  rw [(hingeGraph k).divisorEquiv_zero_iff_mem_range_lapMatrix,
    mem_range_lapMatrix_hingeGraph_iff hk D]
  simp [hsum]

/-! ### 2. Core Matrix Determinant, Critical Group Isomorphism, and Spanning Trees -/

/-- Determinant of a diagonal matrix perturbed by the all-ones matrix `J`. -/
theorem det_diagonal_add_ones {n : ℕ} (d : Fin n → ℤ) :
    (Matrix.diagonal d + Matrix.of fun _ _ ↦ (1 : ℤ)).det =
      (∏ i, d i) + ∑ i, ∏ j ∈ Finset.univ.erase i, d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.diagonal d + Matrix.of fun _ _ ↦ (1 : ℤ)
    have hMcol0 : M = M.updateCol 0 (d 0 • Pi.single 0 (1 : ℤ) + fun _ ↦ 1) := by
      ext i j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rcases eq_or_ne i 0 with rfl | hi0 <;> simp [M, *]
      · simp [M]
    have hsplit : M.det =
        d 0 * (M.updateCol 0 (Pi.single 0 1)).det + (M.updateCol 0 (fun _ ↦ 1)).det := by
      conv_lhs => rw [hMcol0]
      rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
    let A := M.updateCol 0 (Pi.single 0 1)
    have hAdet : A.det = (∏ j : Fin n, d j.succ) +
        ∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, d j.succ := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail : ∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) * A i.succ 0 *
          (A.submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [A]
      have hsub : A.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
          Matrix.diagonal (d ∘ Fin.succ) + Matrix.of fun _ _ ↦ 1 := by
        ext i j; simp [A, M, Fin.succAbove_zero, Matrix.diagonal_apply]
      rw [htail, add_zero, show A 0 0 = 1 by simp [A], hsub, ih (d ∘ Fin.succ)]; simp
    let B := M.updateCol 0 (fun _ ↦ 1)
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      Matrix.of fun r c ↦ if r = c then 1 else if r = 0 then -1 else 0
    have hU_tri : U.IsUpperTriangular := fun r c hlt ↦ by
      have hrc : r ≠ c := ne_of_gt hlt
      have hr0 : r ≠ 0 := by rintro rfl; exact Fin.not_lt_zero c hlt
      simp [U, hrc, hr0]
    have hU_det : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular hU_tri]; simp [U]
    have hBU_tri : (B * U).IsLowerTriangular := fun r c hlt ↦ by
      have hrc : r ≠ c := ne_of_lt hlt
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
      · exact absurd hlt (Fin.not_lt_zero r)
      · rw [Matrix.mul_apply, Fin.sum_univ_succ, Finset.sum_eq_single j
          (fun k _ hkj ↦ by simp [U, (Fin.succ_injective _).ne hkj])
          (fun hj_mem ↦ absurd (Finset.mem_univ j) hj_mem)]
        simp [B, M, U, hrc, (Fin.succ_ne_zero j).symm]
    have hBdet : B.det = ∏ j : Fin n, d j.succ := by
      rw [show B.det = (B * U).det by rw [Matrix.det_mul, hU_det, mul_one],
        Matrix.det_of_isLowerTriangular (B * U) hBU_tri, Fin.prod_univ_succ]
      have h00 : (B * U) 0 0 = 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ,
          Finset.sum_eq_zero fun k _ ↦ by simp [U], add_zero]
        simp [B, U]
      have hdiag : ∀ j : Fin n, (B * U) j.succ j.succ = d j.succ := fun j ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Finset.sum_eq_single j
          (fun k _ hkj ↦ by simp [U, (Fin.succ_injective _).ne hkj])
          (fun hj_mem ↦ absurd (Finset.mem_univ j) hj_mem)]
        simp [B, M, U, (Fin.succ_ne_zero j).symm]
      rw [h00, one_mul]; exact Finset.prod_congr rfl fun j _ ↦ hdiag j
    have herase0 : ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), d j = ∏ j : Fin n, d j.succ := by
      have hmap : (Finset.univ : Finset (Fin (n + 1))).erase 0 =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩ <;> simp
      rw [hmap, Finset.prod_map]; rfl
    have heraseSucc : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i.succ, d j =
        d 0 * ∏ j ∈ Finset.univ.erase i, d j.succ := fun i ↦ by
      have h0mem : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))).erase i.succ := by
        simp [(Fin.succ_ne_zero i).symm]
      rw [← Finset.mul_prod_erase _ _ h0mem]; congr 1
      have hmap : ((Finset.univ : Finset (Fin (n + 1))).erase i.succ).erase 0 =
          (Finset.univ.erase i).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩ <;> simp [Fin.succ_inj]
      rw [hmap, Finset.prod_map]; rfl
    change M.det = _
    rw [hsplit, hAdet, hBdet, Fin.prod_univ_succ, Fin.sum_univ_succ, herase0]
    simp only [heraseSucc, ← Finset.mul_sum]; ring

/-- Closed-form determinant of `hingeCoreMatrix k`. -/
theorem det_hingeCoreMatrix {n : ℕ} (k : Fin n → ℕ) :
    (hingeCoreMatrix k).det =
      (∏ i, (k i - 1 : ℤ)) + ∑ i, ∏ j ∈ Finset.univ.erase i, (k j - 1 : ℤ) :=
  det_diagonal_add_ones (fun i ↦ (k i - 1 : ℤ))

/-- Natural-number cast form of `(hingeCoreMatrix k).det` when `∀ i, 3 ≤ k i`. -/
theorem det_hingeCoreMatrix_eq_natCast {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    (hingeCoreMatrix k).det =
      (((∏ i, (k i - 1)) + ∑ i, ∏ j ∈ Finset.univ.erase i, (k j - 1) : ℕ) : ℤ) := by
  rw [det_hingeCoreMatrix]
  have hcast : ∀ i : Fin n, (k i - 1 : ℤ) = ((k i - 1 : ℕ) : ℤ) := fun i ↦ by
    have := hk i; omega
  simp [hcast]

/-- `(hingeCoreMatrix k).det` is strictly positive whenever `∀ i, 3 ≤ k i`. -/
theorem det_hingeCoreMatrix_pos {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    0 < (hingeCoreMatrix k).det := by
  rw [det_hingeCoreMatrix_eq_natCast hk]
  have hprod : 0 < ∏ i : Fin n, (k i - 1) :=
    Finset.prod_pos fun i _ ↦ by have := hk i; omega
  exact_mod_cast Nat.add_pos_left hprod _

private def hingeAugSweepMap {n : ℕ} (k : Fin n → ℕ) :
    (HingeVertex k → ℤ) →ₗ[ℤ] ℤ × Matrix.intCokernel (hingeCoreMatrix k) where
  toFun D := (∑ v : HingeVertex k, D v, Submodule.Quotient.mk (hingeSweepVec k D))
  map_add' D₁ D₂ := Prod.ext Finset.sum_add_distrib (by rw [hingeSweepVec_add]; rfl)
  map_smul' c D := Prod.ext (by simp [← Finset.mul_sum]) (by rw [hingeSweepVec_smul]; rfl)

private theorem range_lapMatrix_eq_ker_hingeAugSweepMap {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 3 ≤ k i) :
    LinearMap.range ((hingeGraph k).lapMatrix ℤ).mulVecLin =
      LinearMap.ker (hingeAugSweepMap k) := by
  ext D
  rw [mem_range_lapMatrix_hingeGraph_iff hk D, LinearMap.mem_ker, hingeAugSweepMap]
  simp [Prod.ext_iff, Submodule.Quotient.mk_eq_zero]

private theorem surjective_hingeAugSweepMap {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    Function.Surjective (hingeAugSweepMap k) := by
  rintro ⟨c, q⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨D, hsum, hsweep⟩ := exists_sum_and_hingeSweepVec_eq hk c w
  exact ⟨D, Prod.ext hsum (congrArg Submodule.Quotient.mk hsweep)⟩

/-- `ℤ`-linear isomorphism between the full Laplacian cokernel of `hingeGraph k` and
`ℤ × Matrix.intCokernel (hingeCoreMatrix k)`. -/
noncomputable def hingeCokernelLinearEquiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i) :
    ((hingeGraph k).lapMatrix ℤ).intCokernel ≃ₗ[ℤ]
      ℤ × Matrix.intCokernel (hingeCoreMatrix k) :=
  (Submodule.quotEquivOfEq _ _ (range_lapMatrix_eq_ker_hingeAugSweepMap hk)).trans
    (LinearMap.quotKerEquivOfSurjective (hingeAugSweepMap k) (surjective_hingeAugSweepMap hk))

/-- Evaluation of `hingeCokernelLinearEquiv` on a quotient class. -/
@[simp] theorem hingeCokernelLinearEquiv_mk {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i)
    (D : HingeVertex k → ℤ) :
    hingeCokernelLinearEquiv k hk (Submodule.Quotient.mk D) =
      (∑ v : HingeVertex k, D v, Submodule.Quotient.mk (hingeSweepVec k D)) := by
  simp only [hingeCokernelLinearEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- A divisor class in `((hingeGraph k).lapMatrix ℤ).intCokernel` belongs to the critical group iff
the divisor has total degree zero. -/
theorem mem_intCriticalGroup_hingeGraph_iff {n : ℕ} {k : Fin n → ℕ}
    (D : HingeVertex k → ℤ) :
    (Submodule.Quotient.mk D : ((hingeGraph k).lapMatrix ℤ).intCokernel) ∈
        ((hingeGraph k).lapMatrix ℤ).intCriticalGroup ↔
      ∑ v : HingeVertex k, D v = 0 := by
  rw [← Submodule.mkQ_apply, (hingeGraph_connected k).mkQ_mem_intCriticalGroup_iff D,
    SimpleGraph.divisorDeg_def]

/-- Explicit additive isomorphism between `(hingeGraph k).criticalGroup` and the integer
cokernel of the `n × n` core matrix `hingeCoreMatrix k`. -/
noncomputable def hingeCriticalGroupEquiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i) :
    (hingeGraph k).criticalGroup ≃+ Matrix.intCokernel (hingeCoreMatrix k) where
  toFun x := (hingeCokernelLinearEquiv k hk x.1).2
  invFun q :=
    ⟨(hingeCokernelLinearEquiv k hk).symm (0, q), by
      rw [Matrix.mem_intCriticalGroup_iff]
      have hdet : (hingeCoreMatrix k).det ≠ 0 := (det_hingeCoreMatrix_pos hk).ne'
      have hmem : q ∈ (hingeCoreMatrix k).intCriticalGroup := by
        rw [Matrix.intCriticalGroup_eq_top_of_det_ne_zero hdet]; trivial
      obtain ⟨c, hc, hcq⟩ := (Matrix.mem_intCriticalGroup_iff _ _).mp hmem
      refine ⟨c, hc, (hingeCokernelLinearEquiv k hk).injective ?_⟩
      rw [map_zsmul, map_zero, LinearEquiv.apply_symm_apply]
      exact Prod.ext (smul_zero c) hcq⟩
  left_inv x := by
    apply Subtype.ext; dsimp only []
    obtain ⟨c, hc, hcx⟩ := (Matrix.mem_intCriticalGroup_iff _ _).mp x.2
    have himg := congrArg (hingeCokernelLinearEquiv k hk) hcx
    rw [map_zsmul, map_zero] at himg
    have hfst : (hingeCokernelLinearEquiv k hk x.1).1 = 0 :=
      (mul_eq_zero.mp (show c * (hingeCokernelLinearEquiv k hk x.1).1 = 0 from
        congrArg Prod.fst himg)).resolve_left hc
    rw [show (0, (hingeCokernelLinearEquiv k hk x.1).2) = hingeCokernelLinearEquiv k hk x.1 from
      Prod.ext hfst.symm rfl, LinearEquiv.symm_apply_apply]
  right_inv q := by simp
  map_add' x y := by
    change (hingeCokernelLinearEquiv k hk (x.1 + y.1)).2 = _
    rw [map_add]; rfl

/-- Evaluation of `hingeCriticalGroupEquiv` on the class of any degree-zero divisor `D`. -/
@[simp] theorem hingeCriticalGroupEquiv_mk {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i)
    (D : HingeVertex k → ℤ)
    (hD : (Submodule.Quotient.mk D : ((hingeGraph k).lapMatrix ℤ).intCokernel) ∈
      ((hingeGraph k).lapMatrix ℤ).intCriticalGroup) :
    hingeCriticalGroupEquiv k hk ⟨Submodule.Quotient.mk D, hD⟩ =
      Submodule.Quotient.mk (hingeSweepVec k D) := by
  simp [hingeCriticalGroupEquiv]

/-- Evaluation of `hingeCriticalGroupEquiv` on `(hingeGraph_connected k).toCriticalGroup D`. -/
@[simp] theorem hingeCriticalGroupEquiv_toCriticalGroup {n : ℕ} (k : Fin n → ℕ)
    (hk : ∀ i, 3 ≤ k i) (D : degZeroDivisors (HingeVertex k)) :
    hingeCriticalGroupEquiv k hk ((hingeGraph_connected k).toCriticalGroup D) =
      Submodule.Quotient.mk (hingeSweepVec k D.1) := by
  change (hingeCokernelLinearEquiv k hk ((hingeGraph_connected k).toCriticalGroup D).1).2 = _
  rw [(hingeGraph_connected k).coe_toCriticalGroup_apply, Submodule.mkQ_apply,
    hingeCokernelLinearEquiv_mk]

/-- `hingeSweepVec` maps `hingeDelta k` to the constant `-1` vector. -/
@[simp] theorem hingeSweepVec_hingeDelta {n : ℕ} (k : Fin n → ℕ) :
    hingeSweepVec k (hingeDelta k) = fun _ ↦ -1 := by
  ext i; simp [hingeSweepVec_apply]

/-- `hingeSweepVec` maps `hingeEpsilon k i hi` to
`hingeCoreMatrix k *ᵥ Pi.single i 1 - Pi.single i 1`. -/
theorem hingeSweepVec_hingeEpsilon {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (hi : 3 ≤ k i) :
    hingeSweepVec k (hingeEpsilon k i hi) =
      hingeCoreMatrix k *ᵥ Pi.single i 1 - Pi.single i 1 := by
  ext m; rw [hingeSweepVec_apply, Pi.sub_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem)]
  by_cases hmi : m = i
  · subst hmi; rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [firstInternal_def]; ring
    · intro s _ hs0
      have hne : cycleInternal (k := k) m s ≠ firstInternal m hi := by
        rw [firstInternal_def]; intro h
        exact hs0 (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hsum0 : ∑ s : Fin (k m - 2),
        (k m - 2 - s.val : ℤ) * hingeEpsilon k i hi (cycleInternal m s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        have hne : cycleInternal (k := k) m s ≠ firstInternal i hi := by
          rw [firstInternal_def]; intro h; exact hmi (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
        simp [hne]
    rw [hsum0]; simp [hmi]

/-- Quotient evaluation of `hingeSweepVec k (hingeEpsilon k i hi)` in
`Matrix.intCokernel (hingeCoreMatrix k)`. -/
@[simp] theorem mk_hingeSweepVec_hingeEpsilon {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (hi : 3 ≤ k i) :
    (Submodule.Quotient.mk (hingeSweepVec k (hingeEpsilon k i hi)) :
        Matrix.intCokernel (hingeCoreMatrix k)) =
      Submodule.Quotient.mk (-Pi.single i 1) := by
  rw [Submodule.Quotient.eq, hingeSweepVec_hingeEpsilon]
  exact ⟨Pi.single i 1, by rw [mulVecLin_apply]; abel⟩

/-- Quotient evaluation of `hingeSweepVec k (hingeEta k i j hi hj)` in
`Matrix.intCokernel (hingeCoreMatrix k)`. -/
@[simp] theorem mk_hingeSweepVec_hingeEta {n : ℕ} (k : Fin n → ℕ) (i j : Fin n)
    (hi : 3 ≤ k i) (hj : 3 ≤ k j) :
    (Submodule.Quotient.mk (hingeSweepVec k (hingeEta k i j hi hj)) :
        Matrix.intCokernel (hingeCoreMatrix k)) =
      Submodule.Quotient.mk (Pi.single j 1 - Pi.single i 1) := by
  rw [← hingeEpsilon_sub_hingeEpsilon_eq_hingeEta, hingeSweepVec_sub, Submodule.Quotient.mk_sub,
    mk_hingeSweepVec_hingeEpsilon, mk_hingeSweepVec_hingeEpsilon, ← Submodule.Quotient.mk_sub]
  congr 1; abel

/-- Image of `hingeDeltaDiv k` under `hingeCriticalGroupEquiv`. -/
theorem hingeCriticalGroupEquiv_hingeDeltaDiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i) :
    hingeCriticalGroupEquiv k hk ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) =
      Submodule.Quotient.mk (fun _ ↦ -1) := by simp

/-- Image of `hingeEpsilonDiv k i hi` under `hingeCriticalGroupEquiv`. -/
theorem hingeCriticalGroupEquiv_hingeEpsilonDiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i)
    (i : Fin n) (hi : 3 ≤ k i) :
    hingeCriticalGroupEquiv k hk
        ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i hi)) =
      Submodule.Quotient.mk (-Pi.single i 1) := by simp

/-- Image of `hingeEtaDiv k i j hi hj` under `hingeCriticalGroupEquiv`. -/
theorem hingeCriticalGroupEquiv_hingeEtaDiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i)
    (i j : Fin n) (hi : 3 ≤ k i) (hj : 3 ≤ k j) :
    hingeCriticalGroupEquiv k hk
        ((hingeGraph_connected k).toCriticalGroup (hingeEtaDiv k i j hi hj)) =
      Submodule.Quotient.mk (Pi.single j 1 - Pi.single i 1) := by simp

/-- Image of `hingeEtaAdjDiv k hk r` under `hingeCriticalGroupEquiv`. -/
theorem hingeCriticalGroupEquiv_hingeEtaAdjDiv {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 3 ≤ k i)
    (r : Fin (n - 1)) :
    hingeCriticalGroupEquiv k hk
        ((hingeGraph_connected k).toCriticalGroup (hingeEtaAdjDiv k hk r)) =
      Submodule.Quotient.mk
        (Pi.single ⟨r.val + 1, by omega⟩ 1 - Pi.single ⟨r.val, by omega⟩ 1) := by
  simp [hingeEtaAdj_def]

/-- Order of `(hingeGraph k).criticalGroup` when `∀ i, 3 ≤ k i`. -/
theorem natCard_criticalGroup_hingeGraph {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    Nat.card (hingeGraph k).criticalGroup =
      (∏ i, (k i - 1)) + ∑ i, ∏ j ∈ Finset.univ.erase i, (k j - 1) := by
  rw [Nat.card_congr (hingeCriticalGroupEquiv k hk).toEquiv,
    Matrix.natCard_intCokernel_of_det_ne_zero (det_hingeCoreMatrix_pos hk).ne',
    det_hingeCoreMatrix_eq_natCast hk, Int.natAbs_natCast]

/-- Closed-form number of spanning trees of `hingeGraph k` when `∀ i, 3 ≤ k i`. -/
theorem spanningTreeCount_hingeGraph {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    (hingeGraph k).spanningTreeCount =
      (∏ i, (k i - 1)) + ∑ i, ∏ j ∈ Finset.univ.erase i, (k j - 1) := by
  rw [← (hingeGraph_connected k).natCard_criticalGroup_eq_spanningTreeCount,
    natCard_criticalGroup_hingeGraph hk]

/-- Inductive spanning-tree recurrence obtained by attaching an `(n + 1)`-st cycle of length `m`
along the shared hinge edge. -/
theorem spanningTreeCount_hingeGraph_snoc {n : ℕ} {k : Fin n → ℕ} {m : ℕ}
    (hk : ∀ i, 3 ≤ k i) (hm : 3 ≤ m) :
    (hingeGraph (Fin.snoc (α := fun _ ↦ ℕ) k m)).spanningTreeCount =
      (m - 1) * (hingeGraph k).spanningTreeCount + ∏ i, (k i - 1) := by
  have hk' : ∀ j : Fin (n + 1), 3 ≤ Fin.snoc (α := fun _ ↦ ℕ) k m j := fun j ↦ by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc]; exact hk i
    · rw [Fin.snoc_last]; exact hm
  rw [spanningTreeCount_hingeGraph hk', spanningTreeCount_hingeGraph hk]
  have hprod : ∏ j : Fin (n + 1), (Fin.snoc k m j - 1) = (m - 1) * ∏ i : Fin n, (k i - 1) := by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]; simp [Fin.snoc_castSucc]
  have herase_last : ∏ l ∈ Finset.univ.erase (Fin.last n), (Fin.snoc k m l - 1) =
      ∏ i : Fin n, (k i - 1) := by
    have hmap : (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n) =
        Finset.univ.map Fin.castSuccEmb := by
      ext x; rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl <;>
        simp [Fin.castSucc_ne_last]
    rw [hmap, Finset.prod_map]; simp [Fin.snoc_castSucc]
  have herase_cast : ∀ i : Fin n,
      ∏ l ∈ Finset.univ.erase i.castSucc, (Fin.snoc k m l - 1) =
        (m - 1) * ∏ j ∈ Finset.univ.erase i, (k j - 1) := fun i ↦ by
    have hlast_mem : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase i.castSucc := by
      simp [(Fin.castSucc_ne_last i).symm]
    rw [← Finset.mul_prod_erase _ _ hlast_mem, Fin.snoc_last]; congr 1
    have hmap : ((Finset.univ : Finset (Fin (n + 1))).erase i.castSucc).erase (Fin.last n) =
        (Finset.univ.erase i).map Fin.castSuccEmb := by
      ext x; rcases Fin.eq_castSucc_or_eq_last x with ⟨j, rfl⟩ | rfl <;>
        simp [Fin.castSucc_ne_last]
    rw [hmap, Finset.prod_map]; simp [Fin.snoc_castSucc]
  rw [hprod, Fin.sum_univ_castSucc, herase_last]
  simp only [herase_cast, ← Finset.mul_sum]; ring

/-- Spanning tree count of the uniform hinge graph `sameBaseHingeGraph k n` for `1 ≤ n` and
`3 ≤ k`. -/
theorem spanningTreeCount_sameBaseHingeGraph {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    (sameBaseHingeGraph k n).spanningTreeCount = (k - 1) ^ (n - 1) * (k + n - 1) := by
  rw [spanningTreeCount_hingeGraph (fun _ ↦ hk)]
  have herase : ∀ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (k - 1) = (k - 1) ^ (n - 1) :=
    fun i ↦ by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, herase, Finset.sum_const,
    smul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  calc
    (k - 1) ^ m * (k - 1) + (m + 1) * (k - 1) ^ m
        = (k - 1) ^ m * ((k - 1) + (m + 1)) := by ring
    _ = (k - 1) ^ m * (k + (m + 1) - 1) := by
          rw [show (k - 1) + (m + 1) = k + (m + 1) - 1 by omega]

end Papers.arxiv_2210_01793
