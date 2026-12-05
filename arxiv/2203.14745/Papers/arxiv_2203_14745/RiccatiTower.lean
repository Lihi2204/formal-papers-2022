module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v1), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14745.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Section 1 & Appendices A–B: Recursive Sequences and Infinite Quasi-Conservation Tower

This module formalizes the recursive expansion coefficients `u_n`, `τ_n`, `χ_n` of Section 1
(`expan`, `anocons`) and Appendices A–B (`fsca1`, `ap:chi`) of `arXiv:2203.14745v1`, together
with an inductive formal power-series proof of the infinite tower of quasi-conservation laws.

## Main declarations

* `Papers.arxiv_2203_14745.uSeq`: recursive spatial Riccati coefficients `u_n` (`fsca1`) and
  their even/odd split (`uSeq_even_odd`).
* `Papers.arxiv_2203_14745.tauSeq`, `Papers.arxiv_2203_14745.chiSeq`: smooth division-free
  auxiliary sequence `τ_n` and anomaly coefficients `χ_n = q̄ τ_n` (`ap:chi`).
* `Papers.arxiv_2203_14745.contDiff_uSeq`, `Papers.arxiv_2203_14745.contDiff_tauSeq`,
  `Papers.arxiv_2203_14745.contDiff_chiSeq`: `C^∞` regularity of all coefficients.
* `Papers.arxiv_2203_14745.maknsAx`, `Papers.arxiv_2203_14745.maknsAt`,
  `Papers.arxiv_2203_14745.anocons`: infinite tower `∂ₜ a_x^{(n)} + ∂ₓ a_t^{(n)} = χ_{n-1}`
  for all `n : ℕ`.

## Source correspondence

* Section 1 (`sec:riccati`): formal expansions (`expan`) and infinite quasi-conservation tower
  (`anocons`) in `arXiv:2203.14745v1`.
* Appendix A (`fsca1`) and Appendix B (`ap:chi`): recursive sequences `u_n` and `χ_n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

/-! ### Recursive Sequences `u_n`, `τ_n`, `χ_n` (Appendices A–B) -/

private lemma sum_fin_succ_eq_sum_Icc (n : ℕ) (f : ℕ → ℂ) (hf0 : f 0 = 0) :
    ∑ i : Fin (n + 1), f i.1 = ∑ i ∈ Finset.Icc 1 n, f i := by
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ', hf0, add_zero]
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma sum_fin_eq_sum_Icc_pred (n : ℕ) (f : ℕ → ℂ) (hf0 : f 0 = 0) :
    ∑ i : Fin n, f i.1 = ∑ i ∈ Finset.Icc 1 (n - 1), f i := by
  rcases n with _ | n
  · simp
  · simpa using sum_fin_succ_eq_sum_Icc n f hf0

/-- Expansion coefficients `u_n` (`fsca1`) solving `∂ₓ u = -2 i ζ u + q + q̄ u²` order by order
in `ζ⁻¹`, with `u_0 = 0`, `u_1 = -(i/2) q`. -/
@[expose] noncomputable def uSeq (q qb : ℝ × ℝ → ℂ) : ℕ → ℝ × ℝ → ℂ
  | 0 => fun _ ↦ 0
  | 1 => fun p ↦ -(1 / 2 : ℂ) * I * q p
  | n + 2 => fun p ↦
    (1 / 2 : ℂ) * I *
      (-qb p * ∑ i : Fin (n + 1), uSeq q qb i.1 p * uSeq q qb (n + 1 - i.1) p +
        partialX (uSeq q qb (n + 1)) p)
termination_by n => n
decreasing_by
  all_goals
    (try have := i.isLt)
    omega

/-- Base case `u_0 = 0`. -/
@[simp]
theorem uSeq_zero (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : uSeq q qb 0 p = 0 := by
  rw [uSeq]

/-- Leading coefficient `u_1 = -(i/2) q`. -/
@[simp]
theorem uSeq_one (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    uSeq q qb 1 p = -(1 / 2 : ℂ) * I * q p := by
  rw [uSeq]

/-- Recursive step `u_{n+2}` for `n : ℕ`. -/
@[simp]
theorem uSeq_succ_succ (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    uSeq q qb (n + 2) p =
      (1 / 2 : ℂ) * I *
        (-qb p * ∑ i ∈ Finset.Icc 1 n, uSeq q qb i p * uSeq q qb (n + 1 - i) p +
          partialX (uSeq q qb (n + 1)) p) := by
  rw [uSeq]
  dsimp only
  rw [sum_fin_succ_eq_sum_Icc n (fun i ↦ uSeq q qb i p * uSeq q qb (n + 1 - i) p)
    (by rw [uSeq_zero, zero_mul])]

/-- Split of the quadratic convolution sum in `uSeq` into even and odd cases (`fsca1`). -/
theorem uSeq_even_odd (q qb : ℝ × ℝ → ℂ) {n : ℕ} (hn : 2 ≤ n) (p : ℝ × ℝ) :
    uSeq q qb n p =
      (1 / 2 : ℂ) * I *
        (-(if Even (n - 1) then qb p * uSeq q qb ((n - 1) / 2) p ^ 2 else 0) -
          2 * qb p * ∑ i ∈ (Finset.Icc 1 (n - 2)).filter (fun i ↦ 2 * i < n - 1),
            uSeq q qb i p * uSeq q qb (n - 1 - i) p +
          partialX (uSeq q qb (n - 1)) p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, uSeq_succ_succ]
  congr 1
  have hsplit : ∑ i ∈ Finset.Icc 1 m, uSeq q qb i p * uSeq q qb (m + 1 - i) p =
      (if Even (m + 1) then uSeq q qb ((m + 1) / 2) p ^ 2 else 0) +
        2 * ∑ i ∈ (Finset.Icc 1 m).filter (fun i ↦ 2 * i < m + 1),
          uSeq q qb i p * uSeq q qb (m + 1 - i) p := by
    let f : ℕ → ℂ := fun i ↦ uSeq q qb i p * uSeq q qb (m + 1 - i) p
    have hsum : ∑ i ∈ Finset.Icc 1 m, f i =
        ∑ i ∈ (Finset.Icc 1 m).filter (fun i ↦ 2 * i < m + 1), f i +
        ∑ i ∈ (Finset.Icc 1 m).filter (fun i ↦ 2 * i = m + 1), f i +
        ∑ i ∈ (Finset.Icc 1 m).filter (fun i ↦ m + 1 < 2 * i), f i := by
      have h12 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun i ↦ 2 * i ≤ m + 1) f
      have h1 := Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 m).filter (fun i ↦ 2 * i ≤ m + 1)) (fun i ↦ 2 * i < m + 1) f
      have hf1 : ((Finset.Icc 1 m).filter (fun i ↦ 2 * i ≤ m + 1)).filter (fun i ↦ 2 * i < m + 1) =
          (Finset.Icc 1 m).filter (fun i ↦ 2 * i < m + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hf2 : ((Finset.Icc 1 m).filter (fun i ↦ 2 * i ≤ m + 1)).filter
          (fun i ↦ ¬ (2 * i < m + 1)) = (Finset.Icc 1 m).filter (fun i ↦ 2 * i = m + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hf3 : (Finset.Icc 1 m).filter (fun i ↦ ¬ (2 * i ≤ m + 1)) =
          (Finset.Icc 1 m).filter (fun i ↦ m + 1 < 2 * i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hf1, hf2] at h1
      rw [hf3] at h12
      rw [← h12, ← h1]
    have hgt : ∑ i ∈ (Finset.Icc 1 m).filter (fun i ↦ m + 1 < 2 * i), f i =
        ∑ i ∈ (Finset.Icc 1 m).filter (fun i ↦ 2 * i < m + 1), f i := by
      refine Finset.sum_bij (fun i _ ↦ m + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        exact ⟨m + 1 - j, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi; dsimp [f]
        rw [show m + 1 - (m + 1 - i) = i by omega, mul_comm]
    have heq : ∑ i ∈ (Finset.Icc 1 m).filter (fun i ↦ 2 * i = m + 1), f i =
        if Even (m + 1) then uSeq q qb ((m + 1) / 2) p ^ 2 else 0 := by
      by_cases he : Even (m + 1)
      · simp only [he, ↓reduceIte]
        obtain ⟨k, hk⟩ := he
        have hfset : (Finset.Icc 1 m).filter (fun i ↦ 2 * i = m + 1) = {(m + 1) / 2} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hfset, Finset.sum_singleton]
        dsimp [f]
        rw [show m + 1 - (m + 1) / 2 = (m + 1) / 2 by omega, sq]
      · simp only [he, ↓reduceIte]
        have hfset : (Finset.Icc 1 m).filter (fun i ↦ 2 * i = m + 1) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨_, h2⟩; exact he ⟨i, by omega⟩
        rw [hfset, Finset.sum_empty]
    rw [hsum, hgt, heq]
    ring
  rw [hsplit]
  split_ifs <;> ring

/-- Divided auxiliary anomaly sequence `τ_n := χ_n / q̄` (smooth and division-free), satisfying
`τ_0 = 0` and `τ_{n+1} = -i u_{n+1} X - i q̄ ∑_{i=1}^{n-1} u_i τ_{n-i} + (i/2) ∂ₓ τ_n`. -/
@[expose] noncomputable def tauSeq (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) : ℕ → ℝ × ℝ → ℂ
  | 0 => fun _ ↦ 0
  | n + 1 => fun p ↦
    -I * uSeq q qb (n + 1) p * deformationAnomalyX V' q qb p -
      I * qb p * ∑ i : Fin n, uSeq q qb i.1 p * tauSeq V' q qb (n - i.1) p +
      (1 / 2 : ℂ) * I * partialX (tauSeq V' q qb n) p
termination_by n => n
decreasing_by
  all_goals
    omega

/-- Base case `τ_0 = 0`. -/
@[simp]
theorem tauSeq_zero (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    tauSeq V' q qb 0 p = 0 := by
  rw [tauSeq]

/-- Recursive step `τ_{n+1}` for `n : ℕ`. -/
@[simp]
theorem tauSeq_succ (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    tauSeq V' q qb (n + 1) p =
      -I * uSeq q qb (n + 1) p * deformationAnomalyX V' q qb p -
        I * qb p * ∑ i ∈ Finset.Icc 1 (n - 1), uSeq q qb i p * tauSeq V' q qb (n - i) p +
        (1 / 2 : ℂ) * I * partialX (tauSeq V' q qb n) p := by
  rw [tauSeq]
  dsimp only
  rw [sum_fin_eq_sum_Icc_pred n (fun i ↦ uSeq q qb i p * tauSeq V' q qb (n - i) p)
    (by rw [uSeq_zero, zero_mul])]

/-- Auxiliary expansion coefficients `χ_n := q̄ τ_n` (`ap:chi`). -/
noncomputable def chiSeq (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  qb p * tauSeq V' q qb n p

/-- Unfolding lemma for `chiSeq`. -/
theorem chiSeq_def (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) :
    chiSeq V' q qb n = fun p ↦ qb p * tauSeq V' q qb n p := (rfl)

/-- Pointwise evaluation of `chiSeq`. -/
@[simp]
theorem chiSeq_apply (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    chiSeq V' q qb n p = qb p * tauSeq V' q qb n p := (rfl)

/-- `χ_0 = 0`. -/
theorem chiSeq_zero (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    chiSeq V' q qb 0 p = 0 := by simp

/-- Fractional recurrence (`ap:chi`) for `χ_{n+1}` when `q̄ p ≠ 0`. -/
theorem chiSeq_succ_of_qb_ne_zero {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (htau : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tauSeq V' q qb n))
    (n : ℕ) {p : ℝ × ℝ} (hqb_ne : qb p ≠ 0) :
    chiSeq V' q qb (n + 1) p =
      -I * qb p * uSeq q qb (n + 1) p * deformationAnomalyX V' q qb p -
        I * qb p * ∑ i ∈ Finset.Icc 1 (n - 1), uSeq q qb i p * chiSeq V' q qb (n - i) p +
        (1 / 2 : ℂ) * I * partialX (chiSeq V' q qb n) p -
        (1 / 2 : ℂ) * I * chiSeq V' q qb n p * (partialX qb p / qb p) := by
  have hqb_x := differentiableAt_x_of_contDiff hqb p
  have ht_x := differentiableAt_x_of_contDiff (htau n) p
  have hchix : partialX (chiSeq V' q qb n) p =
      partialX qb p * tauSeq V' q qb n p + qb p * partialX (tauSeq V' q qb n) p := by
    rw [chiSeq_def]
    exact partialX_mul hqb_x ht_x
  simp only [chiSeq_apply, tauSeq_succ]
  rw [hchix]
  have hsum : ∑ i ∈ Finset.Icc 1 (n - 1), uSeq q qb i p * (qb p * tauSeq V' q qb (n - i) p) =
      qb p * ∑ i ∈ Finset.Icc 1 (n - 1), uSeq q qb i p * tauSeq V' q qb (n - i) p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  field_simp [hqb_ne]
  ring

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `uSeq q qb n` for all `n : ℕ`. -/
theorem contDiff_uSeq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uSeq q qb n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · have : uSeq q qb 0 = fun _ ↦ 0 := funext fun z ↦ uSeq_zero q qb z
      rw [this]
      exact contDiff_const
    · have : uSeq q qb 1 = fun p ↦ -(1 / 2 : ℂ) * I * q p := funext fun z ↦ uSeq_one q qb z
      rw [this]
      exact contDiff_const.mul hq
    · have : uSeq q qb (k + 2) = fun p ↦ (1 / 2 : ℂ) * I *
          (-qb p * ∑ i ∈ Finset.Icc 1 k, uSeq q qb i p * uSeq q qb (k + 1 - i) p +
            partialX (uSeq q qb (k + 1)) p) := funext fun z ↦ uSeq_succ_succ q qb k z
      rw [this]
      have hsum : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p ↦ ∑ i ∈ Finset.Icc 1 k, uSeq q qb i p * uSeq q qb (k + 1 - i) p) := by
        have hind : ∀ i ∈ Finset.Icc 1 k,
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun p ↦ uSeq q qb i p * uSeq q qb (k + 1 - i) p) := by
          intro i hi; rw [Finset.mem_Icc] at hi
          exact (ih i (by omega)).mul (ih (k + 1 - i) (by omega))
        simpa using ContDiff.sum hind
      exact contDiff_const.mul
        ((hqb.neg.mul hsum).add (contDiff_partialX_infty (ih (k + 1) (by omega))))

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `deformationAnomalyX V' q qb`. -/
theorem contDiff_deformationAnomalyX {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deformationAnomalyX V' q qb) := by
  rw [deformationAnomalyX_def]
  exact (contDiff_partialX_infty ((contDiff_const.mul hV').add (hqb.mul hq))).neg

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `tauSeq V' q qb n` for all `n : ℕ`. -/
theorem contDiff_tauSeq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tauSeq V' q qb n) := by
  have hX := contDiff_deformationAnomalyX hq hqb hV'
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · have : tauSeq V' q qb 0 = fun _ ↦ 0 := funext fun z ↦ tauSeq_zero V' q qb z
      rw [this]
      exact contDiff_const
    · have : tauSeq V' q qb (k + 1) = fun p ↦
          -I * uSeq q qb (k + 1) p * deformationAnomalyX V' q qb p -
            I * qb p * ∑ i ∈ Finset.Icc 1 (k - 1), uSeq q qb i p * tauSeq V' q qb (k - i) p +
            (1 / 2 : ℂ) * I * partialX (tauSeq V' q qb k) p :=
        funext fun z ↦ tauSeq_succ V' q qb k z
      rw [this]
      have hsum : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p ↦ ∑ i ∈ Finset.Icc 1 (k - 1),
            uSeq q qb i p * tauSeq V' q qb (k - i) p) := by
        have hind : ∀ i ∈ Finset.Icc 1 (k - 1),
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun p ↦ uSeq q qb i p * tauSeq V' q qb (k - i) p) := by
          intro i hi; rw [Finset.mem_Icc] at hi
          exact (contDiff_uSeq hq hqb i).mul (ih (k - i) (by omega))
        simpa using ContDiff.sum hind
      have ht1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p ↦ -I * uSeq q qb (k + 1) p * deformationAnomalyX V' q qb p) :=
        ((contDiff_const.mul (contDiff_uSeq hq hqb (k + 1))).mul hX)
      have ht2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p ↦ I * qb p * ∑ i ∈ Finset.Icc 1 (k - 1),
            uSeq q qb i p * tauSeq V' q qb (k - i) p) :=
        (contDiff_const.mul hqb).mul hsum
      have ht3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p ↦ (1 / 2 : ℂ) * I * partialX (tauSeq V' q qb k) p) :=
        contDiff_const.mul (contDiff_partialX_infty (ih k (by omega)))
      exact (ht1.sub ht2).add ht3

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of `chiSeq V' q qb n` for all `n : ℕ`. -/
theorem contDiff_chiSeq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chiSeq V' q qb n) := by
  rw [chiSeq_def]
  exact hqb.mul (contDiff_tauSeq hq hqb hV' n)

/-! ### Infinite Quasi-Conservation Tower (`anocons`) via Generating Power Series -/

/-- `n`-th order density `a_x^{(n)} = i q̄ u_n` in (`anocons`). -/
noncomputable def maknsAx (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  I * qb p * uSeq q qb n p

/-- Unfolding lemma for `maknsAx`. -/
theorem maknsAx_def (q qb : ℝ × ℝ → ℂ) (n : ℕ) :
    maknsAx q qb n = fun p ↦ I * qb p * uSeq q qb n p := (rfl)

/-- Pointwise evaluation of `maknsAx`. -/
@[simp]
theorem maknsAx_apply (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    maknsAx q qb n p = I * qb p * uSeq q qb n p := (rfl)

/-- `n`-th order flux `a_t^{(n)} = -(2 i q̄ u_{n+1} - q̄ q δ_{0,n} + ∂ₓ q̄ u_n)` (`anocons`). -/
noncomputable def maknsAt (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  -(2 * I * qb p * uSeq q qb (n + 1) p - (if n = 0 then qb p * q p else 0) +
      partialX qb p * uSeq q qb n p)

/-- Unfolding lemma for `maknsAt`. -/
theorem maknsAt_def (q qb : ℝ × ℝ → ℂ) (n : ℕ) :
    maknsAt q qb n = fun p ↦
      -(2 * I * qb p * uSeq q qb (n + 1) p - (if n = 0 then qb p * q p else 0) +
        partialX qb p * uSeq q qb n p) := (rfl)

/-- Pointwise evaluation of `maknsAt`. -/
@[simp]
theorem maknsAt_apply (q qb : ℝ × ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    maknsAt q qb n p =
      -(2 * I * qb p * uSeq q qb (n + 1) p - (if n = 0 then qb p * q p else 0) +
        partialX qb p * uSeq q qb n p) := (rfl)

/-- Zeroth order `n = 0` in (`anocons`) is trivial (`a_x^{(0)} = 0` and `a_t^{(0)} = 0`). -/
theorem anocons_zero (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialT (maknsAx q qb 0) p + partialX (maknsAt q qb 0) p = 0 := by
  have h1 : maknsAx q qb 0 = fun _ ↦ 0 := by ext z; simp
  have h2 : maknsAt q qb 0 = fun _ ↦ 0 := by
    ext z
    simp only [maknsAt_apply, zero_add, uSeq_zero, uSeq_one, ↓reduceIte, mul_zero, add_zero]
    calc
      -(2 * I * qb z * (-(1 / 2 : ℂ) * I * q z) - qb z * q z)
        = (I * I) * (qb z * q z) + qb z * q z := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  rw [h1, h2, partialT_const, partialX_const, add_zero]

private lemma sum_Icc_eq_sum_antidiagonal (f g : ℕ → ℂ) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 (m - 1), f i * g (m - i) =
      ∑ x ∈ Finset.antidiagonal m, f x.1 * g x.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i * g j)]
  rcases m with _ | m
  · simp [hf0]
  · rw [Nat.succ_sub_one, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, hg0, mul_zero, add_zero, hf0, zero_mul]
    have hbij : ∑ i ∈ Finset.range m, f (i + 1) * g (m + 1 - (i + 1)) =
        ∑ i ∈ Finset.Icc 1 m, f i * g (m + 1 - i) := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    exact hbij.symm

private lemma partialX_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ f i (y, p.2)) p.1) :
    partialX (fun z ↦ ∑ i ∈ s, f i z) p = ∑ i ∈ s, partialX (f i) p := by
  rw [partialX_apply]
  have heq : (fun y ↦ ∑ i ∈ s, f i (y, p.2)) = ∑ i ∈ s, fun y ↦ f i (y, p.2) := by
    ext y; simp
  rw [heq, deriv_sum hf]
  simp only [partialX_apply]

private lemma partialT_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun t ↦ f i (p.1, t)) p.2) :
    partialT (fun z ↦ ∑ i ∈ s, f i z) p = ∑ i ∈ s, partialT (f i) p := by
  rw [partialT_apply]
  have heq : (fun t ↦ ∑ i ∈ s, f i (p.1, t)) = ∑ i ∈ s, fun t ↦ f i (p.1, t) := by
    ext t; simp
  rw [heq, deriv_sum hf]
  simp only [partialT_apply]

private noncomputable def uSeries (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ uSeq q qb n p

private noncomputable def uxSeries (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ partialX (uSeq q qb n) p

private noncomputable def utSeries (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ partialT (uSeq q qb n) p

private noncomputable def utxSeries (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ partialX (partialT (uSeq q qb n)) p

private noncomputable def tauSeries (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ tauSeq V' q qb n p

private noncomputable def tauxSeries (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ partialX (tauSeq V' q qb n) p

private lemma uSeries_eq (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    PowerSeries.X * uxSeries q qb p =
      PowerSeries.C (-2 * I) * uSeries q qb p + PowerSeries.C (q p) * PowerSeries.X +
        PowerSeries.C (qb p) * PowerSeries.X * uSeries q qb p ^ 2 := by
  ext n
  rcases n with _ | _ | k
  · simp [uSeries, uxSeries]
  · have h0 : partialX (uSeq q qb 0) p = 0 := by
      have : uSeq q qb 0 = fun _ ↦ 0 := funext fun z ↦ uSeq_zero q qb z
      rw [this, partialX_const]
    rw [map_add, map_add, PowerSeries.coeff_succ_X_mul]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
    rw [show PowerSeries.C (qb p) * PowerSeries.X * uSeries q qb p ^ 2 =
      PowerSeries.C (qb p) * (PowerSeries.X * uSeries q qb p ^ 2) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul]
    simp only [uxSeries, uSeries, PowerSeries.coeff_mk, h0, uSeq_zero, Nat.zero_add, uSeq_one,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, mul_zero, add_zero]
    calc
      (0 : ℂ) = (I * I + 1) * q p := by rw [Complex.I_mul_I]; ring
      _ = -2 * I * (-(1 / 2) * I * q p) + q p := by ring
  · rw [map_add, map_add, PowerSeries.coeff_succ_X_mul]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_X, show ¬(k + 2 = 1) by omega, ↓reduceIte, mul_zero, add_zero]
    rw [show PowerSeries.C (qb p) * PowerSeries.X * uSeries q qb p ^ 2 =
      PowerSeries.C (qb p) * (PowerSeries.X * uSeries q qb p ^ 2) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul]
    have hsum : ∑ x ∈ Finset.antidiagonal (k + 1),
        PowerSeries.coeff x.1 (uSeries q qb p) * PowerSeries.coeff x.2 (uSeries q qb p) =
        ∑ i ∈ Finset.Icc 1 k, uSeq q qb i p * uSeq q qb (k + 1 - i) p := by
      simp only [uSeries, PowerSeries.coeff_mk]
      rw [← sum_Icc_eq_sum_antidiagonal (fun i ↦ uSeq q qb i p) (fun i ↦ uSeq q qb i p)
        (uSeq_zero q qb p) (uSeq_zero q qb p) (k + 1), Nat.add_sub_cancel]
    rw [hsum]
    simp only [uxSeries, uSeries, PowerSeries.coeff_mk, uSeq_succ_succ]
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma tauSeries_eq (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    PowerSeries.X * tauxSeries V' q qb p =
      PowerSeries.C (-2 * I) * tauSeries V' q qb p +
        PowerSeries.C (2 * qb p) * PowerSeries.X * uSeries q qb p * tauSeries V' q qb p +
        PowerSeries.C (2 * deformationAnomalyX V' q qb p) * uSeries q qb p := by
  ext n
  rcases n with _ | k
  · simp [tauSeries, tauxSeries, uSeries]
  · rw [map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    rw [show PowerSeries.C (2 * qb p) * PowerSeries.X * uSeries q qb p * tauSeries V' q qb p =
      PowerSeries.C (2 * qb p) * (PowerSeries.X * (uSeries q qb p * tauSeries V' q qb p)) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    have hsum : ∑ x ∈ Finset.antidiagonal k,
        PowerSeries.coeff x.1 (uSeries q qb p) * PowerSeries.coeff x.2 (tauSeries V' q qb p) =
        ∑ i ∈ Finset.Icc 1 (k - 1), uSeq q qb i p * tauSeq V' q qb (k - i) p := by
      simp only [uSeries, tauSeries, PowerSeries.coeff_mk]
      exact (sum_Icc_eq_sum_antidiagonal (fun i ↦ uSeq q qb i p)
        (fun i ↦ tauSeq V' q qb i p) (uSeq_zero q qb p) (tauSeq_zero V' q qb p) k).symm
    rw [hsum, PowerSeries.coeff_C_mul]
    simp only [tauxSeries, tauSeries, uSeries, PowerSeries.coeff_mk, tauSeq_succ]
    ring_nf
    rw [Complex.I_sq]
    ring

private lemma utSeries_eq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (p : ℝ × ℝ) :
    PowerSeries.X * utxSeries q qb p =
      PowerSeries.C (-2 * I) * utSeries q qb p + PowerSeries.C (partialT q p) * PowerSeries.X +
        PowerSeries.C (partialT qb p) * PowerSeries.X * uSeries q qb p ^ 2 +
        PowerSeries.C (2 * qb p) * PowerSeries.X * uSeries q qb p * utSeries q qb p := by
  ext n
  rcases n with _ | _ | k
  · rw [PowerSeries.coeff_zero_X_mul, map_add, map_add, map_add]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X, mul_zero,
      add_zero]
    rw [show PowerSeries.C (partialT qb p) * PowerSeries.X * uSeries q qb p ^ 2 =
      PowerSeries.C (partialT qb p) * (PowerSeries.X * uSeries q qb p ^ 2) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
    rw [show PowerSeries.C (2 * qb p) * PowerSeries.X * uSeries q qb p * utSeries q qb p =
      PowerSeries.C (2 * qb p) * (PowerSeries.X * (uSeries q qb p * utSeries q qb p)) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
    simp [utSeries, PowerSeries.coeff_mk]
  · have h0 : partialX (partialT (uSeq q qb 0)) p = 0 := by
      have : partialT (uSeq q qb 0) = fun _ ↦ 0 := funext fun z ↦ by
        rw [show uSeq q qb 0 = fun _ ↦ 0 from funext fun w ↦ uSeq_zero q qb w, partialT_const]
      rw [this, partialX_const]
    have h1 : partialT (uSeq q qb 1) p = -(1 / 2 : ℂ) * I * partialT q p := by
      have : uSeq q qb 1 = fun z ↦ -(1 / 2 : ℂ) * I * q z := funext fun z ↦ uSeq_one q qb z
      rw [this, partialT_const_mul]
    rw [map_add, map_add, map_add, PowerSeries.coeff_succ_X_mul]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
    rw [show PowerSeries.C (partialT qb p) * PowerSeries.X * uSeries q qb p ^ 2 =
      PowerSeries.C (partialT qb p) * (PowerSeries.X * uSeries q qb p ^ 2) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul]
    rw [show PowerSeries.C (2 * qb p) * PowerSeries.X * uSeries q qb p * utSeries q qb p =
      PowerSeries.C (2 * qb p) * (PowerSeries.X * (uSeries q qb p * utSeries q qb p)) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    simp only [utxSeries, utSeries, uSeries, PowerSeries.coeff_mk, h0, h1, uSeq_zero,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_mul, mul_zero, add_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hu_k1 := contDiff_uSeq hq hqb (k + 1)
    have hux_fn : partialX (uSeq q qb (k + 1)) = fun z ↦
        -2 * I * uSeq q qb (k + 2) z +
          qb z * ∑ i ∈ Finset.Icc 1 k, uSeq q qb i z * uSeq q qb (k + 1 - i) z := by
      ext z; rw [uSeq_succ_succ]; ring_nf; rw [Complex.I_sq]; ring
    have hxt := (partialT_partialX_eq (hu_k1.of_le (by simp)) p).symm
    have hut_sum_diff : DifferentiableAt ℝ (fun t ↦
        ∑ i ∈ Finset.Icc 1 k, uSeq q qb i (p.1, t) * uSeq q qb (k + 1 - i) (p.1, t)) p.2 :=
      DifferentiableAt.fun_sum fun i _ ↦
        (differentiableAt_t_of_contDiff (contDiff_uSeq hq hqb i) p).mul
          (differentiableAt_t_of_contDiff (contDiff_uSeq hq hqb (k + 1 - i)) p)
    have hqb_t := differentiableAt_t_of_contDiff hqb p
    have hu_k2_t := differentiableAt_t_of_contDiff (contDiff_uSeq hq hqb (k + 2)) p
    have hsum_t : partialT (fun z ↦
        ∑ i ∈ Finset.Icc 1 k, uSeq q qb i z * uSeq q qb (k + 1 - i) z) p =
        ∑ i ∈ Finset.Icc 1 k,
          (partialT (uSeq q qb i) p * uSeq q qb (k + 1 - i) p +
            uSeq q qb i p * partialT (uSeq q qb (k + 1 - i)) p) := by
      rw [partialT_sum _ _ _ fun i _ ↦
        (differentiableAt_t_of_contDiff (contDiff_uSeq hq hqb i) p).mul
          (differentiableAt_t_of_contDiff (contDiff_uSeq hq hqb (k + 1 - i)) p)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact partialT_mul (differentiableAt_t_of_contDiff (contDiff_uSeq hq hqb i) p)
        (differentiableAt_t_of_contDiff (contDiff_uSeq hq hqb (k + 1 - i)) p)
    have hdt : partialT (partialX (uSeq q qb (k + 1))) p =
        -2 * I * partialT (uSeq q qb (k + 2)) p +
          (partialT qb p * ∑ i ∈ Finset.Icc 1 k, uSeq q qb i p * uSeq q qb (k + 1 - i) p +
            qb p * ∑ i ∈ Finset.Icc 1 k,
              (partialT (uSeq q qb i) p * uSeq q qb (k + 1 - i) p +
                uSeq q qb i p * partialT (uSeq q qb (k + 1 - i)) p)) := by
      rw [hux_fn, partialT_add (hu_k2_t.const_mul (-2 * I)) (hqb_t.mul hut_sum_diff),
        partialT_const_mul, partialT_mul hqb_t hut_sum_diff, hsum_t]
    have hrev : ∑ i ∈ Finset.Icc 1 k, partialT (uSeq q qb i) p * uSeq q qb (k + 1 - i) p =
        ∑ i ∈ Finset.Icc 1 k, uSeq q qb i p * partialT (uSeq q qb (k + 1 - i)) p := by
      refine Finset.sum_bij (fun i _ ↦ k + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨k + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_Icc] at hi
        rw [show k + 1 - (k + 1 - i) = i by omega, mul_comm]
    have hsum1 : ∑ x ∈ Finset.antidiagonal (k + 1),
        PowerSeries.coeff x.1 (uSeries q qb p) * PowerSeries.coeff x.2 (uSeries q qb p) =
        ∑ i ∈ Finset.Icc 1 k, uSeq q qb i p * uSeq q qb (k + 1 - i) p := by
      simp only [uSeries, PowerSeries.coeff_mk]
      rw [← sum_Icc_eq_sum_antidiagonal (fun i ↦ uSeq q qb i p) (fun i ↦ uSeq q qb i p)
        (uSeq_zero q qb p) (uSeq_zero q qb p) (k + 1), Nat.add_sub_cancel]
    have hsum2 : ∑ x ∈ Finset.antidiagonal (k + 1),
        PowerSeries.coeff x.1 (uSeries q qb p) * PowerSeries.coeff x.2 (utSeries q qb p) =
        ∑ i ∈ Finset.Icc 1 k, uSeq q qb i p * partialT (uSeq q qb (k + 1 - i)) p := by
      simp only [uSeries, utSeries, PowerSeries.coeff_mk]
      have hz : partialT (uSeq q qb 0) p = 0 := by
        rw [show uSeq q qb 0 = fun _ ↦ 0 from funext fun z ↦ uSeq_zero q qb z, partialT_const]
      rw [← sum_Icc_eq_sum_antidiagonal (fun i ↦ uSeq q qb i p)
        (fun i ↦ partialT (uSeq q qb i) p) (uSeq_zero q qb p) hz (k + 1), Nat.add_sub_cancel]
    rw [map_add, map_add, map_add, PowerSeries.coeff_succ_X_mul]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_X, show ¬(k + 2 = 1) by omega, ↓reduceIte, mul_zero, add_zero]
    rw [show PowerSeries.C (partialT qb p) * PowerSeries.X * uSeries q qb p ^ 2 =
      PowerSeries.C (partialT qb p) * (PowerSeries.X * uSeries q qb p ^ 2) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul, hsum1]
    rw [show PowerSeries.C (2 * qb p) * PowerSeries.X * uSeries q qb p * utSeries q qb p =
      PowerSeries.C (2 * qb p) * (PowerSeries.X * (uSeries q qb p * utSeries q qb p)) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, hsum2]
    simp only [utxSeries, utSeries, PowerSeries.coeff_mk]
    rw [hxt, hdt, Finset.sum_add_distrib, hrev]
    ring

private noncomputable def rSeries (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    PowerSeries ℂ :=
  PowerSeries.C (-4 * I) * uSeries q qb p -
    PowerSeries.C (I * V' (qb p * q p)) * PowerSeries.X ^ 2 * uSeries q qb p +
    PowerSeries.C (2 * qb p) * PowerSeries.X * uSeries q qb p ^ 2 -
    PowerSeries.C (I * partialX qb p) * PowerSeries.X ^ 2 * uSeries q qb p ^ 2 +
    PowerSeries.C (2 * q p) * PowerSeries.X +
    PowerSeries.C (I * partialX q p) * PowerSeries.X ^ 2 -
    PowerSeries.C I * PowerSeries.X ^ 3 * tauSeries V' q qb p

private lemma contDiff_coeff_C_X_pow {c : ℝ × ℝ → ℂ}
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (k n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z ↦ PowerSeries.coeff n (PowerSeries.C (c z) * PowerSeries.X ^ k)) := by
  have heq : (fun z ↦ PowerSeries.coeff n (PowerSeries.C (c z) * PowerSeries.X ^ k)) =
      fun z ↦ if n = k then c z else 0 := by
    ext z; exact PowerSeries.coeff_C_mul_X_pow (c z) k n
  rw [heq]
  by_cases hnk : n = k
  · simp only [hnk, ↓reduceIte]; exact hc
  · simp only [hnk, ↓reduceIte]; exact contDiff_const

private lemma partialX_coeff_C_X_pow (c : ℝ × ℝ → ℂ) (k n : ℕ) (p : ℝ × ℝ) :
    partialX (fun z ↦ PowerSeries.coeff n (PowerSeries.C (c z) * PowerSeries.X ^ k)) p =
      PowerSeries.coeff n (PowerSeries.C (partialX c p) * PowerSeries.X ^ k) := by
  have heq : (fun z ↦ PowerSeries.coeff n (PowerSeries.C (c z) * PowerSeries.X ^ k)) =
      fun z ↦ if n = k then c z else 0 := by
    ext z; exact PowerSeries.coeff_C_mul_X_pow (c z) k n
  rw [heq, PowerSeries.coeff_C_mul_X_pow]
  by_cases hnk : n = k
  · simp only [hnk, ↓reduceIte]
  · simp only [hnk, ↓reduceIte, partialX_const]

private lemma contDiff_coeff_C_X_pow_mul {c : ℝ × ℝ → ℂ} {f : ℕ → ℝ × ℝ → ℂ}
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c)
    (hf : ∀ m, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f m)) (k n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z ↦ PowerSeries.coeff n
        (PowerSeries.C (c z) * PowerSeries.X ^ k * PowerSeries.mk (fun m ↦ f m z))) := by
  have heq : (fun z ↦ PowerSeries.coeff n
        (PowerSeries.C (c z) * PowerSeries.X ^ k * PowerSeries.mk (fun m ↦ f m z))) =
      fun z ↦ if k ≤ n then c z * f (n - k) z else 0 := by
    ext z; rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [PowerSeries.coeff_mk]
  rw [heq]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]; exact hc.mul (hf (n - k))
  · simp only [hkn, ↓reduceIte]; exact contDiff_const

private lemma partialX_coeff_C_X_pow_mul {c : ℝ × ℝ → ℂ} {f : ℕ → ℝ × ℝ → ℂ}
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c)
    (hf : ∀ m, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f m)) (k n : ℕ) (p : ℝ × ℝ) :
    partialX (fun z ↦ PowerSeries.coeff n
        (PowerSeries.C (c z) * PowerSeries.X ^ k * PowerSeries.mk (fun m ↦ f m z))) p =
      PowerSeries.coeff n
        (PowerSeries.C (partialX c p) * PowerSeries.X ^ k * PowerSeries.mk (fun m ↦ f m p) +
          PowerSeries.C (c p) * PowerSeries.X ^ k *
            PowerSeries.mk (fun m ↦ partialX (f m) p)) := by
  have heq : (fun z ↦ PowerSeries.coeff n
        (PowerSeries.C (c z) * PowerSeries.X ^ k * PowerSeries.mk (fun m ↦ f m z))) =
      fun z ↦ if k ≤ n then c z * f (n - k) z else 0 := by
    ext z; rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [PowerSeries.coeff_mk]
  rw [heq, map_add, mul_assoc (PowerSeries.C (partialX c p)), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  rw [mul_assoc (PowerSeries.C (c p)), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    exact partialX_mul (differentiableAt_x_of_contDiff hc p)
      (differentiableAt_x_of_contDiff (hf (n - k)) p)
  · simp only [hkn, ↓reduceIte, partialX_const, zero_add, mul_zero]

private lemma contDiff_coeff_uSq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ PowerSeries.coeff n (uSeries q qb z ^ 2)) := by
  have heq : (fun z ↦ PowerSeries.coeff n (uSeries q qb z ^ 2)) =
      fun z ↦ ∑ x ∈ Finset.antidiagonal n, uSeq q qb x.1 z * uSeq q qb x.2 z := by
    ext z; simp [sq, PowerSeries.coeff_mul, uSeries, PowerSeries.coeff_mk]
  rw [heq]
  have hind : ∀ x ∈ Finset.antidiagonal n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z ↦ uSeq q qb x.1 z * uSeq q qb x.2 z) :=
    fun x _ ↦ (contDiff_uSeq hq hqb x.1).mul (contDiff_uSeq hq hqb x.2)
  simpa using ContDiff.sum hind

private lemma partialX_coeff_uSq {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb) (n : ℕ) (p : ℝ × ℝ) :
    partialX (fun z ↦ PowerSeries.coeff n (uSeries q qb z ^ 2)) p =
      PowerSeries.coeff n (2 * uSeries q qb p * uxSeries q qb p) := by
  have heq : (fun z ↦ PowerSeries.coeff n (uSeries q qb z ^ 2)) =
      fun z ↦ ∑ x ∈ Finset.antidiagonal n, uSeq q qb x.1 z * uSeq q qb x.2 z := by
    ext z; simp [sq, PowerSeries.coeff_mul, uSeries, PowerSeries.coeff_mk]
  rw [heq, partialX_sum]
  · have hswap : ∑ x ∈ Finset.antidiagonal n, partialX (uSeq q qb x.1) p * uSeq q qb x.2 p =
        ∑ x ∈ Finset.antidiagonal n, uSeq q qb x.1 p * partialX (uSeq q qb x.2) p := by
      refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_antidiagonal] at hx ⊢; omega
      · intro x y _ _ h; ext <;> simp_all
      · intro y hy; rw [Finset.mem_antidiagonal] at hy
        exact ⟨(y.2, y.1), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
      · intro x _; rw [mul_comm]
    have hterm : ∑ x ∈ Finset.antidiagonal n,
        partialX (fun z ↦ uSeq q qb x.1 z * uSeq q qb x.2 z) p =
        ∑ x ∈ Finset.antidiagonal n,
          (partialX (uSeq q qb x.1) p * uSeq q qb x.2 p +
            uSeq q qb x.1 p * partialX (uSeq q qb x.2) p) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact partialX_mul (differentiableAt_x_of_contDiff (contDiff_uSeq hq hqb x.1) p)
        (differentiableAt_x_of_contDiff (contDiff_uSeq hq hqb x.2) p)
    have hC2 : (2 : PowerSeries ℂ) = PowerSeries.C (2 : ℂ) := (map_ofNat PowerSeries.C 2).symm
    rw [hterm, Finset.sum_add_distrib, hswap, mul_assoc, ← two_mul, hC2, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul]
    simp only [uSeries, uxSeries, PowerSeries.coeff_mk]
  · intro x _
    exact (differentiableAt_x_of_contDiff (contDiff_uSeq hq hqb x.1) p).mul
      (differentiableAt_x_of_contDiff (contDiff_uSeq hq hqb x.2) p)

private lemma rSeries_coeff_decomp (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (n : ℕ) (z : ℝ × ℝ) :
    PowerSeries.coeff n (rSeries V' q qb z) =
      PowerSeries.coeff n (PowerSeries.C (-4 * I) * PowerSeries.X ^ 0 *
        PowerSeries.mk (fun m ↦ uSeq q qb m z)) -
      PowerSeries.coeff n (PowerSeries.C (I * V' (qb z * q z)) * PowerSeries.X ^ 2 *
        PowerSeries.mk (fun m ↦ uSeq q qb m z)) +
      PowerSeries.coeff n (PowerSeries.C (2 * qb z) * PowerSeries.X ^ 1 *
        PowerSeries.mk (fun m ↦ PowerSeries.coeff m (uSeries q qb z ^ 2))) -
      PowerSeries.coeff n (PowerSeries.C (I * partialX qb z) * PowerSeries.X ^ 2 *
        PowerSeries.mk (fun m ↦ PowerSeries.coeff m (uSeries q qb z ^ 2))) +
      PowerSeries.coeff n (PowerSeries.C (2 * q z) * PowerSeries.X ^ 1) +
      PowerSeries.coeff n (PowerSeries.C (I * partialX q z) * PowerSeries.X ^ 2) -
      PowerSeries.coeff n (PowerSeries.C I * PowerSeries.X ^ 3 *
        PowerSeries.mk (fun m ↦ tauSeq V' q qb m z)) := by
  have hu2 : PowerSeries.mk (fun m ↦ PowerSeries.coeff m (uSeries q qb z ^ 2)) =
      uSeries q qb z ^ 2 := by ext m; simp [PowerSeries.coeff_mk]
  rw [hu2]
  simp only [rSeries, pow_zero, mul_one, pow_one, map_add, map_sub, uSeries, tauSeries]

private lemma contDiff_coeff_rSeries {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p))) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ PowerSeries.coeff n (rSeries V' q qb z)) := by
  have hc1 := contDiff_coeff_C_X_pow_mul (c := fun _ ↦ -4 * I) contDiff_const
    (contDiff_uSeq hq hqb) 0 n
  have hc2 := contDiff_coeff_C_X_pow_mul (c := fun z ↦ I * V' (qb z * q z))
    (contDiff_const.mul hV') (contDiff_uSeq hq hqb) 2 n
  have hc3 := contDiff_coeff_C_X_pow_mul (c := fun z ↦ 2 * qb z)
    (contDiff_const.mul hqb) (fun m ↦ contDiff_coeff_uSq hq hqb m) 1 n
  have hc4 := contDiff_coeff_C_X_pow_mul (c := fun z ↦ I * partialX qb z)
    (contDiff_const.mul (contDiff_partialX_infty hqb)) (fun m ↦ contDiff_coeff_uSq hq hqb m) 2 n
  have hc5 := contDiff_coeff_C_X_pow (c := fun z ↦ 2 * q z) (contDiff_const.mul hq) 1 n
  have hc6 := contDiff_coeff_C_X_pow (c := fun z ↦ I * partialX q z)
    (contDiff_const.mul (contDiff_partialX_infty hq)) 2 n
  have hc7 := contDiff_coeff_C_X_pow_mul (c := fun _ ↦ I) contDiff_const
    (contDiff_tauSeq hq hqb hV') 3 n
  have heq : (fun z ↦ PowerSeries.coeff n (rSeries V' q qb z)) = fun z ↦
      PowerSeries.coeff n (PowerSeries.C (-4 * I) * PowerSeries.X ^ 0 *
        PowerSeries.mk (fun m ↦ uSeq q qb m z)) -
      PowerSeries.coeff n (PowerSeries.C (I * V' (qb z * q z)) * PowerSeries.X ^ 2 *
        PowerSeries.mk (fun m ↦ uSeq q qb m z)) +
      PowerSeries.coeff n (PowerSeries.C (2 * qb z) * PowerSeries.X ^ 1 *
        PowerSeries.mk (fun m ↦ PowerSeries.coeff m (uSeries q qb z ^ 2))) -
      PowerSeries.coeff n (PowerSeries.C (I * partialX qb z) * PowerSeries.X ^ 2 *
        PowerSeries.mk (fun m ↦ PowerSeries.coeff m (uSeries q qb z ^ 2))) +
      PowerSeries.coeff n (PowerSeries.C (2 * q z) * PowerSeries.X ^ 1) +
      PowerSeries.coeff n (PowerSeries.C (I * partialX q z) * PowerSeries.X ^ 2) -
      PowerSeries.coeff n (PowerSeries.C I * PowerSeries.X ^ 3 *
        PowerSeries.mk (fun m ↦ tauSeq V' q qb m z)) :=
    funext fun z ↦ rSeries_coeff_decomp V' q qb n z
  rw [heq]
  exact (((((hc1.sub hc2).add hc3).sub hc4).add hc5).add hc6).sub hc7

private lemma rxSeries_eq {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    PowerSeries.X * PowerSeries.mk
        (fun n ↦ partialX (fun z ↦ PowerSeries.coeff n (rSeries V' q qb z)) p) =
      PowerSeries.C (-2 * I) * rSeries V' q qb p +
        PowerSeries.C (partialT q p) * PowerSeries.X ^ 3 +
        PowerSeries.C (partialT qb p) * PowerSeries.X ^ 3 * uSeries q qb p ^ 2 +
        PowerSeries.C (2 * qb p) * PowerSeries.X * uSeries q qb p * rSeries V' q qb p := by
  have hm := (isMaknsSolution_iff V' q qb).mp hmakns p
  have hqxx : partialX (partialX q) p = V' (qb p * q p) * q p - I * partialT q p := by
    linear_combination hm.1
  have hqbxx : partialX (partialX qb) p = V' (qb p * q p) * qb p + I * partialT qb p := by
    linear_combination hm.2
  have hX2 : 2 * deformationAnomalyX V' q qb p =
      -partialX (fun z ↦ V' (qb z * q z)) p -
        2 * (partialX qb p * q p + qb p * partialX q p) := by
    rw [deformationAnomalyX_apply]
    have hV'x := differentiableAt_x_of_contDiff hV' p
    have hqx := differentiableAt_x_of_contDiff hq p
    have hqbx := differentiableAt_x_of_contDiff hqb p
    rw [partialX_add (hV'x.const_mul (1 / 2 : ℂ)) (hqbx.mul hqx),
      partialX_const_mul (1 / 2 : ℂ) _ p, partialX_mul hqbx hqx]
    ring
  have hdx_r : PowerSeries.mk
      (fun n ↦ partialX (fun z ↦ PowerSeries.coeff n (rSeries V' q qb z)) p) =
      PowerSeries.C (-4 * I) * uxSeries q qb p -
        PowerSeries.C (I * partialX (fun z ↦ V' (qb z * q z)) p) * PowerSeries.X ^ 2 *
          uSeries q qb p -
        PowerSeries.C (I * V' (qb p * q p)) * PowerSeries.X ^ 2 * uxSeries q qb p +
        PowerSeries.C (2 * partialX qb p) * PowerSeries.X * uSeries q qb p ^ 2 +
        PowerSeries.C (2 * qb p) * PowerSeries.X * (2 * uSeries q qb p * uxSeries q qb p) -
        PowerSeries.C (I * partialX (partialX qb) p) * PowerSeries.X ^ 2 * uSeries q qb p ^ 2 -
        PowerSeries.C (I * partialX qb p) * PowerSeries.X ^ 2 *
          (2 * uSeries q qb p * uxSeries q qb p) +
        PowerSeries.C (2 * partialX q p) * PowerSeries.X +
        PowerSeries.C (I * partialX (partialX q) p) * PowerSeries.X ^ 2 -
        PowerSeries.C I * PowerSeries.X ^ 3 * tauxSeries V' q qb p := by
    ext n
    simp only [PowerSeries.coeff_mk]
    have hr_fn : (fun z ↦ PowerSeries.coeff n (rSeries V' q qb z)) = _ :=
      funext fun z ↦ rSeries_coeff_decomp V' q qb n z
    rw [hr_fn]
    have dx1 := differentiableAt_x_of_contDiff (contDiff_coeff_C_X_pow_mul
      (c := fun _ ↦ -4 * I) contDiff_const (contDiff_uSeq hq hqb) 0 n) p
    have dx2 := differentiableAt_x_of_contDiff (contDiff_coeff_C_X_pow_mul
      (c := fun z ↦ I * V' (qb z * q z)) (contDiff_const.mul hV') (contDiff_uSeq hq hqb) 2 n) p
    have dx3 := differentiableAt_x_of_contDiff (contDiff_coeff_C_X_pow_mul
      (c := fun z ↦ 2 * qb z) (contDiff_const.mul hqb)
      (fun m ↦ contDiff_coeff_uSq hq hqb m) 1 n) p
    have dx4 := differentiableAt_x_of_contDiff (contDiff_coeff_C_X_pow_mul
      (c := fun z ↦ I * partialX qb z) (contDiff_const.mul (contDiff_partialX_infty hqb))
      (fun m ↦ contDiff_coeff_uSq hq hqb m) 2 n) p
    have dx5 := differentiableAt_x_of_contDiff
      (contDiff_coeff_C_X_pow (c := fun z ↦ 2 * q z) (contDiff_const.mul hq) 1 n) p
    have dx6 := differentiableAt_x_of_contDiff
      (contDiff_coeff_C_X_pow (c := fun z ↦ I * partialX q z)
        (contDiff_const.mul (contDiff_partialX_infty hq)) 2 n) p
    have dx7 := differentiableAt_x_of_contDiff (contDiff_coeff_C_X_pow_mul
      (c := fun _ ↦ I) contDiff_const (contDiff_tauSeq hq hqb hV') 3 n) p
    rw [partialX_sub ((((dx1.sub dx2).add dx3).sub dx4).add dx5 |>.add dx6) dx7,
      partialX_add ((((dx1.sub dx2).add dx3).sub dx4).add dx5) dx6,
      partialX_add (((dx1.sub dx2).add dx3).sub dx4) dx5,
      partialX_sub ((dx1.sub dx2).add dx3) dx4,
      partialX_add (dx1.sub dx2) dx3,
      partialX_sub dx1 dx2]
    rw [partialX_coeff_C_X_pow_mul contDiff_const (contDiff_uSeq hq hqb) 0 n p,
      partialX_coeff_C_X_pow_mul (contDiff_const.mul hV') (contDiff_uSeq hq hqb) 2 n p,
      partialX_coeff_C_X_pow_mul (contDiff_const.mul hqb)
        (fun m ↦ contDiff_coeff_uSq hq hqb m) 1 n p,
      partialX_coeff_C_X_pow_mul (contDiff_const.mul (contDiff_partialX_infty hqb))
        (fun m ↦ contDiff_coeff_uSq hq hqb m) 2 n p,
      partialX_coeff_C_X_pow (fun z ↦ 2 * q z) 1 n p,
      partialX_coeff_C_X_pow (fun z ↦ I * partialX q z) 2 n p,
      partialX_coeff_C_X_pow_mul contDiff_const (contDiff_tauSeq hq hqb hV') 3 n p]
    have hp1 : partialX (fun _ : ℝ × ℝ ↦ (-4 : ℂ) * I) p = 0 := partialX_const _ p
    have hp2 : partialX (fun z ↦ I * V' (qb z * q z)) p =
        I * partialX (fun z ↦ V' (qb z * q z)) p := partialX_const_mul I _ p
    have hp3 : partialX (fun z ↦ 2 * qb z) p = 2 * partialX qb p := partialX_const_mul 2 qb p
    have hp4 : partialX (fun z ↦ I * partialX qb z) p = I * partialX (partialX qb) p :=
      partialX_const_mul I (partialX qb) p
    have hp5 : partialX (fun z ↦ 2 * q z) p = 2 * partialX q p := partialX_const_mul 2 q p
    have hp6 : partialX (fun z ↦ I * partialX q z) p = I * partialX (partialX q) p :=
      partialX_const_mul I (partialX q) p
    have hp7 : partialX (fun _ : ℝ × ℝ ↦ I) p = 0 := partialX_const I p
    have hmk_sq : PowerSeries.mk (fun m ↦ PowerSeries.coeff m (uSeries q qb p ^ 2)) =
        uSeries q qb p ^ 2 := by ext m; simp [PowerSeries.coeff_mk]
    have hmk_sqx : PowerSeries.mk
        (fun m ↦ partialX (fun z ↦ PowerSeries.coeff m (uSeries q qb z ^ 2)) p) =
        2 * uSeries q qb p * uxSeries q qb p := by
      ext m; rw [PowerSeries.coeff_mk, partialX_coeff_uSq hq hqb m p]
    rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hmk_sq, hmk_sqx]
    simp only [map_zero, zero_mul, zero_add, pow_zero, pow_one, mul_one,
      map_add, map_sub]
    rw [show PowerSeries.mk (fun m ↦ partialX (uSeq q qb m) p) = uxSeries q qb p from rfl,
      show PowerSeries.mk (fun m ↦ uSeq q qb m p) = uSeries q qb p from rfl,
      show PowerSeries.mk (fun m ↦ partialX (tauSeq V' q qb m) p) = tauxSeries V' q qb p from rfl]
    ring
  rw [hdx_r]
  have hmulX :
      PowerSeries.X *
        (PowerSeries.C (-4 * I) * uxSeries q qb p -
          PowerSeries.C (I * partialX (fun z ↦ V' (qb z * q z)) p) * PowerSeries.X ^ 2 *
            uSeries q qb p -
          PowerSeries.C (I * V' (qb p * q p)) * PowerSeries.X ^ 2 * uxSeries q qb p +
          PowerSeries.C (2 * partialX qb p) * PowerSeries.X * uSeries q qb p ^ 2 +
          PowerSeries.C (2 * qb p) * PowerSeries.X * (2 * uSeries q qb p * uxSeries q qb p) -
          PowerSeries.C (I * partialX (partialX qb) p) * PowerSeries.X ^ 2 * uSeries q qb p ^ 2 -
          PowerSeries.C (I * partialX qb p) * PowerSeries.X ^ 2 *
            (2 * uSeries q qb p * uxSeries q qb p) +
          PowerSeries.C (2 * partialX q p) * PowerSeries.X +
          PowerSeries.C (I * partialX (partialX q) p) * PowerSeries.X ^ 2 -
          PowerSeries.C I * PowerSeries.X ^ 3 * tauxSeries V' q qb p) =
      PowerSeries.C (-4 * I) * (PowerSeries.X * uxSeries q qb p) -
        PowerSeries.C (I * partialX (fun z ↦ V' (qb z * q z)) p) * PowerSeries.X ^ 3 *
          uSeries q qb p -
        PowerSeries.C (I * V' (qb p * q p)) * PowerSeries.X ^ 2 *
          (PowerSeries.X * uxSeries q qb p) +
        PowerSeries.C (2 * partialX qb p) * PowerSeries.X ^ 2 * uSeries q qb p ^ 2 +
        PowerSeries.C (2 * qb p) * PowerSeries.X * (2 * uSeries q qb p *
          (PowerSeries.X * uxSeries q qb p)) -
        PowerSeries.C (I * partialX (partialX qb) p) * PowerSeries.X ^ 3 * uSeries q qb p ^ 2 -
        PowerSeries.C (I * partialX qb p) * PowerSeries.X ^ 2 *
          (2 * uSeries q qb p * (PowerSeries.X * uxSeries q qb p)) +
        PowerSeries.C (2 * partialX q p) * PowerSeries.X ^ 2 +
        PowerSeries.C (I * partialX (partialX q) p) * PowerSeries.X ^ 3 -
        PowerSeries.C I * PowerSeries.X ^ 3 * (PowerSeries.X * tauxSeries V' q qb p) := by
    ring
  rw [hmulX, uSeries_eq, tauSeries_eq, hqxx, hqbxx, hX2]
  simp only [rSeries, map_add, map_sub, map_mul, map_neg]
  have hC2 : (PowerSeries.C (2 : ℂ) : PowerSeries ℂ) = 2 := map_ofNat PowerSeries.C 2
  have hC4 : (PowerSeries.C (4 : ℂ) : PowerSeries ℂ) = 4 := map_ofNat PowerSeries.C 4
  have hI2 : (PowerSeries.C I : PowerSeries ℂ) * PowerSeries.C I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  rw [hC2, hC4]
  ring_nf
  rw [show (PowerSeries.C I : PowerSeries ℂ) ^ 2 = -1 by rw [sq, hI2]]
  ring

private lemma partialT_uSeq_series {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    PowerSeries.X ^ 2 * utSeries q qb p = rSeries V' q qb p := by
  let D : ℕ → ℝ × ℝ → ℂ := fun n z ↦
    PowerSeries.coeff n (PowerSeries.X ^ 2 * utSeries q qb z - rSeries V' q qb z)
  have hD0 : ∀ z, D 0 z = 0 := fun z ↦ by
    simp [D, rSeries, uSeries, PowerSeries.coeff_X_pow_mul']
  have hut_coeff : ∀ n : ℕ, (fun w ↦ PowerSeries.coeff n (PowerSeries.X ^ 2 * utSeries q qb w)) =
      fun w ↦ if 2 ≤ n then partialT (uSeq q qb (n - 2)) w else 0 := by
    intro n; ext w; rw [PowerSeries.coeff_X_pow_mul']; simp [utSeries, PowerSeries.coeff_mk]
  have hut_smooth : ∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z ↦ PowerSeries.coeff n (PowerSeries.X ^ 2 * utSeries q qb z)) := by
    intro n; rw [hut_coeff n]
    by_cases h2n : 2 ≤ n
    · simp only [h2n, ↓reduceIte]; exact contDiff_partialT_infty (contDiff_uSeq hq hqb (n - 2))
    · simp only [h2n, ↓reduceIte]; exact contDiff_const
  have hD_rec : ∀ m z,
      partialX (D m) z =
        -2 * I * D (m + 1) z + 2 * qb z *
          ∑ x ∈ Finset.antidiagonal m, uSeq q qb x.1 z * D x.2 z := by
    intro m z
    have hdiff_ut : PowerSeries.coeff (m + 1) (PowerSeries.X *
        PowerSeries.mk (fun k ↦ partialX (fun w ↦
          PowerSeries.coeff k (PowerSeries.X ^ 2 * utSeries q qb w)) z)) =
        PowerSeries.coeff (m + 1) (PowerSeries.X ^ 3 * utxSeries q qb z) := by
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
        hut_coeff m]
      by_cases h2m : 2 ≤ m
      · have hle : 3 ≤ m + 1 := by omega
        simp [h2m, hle, utxSeries, PowerSeries.coeff_mk, show m + 1 - 3 = m - 2 by omega]
      · have hlt : ¬ (3 ≤ m + 1) := by omega
        simp [h2m, hlt]
    have hUT3 : PowerSeries.coeff (m + 1) (PowerSeries.X ^ 3 * utxSeries q qb z) =
        PowerSeries.coeff (m + 1) (PowerSeries.C (-2 * I) * (PowerSeries.X ^ 2 * utSeries q qb z) +
          PowerSeries.C (partialT q z) * PowerSeries.X ^ 3 +
          PowerSeries.C (partialT qb z) * PowerSeries.X ^ 3 * uSeries q qb z ^ 2 +
          PowerSeries.C (2 * qb z) * PowerSeries.X * uSeries q qb z *
            (PowerSeries.X ^ 2 * utSeries q qb z)) := by
      have hmul := congrArg (PowerSeries.X ^ 2 * ·) (utSeries_eq hq hqb z)
      have hre : PowerSeries.X ^ 2 * (PowerSeries.X * utxSeries q qb z) =
          PowerSeries.X ^ 3 * utxSeries q qb z := by ring
      have hre2 : PowerSeries.X ^ 2 * (PowerSeries.C (-2 * I) * utSeries q qb z +
            PowerSeries.C (partialT q z) * PowerSeries.X +
            PowerSeries.C (partialT qb z) * PowerSeries.X * uSeries q qb z ^ 2 +
            PowerSeries.C (2 * qb z) * PowerSeries.X * uSeries q qb z * utSeries q qb z) =
          PowerSeries.C (-2 * I) * (PowerSeries.X ^ 2 * utSeries q qb z) +
            PowerSeries.C (partialT q z) * PowerSeries.X ^ 3 +
            PowerSeries.C (partialT qb z) * PowerSeries.X ^ 3 * uSeries q qb z ^ 2 +
            PowerSeries.C (2 * qb z) * PowerSeries.X * uSeries q qb z *
              (PowerSeries.X ^ 2 * utSeries q qb z) := by ring
      rw [← hre, ← hre2, hmul]
    have hR := congrArg (PowerSeries.coeff (m + 1)) (rxSeries_eq hq hqb hV' hmakns z)
    have hDx : partialX (D m) z =
        partialX (fun w ↦ PowerSeries.coeff m (PowerSeries.X ^ 2 * utSeries q qb w)) z -
          partialX (fun w ↦ PowerSeries.coeff m (rSeries V' q qb w)) z :=
      partialX_sub (differentiableAt_x_of_contDiff (hut_smooth m) z)
        (differentiableAt_x_of_contDiff (contDiff_coeff_rSeries hq hqb hV' m) z)
    have hLHS : partialX (D m) z =
        PowerSeries.coeff (m + 1) (PowerSeries.X ^ 3 * utxSeries q qb z) -
          PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.mk
            (fun k ↦ partialX (fun w ↦ PowerSeries.coeff k (rSeries V' q qb w)) z)) := by
      rw [hDx, ← hdiff_ut, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    rw [hLHS, hUT3, hR]
    have hcomb : PowerSeries.C (-2 * I) * (PowerSeries.X ^ 2 * utSeries q qb z) +
          PowerSeries.C (partialT q z) * PowerSeries.X ^ 3 +
          PowerSeries.C (partialT qb z) * PowerSeries.X ^ 3 * uSeries q qb z ^ 2 +
          PowerSeries.C (2 * qb z) * PowerSeries.X * uSeries q qb z *
            (PowerSeries.X ^ 2 * utSeries q qb z) -
        (PowerSeries.C (-2 * I) * rSeries V' q qb z +
          PowerSeries.C (partialT q z) * PowerSeries.X ^ 3 +
          PowerSeries.C (partialT qb z) * PowerSeries.X ^ 3 * uSeries q qb z ^ 2 +
          PowerSeries.C (2 * qb z) * PowerSeries.X * uSeries q qb z * rSeries V' q qb z) =
        PowerSeries.C (-2 * I) * (PowerSeries.X ^ 2 * utSeries q qb z - rSeries V' q qb z) +
          PowerSeries.C (2 * qb z) * PowerSeries.X *
            (uSeries q qb z * (PowerSeries.X ^ 2 * utSeries q qb z - rSeries V' q qb z)) := by
      ring
    rw [← map_sub, hcomb, map_add, PowerSeries.coeff_C_mul,
      mul_assoc (PowerSeries.C (2 * qb z)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    simp only [D, uSeries, PowerSeries.coeff_mk, map_sub]
  have hD_zero : ∀ n z, D n z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z
      rcases n with _ | m
      · exact hD0 z
      · have hrec := hD_rec m z
        have hDm : D m = fun _ ↦ 0 := funext fun w ↦ ih m (by omega) w
        have hxm : partialX (D m) z = 0 := by rw [hDm, partialX_const]
        have hsum : ∑ x ∈ Finset.antidiagonal m, uSeq q qb x.1 z * D x.2 z = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.mem_antidiagonal] at hx
          rw [ih x.2 (by omega) z, mul_zero]
        rw [hxm, hsum, mul_zero, add_zero] at hrec
        have hmul : (-2 * I) * D (m + 1) z = 0 := hrec.symm
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  ext n
  exact sub_eq_zero.mp (hD_zero n p)

/-- Infinite tower of quasi-conservation laws (`anocons`) for all orders `n + 1` (`n : ℕ`):
`∂ₜ a_x^{(n+1)} + ∂ₓ a_t^{(n+1)} = χ_n`. -/
theorem anocons_succ {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (n : ℕ) (p : ℝ × ℝ) :
    partialT (maknsAx q qb (n + 1)) p + partialX (maknsAt q qb (n + 1)) p =
      chiSeq V' q qb n p := by
  have hm := (isMaknsSolution_iff V' q qb).mp hmakns p
  have hqbxx : partialX (partialX qb) p = V' (qb p * q p) * qb p + I * partialT qb p := by
    linear_combination hm.2
  have hut : PowerSeries.X ^ 2 * utSeries q qb p = rSeries V' q qb p :=
    partialT_uSeq_series hq hqb hV' hmakns p
  have hux : PowerSeries.X * uxSeries q qb p =
      PowerSeries.C (-2 * I) * uSeries q qb p + PowerSeries.C (q p) * PowerSeries.X +
        PowerSeries.C (qb p) * PowerSeries.X * uSeries q qb p ^ 2 := uSeries_eq q qb p
  have hP :
      PowerSeries.C (I * partialT qb p) * PowerSeries.X ^ 2 * uSeries q qb p +
        PowerSeries.C (I * qb p) * (PowerSeries.X ^ 2 * utSeries q qb p) -
        (PowerSeries.C (2 * I * partialX qb p) * PowerSeries.X * uSeries q qb p +
          PowerSeries.C (2 * I * qb p) * (PowerSeries.X * uxSeries q qb p) +
          PowerSeries.C (partialX (partialX qb) p) * PowerSeries.X ^ 2 * uSeries q qb p +
          PowerSeries.C (partialX qb p) * PowerSeries.X * (PowerSeries.X * uxSeries q qb p)) -
        PowerSeries.C (qb p) * PowerSeries.X ^ 3 * tauSeries V' q qb p =
      -PowerSeries.C (partialX qb p * q p + qb p * partialX q p) * PowerSeries.X ^ 2 := by
    rw [hut, hux, hqbxx]
    simp only [rSeries, map_add, map_mul, map_neg]
    have hC2 : (PowerSeries.C (2 : ℂ) : PowerSeries ℂ) = 2 := map_ofNat PowerSeries.C 2
    have hC4 : (PowerSeries.C (4 : ℂ) : PowerSeries ℂ) = 4 := map_ofNat PowerSeries.C 4
    have hI2 : (PowerSeries.C I : PowerSeries ℂ) * PowerSeries.C I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    rw [hC2, hC4]
    ring_nf
    rw [show (PowerSeries.C I : PowerSeries ℂ) ^ 2 = -1 by rw [sq, hI2]]
    ring
  have hcoeff := congrArg (PowerSeries.coeff (n + 3)) hP
  have hax : partialT (maknsAx q qb (n + 1)) p =
      I * partialT qb p * uSeq q qb (n + 1) p + I * qb p * partialT (uSeq q qb (n + 1)) p := by
    rw [maknsAx_def]
    let f1 : ℝ × ℝ → ℂ := fun z ↦ I * qb z
    have hf1 : DifferentiableAt ℝ (fun t ↦ f1 (p.1, t)) p.2 :=
      (differentiableAt_t_of_contDiff hqb p).const_mul I
    have hmul := partialT_mul hf1 (differentiableAt_t_of_contDiff (contDiff_uSeq hq hqb (n + 1)) p)
    change partialT (fun z ↦ f1 z * uSeq q qb (n + 1) z) p = _
    rw [hmul]
    simp only [f1, partialT_const_mul]
  have hat : partialX (maknsAt q qb (n + 1)) p =
      -((2 * I * partialX qb p * uSeq q qb (n + 2) p +
          2 * I * qb p * partialX (uSeq q qb (n + 2)) p) +
        (partialX (partialX qb) p * uSeq q qb (n + 1) p +
          partialX qb p * partialX (uSeq q qb (n + 1)) p)) := by
    rw [maknsAt_def]
    have hsimpl : (fun z ↦ -(2 * I * qb z * uSeq q qb (n + 2) z -
        (if n + 1 = 0 then qb z * q z else 0) + partialX qb z * uSeq q qb (n + 1) z)) =
        fun z ↦ -(2 * I * qb z * uSeq q qb (n + 2) z +
          partialX qb z * uSeq q qb (n + 1) z) := by
      ext z; simp
    rw [hsimpl, partialX_neg]
    let f1 : ℝ × ℝ → ℂ := fun z ↦ 2 * I * qb z
    have hf1 : DifferentiableAt ℝ (fun y ↦ f1 (y, p.2)) p.1 :=
      (differentiableAt_x_of_contDiff hqb p).const_mul (2 * I)
    have d1 : DifferentiableAt ℝ (fun y ↦ f1 (y, p.2) * uSeq q qb (n + 2) (y, p.2)) p.1 :=
      hf1.mul (differentiableAt_x_of_contDiff (contDiff_uSeq hq hqb (n + 2)) p)
    have d2 : DifferentiableAt ℝ (fun y ↦ partialX qb (y, p.2) * uSeq q qb (n + 1) (y, p.2)) p.1 :=
      (differentiableAt_x_of_contDiff (contDiff_partialX_infty hqb) p).mul
        (differentiableAt_x_of_contDiff (contDiff_uSeq hq hqb (n + 1)) p)
    change -(partialX (fun z ↦ f1 z * uSeq q qb (n + 2) z +
        partialX qb z * uSeq q qb (n + 1) z) p) = _
    rw [partialX_add d1 d2, partialX_mul hf1
        (differentiableAt_x_of_contDiff (contDiff_uSeq hq hqb (n + 2)) p),
      partialX_mul (differentiableAt_x_of_contDiff (contDiff_partialX_infty hqb) p)
        (differentiableAt_x_of_contDiff (contDiff_uSeq hq hqb (n + 1)) p)]
    simp only [f1, partialX_const_mul]
  have hrhs : PowerSeries.coeff (n + 3)
      (-PowerSeries.C (partialX qb p * q p + qb p * partialX q p) * PowerSeries.X ^ 2) = 0 := by
    rw [neg_mul, map_neg, PowerSeries.coeff_C_mul_X_pow]
    simp [show n + 3 ≠ 2 by omega]
  rw [hrhs] at hcoeff
  simp only [map_sub, map_add] at hcoeff
  have hle2 : 2 ≤ n + 3 := by omega
  have hle3 : 3 ≤ n + 3 := by omega
  have hc1 : PowerSeries.coeff (n + 3) (PowerSeries.C (I * partialT qb p) * PowerSeries.X ^ 2 *
      uSeries q qb p) = I * partialT qb p * uSeq q qb (n + 1) p := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp [hle2, show n + 3 - 2 = n + 1 by omega, uSeries, PowerSeries.coeff_mk]
  have hc2 : PowerSeries.coeff (n + 3) (PowerSeries.C (I * qb p) *
      (PowerSeries.X ^ 2 * utSeries q qb p)) = I * qb p * partialT (uSeq q qb (n + 1)) p := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp [hle2, show n + 3 - 2 = n + 1 by omega, utSeries, PowerSeries.coeff_mk]
  have hc3 : PowerSeries.coeff (n + 3) (PowerSeries.C (2 * I * partialX qb p) * PowerSeries.X *
      uSeries q qb p) = 2 * I * partialX qb p * uSeq q qb (n + 2) p := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp [uSeries, PowerSeries.coeff_mk]
  have hc4 : PowerSeries.coeff (n + 3) (PowerSeries.C (2 * I * qb p) *
      (PowerSeries.X * uxSeries q qb p)) = 2 * I * qb p * partialX (uSeq q qb (n + 2)) p := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp [uxSeries, PowerSeries.coeff_mk]
  have hc5 : PowerSeries.coeff (n + 3) (PowerSeries.C (partialX (partialX qb) p) *
      PowerSeries.X ^ 2 * uSeries q qb p) = partialX (partialX qb) p * uSeq q qb (n + 1) p := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp [hle2, show n + 3 - 2 = n + 1 by omega, uSeries, PowerSeries.coeff_mk]
  have hc6 : PowerSeries.coeff (n + 3) (PowerSeries.C (partialX qb p) * PowerSeries.X *
      (PowerSeries.X * uxSeries q qb p)) = partialX qb p * partialX (uSeq q qb (n + 1)) p := by
    rw [mul_assoc (PowerSeries.C (partialX qb p)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    simp [uxSeries, PowerSeries.coeff_mk]
  have hc7 : PowerSeries.coeff (n + 3) (PowerSeries.C (qb p) * PowerSeries.X ^ 3 *
      tauSeries V' q qb p) = chiSeq V' q qb n p := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp [hle3, show n + 3 - 3 = n by omega, tauSeries, PowerSeries.coeff_mk, chiSeq_apply]
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7] at hcoeff
  rw [hax, hat]
  linear_combination hcoeff

/-- Unified statement of (`anocons`) for all `n : ℕ`. -/
theorem anocons {V' : ℂ → ℂ} {q qb : ℝ × ℝ → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb)
    (hV' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ V' (qb p * q p)))
    (hmakns : IsMaknsSolution V' q qb) (n : ℕ) (p : ℝ × ℝ) :
    partialT (maknsAx q qb n) p + partialX (maknsAt q qb n) p =
      if n = 0 then 0 else chiSeq V' q qb (n - 1) p := by
  rcases n with _ | k
  · exact (anocons_zero q qb p).trans (by simp)
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    exact anocons_succ hq hqb hV' hmakns k p

end Papers.arxiv_2203_14745
