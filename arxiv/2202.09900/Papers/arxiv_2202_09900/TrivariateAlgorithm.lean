module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "A
   Linear Time, and Constant Space, Algorithm to Compute the Mixed Moments of the Multivariate
   Normal Distributions", arXiv:2202.09900, https://arxiv.org/abs/2202.09900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09900.Bivariate
public import Papers.arxiv_2202_09900.TrivariateRecurrence

import Mathlib.RingTheory.Localization.FractionRing

/-!
# Linear-Time, Constant-Space Trivariate Moment Algorithm `MOM3` (`arXiv:2202.09900`)

Formalizes the linear-time, constant-space trivariate algorithm `MOM3` of Ekhad and Zeilberger
(`arXiv:2202.09900`, lines 130–166), using `mom2` on the `m₁ = 0` boundary slice (`O(m₂ + m₃)`
steps, `O(1)` registers), seven Stein layers to initialize `(M(0, m₂, m₃), ..., M(7, m₂, m₃))`,
and four-register step-2 recurrence stepping via `triPoly` (`O(m₁)` steps, `O(1)` registers).

## Main declarations

- `Papers.arxiv_2202_09900.mom3InitSlice`: `8 × 8` boundary table `M(0, m₂ - j, m₃ - l)` built
  via `mom2` in `O(m₂ + m₃)` steps and `O(1)` registers.
- `Papers.arxiv_2202_09900.mom3InitOctuple`: initial octuple `(M(0, m₂, m₃), ..., M(7, m₂, m₃))`
  built by 7 constant-space Stein layers.
- `Papers.arxiv_2202_09900.mom3Step`: 4-register step-2 recurrence stepper using `triPoly`.
- `Papers.arxiv_2202_09900.mom3` and `Papers.arxiv_2202_09900.mom3StepCount`: linear-time
  (`O(m₁ + m₂ + m₃)` steps), constant-space trivariate moment algorithm over any field `K`.
- `Papers.arxiv_2202_09900.mom3_eq_symMixedMoment` and
  `Papers.arxiv_2202_09900.mom3_eq_mixedMoment`: exact correctness theorems.
- `Papers.arxiv_2202_09900.mom3Sym` and `Papers.arxiv_2202_09900.mom3Sym_eq_symMixedMoment`:
  unconditional symbolic algorithm over `FractionRing (MvPolynomial (Fin 3) ℚ)` for all
  `(m₁, m₂, m₃) : ℕ`, including the paper's `(100, 50, 40)` benchmark.
- `Papers.arxiv_2202_09900.mom3_paper_example_eq_symMixedMoment` and
  `Papers.arxiv_2202_09900.mom3_paper_example_eq_mixedMoment`: unconditional correctness at
  `(c₁₂, c₁₃, c₂₃) = (1/2, 1/3, 1/4)` and `(m₁, m₂, m₃) = (570, 560, 750)`.

## Source correspondence

- `main.tex`: lines 130–166 (`MOM3(c12, c13, c23, [m1, m2, m3])`,
  linear-time and constant-space complexity, `(1/2, 1/3, 1/4)` at `[570, 560, 750]`, and symbolic
  `(c12, c13, c23)` at `[100, 50, 40]`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Nat

namespace Papers.arxiv_2202_09900

/-! ### 1. Constant-Space Boundary Slice and Stein Initialization -/

/-- `8 × 8` boundary table `T j l = M(0, m₂ - j, m₃ - l)` (with `0` when `j > m₂` or `l > m₃`),
computed via `mom2 c₂₃` in `O(m₂ + m₃)` steps and `O(1)` space. -/
def mom3InitSlice {R : Type*} [CommRing R] (c₂₃ : R) (m₂ m₃ : ℕ) : Fin 8 → Fin 8 → R :=
  fun j l ↦ if j.1 ≤ m₂ ∧ l.1 ≤ m₃ then mom2 c₂₃ (m₂ - j.1) (m₃ - l.1) else 0

private lemma mom3InitSlice_spec {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₂ m₃ : ℕ)
    (j l : Fin 8) (hj : j.1 ≤ m₂) (hl : l.1 ≤ m₃) :
    mom3InitSlice c₂₃ m₂ m₃ j l =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![0, m₂ - j.1, m₃ - l.1] := by
  simp only [mom3InitSlice, hj, hl, and_self, ↓reduceIte]
  rw [mom2_eq_symMixedMoment, symMixedMoment_triMatrix_zero_left]

/-- Single constant-space Stein layer advancing `(T_{r-1}, T_r)` to `T_{r+1}` on the `8 × 8`
boundary grid `j, l ∈ Fin 8` using `M(r + 1, a, b) = r M(r - 1, a, b) + c₁₂ a M(r, a - 1, b) +
c₁₃ b M(r, a, b - 1)`. -/
def mom3SteinLayer {R : Type*} [CommRing R] (c₁₂ c₁₃ : R) (m₂ m₃ r : ℕ)
    (prev curr : Fin 8 → Fin 8 → R) : Fin 8 → Fin 8 → R :=
  fun j l ↦
    let t0 : R := (r : R) * prev j l
    let t2 : R :=
      if hj : j.1 + 1 < 8 ∧ j.1 < m₂ then
        c₁₂ * ((m₂ - j.1 : ℕ) : R) * curr ⟨j.1 + 1, hj.1⟩ l
      else 0
    let t3 : R :=
      if hl : l.1 + 1 < 8 ∧ l.1 < m₃ then
        c₁₃ * ((m₃ - l.1 : ℕ) : R) * curr j ⟨l.1 + 1, hl.1⟩
      else 0
    t0 + t2 + t3

private lemma mom3SteinLayer_spec {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₂ m₃ r : ℕ)
    (prev curr : Fin 8 → Fin 8 → R)
    (hprev : ∀ j l : Fin 8, j.1 + l.1 + r ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      prev j l = if r = 0 then 0 else
        symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![r - 1, m₂ - j.1, m₃ - l.1])
    (hcurr : ∀ j l : Fin 8, j.1 + l.1 + r ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      curr j l = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![r, m₂ - j.1, m₃ - l.1]) :
    ∀ j l : Fin 8, j.1 + l.1 + (r + 1) ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      mom3SteinLayer c₁₂ c₁₃ m₂ m₃ r prev curr j l =
        symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![r + 1, m₂ - j.1, m₃ - l.1] := by
  intro j l hsum hj hl
  dsimp only [mom3SteinLayer]
  rw [symMixedMoment_tri_stein0, hprev j l (by omega) hj hl]
  have ht2 :
      (if hj' : j.1 + 1 < 8 ∧ j.1 < m₂ then
          c₁₂ * ((m₂ - j.1 : ℕ) : R) * curr ⟨j.1 + 1, hj'.1⟩ l
        else 0) =
        c₁₂ * ((m₂ - j.1 : ℕ) : R) * (if m₂ - j.1 = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![r, m₂ - j.1 - 1, m₃ - l.1]) := by
    by_cases hjm : j.1 < m₂
    · have hj8 : j.1 + 1 < 8 := by omega
      simp only [hj8, hjm, and_self, ↓reduceDIte]
      rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega),
        hcurr ⟨j.1 + 1, hj8⟩ l (by dsimp; omega) (by dsimp; omega) hl]
      have hsub : m₂ - (j.1 + 1) = m₂ - j.1 - 1 := by omega
      rw [hsub]
    · have hnot : ¬ (j.1 + 1 < 8 ∧ j.1 < m₂) := fun h ↦ hjm h.2
      simp only [hnot, ↓reduceDIte]
      have heq : m₂ - j.1 = 0 := by omega
      simp [heq]
  have ht3 :
      (if hl' : l.1 + 1 < 8 ∧ l.1 < m₃ then
          c₁₃ * ((m₃ - l.1 : ℕ) : R) * curr j ⟨l.1 + 1, hl'.1⟩
        else 0) =
        c₁₃ * ((m₃ - l.1 : ℕ) : R) * (if m₃ - l.1 = 0 then 0 else
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![r, m₂ - j.1, m₃ - l.1 - 1]) := by
    by_cases hlm : l.1 < m₃
    · have hl8 : l.1 + 1 < 8 := by omega
      simp only [hl8, hlm, and_self, ↓reduceDIte]
      rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega),
        hcurr j ⟨l.1 + 1, hl8⟩ (by dsimp; omega) hj (by dsimp; omega)]
      have hsub : m₃ - (l.1 + 1) = m₃ - l.1 - 1 := by omega
      rw [hsub]
    · have hnot : ¬ (l.1 + 1 < 8 ∧ l.1 < m₃) := fun h ↦ hlm h.2
      simp only [hnot, ↓reduceDIte]
      have heq : m₃ - l.1 = 0 := by omega
      simp [heq]
  rw [ht2, ht3]

/-- Constant-space (`O(1)` register) computation of the initial octuple
`(M(0, m₂, m₃), M(1, m₂, m₃), ..., M(7, m₂, m₃))`. -/
def mom3InitOctuple {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₂ m₃ : ℕ) :
    Fin 8 → R :=
  let t0 := mom3InitSlice c₂₃ m₂ m₃
  let z : Fin 8 → Fin 8 → R := fun _ _ ↦ 0
  let t1 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 0 z t0
  let t2 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 1 t0 t1
  let t3 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 2 t1 t2
  let t4 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 3 t2 t3
  let t5 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 4 t3 t4
  let t6 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 5 t4 t5
  let t7 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 6 t5 t6
  ![t0 0 0, t1 0 0, t2 0 0, t3 0 0, t4 0 0, t5 0 0, t6 0 0, t7 0 0]

private lemma mom3InitOctuple_spec {R : Type*} [CommRing R] (c₁₂ c₁₃ c₂₃ : R) (m₂ m₃ : ℕ)
    (r : Fin 8) :
    mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃ r =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![r.1, m₂, m₃] := by
  let t0 := mom3InitSlice c₂₃ m₂ m₃
  let z : Fin 8 → Fin 8 → R := fun _ _ ↦ 0
  let t1 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 0 z t0
  let t2 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 1 t0 t1
  let t3 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 2 t1 t2
  let t4 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 3 t2 t3
  let t5 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 4 t3 t4
  let t6 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 5 t4 t5
  let t7 := mom3SteinLayer c₁₂ c₁₃ m₂ m₃ 6 t5 t6
  have ht0 : ∀ j l : Fin 8, j.1 + l.1 + 0 ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      t0 j l = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![0, m₂ - j.1, m₃ - l.1] :=
    fun j l _ hj hl ↦ mom3InitSlice_spec c₁₂ c₁₃ c₂₃ m₂ m₃ j l hj hl
  have ht1 : ∀ j l : Fin 8, j.1 + l.1 + 1 ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      t1 j l = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![1, m₂ - j.1, m₃ - l.1] :=
    mom3SteinLayer_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 0 z t0 (fun _ _ _ _ _ ↦ rfl) ht0
  have ht2 : ∀ j l : Fin 8, j.1 + l.1 + 2 ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      t2 j l = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![2, m₂ - j.1, m₃ - l.1] :=
    mom3SteinLayer_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 1 t0 t1
      (fun j l hs hj hl ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero 0 h).elim)]
        exact ht0 j l (by omega) hj hl) ht1
  have ht3 : ∀ j l : Fin 8, j.1 + l.1 + 3 ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      t3 j l = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![3, m₂ - j.1, m₃ - l.1] :=
    mom3SteinLayer_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 2 t1 t2
      (fun j l hs hj hl ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero 1 h).elim)]
        exact ht1 j l (by omega) hj hl) ht2
  have ht4 : ∀ j l : Fin 8, j.1 + l.1 + 4 ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      t4 j l = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![4, m₂ - j.1, m₃ - l.1] :=
    mom3SteinLayer_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 3 t2 t3
      (fun j l hs hj hl ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero 2 h).elim)]
        exact ht2 j l (by omega) hj hl) ht3
  have ht5 : ∀ j l : Fin 8, j.1 + l.1 + 5 ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      t5 j l = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![5, m₂ - j.1, m₃ - l.1] :=
    mom3SteinLayer_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 4 t3 t4
      (fun j l hs hj hl ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero 3 h).elim)]
        exact ht3 j l (by omega) hj hl) ht4
  have ht6 : ∀ j l : Fin 8, j.1 + l.1 + 6 ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      t6 j l = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![6, m₂ - j.1, m₃ - l.1] :=
    mom3SteinLayer_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 5 t4 t5
      (fun j l hs hj hl ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero 4 h).elim)]
        exact ht4 j l (by omega) hj hl) ht5
  have ht7 : ∀ j l : Fin 8, j.1 + l.1 + 7 ≤ 7 → j.1 ≤ m₂ → l.1 ≤ m₃ →
      t7 j l = symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![7, m₂ - j.1, m₃ - l.1] :=
    mom3SteinLayer_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 6 t5 t6
      (fun j l hs hj hl ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero 5 h).elim)]
        exact ht5 j l (by omega) hj hl) ht6
  fin_cases r
  · exact ht0 0 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)
  · exact ht1 0 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)
  · exact ht2 0 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)
  · exact ht3 0 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)
  · exact ht4 0 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)
  · exact ht5 0 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)
  · exact ht6 0 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)
  · exact ht7 0 0 (by simp) (Nat.zero_le _) (Nat.zero_le _)

/-! ### 2. Constant-Space 4-Register Recurrence Stepper `mom3Step` and `mom3` -/

/-- Constant-space (`4`-register) step-2 recurrence stepper advancing
`(M(k, m₂, m₃), M(k + 2, m₂, m₃), M(k + 4, m₂, m₃), M(k + 6, m₂, m₃))` by `n` even steps
along coordinate `1` to
`(M(k + 2n, m₂, m₃), M(k + 2n + 2, m₂, m₃), M(k + 2n + 4, m₂, m₃), M(k + 2n + 6, m₂, m₃))`. -/
def mom3Step {K : Type*} [Field K] (c₁₂ c₁₃ c₂₃ : K) (m₂ m₃ k0 : ℕ)
    (init : K × K × K × K) : ℕ → K × K × K × K
  | 0 => init
  | n + 1 =>
    let st := mom3Step c₁₂ c₁₃ c₂₃ m₂ m₃ k0 init n
    let k : ℕ := k0 + 2 * n
    let p0 := triPoly 0 c₁₂ c₁₃ c₂₃ k m₂ m₃
    let p1 := triPoly 1 c₁₂ c₁₃ c₂₃ k m₂ m₃
    let p2 := triPoly 2 c₁₂ c₁₃ c₂₃ k m₂ m₃
    let p3 := triPoly 3 c₁₂ c₁₃ c₂₃ k m₂ m₃
    let p4 := triPoly 4 c₁₂ c₁₃ c₂₃ k m₂ m₃
    let nxt : K := -(p0 * st.1 + p1 * st.2.1 + p2 * st.2.2.1 + p3 * st.2.2.2) / p4
    (st.2.1, st.2.2.1, st.2.2.2, nxt)

private lemma mom3Step_spec {K : Type*} [Field K] (c₁₂ c₁₃ c₂₃ : K) (m₂ m₃ k0 n : ℕ)
    (hlead : ∀ j < n, triPoly 4 c₁₂ c₁₃ c₂₃ (k0 + 2 * j) m₂ m₃ ≠ 0) :
    mom3Step c₁₂ c₁₃ c₂₃ m₂ m₃ k0
        (symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![k0, m₂, m₃],
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![k0 + 2, m₂, m₃],
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![k0 + 4, m₂, m₃],
          symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![k0 + 6, m₂, m₃]) n =
      (symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![k0 + 2 * n, m₂, m₃],
        symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![k0 + 2 * n + 2, m₂, m₃],
        symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![k0 + 2 * n + 4, m₂, m₃],
        symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![k0 + 2 * n + 6, m₂, m₃]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [mom3Step]
    rw [ih (fun j hj ↦ hlead j (Nat.lt_succ_of_lt hj))]
    dsimp only
    have hp4 : triPoly 4 c₁₂ c₁₃ c₂₃ (k0 + 2 * n) m₂ m₃ ≠ 0 := hlead n (Nat.lt_succ_self n)
    have hrec := trivariate_pure_recurrence c₁₂ c₁₃ c₂₃ (k0 + 2 * n) m₂ m₃
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, add_zero, mul_one] at hrec
    have hv3 : (3 : Fin 5).1 = 3 := rfl
    have hv4 : (4 : Fin 5).1 = 4 := rfl
    rw [hv3, hv4] at hrec
    have h4 : (k0 + 2 * n + 2 * 2 : ℕ) = k0 + 2 * n + 4 := by omega
    have h6 : (k0 + 2 * n + 2 * 3 : ℕ) = k0 + 2 * n + 6 := by omega
    have h8 : (k0 + 2 * n + 2 * 4 : ℕ) = k0 + 2 * n + 2 + 6 := by omega
    have h2 : (k0 + 2 * (n + 1) : ℕ) = k0 + 2 * n + 2 := by omega
    have h4' : (k0 + 2 * n + 2 + 2 : ℕ) = k0 + 2 * n + 4 := by omega
    have h6' : (k0 + 2 * n + 2 + 4 : ℕ) = k0 + 2 * n + 6 := by omega
    rw [h4, h6, h8] at hrec
    rw [h2, h4', h6']
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    rw [div_eq_iff hp4]
    linear_combination -hrec

/-- **Linear-Time, Constant-Space Trivariate Moment Algorithm (`MOM3`)**:
computes the mixed moment `M_{[[1,c₁₂,c₁₃],[c₁₂,1,c₂₃],[c₁₃,c₂₃,1]]}(m₁, m₂, m₃)` over any
field `K` using fixed-size boundary/step register tuples in `O(m₁ + m₂ + m₃)` arithmetic steps. -/
def mom3 {K : Type*} [Field K] (c₁₂ c₁₃ c₂₃ : K) (m₁ m₂ m₃ : ℕ) : K :=
  let init := mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃
  match m₁ with
  | 0 => init 0
  | 1 => init 1
  | 2 => init 2
  | 3 => init 3
  | 4 => init 4
  | 5 => init 5
  | 6 => init 6
  | 7 => init 7
  | m + 8 =>
    if (m + 8) % 2 = 0 then
      (mom3Step c₁₂ c₁₃ c₂₃ m₂ m₃ 0 (init 0, init 2, init 4, init 6) ((m + 8) / 2 - 3)).2.2.2
    else
      (mom3Step c₁₂ c₁₃ c₂₃ m₂ m₃ 1 (init 1, init 3, init 5, init 7) ((m + 7) / 2 - 3)).2.2.2

/-- Exact loop-iteration count of `mom3 c₁₂ c₁₃ c₂₃ m₁ m₂ m₃`: bounded by
`64 * m₃ + 32 * m₂ + 7 + m₁ / 2` (linear time in `m₁ + m₂ + m₃`). -/
def mom3StepCount (m₁ m₂ m₃ : ℕ) : ℕ :=
  (∑ j : Fin 8, ∑ l : Fin 8,
    if j.1 ≤ m₂ ∧ l.1 ≤ m₃ then mom2StepCount (m₂ - j.1) (m₃ - l.1) else 0) +
    7 + if m₁ ≤ 7 then 0 else if m₁ % 2 = 0 then m₁ / 2 - 3 else (m₁ - 1) / 2 - 3

theorem mom3StepCount_le (m₁ m₂ m₃ : ℕ) :
    mom3StepCount m₁ m₂ m₃ ≤ 64 * m₃ + 32 * m₂ + 7 + m₁ / 2 := by
  dsimp [mom3StepCount]
  have hsum :
      (∑ j : Fin 8, ∑ l : Fin 8,
        if j.1 ≤ m₂ ∧ l.1 ≤ m₃ then mom2StepCount (m₂ - j.1) (m₃ - l.1) else 0) ≤
      64 * m₃ + 32 * m₂ := by
    have hterm : ∀ j l : Fin 8,
        (if j.1 ≤ m₂ ∧ l.1 ≤ m₃ then mom2StepCount (m₂ - j.1) (m₃ - l.1) else 0) ≤
          m₃ + m₂ / 2 := by
      intro j l
      split_ifs with h
      · have hle := mom2StepCount_le (m₂ - j.1) (m₃ - l.1)
        omega
      · omega
    calc
      (∑ j : Fin 8, ∑ l : Fin 8,
          if j.1 ≤ m₂ ∧ l.1 ≤ m₃ then mom2StepCount (m₂ - j.1) (m₃ - l.1) else 0)
        ≤ ∑ _j : Fin 8, ∑ _l : Fin 8, (m₃ + m₂ / 2) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hterm j l
      _ = 64 * (m₃ + m₂ / 2) := by simp; omega
      _ ≤ 64 * m₃ + 32 * m₂ := by omega
  have htail :
      (if m₁ ≤ 7 then 0 else if m₁ % 2 = 0 then m₁ / 2 - 3 else (m₁ - 1) / 2 - 3) ≤ m₁ / 2 := by
    split_ifs <;> omega
  omega

private lemma mom3_succ8 {K : Type*} [Field K] (c₁₂ c₁₃ c₂₃ : K) (m m₂ m₃ : ℕ) :
    mom3 c₁₂ c₁₃ c₂₃ (m + 8) m₂ m₃ =
      let init := mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃
      if (m + 8) % 2 = 0 then
        (mom3Step c₁₂ c₁₃ c₂₃ m₂ m₃ 0 (init 0, init 2, init 4, init 6) ((m + 8) / 2 - 3)).2.2.2
      else
        (mom3Step c₁₂ c₁₃ c₂₃ m₂ m₃ 1 (init 1, init 3, init 5, init 7) ((m + 7) / 2 - 3)).2.2.2 :=
  rfl

/-- **Exactness of `mom3` (`symMixedMoment`)**: whenever the leading recurrence coefficient
`triPoly 4 c₁₂ c₁₃ c₂₃ k m₂ m₃` is nonzero for `k < m₁`, `mom3 c₁₂ c₁₃ c₂₃ m₁ m₂ m₃` equals
`symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃]`. -/
theorem mom3_eq_symMixedMoment {K : Type*} [Field K] (c₁₂ c₁₃ c₂₃ : K) (m₁ m₂ m₃ : ℕ)
    (hlead : ∀ k < m₁, triPoly 4 c₁₂ c₁₃ c₂₃ k m₂ m₃ ≠ 0) :
    mom3 c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃] := by
  have hi0 : mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃ 0 =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![0, m₂, m₃] :=
    mom3InitOctuple_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 0
  have hi1 : mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃ 1 =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![1, m₂, m₃] :=
    mom3InitOctuple_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 1
  have hi2 : mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃ 2 =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![2, m₂, m₃] :=
    mom3InitOctuple_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 2
  have hi3 : mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃ 3 =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![3, m₂, m₃] :=
    mom3InitOctuple_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 3
  have hi4 : mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃ 4 =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![4, m₂, m₃] :=
    mom3InitOctuple_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 4
  have hi5 : mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃ 5 =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![5, m₂, m₃] :=
    mom3InitOctuple_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 5
  have hi6 : mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃ 6 =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![6, m₂, m₃] :=
    mom3InitOctuple_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 6
  have hi7 : mom3InitOctuple c₁₂ c₁₃ c₂₃ m₂ m₃ 7 =
      symMixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![7, m₂, m₃] :=
    mom3InitOctuple_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 7
  rcases m₁ with _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact hi0
  · exact hi1
  · exact hi2
  · exact hi3
  · exact hi4
  · exact hi5
  · exact hi6
  · exact hi7
  · rw [mom3_succ8]
    dsimp only
    rw [hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7]
    by_cases heven : (m + 8) % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h heven).elim)]
      have hspec := mom3Step_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 0 ((m + 8) / 2 - 3)
        (fun j hj ↦ hlead (0 + 2 * j) (by omega))
      have hidx : 0 + 2 * ((m + 8) / 2 - 3) + 6 = m + 8 := by omega
      have h4 := congrArg (fun x ↦ x.2.2.2) hspec
      rw [h4, hidx]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (heven h).elim)]
      have hspec := mom3Step_spec c₁₂ c₁₃ c₂₃ m₂ m₃ 1 ((m + 7) / 2 - 3)
        (fun j hj ↦ hlead (1 + 2 * j) (by omega))
      have hidx : 1 + 2 * ((m + 7) / 2 - 3) + 6 = m + 8 := by omega
      have h4 := congrArg (fun x ↦ x.2.2.2) hspec
      rw [h4, hidx]

/-- **Exactness of `mom3` (Analytic Multivariate Normal Case)**:
for any positive-semidefinite trivariate correlation matrix `triMatrix c₁₂ c₁₃ c₂₃` whose leading
recurrence coefficient does not vanish below `m₁`, `mom3 c₁₂ c₁₃ c₂₃ m₁ m₂ m₃` equals the
analytic Gaussian integral `mixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃]`. -/
theorem mom3_eq_mixedMoment {c₁₂ c₁₃ c₂₃ : ℝ}
    (hpsd : (triMatrix c₁₂ c₁₃ c₂₃).PosSemidef) (m₁ m₂ m₃ : ℕ)
    (hlead : ∀ k < m₁, triPoly 4 c₁₂ c₁₃ c₂₃ k m₂ m₃ ≠ 0) :
    mom3 c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ =
      mixedMoment (triMatrix c₁₂ c₁₃ c₂₃) ![m₁, m₂, m₃] := by
  rw [mom3_eq_symMixedMoment c₁₂ c₁₃ c₂₃ m₁ m₂ m₃ hlead, ← mixedMoment_eq_symMixedMoment hpsd]

/-! ### 3. Unconditional Symbolic Algorithm and Paper Benchmarks -/

/-- The field of rational functions `ℚ(c₁₂, c₁₃, c₂₃)` used to execute `mom3` symbolically
without division-by-zero exceptions. -/
abbrev TriSymField := FractionRing (MvPolynomial (Fin 3) ℚ)

/-- Symbolic correlation `c₁₂` in `TriSymField`. -/
noncomputable def symC12 : TriSymField :=
  algebraMap (MvPolynomial (Fin 3) ℚ) TriSymField (MvPolynomial.X 0)

/-- Symbolic correlation `c₁₃` in `TriSymField`. -/
noncomputable def symC13 : TriSymField :=
  algebraMap (MvPolynomial (Fin 3) ℚ) TriSymField (MvPolynomial.X 1)

/-- Symbolic correlation `c₂₃` in `TriSymField`. -/
noncomputable def symC23 : TriSymField :=
  algebraMap (MvPolynomial (Fin 3) ℚ) TriSymField (MvPolynomial.X 2)

/-- Unconditional symbolic trivariate moment algorithm `MOM3(c₁₂, c₁₃, c₂₃, [m₁, m₂, m₃])`
in `ℚ(c₁₂, c₁₃, c₂₃)`. -/
noncomputable def mom3Sym (m₁ m₂ m₃ : ℕ) : TriSymField :=
  mom3 symC12 symC13 symC23 m₁ m₂ m₃

/-- **Unconditional Symbolic Correctness**: for every `(m₁, m₂, m₃) : ℕ`, `mom3Sym m₁ m₂ m₃`
computes the exact polynomial `symMixedMoment (triMatrix (X 0) (X 1) (X 2)) ![m₁, m₂, m₃]` inside
`ℚ(c₁₂, c₁₃, c₂₃)`. -/
theorem mom3Sym_eq_symMixedMoment (m₁ m₂ m₃ : ℕ) :
    mom3Sym m₁ m₂ m₃ =
      algebraMap (MvPolynomial (Fin 3) ℚ) TriSymField
        (symMixedMoment (triMatrix (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
          ![m₁, m₂, m₃]) := by
  have hlead : ∀ k < m₁, triPoly 4 symC12 symC13 symC23 k m₂ m₃ ≠ 0 := by
    intro k _ h0
    have hmap : triPoly 4 symC12 symC13 symC23 k m₂ m₃ =
        algebraMap (MvPolynomial (Fin 3) ℚ) TriSymField
          (triPoly 4 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) k m₂ m₃) := by
      simp only [symC12, symC13, symC23, map_triPoly]
    rw [hmap] at h0
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) TriSymField
    exact trivariate_pure_recurrence_nontrivial k m₂ m₃ (hinj (h0.trans (map_zero _).symm))
  rw [mom3Sym, mom3_eq_symMixedMoment symC12 symC13 symC23 m₁ m₂ m₃ hlead]
  simp only [symC12, symC13, symC23, map_triMatrix, map_symMixedMoment]

/-- Paper symbolic benchmark (`main.tex` line 164): `MOM3(c12, c13, c23, [100, 50, 40])`
computes the exact symbolic `(100, 50, 40)` mixed moment unconditionally. -/
theorem mom3Sym_hundred_fifty_forty :
    mom3Sym 100 50 40 =
      algebraMap (MvPolynomial (Fin 3) ℚ) TriSymField
        (symMixedMoment (triMatrix (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
          ![100, 50, 40]) :=
  mom3Sym_eq_symMixedMoment 100 50 40

/-- Paper numerical benchmark (`main.tex` line 151, symbolic side):
`MOM3(1/2, 1/3, 1/4, [570, 560, 750])` equals the exact `(570, 560, 750)` mixed moment. -/
theorem mom3_paper_example_eq_symMixedMoment :
    mom3 (1 / 2 : ℚ) (1 / 3) (1 / 4) 570 560 750 =
      symMixedMoment (triMatrix (1 / 2 : ℚ) (1 / 3) (1 / 4)) ![570, 560, 750] :=
  mom3_eq_symMixedMoment (1 / 2 : ℚ) (1 / 3) (1 / 4) 570 560 750
    (fun k _ ↦ ne_of_lt (trivariate_pure_recurrence_paper_example_nonzero k))

/-- Paper numerical benchmark (`main.tex` line 151, analytic Gaussian integral side):
`MOM3(1/2, 1/3, 1/4, [570, 560, 750])` equals the exact multivariate normal integral
`mixedMoment (triMatrix (1/2) (1/3) (1/4)) ![570, 560, 750]`. -/
theorem mom3_paper_example_eq_mixedMoment :
    mom3 (1 / 2 : ℝ) (1 / 3) (1 / 4) 570 560 750 =
      mixedMoment (triMatrix (1 / 2 : ℝ) (1 / 3) (1 / 4)) ![570, 560, 750] := by
  have hpsd : (triMatrix (1 / 2 : ℝ) (1 / 3) (1 / 4)).PosSemidef := by
    rw [triMatrix_posSemidef_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [triDet_def]
  refine mom3_eq_mixedMoment hpsd 570 560 750 fun k _ h0 ↦ ?_
  have hq := trivariate_pure_recurrence_paper_example_nonzero k
  have hcast : ((triPoly 4 (1 / 2 : ℚ) (1 / 3) (1 / 4) k 560 750 : ℚ) : ℝ) =
      triPoly 4 (1 / 2 : ℝ) (1 / 3) (1 / 4) k 560 750 := by
    have hmap := map_triPoly (algebraMap ℚ ℝ) 4 (1 / 2 : ℚ) (1 / 3) (1 / 4) k 560 750
    simpa using hmap
  rw [← hcast] at h0
  exact ne_of_lt hq (Rat.cast_eq_zero.mp h0)

end Papers.arxiv_2202_09900
