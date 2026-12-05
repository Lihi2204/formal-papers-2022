module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo
   Bai, Hanxu Hou, "Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower
   Repair Bandwidth", arXiv:2209.09691 (v1), https://arxiv.org/abs/2209.09691. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09691.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Construction and MDS Array Property of the Second Piggybacking Code

This module formalizes the construction of the second piggybacking code family
`\mathcal{C}_2(n, k, s \cdot r, L)` over an arbitrary field `F` (`r = n - k`, `2 \le s \le r`,
`1 \le L < s`), together with a proof under standard Lean axioms that `\mathcal{C}_2` is an
`(n, k)` Maximum Distance Separable (MDS) array code of sub-packetization `m = s \cdot r` and
dimension `k \cdot s \cdot r`.

## Main declarations

* `Papers.arxiv_2209_09691.col2Idx`, `Papers.arxiv_2209_09691.col2Equiv`:
  row-major column bijection `Fin s × Fin r ≃ Fin (s * r)` partitioning `s * r` columns into `s`
  blocks of `r` columns.
* `Papers.arxiv_2209_09691.cyclicShiftIdx`, `Papers.arxiv_2209_09691.cyclicShiftEquiv`:
  cyclic parity-symbol shift `(x + r - i) mod r` on `Fin r`.
* `Papers.arxiv_2209_09691.psSize2`, `Papers.arxiv_2209_09691.psTable2`,
  `Papers.arxiv_2209_09691.piggyback2Count`, `Papers.arxiv_2209_09691.piggyback2`:
  Protect Symbols (PS) table, balanced piggyback counts summing to `psSize2`, and linear
  piggyback functions `g(j, s - u)`.
* `Papers.arxiv_2209_09691.fPrime2`, `Papers.arxiv_2209_09691.fDoublePrime2`:
  intermediate cyclically shifted piggybacked parity symbols and `2 × 2` transformed parity
  symbols, with explicit `2 × 2` inversion and recovery formulas.
* `Papers.arxiv_2209_09691.code2Encode`, `Papers.arxiv_2209_09691.code2`,
  `Papers.arxiv_2209_09691.finrank_code2`, `Papers.arxiv_2209_09691.isMDSArrayCode_code2`:
  systematic encoder, linear array code `\mathcal{C}_2(n, k, s \cdot r, L)`, dimension formula
  `k * (s * (n - k))`, and proof of the `(n, k)` MDS array code property.
* `Papers.arxiv_2209_09691.example2_piggyback_formulas`,
  `Papers.arxiv_2209_09691.isMDSArrayCode_code2_example2`:
  explicit verification of the piggyback formulas and MDS array property for `(n, k, s, L) =
  (12, 8, 4, 2)`.

## Source correspondence

* `piggyback-v9.tex`:
  * Section IV (, lines 524–611):
    * Step 1 (lines 537–542): `s * r` base `(n, k)` MDS code instances indexed by `col2Idx`.
    * Step 2 (lines 543–549): cyclic parity shifts `cyclicShiftIdx`.
    * Step 3 (lines 550–579, Eq. `\eqref{gx}`): Protect Symbols `psTable2` and piggyback
      functions `piggyback2` (`0`-indexed `u : Fin L` corresponds to `1`-indexed group
      `i = u + 1`, placed in block `s - 1 - u` corresponding to `s - i + 1`).
    * Step 4 (lines 580–611, Eq. `\eqref{eq:trans}`): parity transformation `fDoublePrime2` and
      `2 × 2` recovery identities.
  * Example 5 (, lines 613–642): `(n, k, m, L) = (12, 8, 16, 2)` piggyback formulas
    (where the example writes the second argument of `g` as the `1`-based group index `1, 2`
    rather than `s - i + 1 = 4, 3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Column block bijection and cyclic parity shifts -/

section IndexBijections

/-- Column index `ℓ * r + i` in `Fin (s * r)` for block `ℓ : Fin s` and offset `i : Fin r`. -/
def col2Idx (s r : ℕ) (ℓ : Fin s) (i : Fin r) : Fin (s * r) :=
  ⟨ℓ.1 * r + i.1, by
    calc
      ℓ.1 * r + i.1 < ℓ.1 * r + r := Nat.add_lt_add_left i.2 _
      _ = (ℓ.1 + 1) * r := by ring
      _ ≤ s * r := Nat.mul_le_mul_right r ℓ.2⟩

/-- Defining equation for `col2Idx`. -/
theorem col2Idx_def (s r : ℕ) (ℓ : Fin s) (i : Fin r) :
    col2Idx s r ℓ i =
      ⟨ℓ.1 * r + i.1, by
        calc
          ℓ.1 * r + i.1 < ℓ.1 * r + r := Nat.add_lt_add_left i.2 _
          _ = (ℓ.1 + 1) * r := by ring
          _ ≤ s * r := Nat.mul_le_mul_right r ℓ.2⟩ := rfl

@[simp]
theorem col2Idx_val (s r : ℕ) (ℓ : Fin s) (i : Fin r) :
    (col2Idx s r ℓ i).1 = ℓ.1 * r + i.1 := rfl

/-- Row-major equivalence `Fin s × Fin r ≃ Fin (s * r)` splitting `s * r` columns into `s` blocks
of size `r`. -/
def col2Equiv (s r : ℕ) : Fin s × Fin r ≃ Fin (s * r) where
  toFun p := col2Idx s r p.1 p.2
  invFun m :=
    have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by subst hr0; exact Nat.not_lt_zero _ m.2
    (⟨m.1 / r, (Nat.div_lt_iff_lt_mul hr).mpr m.2⟩,
     ⟨m.1 % r, Nat.mod_lt m.1 hr⟩)
  left_inv p := by
    have hr : 0 < r := Nat.zero_lt_of_lt p.2.2
    ext
    · dsimp [col2Idx]
      rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp [col2Idx]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv m := by
    apply Fin.ext
    dsimp [col2Idx]
    rw [mul_comm]
    exact Nat.div_add_mod m.1 r

@[simp]
theorem col2Equiv_apply (s r : ℕ) (p : Fin s × Fin r) :
    col2Equiv s r p = col2Idx s r p.1 p.2 := rfl

@[simp]
theorem col2Equiv_symm_fst_val (s r : ℕ) (m : Fin (s * r)) :
    ((col2Equiv s r).symm m).1.1 = m.1 / r := rfl

@[simp]
theorem col2Equiv_symm_snd_val (s r : ℕ) (m : Fin (s * r)) :
    ((col2Equiv s r).symm m).2.1 = m.1 % r := rfl

theorem col2Equiv_symm_apply (s r : ℕ) (m : Fin (s * r)) (hr : 0 < r) :
    (col2Equiv s r).symm m =
      (⟨m.1 / r, (Nat.div_lt_iff_lt_mul hr).mpr m.2⟩, ⟨m.1 % r, Nat.mod_lt m.1 hr⟩) := by
  ext <;> rfl

/-- Cyclically shifted parity index `(x + r - i) mod r` in `Fin r` (`0`-indexed form of
`((x - i) mod r) + 1`). -/
def cyclicShiftIdx (r : ℕ) (hr : 1 ≤ r) (x i : Fin r) : Fin r :=
  ⟨(x.1 + r - i.1) % r, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)⟩

/-- Defining equation for `cyclicShiftIdx`. -/
theorem cyclicShiftIdx_def (r : ℕ) (hr : 1 ≤ r) (x i : Fin r) :
    cyclicShiftIdx r hr x i =
      ⟨(x.1 + r - i.1) % r, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)⟩ := rfl

@[simp]
theorem cyclicShiftIdx_val (r : ℕ) (hr : 1 ≤ r) (x i : Fin r) :
    (cyclicShiftIdx r hr x i).1 = (x.1 + r - i.1) % r := rfl

@[simp]
theorem cyclicShiftIdx_self (r : ℕ) (hr : 1 ≤ r) (i : Fin r) :
    cyclicShiftIdx r hr i i = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩ := by
  ext
  dsimp [cyclicShiftIdx]
  rw [Nat.add_sub_cancel_left, Nat.mod_self]

theorem cyclicShiftIdx_eq_of_le {r : ℕ} (hr : 1 ≤ r) {x i : Fin r} (h : i.1 ≤ x.1) :
    cyclicShiftIdx r hr x i = ⟨x.1 - i.1, by omega⟩ := by
  ext
  dsimp [cyclicShiftIdx]
  have heq : x.1 + r - i.1 = (x.1 - i.1) + r := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cyclicShiftIdx_eq_of_lt {r : ℕ} (hr : 1 ≤ r) {x i : Fin r} (h : x.1 < i.1) :
    cyclicShiftIdx r hr x i = ⟨x.1 + r - i.1, by omega⟩ := by
  ext
  dsimp [cyclicShiftIdx]
  exact Nat.mod_eq_of_lt (by omega)

/-- Cyclic shift permutation `x ↦ (x + r - i) mod r` on `Fin r` for fixed `i : Fin r`. -/
def cyclicShiftEquiv (r : ℕ) (hr : 1 ≤ r) (i : Fin r) : Fin r ≃ Fin r where
  toFun x := cyclicShiftIdx r hr x i
  invFun y := ⟨(y.1 + i.1) % r, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)⟩
  left_inv x := by
    ext
    dsimp [cyclicShiftIdx]
    rw [Nat.mod_add_mod]
    have heq : x.1 + r - i.1 + i.1 = x.1 + r := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  right_inv y := by
    ext
    dsimp [cyclicShiftIdx]
    by_cases hlt : y.1 + i.1 < r
    · rw [Nat.mod_eq_of_lt hlt]
      have heq : y.1 + i.1 + r - i.1 = y.1 + r := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]
    · have hsub : y.1 + i.1 - r < r := by omega
      have heq1 : y.1 + i.1 = (y.1 + i.1 - r) + r := by omega
      rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      have heq2 : y.1 + i.1 - r + r - i.1 = y.1 := by omega
      rw [heq2, Nat.mod_eq_of_lt y.2]

@[simp]
theorem cyclicShiftEquiv_apply (r : ℕ) (hr : 1 ≤ r) (i x : Fin r) :
    cyclicShiftEquiv r hr i x = cyclicShiftIdx r hr x i := rfl

@[simp]
theorem cyclicShiftEquiv_symm_apply (r : ℕ) (hr : 1 ≤ r) (i y : Fin r) :
    (cyclicShiftEquiv r hr i).symm y =
      ⟨(y.1 + i.1) % r, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)⟩ := rfl

/-- For fixed `i : Fin r`, `x ↦ cyclicShiftIdx r hr x i` is injective. -/
theorem cyclicShiftIdx_injective (r : ℕ) (hr : 1 ≤ r) (i : Fin r) :
    Function.Injective (fun x : Fin r ↦ cyclicShiftIdx r hr x i) :=
  (cyclicShiftEquiv r hr i).injective

end IndexBijections

/-! ### Protect Symbols and piggyback functions -/

section Piggyback2

/-- Total number `p_u = |\Phi_u| (s - (u + 1)) r` of Protect Symbols (PS) in data group `u`. -/
def psSize2 (k s r L : ℕ) (u : Fin L) : ℕ :=
  phiSize k L u * ((s - (u.1 + 1)) * r)

/-- Defining equation for `psSize2`. -/
theorem psSize2_def (k s r L : ℕ) (u : Fin L) :
    psSize2 k s r L u = phiSize k L u * ((s - (u.1 + 1)) * r) := rfl

/-- Protect Symbol `t_{u, q * ((s - (u + 1)) * r) + (ℓ * r + i)}` in data group `u : Fin L`,
local row `q : Fin (phiSize k L u)`, block `ℓ : Fin (s - (u + 1))`, and offset `i : Fin r`. -/
def psTable2 {F : Type*} {n k s L : ℕ} (hL1 : 1 ≤ L)
    (a : Fin (s * (n - k)) → (Fin k → F))
    (u : Fin L) (q : Fin (phiSize k L u)) (ℓ : Fin (s - (u.1 + 1))) (i : Fin (n - k)) : F :=
  a (col2Idx s (n - k) ⟨ℓ.1, by omega⟩ i)
    ⟨phiOffset k L u.1 + q.1, by
      have h1 : phiOffset k L u.1 + q.1 < phiOffset k L (u.1 + 1) := by
        rw [phiOffset_succ]
        exact Nat.add_lt_add_left q.2 _
      exact h1.trans_le (phiOffset_le_self k hL1 u.2)⟩

/-- Defining equation for `psTable2`. -/
theorem psTable2_def {F : Type*} {n k s L : ℕ} (hL1 : 1 ≤ L)
    (a : Fin (s * (n - k)) → (Fin k → F))
    (u : Fin L) (q : Fin (phiSize k L u)) (ℓ : Fin (s - (u.1 + 1))) (i : Fin (n - k)) :
    psTable2 hL1 a u q ℓ i =
      a (col2Idx s (n - k) ⟨ℓ.1, by omega⟩ i)
        ⟨phiOffset k L u.1 + q.1, by
          have h1 : phiOffset k L u.1 + q.1 < phiOffset k L (u.1 + 1) := by
            rw [phiOffset_succ]
            exact Nat.add_lt_add_left q.2 _
          exact h1.trans_le (phiOffset_le_self k hL1 u.2)⟩ := rfl

/-- Number `s_{u, j}` of Protect Symbols summed in piggyback function `j : Fin (r * (r - 1))`
for data group `u : Fin L`. -/
def piggyback2Count (k s r L : ℕ) (u : Fin L) (j : Fin (r * (r - 1))) : ℕ :=
  if j.1 < psSize2 k s r L u then
    (psSize2 k s r L u - (j.1 + 1)) / (r * (r - 1)) + 1
  else
    0

/-- Defining equation for `piggyback2Count`. -/
theorem piggyback2Count_def (k s r L : ℕ) (u : Fin L) (j : Fin (r * (r - 1))) :
    piggyback2Count k s r L u j =
      if j.1 < psSize2 k s r L u then
        (psSize2 k s r L u - (j.1 + 1)) / (r * (r - 1)) + 1
      else
        0 := rfl

/-- Balanced quotient-remainder characterization of `piggyback2Count`. -/
theorem piggyback2Count_eq_mod (k s r L : ℕ) (u : Fin L) (j : Fin (r * (r - 1))) :
    piggyback2Count k s r L u j =
      if j.1 < psSize2 k s r L u % (r * (r - 1)) then
        psSize2 k s r L u / (r * (r - 1)) + 1
      else
        psSize2 k s r L u / (r * (r - 1)) := by
  let M := r * (r - 1)
  let P := psSize2 k s r L u
  have hM : 0 < M := Nat.zero_lt_of_lt j.2
  have hdiv : M * (P / M) + P % M = P := Nat.div_add_mod P M
  have hrem : P % M < M := Nat.mod_lt P hM
  change (if j.1 < P then (P - (j.1 + 1)) / M + 1 else 0) =
    if j.1 < P % M then P / M + 1 else P / M
  by_cases hlt : j.1 < P % M
  · have hjP : j.1 < P := by omega
    have heq : P - (j.1 + 1) = (P / M) * M + (P % M - (j.1 + 1)) := by
      have hcomm : (P / M) * M = M * (P / M) := mul_comm _ _
      omega
    have hq : (P - (j.1 + 1)) / M = P / M := by
      rw [heq, mul_comm (P / M) M, Nat.mul_add_div hM,
        Nat.div_eq_of_lt (by omega : P % M - (j.1 + 1) < M), add_zero]
    simp [hjP, hlt, hq]
  · by_cases hq0 : P / M = 0
    · have hP : P = P % M := by
        have h := hdiv
        rw [hq0, mul_zero, zero_add] at h
        exact h.symm
      have hnP : ¬ (j.1 < P) := by
        rw [hP]
        exact hlt
      simp only [hnP, hlt, ite_false, hq0]
    · have hq1 : 1 ≤ P / M := Nat.one_le_iff_ne_zero.mpr hq0
      have hMP : M ≤ P := by
        have : M * 1 ≤ M * (P / M) := Nat.mul_le_mul_left M hq1
        omega
      have hjP : j.1 < P := lt_of_lt_of_le j.2 hMP
      have heq : P - (j.1 + 1) = (P / M - 1) * M + (M + P % M - (j.1 + 1)) := by
        have hmul : (P / M - 1) * M + M = M * (P / M) := by
          zify [hq1]
          ring
        omega
      have hrem2 : M + P % M - (j.1 + 1) < M := by
        have hjM : j.1 < M := j.2
        omega
      have hq : (P - (j.1 + 1)) / M = P / M - 1 := by
        rw [heq, mul_comm (P / M - 1) M, Nat.mul_add_div hM, Nat.div_eq_of_lt hrem2, add_zero]
      simp only [hjP, hlt, ite_true, ite_false, hq]
      omega

/-- The `r * (r - 1)` piggyback counts partition all `psSize2 k s r L u` Protect Symbols. -/
theorem sum_piggyback2Count (k s : ℕ) {r : ℕ} (hr : 2 ≤ r) (L : ℕ) (u : Fin L) :
    ∑ j : Fin (r * (r - 1)), piggyback2Count k s r L u j = psSize2 k s r L u := by
  let M := r * (r - 1)
  let P := psSize2 k s r L u
  have hM : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hrem : P % M < M := Nat.mod_lt P hM
  have hsum :
      ∑ j : Fin M, piggyback2Count k s r L u j =
        ∑ j : Fin M, if j.1 < P % M then P / M + 1 else P / M :=
    Finset.sum_congr rfl fun j _ ↦ piggyback2Count_eq_mod k s r L u j
  rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hcard1 : (Finset.univ.filter (fun j : Fin M ↦ j.1 < P % M)).card = P % M := by
    refine (Finset.card_bij
      (s := Finset.univ.filter (fun j : Fin M ↦ j.1 < P % M))
      (t := (Finset.univ : Finset (Fin (P % M))))
      (fun (j : Fin M) (hj : j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < P % M)) ↦
        (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (P % M))) ?_ ?_ ?_).trans (by simp)
    · intro j _
      exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin (P % M) → ℕ) h)
    · intro x _
      exact ⟨⟨x.1, x.2.trans hrem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Fin.ext rfl⟩
  have hcard2 : (Finset.univ.filter (fun j : Fin M ↦ ¬ j.1 < P % M)).card = M - P % M := by
    refine (Finset.card_bij
      (s := Finset.univ.filter (fun j : Fin M ↦ ¬ j.1 < P % M))
      (t := (Finset.univ : Finset (Fin (M - P % M))))
      (fun (j : Fin M) (hj : j ∈ Finset.univ.filter (fun j : Fin M ↦ ¬ j.1 < P % M)) ↦
        (⟨j.1 - P % M, by
          have hjM : j.1 < M := j.2
          have hge : ¬ j.1 < P % M := (Finset.mem_filter.mp hj).2
          omega⟩ : Fin (M - P % M))) ?_ ?_ ?_).trans (by simp)
    · intro j _
      exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h
      have hge1 : ¬ j₁.1 < P % M := (Finset.mem_filter.mp hj₁).2
      have hge2 : ¬ j₂.1 < P % M := (Finset.mem_filter.mp hj₂).2
      have hv := congrArg (Fin.val : Fin (M - P % M) → ℕ) h
      dsimp at hv
      exact Fin.ext (by omega)
    · intro x _
      have hx_lt : P % M + x.1 < M := by
        have hx2 : x.1 < M - P % M := x.2
        omega
      refine ⟨⟨P % M + x.1, hx_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mpr (Nat.le_add_right _ _)⟩, ?_⟩
      ext
      dsimp
      omega
  rw [hcard1, hcard2]
  have hmul : (P % M) * (P / M + 1) + (M - P % M) * (P / M) = M * (P / M) + P % M := by
    zify [le_of_lt hrem]
    ring
  rw [hmul]
  exact Nat.div_add_mod P M

/-- Piggyback function `g(j, s - u)` summing the assigned Protect Symbols of data group
`u : Fin L` at off-diagonal index `j : Fin ((n - k) * (n - k - 1))`. -/
def piggyback2 {F : Type*} [AddCommMonoid F] {n k s L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a : Fin (s * (n - k)) → (Fin k → F)) (u : Fin L)
    (j : Fin ((n - k) * (n - k - 1))) : F :=
  ∑ ℓ : Fin (piggyback2Count k s (n - k) L u j),
    have hidx : ℓ.1 * ((n - k) * (n - k - 1)) + j.1 < psSize2 k s (n - k) L u := by
      have hcnt : 0 < piggyback2Count k s (n - k) L u j := Nat.zero_lt_of_lt ℓ.2
      have hjP : j.1 < psSize2 k s (n - k) L u := by
        by_contra hn
        simp [piggyback2Count, hn] at hcnt
      have hℓ_le :
          ℓ.1 ≤ (psSize2 k s (n - k) L u - (j.1 + 1)) / ((n - k) * (n - k - 1)) := by
        have h2 := ℓ.2
        simp only [piggyback2Count, hjP, ite_true] at h2
        omega
      have hmul :
          ℓ.1 * ((n - k) * (n - k - 1)) ≤ psSize2 k s (n - k) L u - (j.1 + 1) :=
        (Nat.mul_le_mul_right _ hℓ_le).trans (Nat.div_mul_le_self _ _)
      omega
    have hblock : 0 < (s - (u.1 + 1)) * (n - k) :=
      Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt u.2 hLs))
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr))
    have hr : 0 < n - k := Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr)
    let idx := ℓ.1 * ((n - k) * (n - k - 1)) + j.1
    let blk := (s - (u.1 + 1)) * (n - k)
    let rem := idx % blk
    have hrem : rem < (s - (u.1 + 1)) * (n - k) := Nat.mod_lt idx hblock
    psTable2 hL1 a u
      ⟨idx / blk, (Nat.div_lt_iff_lt_mul hblock).mpr hidx⟩
      ⟨rem / (n - k), (Nat.div_lt_iff_lt_mul hr).mpr hrem⟩
      ⟨rem % (n - k), Nat.mod_lt rem hr⟩

/-- Defining equation for `piggyback2`. -/
theorem piggyback2_def {F : Type*} [AddCommMonoid F] {n k s L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a : Fin (s * (n - k)) → (Fin k → F)) (u : Fin L)
    (j : Fin ((n - k) * (n - k - 1))) :
    piggyback2 hs2 hsr hL1 hLs a u j =
      ∑ ℓ : Fin (piggyback2Count k s (n - k) L u j),
        have hidx : ℓ.1 * ((n - k) * (n - k - 1)) + j.1 < psSize2 k s (n - k) L u := by
          have hcnt : 0 < piggyback2Count k s (n - k) L u j := Nat.zero_lt_of_lt ℓ.2
          have hjP : j.1 < psSize2 k s (n - k) L u := by
            by_contra hn
            simp [piggyback2Count, hn] at hcnt
          have hℓ_le :
              ℓ.1 ≤ (psSize2 k s (n - k) L u - (j.1 + 1)) / ((n - k) * (n - k - 1)) := by
            have h2 := ℓ.2
            simp only [piggyback2Count, hjP, ite_true] at h2
            omega
          have hmul :
              ℓ.1 * ((n - k) * (n - k - 1)) ≤ psSize2 k s (n - k) L u - (j.1 + 1) :=
            (Nat.mul_le_mul_right _ hℓ_le).trans (Nat.div_mul_le_self _ _)
          omega
        have hblock : 0 < (s - (u.1 + 1)) * (n - k) :=
          Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt u.2 hLs))
            (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr))
        have hr : 0 < n - k := Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr)
        let idx := ℓ.1 * ((n - k) * (n - k - 1)) + j.1
        let blk := (s - (u.1 + 1)) * (n - k)
        let rem := idx % blk
        have hrem : rem < (s - (u.1 + 1)) * (n - k) := Nat.mod_lt idx hblock
        psTable2 hL1 a u
          ⟨idx / blk, (Nat.div_lt_iff_lt_mul hblock).mpr hidx⟩
          ⟨rem / (n - k), (Nat.div_lt_iff_lt_mul hr).mpr hrem⟩
          ⟨rem % (n - k), Nat.mod_lt rem hr⟩ := rfl

@[simp]
theorem piggyback2_zero {F : Type*} [AddCommMonoid F] {n k s L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (u : Fin L) (j : Fin ((n - k) * (n - k - 1))) :
    piggyback2 hs2 hsr hL1 hLs (0 : Fin (s * (n - k)) → (Fin k → F)) u j = 0 := by
  simp [piggyback2, psTable2]

@[simp]
theorem piggyback2_add {F : Type*} [AddCommMonoid F] {n k s L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a b : Fin (s * (n - k)) → (Fin k → F)) (u : Fin L)
    (j : Fin ((n - k) * (n - k - 1))) :
    piggyback2 hs2 hsr hL1 hLs (a + b) u j =
      piggyback2 hs2 hsr hL1 hLs a u j + piggyback2 hs2 hsr hL1 hLs b u j := by
  simp [piggyback2, psTable2, Finset.sum_add_distrib]

@[simp]
theorem piggyback2_smul {F : Type*} [Semiring F] {n k s L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (c : F) (a : Fin (s * (n - k)) → (Fin k → F)) (u : Fin L)
    (j : Fin ((n - k) * (n - k - 1))) :
    piggyback2 hs2 hsr hL1 hLs (c • a) u j =
      c * piggyback2 hs2 hsr hL1 hLs a u j := by
  simp [piggyback2, psTable2, Finset.mul_sum]

@[simp]
theorem piggyback2_sub {F : Type*} [AddCommGroup F] {n k s L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a b : Fin (s * (n - k)) → (Fin k → F)) (u : Fin L)
    (j : Fin ((n - k) * (n - k - 1))) :
    piggyback2 hs2 hsr hL1 hLs (a - b) u j =
      piggyback2 hs2 hsr hL1 hLs a u j - piggyback2 hs2 hsr hL1 hLs b u j := by
  simp [piggyback2, psTable2, Finset.sum_sub_distrib]

@[simp]
theorem piggyback2_neg {F : Type*} [AddCommGroup F] {n k s L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a : Fin (s * (n - k)) → (Fin k → F)) (u : Fin L)
    (j : Fin ((n - k) * (n - k - 1))) :
    piggyback2 hs2 hsr hL1 hLs (-a) u j = -piggyback2 hs2 hsr hL1 hLs a u j := by
  simp [piggyback2, psTable2]

private lemma psTable2_eq_zero_of_lt {F : Type*} [AddCommMonoid F] {n k s L : ℕ}
    (hL1 : 1 ≤ L) {a : Fin (s * (n - k)) → (Fin k → F)} {u : Fin L}
    (ha : ∀ (ℓ : Fin s) (i : Fin (n - k)), ℓ.1 < s - (u.1 + 1) →
      a (col2Idx s (n - k) ℓ i) = 0)
    (q : Fin (phiSize k L u)) (ℓ : Fin (s - (u.1 + 1))) (i : Fin (n - k)) :
    psTable2 hL1 a u q ℓ i = 0 := by
  dsimp only [psTable2]
  rw [ha ⟨ℓ.1, by omega⟩ i ℓ.2]
  rfl

/-- If all data symbols in blocks `0, ..., s - (u + 2)` vanish, then every piggyback function
`piggyback2 ... a u j` for group `u` vanishes. -/
theorem piggyback2_eq_zero_of_lt {F : Type*} [AddCommMonoid F] {n k s L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    {a : Fin (s * (n - k)) → (Fin k → F)} {u : Fin L}
    (ha : ∀ (ℓ : Fin s) (i : Fin (n - k)), ℓ.1 < s - (u.1 + 1) →
      a (col2Idx s (n - k) ℓ i) = 0)
    (j : Fin ((n - k) * (n - k - 1))) :
    piggyback2 hs2 hsr hL1 hLs a u j = 0 := by
  unfold piggyback2
  exact Finset.sum_eq_zero fun ℓ _ ↦ psTable2_eq_zero_of_lt hL1 ha _ _ _

end Piggyback2

/-! ### Intermediate and transformed parity symbols -/

section ParityTransform2

variable {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}

/-- Intermediate parity symbol `f'_x(\boldsymbol{a}_i^{(\ell)})` after cyclic shift and
piggyback addition in the last `L` blocks `s - L ≤ ℓ < s`. -/
noncomputable def fPrime2 {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) : F :=
  if hxi : x = i then
    paritySym hMDS hdim ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (hs2.trans hsr)⟩
      (a (col2Idx s (n - k) ℓ i))
  else
    paritySym hMDS hdim
      (cyclicShiftIdx (n - k) (Nat.lt_of_lt_of_le Nat.zero_lt_one (by omega)) x i)
      (a (col2Idx s (n - k) ℓ i)) +
      if hblock : s - L ≤ ℓ.1 then
        piggyback2 hs2 hsr hL1 hLs a ⟨s - 1 - ℓ.1, by omega⟩ (offDiagIdx (n - k) x i hxi)
      else 0

/-- Defining equation for `fPrime2`. -/
theorem fPrime2_def {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i =
      if hxi : x = i then
        paritySym hMDS hdim ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (hs2.trans hsr)⟩
          (a (col2Idx s (n - k) ℓ i))
      else
        paritySym hMDS hdim
          (cyclicShiftIdx (n - k) (Nat.lt_of_lt_of_le Nat.zero_lt_one (by omega)) x i)
          (a (col2Idx s (n - k) ℓ i)) +
          if hblock : s - L ≤ ℓ.1 then
            piggyback2 hs2 hsr hL1 hLs a ⟨s - 1 - ℓ.1, by omega⟩ (offDiagIdx (n - k) x i hxi)
          else 0 := rfl

@[simp]
theorem fPrime2_self {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (i : Fin (n - k)) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i i =
      paritySym hMDS hdim ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (hs2.trans hsr)⟩
        (a (col2Idx s (n - k) ℓ i)) := by
  simp [fPrime2]

theorem fPrime2_of_ne_of_lt {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) {x i : Fin (n - k)}
    (hxi : x ≠ i) (hℓ : ℓ.1 < s - L) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i =
      paritySym hMDS hdim
        (cyclicShiftIdx (n - k) (Nat.lt_of_lt_of_le Nat.zero_lt_one (by omega)) x i)
        (a (col2Idx s (n - k) ℓ i)) := by
  have hnot : ¬ (s - L ≤ ℓ.1) := by omega
  simp [fPrime2, hxi, hnot]

theorem fPrime2_of_ne_of_le {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) {x i : Fin (n - k)}
    (hxi : x ≠ i) (hℓ : s - L ≤ ℓ.1) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i =
      paritySym hMDS hdim
        (cyclicShiftIdx (n - k) (Nat.lt_of_lt_of_le Nat.zero_lt_one (by omega)) x i)
        (a (col2Idx s (n - k) ℓ i)) +
        piggyback2 hs2 hsr hL1 hLs a ⟨s - 1 - ℓ.1, by omega⟩ (offDiagIdx (n - k) x i hxi) := by
  simp [fPrime2, hxi, hℓ]

@[simp]
theorem fPrime2_zero {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (ℓ : Fin s) (x i : Fin (n - k)) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs 0 ℓ x i = 0 := by
  unfold fPrime2
  split_ifs <;> simp

@[simp]
theorem fPrime2_add {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a b : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs (a + b) ℓ x i =
      fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i +
        fPrime2 hMDS hdim hs2 hsr hL1 hLs b ℓ x i := by
  unfold fPrime2
  split_ifs
  · simp
  · simp only [Pi.add_apply, map_add, piggyback2_add]
    ring
  · simp

@[simp]
theorem fPrime2_smul {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (c : F) (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs (c • a) ℓ x i =
      c * fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i := by
  unfold fPrime2
  split_ifs
  · simp
  · simp only [Pi.smul_apply, map_smul, smul_eq_mul, piggyback2_smul]
    ring
  · simp

@[simp]
theorem fPrime2_sub {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a b : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs (a - b) ℓ x i =
      fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i -
        fPrime2 hMDS hdim hs2 hsr hL1 hLs b ℓ x i := by
  unfold fPrime2
  split_ifs
  · simp
  · simp only [Pi.sub_apply, map_sub, piggyback2_sub]
    ring
  · simp

@[simp]
theorem fPrime2_neg {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs (-a) ℓ x i =
      -fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i := by
  unfold fPrime2
  split_ifs
  · simp
  · simp only [Pi.neg_apply, map_neg, piggyback2_neg]
    ring
  · simp

/-- Transformed parity symbol `f''_x(\boldsymbol{a}_i^{(\ell)})` coupling symmetric
off-diagonal pairs `(x, i)` and `(i, x)` via `θ : Fin (n - k) → Fin (n - k) → F`. -/
noncomputable def fDoublePrime2 {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) : F :=
  if x.1 < i.1 then
    fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i + fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x
  else if i.1 < x.1 then
    θ x i * fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x +
      fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i
  else
    fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i

/-- Defining equation for `fDoublePrime2`. -/
theorem fDoublePrime2_def {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i =
      if x.1 < i.1 then
        fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i + fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x
      else if i.1 < x.1 then
        θ x i * fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x +
          fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i
      else
        fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i := rfl

theorem fDoublePrime2_of_lt {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) {x i : Fin (n - k)}
    (h : x.1 < i.1) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i =
      fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i + fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x := by
  simp [fDoublePrime2, h]

theorem fDoublePrime2_of_gt {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) {x i : Fin (n - k)}
    (h : i.1 < x.1) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i =
      θ x i * fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x +
        fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i := by
  have hnot : ¬ (x.1 < i.1) := by omega
  simp [fDoublePrime2, hnot, h]

@[simp]
theorem fDoublePrime2_self {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (i : Fin (n - k)) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ i i =
      fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i i := by
  simp [fDoublePrime2]

@[simp]
theorem fDoublePrime2_zero {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (ℓ : Fin s) (x i : Fin (n - k)) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ 0 ℓ x i = 0 := by
  unfold fDoublePrime2
  split_ifs <;> simp

@[simp]
theorem fDoublePrime2_add {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a b : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ (a + b) ℓ x i =
      fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i +
        fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ b ℓ x i := by
  unfold fDoublePrime2
  split_ifs <;> simp only [fPrime2_add] <;> ring

@[simp]
theorem fDoublePrime2_smul {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (c : F) (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ (c • a) ℓ x i =
      c * fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i := by
  unfold fDoublePrime2
  split_ifs <;> simp only [fPrime2_smul] <;> ring

@[simp]
theorem fDoublePrime2_sub {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a b : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ (a - b) ℓ x i =
      fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i -
        fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ b ℓ x i := by
  unfold fDoublePrime2
  split_ifs <;> simp only [fPrime2_sub] <;> ring

@[simp]
theorem fDoublePrime2_neg {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k)) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ (-a) ℓ x i =
      -fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i := by
  unfold fDoublePrime2
  split_ifs <;> simp only [fPrime2_neg] <;> ring

/-- Recover `f'_i(\boldsymbol{a}_x^{(\ell)})` from the transformed pair `(f''_x, f''_i)` when
`i < x` and `θ x i ≠ 1`. -/
theorem fPrime2_pair_recover_left {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) {x i : Fin (n - k)}
    (h : i.1 < x.1) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x =
      (θ x i - 1)⁻¹ *
        (fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i -
          fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ i x) := by
  have hxi : x ≠ i := fun heq ↦ by subst heq; exact Nat.lt_irrefl _ h
  have ht1 : θ x i - 1 ≠ 0 := sub_ne_zero.mpr (hθ x i hxi).2
  rw [fDoublePrime2_of_gt hMDS hdim hs2 hsr hL1 hLs θ a ℓ h,
    fDoublePrime2_of_lt hMDS hdim hs2 hsr hL1 hLs θ a ℓ h]
  have hdiff :
      θ x i * fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x +
          fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i -
        (fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x +
          fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i) =
        (θ x i - 1) * fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x := by ring
  rw [hdiff, ← mul_assoc, inv_mul_cancel₀ ht1, one_mul]

/-- Recover `f'_x(\boldsymbol{a}_i^{(\ell)})` from the transformed pair `(f''_x, f''_i)` when
`i < x` and `θ x i ≠ 1`. -/
theorem fPrime2_pair_recover_right {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) {x i : Fin (n - k)}
    (h : i.1 < x.1) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i =
      (θ x i - 1)⁻¹ *
        (θ x i * fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ i x -
          fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i) := by
  have hxi : x ≠ i := fun heq ↦ by subst heq; exact Nat.lt_irrefl _ h
  have ht1 : θ x i - 1 ≠ 0 := sub_ne_zero.mpr (hθ x i hxi).2
  rw [fDoublePrime2_of_gt hMDS hdim hs2 hsr hL1 hLs θ a ℓ h,
    fDoublePrime2_of_lt hMDS hdim hs2 hsr hL1 hLs θ a ℓ h]
  have hdiff :
      θ x i *
          (fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x +
            fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i) -
        (θ x i * fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x +
          fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i) =
        (θ x i - 1) * fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i := by ring
  rw [hdiff, ← mul_assoc, inv_mul_cancel₀ ht1, one_mul]

/-- Vanishing of both transformed symbols `f''_x(\boldsymbol{a}_i^{(\ell)})` and
`f''_i(\boldsymbol{a}_x^{(\ell)})` (`x ≠ i`) implies vanishing of both intermediate symbols
`f'_x(\boldsymbol{a}_i^{(\ell)})` and `f'_i(\boldsymbol{a}_x^{(\ell)})`. -/
theorem fDoublePrime2_eq_zero_pair {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) {x i : Fin (n - k)}
    (hxi : x ≠ i)
    (h1 : fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i = 0)
    (h2 : fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ i x = 0) :
    fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i = 0 ∧
      fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x = 0 := by
  rcases lt_trichotomy i.1 x.1 with hlt | heq | hgt
  · refine ⟨?_, ?_⟩
    · rw [fPrime2_pair_recover_right hMDS hdim hs2 hsr hL1 hLs θ hθ a ℓ hlt, h1, h2]
      simp
    · rw [fPrime2_pair_recover_left hMDS hdim hs2 hsr hL1 hLs θ hθ a ℓ hlt, h1, h2]
      simp
  · exact absurd (Fin.ext heq.symm) hxi
  · refine ⟨?_, ?_⟩
    · rw [fPrime2_pair_recover_left hMDS hdim hs2 hsr hL1 hLs θ hθ a ℓ hgt, h2, h1]
      simp
    · rw [fPrime2_pair_recover_right hMDS hdim hs2 hsr hL1 hLs θ hθ a ℓ hgt, h2, h1]
      simp

/-- Express `f''_i(\boldsymbol{a}_x^{(\ell)})` (`x ≠ i`) as an explicit linear combination of
`f''_x(\boldsymbol{a}_i^{(\ell)})` and `f'_x(\boldsymbol{a}_i^{(\ell)})` (with intermediate
`f'_i(\boldsymbol{a}_x^{(\ell)}) = (θ x i)⁻¹ * (f''_x - f'_x)` when `i < x`). -/
theorem fDoublePrime2_recover_from_fPrime2 {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) {x i : Fin (n - k)}
    (hxi : x ≠ i) :
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ i x =
      if i.1 < x.1 then
        (θ x i)⁻¹ *
            (fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i -
              fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i) +
          fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i
      else
        fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i +
          (θ i x - 1) * fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i := by
  split_ifs with hlt
  · have ht0 : θ x i ≠ 0 := (hθ x i hxi).1
    rw [fDoublePrime2_of_lt hMDS hdim hs2 hsr hL1 hLs θ a ℓ hlt,
      fDoublePrime2_of_gt hMDS hdim hs2 hsr hL1 hLs θ a ℓ hlt,
      add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  · have hgt : x.1 < i.1 := by
      have hne : x.1 ≠ i.1 := Fin.val_ne_of_ne hxi
      omega
    rw [fDoublePrime2_of_gt hMDS hdim hs2 hsr hL1 hLs θ a ℓ hgt,
      fDoublePrime2_of_lt hMDS hdim hs2 hsr hL1 hLs θ a ℓ hgt]
    ring

end ParityTransform2

/-! ### Systematic encoder, code definition, dimension, and MDS array property -/

section Code2MDS

variable {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}

/-- Systematic `F`-linear encoder for `\mathcal{C}_2(n, k, s \cdot r, L)` mapping an array of
`s * (n - k)` data columns in `Fin k → F` to an `n × (s * (n - k))` array codeword. -/
noncomputable def code2Encode {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) :
    (Fin (s * (n - k)) → (Fin k → F)) →ₗ[F] (Fin n → (Fin (s * (n - k)) → F)) where
  toFun a node col :=
    if hnode : node.1 < k then
      a col ⟨node.1, hnode⟩
    else
      let p := (col2Equiv s (n - k)).symm col
      fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a p.1 ⟨node.1 - k, by omega⟩ p.2
  map_add' a b := by
    ext node col
    simp only [Pi.add_apply]
    split_ifs with hnode
    · rfl
    · exact fDoublePrime2_add hMDS hdim hs2 hsr hL1 hLs θ a b _ _ _
  map_smul' c a := by
    ext node col
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs with hnode
    · rfl
    · exact fDoublePrime2_smul hMDS hdim hs2 hsr hL1 hLs θ c a _ _ _

/-- Pointwise evaluation formula for `code2Encode`. -/
theorem code2Encode_apply {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (node : Fin n) (col : Fin (s * (n - k))) :
    code2Encode hMDS hdim hs2 hsr hL1 hLs θ a node col =
      if hnode : node.1 < k then
        a col ⟨node.1, hnode⟩
      else
        let p := (col2Equiv s (n - k)).symm col
        fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a p.1 ⟨node.1 - k, by omega⟩ p.2 := rfl

/-- On the first `k` nodes (`node.1 < k`), `code2Encode` stores the uncoded data symbols. -/
@[simp]
theorem code2Encode_data {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (node : Fin n) (hnode : node.1 < k)
    (col : Fin (s * (n - k))) :
    code2Encode hMDS hdim hs2 hsr hL1 hLs θ a node col = a col ⟨node.1, hnode⟩ := by
  simp [code2Encode, hnode]

/-- General parity-node evaluation of `code2Encode` at `node : Fin n` with `k ≤ node.1`. -/
theorem code2Encode_parity_of_ge {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (node : Fin n) (hnode : k ≤ node.1)
    (col : Fin (s * (n - k))) :
    code2Encode hMDS hdim hs2 hsr hL1 hLs θ a node col =
      fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a
        ((col2Equiv s (n - k)).symm col).1
        ⟨node.1 - k, by omega⟩
        ((col2Equiv s (n - k)).symm col).2 := by
  have hnot : ¬ (node.1 < k) := by omega
  simp [code2Encode, hnot]

/-- On parity node `k + x` and column `col2Idx s (n - k) ℓ i`, `code2Encode` stores the
transformed parity symbol `fDoublePrime2 ... θ a ℓ x i`. -/
@[simp]
theorem code2Encode_parity {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (ℓ : Fin s) (x i : Fin (n - k))
    (hx : k + x.1 < n) :
    code2Encode hMDS hdim hs2 hsr hL1 hLs θ a ⟨k + x.1, hx⟩ (col2Idx s (n - k) ℓ i) =
      fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i := by
  rw [code2Encode_parity_of_ge hMDS hdim hs2 hsr hL1 hLs θ a ⟨k + x.1, hx⟩
    (Nat.le_add_right k x.1)]
  have hp : (col2Equiv s (n - k)).symm (col2Idx s (n - k) ℓ i) = (ℓ, i) :=
    (col2Equiv s (n - k)).symm_apply_apply (ℓ, i)
  have hsub : (⟨k + x.1 - k, by omega⟩ : Fin (n - k)) = x :=
    Fin.ext (Nat.add_sub_cancel_left k x.1)
  rw [hp, hsub]

/-- The second piggybacking code `\mathcal{C}_2(n, k, s \cdot r, L)` as an `F`-linear array
code in `LinearArrayCode F (Fin n) (Fin (s * (n - k)))`. -/
noncomputable def code2 {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) :
    TauCeti.LinearArrayCode F (Fin n) (Fin (s * (n - k))) :=
  LinearMap.range (code2Encode hMDS hdim hs2 hsr hL1 hLs θ)

/-- Defining range equation for `code2`. -/
theorem code2_def {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) :
    code2 hMDS hdim hs2 hsr hL1 hLs θ =
      LinearMap.range (code2Encode hMDS hdim hs2 hsr hL1 hLs θ) := rfl

/-- Codeword membership characterization for `code2`. -/
@[simp, grind =]
theorem mem_code2_iff {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (c : Fin n → (Fin (s * (n - k)) → F)) :
    c ∈ code2 hMDS hdim hs2 hsr hL1 hLs θ ↔
      ∃ a, code2Encode hMDS hdim hs2 hsr hL1 hLs θ a = c :=
  Iff.rfl

/-- Systematic encoding `code2Encode` is injective. -/
theorem injective_code2Encode {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) :
    Function.Injective (code2Encode hMDS hdim hs2 hsr hL1 hLs θ) := by
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext col d
  have h0 := congrFun (congrFun ha ⟨d.1, d.2.trans_le hk⟩) col
  simpa [code2Encode_data] using h0

/-- The `F`-dimension of `\mathcal{C}_2(n, k, s \cdot r, L)` equals `k * (s * (n - k))`. -/
theorem finrank_code2 {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) :
    Module.finrank F (code2 hMDS hdim hs2 hsr hL1 hLs θ) = k * (s * (n - k)) := by
  rw [code2_def,
    LinearMap.finrank_range_of_inj (injective_code2Encode hMDS hdim hs2 hsr hL1 hLs θ),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, mul_comm]

/-- `\mathcal{C}_2(n, k, s \cdot r, L)` is an `(n, k)` MDS array code whenever `C₀` is an `(n, k)`
MDS code, `2 ≤ s ≤ n - k`, `1 ≤ L < s`, and `θ x i ∉ {0, 1}` for all `x ≠ i`. -/
theorem isMDSArrayCode_code2 {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1) :
    TauCeti.IsMDSArrayCode (code2 hMDS hdim hs2 hsr hL1 hLs θ) k := by
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  have hr_pos : 1 ≤ n - k := by omega
  rw [TauCeti.isMDSArrayCode_iff_finrank_and_erase_zero]
  refine ⟨by simpa [Fintype.card_fin] using hk, ?_, ?_⟩
  · rw [finrank_code2 hMDS hdim hs2 hsr hL1 hLs θ, Fintype.card_fin]
  · intro Fset hFset c hc hc0
    obtain ⟨a, rfl⟩ := (mem_code2_iff hMDS hdim hs2 hsr hL1 hLs θ c).mp hc
    suffices ha0 : a = 0 by
      rw [ha0, LinearMap.map_zero]
    let S : Set (Fin n) := Fsetᶜ
    have hS : S.ncard = k := by
      have hsum := Set.ncard_add_ncard_compl Fset
      change Fset.ncard + S.ncard = Nat.card (Fin n) at hsum
      rw [Fintype.card_fin] at hFset
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hFset] at hsum
      omega
    have hcS : ∀ node ∈ S, code2Encode hMDS hdim hs2 hsr hL1 hLs θ a node = 0 :=
      fun node hnode ↦ hc0 node hnode
    let fData : Fin k → Fin n := fun d ↦ ⟨d.1, d.2.trans_le hk⟩
    let fPar : Fin (n - k) → Fin n := fun x ↦ ⟨k + x.1, by omega⟩
    let S_data : Set (Fin k) := { d : Fin k | fData d ∈ S }
    let P_surv : Set (Fin (n - k)) := { x : Fin (n - k) | fPar x ∈ S }
    have hfData_inj : Function.Injective fData :=
      fun x y h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    have hfPar_inj : Function.Injective fPar := by
      intro x y h
      have hv := congrArg (Fin.val : Fin n → ℕ) h
      dsimp [fPar] at hv
      exact Fin.ext (by omega)
    have hunion : fData '' S_data ∪ fPar '' P_surv = S := by
      ext node
      constructor
      · rintro (⟨d, hd, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact hd
        · exact hx
      · intro hnode
        by_cases hlt : node.1 < k
        · refine Or.inl ⟨⟨node.1, hlt⟩, ?_, Fin.ext rfl⟩
          simpa [S_data, fData] using hnode
        · have heq : fPar ⟨node.1 - k, by omega⟩ = node :=
            Fin.ext (by dsimp [fPar]; omega)
          refine Or.inr ⟨⟨node.1 - k, by omega⟩, ?_, heq⟩
          dsimp [P_surv]
          rwa [heq]
    have hdisj : Disjoint (fData '' S_data) (fPar '' P_surv) := by
      rw [Set.disjoint_left]
      rintro _ ⟨d, _, rfl⟩ ⟨x, _, h⟩
      have hv := congrArg (Fin.val : Fin n → ℕ) h
      dsimp [fData, fPar] at hv
      omega
    have hcard : S_data.ncard + P_surv.ncard = k := by
      rw [← Set.ncard_image_of_injective S_data hfData_inj,
        ← Set.ncard_image_of_injective P_surv hfPar_inj,
        ← Set.ncard_union_eq hdisj, hunion, hS]
    have ha_data : ∀ (col : Fin (s * (n - k))) (d : Fin k), d ∈ S_data → a col d = 0 := by
      intro col d hd
      have h0 := congrFun (hcS (fData d) hd) col
      simpa [fData, code2Encode_data] using h0
    have hf2_par :
        ∀ (ℓ : Fin s) (x i : Fin (n - k)), x ∈ P_surv →
          fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ x i = 0 := by
      intro ℓ x i hx
      have h0 := congrFun (hcS (fPar x) hx) (col2Idx s (n - k) ℓ i)
      simpa [fPar, code2Encode_parity] using h0
    have hmds_zero :
        ∀ (x₀ : Fin (n - k)) (v : Fin k → F),
          (∀ d ∈ S_data, v d = 0) →
          (∀ x' ∈ P_surv, paritySym hMDS hdim (cyclicShiftIdx (n - k) hr_pos x' x₀) v = 0) →
          v = 0 := by
      intro x₀ v hv_data hv_par
      let fShift : Fin (n - k) → Fin n :=
        fun x' ↦ fPar (cyclicShiftIdx (n - k) hr_pos x' x₀)
      have hfShift_inj : Function.Injective fShift :=
        hfPar_inj.comp (cyclicShiftIdx_injective (n - k) hr_pos x₀)
      let T : Set (Fin n) := fData '' S_data ∪ fShift '' P_surv
      have hT_disj : Disjoint (fData '' S_data) (fShift '' P_surv) := by
        rw [Set.disjoint_left]
        rintro _ ⟨d, _, rfl⟩ ⟨x', _, h⟩
        have hv := congrArg (Fin.val : Fin n → ℕ) h
        dsimp [fData, fShift, fPar] at hv
        omega
      have hT_card : T.ncard = k := by
        rw [Set.ncard_union_eq hT_disj,
          Set.ncard_image_of_injective S_data hfData_inj,
          Set.ncard_image_of_injective P_surv hfShift_inj, hcard]
      have hT_zero : (fun node : T ↦ encodeMDS hMDS hdim v node.1) = 0 := by
        ext ⟨node, hnode⟩
        rcases hnode with ⟨d, hd, rfl⟩ | ⟨x', hx', rfl⟩
        · dsimp [fData]
          rw [encodeMDS_data hMDS hdim v _ d.2]
          exact hv_data d hd
        · dsimp [fShift]
          have hge : k ≤ (fPar (cyclicShiftIdx (n - k) hr_pos x' x₀)).1 := Nat.le_add_right k _
          rw [encodeMDS_parity hMDS hdim v _ hge]
          have hsub :
              (⟨(fPar (cyclicShiftIdx (n - k) hr_pos x' x₀)).1 - k, by omega⟩ : Fin (n - k)) =
                cyclicShiftIdx (n - k) hr_pos x' x₀ := by
            ext
            dsimp [fPar]
            exact Nat.add_sub_cancel_left k _
          rw [hsub]
          exact hv_par x' hx'
      have hrec := mdsRecoverLinear_apply hMDS hdim hT_card v
      rw [hT_zero, LinearMap.map_zero] at hrec
      exact hrec.symm
    have hblock_zero :
        ∀ ℓ_val : ℕ, (hℓ : ℓ_val < s) → ∀ i : Fin (n - k),
          a (col2Idx s (n - k) ⟨ℓ_val, hℓ⟩ i) = 0 := by
      intro ℓ_val
      induction ℓ_val using Nat.strong_induction_on with
      | ind ℓ_val ih =>
        intro hℓ
        let ℓ : Fin s := ⟨ℓ_val, hℓ⟩
        have hf1_eq :
            ∀ x i : Fin (n - k),
              fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ x i =
                paritySym hMDS hdim (cyclicShiftIdx (n - k) hr_pos x i)
                  (a (col2Idx s (n - k) ℓ i)) := by
          intro x i
          by_cases hxi : x = i
          · subst hxi
            rw [fPrime2_self, cyclicShiftIdx_self]
          · by_cases hblk : s - L ≤ ℓ.1
            · rw [fPrime2_of_ne_of_le hMDS hdim hs2 hsr hL1 hLs a ℓ hxi hblk]
              have hpb :
                  piggyback2 hs2 hsr hL1 hLs a ⟨s - 1 - ℓ.1, by omega⟩
                    (offDiagIdx (n - k) x i hxi) = 0 := by
                refine piggyback2_eq_zero_of_lt hs2 hsr hL1 hLs ?_ _
                intro ℓ' i' hlt'
                exact ih ℓ'.1 (by dsimp [ℓ] at hlt'; omega) ℓ'.2 i'
              rw [hpb, add_zero]
            · rw [fPrime2_of_ne_of_lt hMDS hdim hs2 hsr hL1 hLs a ℓ hxi (by omega)]
        have hstageA : ∀ x ∈ P_surv, a (col2Idx s (n - k) ℓ x) = 0 := by
          intro x hx
          refine hmds_zero x _ (fun d hd ↦ ha_data _ d hd) (fun x' hx' ↦ ?_)
          rw [← hf1_eq x' x]
          by_cases hxx' : x' = x
          · subst hxx'
            have h0 := hf2_par ℓ x' x' hx'
            rwa [fDoublePrime2_self] at h0
          · exact (fDoublePrime2_eq_zero_pair hMDS hdim hs2 hsr hL1 hLs θ hθ a ℓ hxx'
              (hf2_par ℓ x' x hx') (hf2_par ℓ x x' hx)).1
        intro i
        by_cases hi : i ∈ P_surv
        · exact hstageA i hi
        · refine hmds_zero i _ (fun d hd ↦ ha_data _ d hd) (fun x hx ↦ ?_)
          rw [← hf1_eq x i]
          have hxi : x ≠ i := fun heq ↦ hi (heq ▸ hx)
          have hrev : fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x = 0 := by
            rw [hf1_eq i x, hstageA x hx, LinearMap.map_zero]
          have h2 := hf2_par ℓ x i hx
          rcases lt_trichotomy x.1 i.1 with hlt | heq | hgt
          · rw [fDoublePrime2_of_lt hMDS hdim hs2 hsr hL1 hLs θ a ℓ hlt,
              hrev, add_zero] at h2
            exact h2
          · exact absurd (Fin.ext heq) hxi
          · rw [fDoublePrime2_of_gt hMDS hdim hs2 hsr hL1 hLs θ a ℓ hgt,
              hrev, mul_zero, zero_add] at h2
            exact h2
    ext col d
    have hcol :
        col2Idx s (n - k)
          ((col2Equiv s (n - k)).symm col).1
          ((col2Equiv s (n - k)).symm col).2 = col := by
      change (col2Equiv s (n - k)) ((col2Equiv s (n - k)).symm col) = col
      exact (col2Equiv s (n - k)).apply_symm_apply col
    rw [← hcol, hblock_zero _ _ _]
    rfl

end Code2MDS

/-! ### Explicit benchmark instantiation for `(n, k, s, L) = (12, 8, 4, 2)` -/

section Example2

private lemma sum_fin_cast {F : Type*} [AddCommMonoid F] {n m : ℕ} (h : n = m)
    (f : Fin n → F) :
    ∑ ℓ : Fin n, f ℓ = ∑ ℓ : Fin m, f (ℓ.cast h.symm) := by
  subst h
  rfl

/-- Explicit verification of all six piggyback families `g(1..12, 1)` (`u = 0`) and
`g(1..12, 2)` (`u = 1`) for `(n, k, s, L) = (12, 8, 4, 2)` (`m = 16`, `r = 4`). -/
theorem example2_piggyback_formulas {F : Type*} [AddCommMonoid F]
    (a : Fin (4 * (12 - 8)) → (Fin 8 → F)) (i : Fin 4) :
    (piggyback2 (by decide : 2 ≤ 4) (by decide : 4 ≤ 12 - 8)
        (by decide : 1 ≤ 2) (by decide : 2 < 4) a ⟨0, by decide⟩ ⟨i.1, by omega⟩ =
      a (col2Idx 4 (12 - 8) ⟨0, by decide⟩ i) ⟨0, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨0, by decide⟩ i) ⟨1, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨0, by decide⟩ i) ⟨2, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨0, by decide⟩ i) ⟨3, by decide⟩) ∧
    (piggyback2 (by decide : 2 ≤ 4) (by decide : 4 ≤ 12 - 8)
        (by decide : 1 ≤ 2) (by decide : 2 < 4) a ⟨0, by decide⟩ ⟨4 + i.1, by omega⟩ =
      a (col2Idx 4 (12 - 8) ⟨1, by decide⟩ i) ⟨0, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨1, by decide⟩ i) ⟨1, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨1, by decide⟩ i) ⟨2, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨1, by decide⟩ i) ⟨3, by decide⟩) ∧
    (piggyback2 (by decide : 2 ≤ 4) (by decide : 4 ≤ 12 - 8)
        (by decide : 1 ≤ 2) (by decide : 2 < 4) a ⟨0, by decide⟩ ⟨8 + i.1, by omega⟩ =
      a (col2Idx 4 (12 - 8) ⟨2, by decide⟩ i) ⟨0, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨2, by decide⟩ i) ⟨1, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨2, by decide⟩ i) ⟨2, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨2, by decide⟩ i) ⟨3, by decide⟩) ∧
    (piggyback2 (by decide : 2 ≤ 4) (by decide : 4 ≤ 12 - 8)
        (by decide : 1 ≤ 2) (by decide : 2 < 4) a ⟨1, by decide⟩ ⟨i.1, by omega⟩ =
      a (col2Idx 4 (12 - 8) ⟨0, by decide⟩ i) ⟨4, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨1, by decide⟩ i) ⟨5, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨0, by decide⟩ i) ⟨7, by decide⟩) ∧
    (piggyback2 (by decide : 2 ≤ 4) (by decide : 4 ≤ 12 - 8)
        (by decide : 1 ≤ 2) (by decide : 2 < 4) a ⟨1, by decide⟩ ⟨4 + i.1, by omega⟩ =
      a (col2Idx 4 (12 - 8) ⟨1, by decide⟩ i) ⟨4, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨0, by decide⟩ i) ⟨6, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨1, by decide⟩ i) ⟨7, by decide⟩) ∧
    (piggyback2 (by decide : 2 ≤ 4) (by decide : 4 ≤ 12 - 8)
        (by decide : 1 ≤ 2) (by decide : 2 < 4) a ⟨1, by decide⟩ ⟨8 + i.1, by omega⟩ =
      a (col2Idx 4 (12 - 8) ⟨0, by decide⟩ i) ⟨5, by decide⟩ +
        a (col2Idx 4 (12 - 8) ⟨1, by decide⟩ i) ⟨6, by decide⟩) := by
  fin_cases i <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (rw [piggyback2, sum_fin_cast (by decide : piggyback2Count _ _ _ _ _ _ = 4),
          Fin.sum_univ_four]
       simp only [psTable2, phiOffset_def]
       rfl)
    | (rw [piggyback2, sum_fin_cast (by decide : piggyback2Count _ _ _ _ _ _ = 3),
          Fin.sum_univ_three]
       simp only [psTable2, phiOffset_def]
       rfl)
    | (rw [piggyback2, sum_fin_cast (by decide : piggyback2Count _ _ _ _ _ _ = 2),
          Fin.sum_univ_two]
       simp only [psTable2, phiOffset_def]
       rfl)

/-- Concrete instantiation of `\mathcal{C}_2(12, 8, 16, 2)` over `ZMod p` for any prime
`p ≥ 12` using the `(12, 8)` Reed–Solomon base code and multiplier `θ x i = 2`, establishing
both the `(12, 8)` MDS array property and exact dimension `128`. -/
theorem isMDSArrayCode_code2_example2 {p : ℕ} [Fact (Nat.Prime p)] (hnp : 12 ≤ p) :
    let hMDS : TauCeti.IsMDS (rsBaseCode p 12 8) :=
      isMDS_rsBaseCode (by decide) (by decide) hnp
    let hdim : Module.finrank (ZMod p) (rsBaseCode p 12 8) = 8 :=
      finrank_rsBaseCode (by decide) hnp
    let θ : Fin (12 - 8) → Fin (12 - 8) → ZMod p := fun _ _ ↦ 2
    TauCeti.IsMDSArrayCode
        (code2 (s := 4) (L := 2) hMDS hdim (by decide) (by decide) (by decide) (by decide) θ)
        8 ∧
      Module.finrank (ZMod p)
        (code2 (s := 4) (L := 2) hMDS hdim (by decide) (by decide) (by decide) (by decide) θ) =
        128 := by
  intro hMDS hdim θ
  have hθ : ∀ x i : Fin (12 - 8), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1 := by
    intro x i _
    dsimp [θ]
    refine ⟨?_, ?_⟩
    · intro h0
      have hv : ZMod.val ((2 : ℕ) : ZMod p) = ZMod.val (0 : ZMod p) := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 2 < p)] at hv
      omega
    · intro h1
      have hv : ZMod.val ((2 : ℕ) : ZMod p) = ZMod.val ((1 : ℕ) : ZMod p) :=
        congrArg ZMod.val (by simpa using h1)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < p),
        Nat.mod_eq_of_lt (by omega : 1 < p)] at hv
      omega
  exact ⟨isMDSArrayCode_code2 hMDS hdim (by decide) (by decide) (by decide) (by decide) θ hθ,
    finrank_code2 hMDS hdim (by decide) (by decide) (by decide) (by decide) θ⟩

/-- Existence of a non-degenerate `(12, 8)` MDS array code of sub-packetization `16` and
dimension `128` over `ZMod p` for every prime `p ≥ 12`, realized by
`\mathcal{C}_2(12, 8, 16, 2)`. -/
theorem exists_isMDSArrayCode_code2_example2 {p : ℕ} [Fact (Nat.Prime p)] (hnp : 12 ≤ p) :
    ∃ C : TauCeti.LinearArrayCode (ZMod p) (Fin 12) (Fin (4 * (12 - 8))),
      TauCeti.IsMDSArrayCode C 8 ∧ Module.finrank (ZMod p) C = 128 :=
  ⟨_, (isMDSArrayCode_code2_example2 hnp).1, (isMDSArrayCode_code2_example2 hnp).2⟩

end Example2

end Papers.arxiv_2209_09691
