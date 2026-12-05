module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2201_05704.ConvexProgram
public import Papers.arxiv_2201_05704.SOCPDuality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix I Primal SOCP and Literal Table 5 Counterexamples

Formalizes Appendix I (`minimum_overlap_7.tex`, lines 712–910, Tables 4–5) of `arXiv:2201.05704v1`
under standard Lean axioms: constructing the primal second-order cone program (`paperPhi`, `paperA`,
`paperB`, `paperC`, `paperD`), proving its exact equivalence with `IsFullConvexFeasible` under
`0 < N`, `1 ≤ R ≤ T`, exposing the Table 6 / Table 7 block index API (`paperElimIdx`,
`PaperRemBlock`, `paperRemIdx`) consumed by `DualSOCPReuse.lean`, and proving concrete
counterexamples to the literal Table 5 `coscone` and `d_cosup` entries. (Appendix II.1 and II.3 are
formalized in `DualSOCPReuse.lean`.)

## Main declarations

* `Papers.arxiv_2201_05704.paperPrimalDim`, `Papers.arxiv_2201_05704.paperRemBlockCount`,
  `Papers.arxiv_2201_05704.paperBlockCount`: primal variable and SOCP block dimensions.
* `Papers.arxiv_2201_05704.fullConvexPointToVec`,
  `Papers.arxiv_2201_05704.vecToFullConvexPoint`: primal vector–point conversions.
* `Papers.arxiv_2201_05704.paperPhi`, `Papers.arxiv_2201_05704.paperBlockDim`,
  `Papers.arxiv_2201_05704.paperA`, `Papers.arxiv_2201_05704.paperB`,
  `Papers.arxiv_2201_05704.paperC`, `Papers.arxiv_2201_05704.paperD`: Appendix I SOCP data.
* `Papers.arxiv_2201_05704.PaperRemBlock`, `Papers.arxiv_2201_05704.paperElimIdx`,
  `Papers.arxiv_2201_05704.paperRemIdx`: Table 6 eliminated and Table 7 remaining block indices.
* `Papers.arxiv_2201_05704.isFullConvexFeasible_iff_paperSOCPPrimalFeasible`: exact primal
  equivalence with Section 5 `IsFullConvexFeasible`.
* `Papers.arxiv_2201_05704.not_literal_table5_coscone`,
  `Papers.arxiv_2201_05704.not_literal_table5_d_cosup`: genuine primal-feasible
  counterexamples (`N = 4` and `N = 8`) refuting literal Table 5 `coscone` and `d_cosup`.

## Source correspondence

* Appendix I (`minimum_overlap_7.tex`, lines 712–905, Tables 4–5 ,
  ): primal SOCP variable mapping, block data, and Section 5 equivalence.
* Appendix II (`minimum_overlap_7.tex`, lines 967–998, Table 6 ): index split
  between eliminated `paperElimIdx` rows and remaining `PaperRemBlock` blocks.

## Formalization Notes

* Appendix I (`minimum_overlap_7.tex`, lines 788–801, 831–894, `arXiv:2201.05704v1`): Table 4 omits
  `1 / (2 m^2)` in `a_m^*` (absorbed into `b_coscone` and `d_coscone`), writes `\epsilon_m` /
  `\delta_m` for `\epsilon_{(m+1)/2}` / `\delta_{(m+1)/2}`, and mislabels `Fsin_LB` as `Fsin_UB`;
  Table 5 omits a `1/2` factor on `Fcos_LB` and doubles the `sin^2` shift in `coscone`
  (`not_literal_table5_coscone`), writes `X_{j-1}` for `X_{N+j}` in `c_mean`, retains
  `8 / (m π)` and `Fsin_LB` in `c_sin-lower` / `c_sin-upper`, uses `m` for `2m - 1` in `d_ep` /
  `d_del`, and multiplies `d_cosup` by `N` (`not_literal_table5_d_cosup`).
-/

public section

namespace Papers.arxiv_2201_05704

/-! ### Appendix I primal SOCP dimensions, variable conversions, and block indexing -/

/-- Primal SOCP variable dimension `E + 1 = 2 N + 2 T + 2 R + 1`. -/
@[expose] def paperPrimalDim (N T R : ℕ) : ℕ := 2 * N + 2 * T + 2 * R + 1
theorem paperPrimalDim_def (N T R : ℕ) : paperPrimalDim N T R = 2 * N + 2 * T + 2 * R + 1 := rfl

/-- Number of non-eliminated SOCP blocks (`2 N + 2 T + 8 R + 10`, matching Table 7). -/
@[expose] def paperRemBlockCount (N T R : ℕ) : ℕ := 2 * N + 2 * T + 8 * R + 10
theorem paperRemBlockCount_def (N T R : ℕ) :
    paperRemBlockCount N T R = 2 * N + 2 * T + 8 * R + 10 := rfl

/-- Total number of blocks in the Appendix I SOCP (`paperPrimalDim + paperRemBlockCount`). -/
@[expose] def paperBlockCount (N T R : ℕ) : ℕ := paperPrimalDim N T R + paperRemBlockCount N T R
theorem paperBlockCount_def (N T R : ℕ) :
    paperBlockCount N T R = paperPrimalDim N T R + paperRemBlockCount N T R := rfl

/-- Convert a `FullConvexPoint N T R` to its `(2 N + 2 T + 2 R + 1)`-vector `X`. -/
def fullConvexPointToVec {N T R : ℕ} (p : FullConvexPoint N T R) :
    Fin (paperPrimalDim N T R) → ℝ := fun i ↦
  if i.1 = 0 then p.omega else if i.1 ≤ N then p.w i.1
  else if i.1 ≤ 2 * N then p.v (i.1 - N) else if i.1 ≤ 2 * N + T then p.c (i.1 - 2 * N)
  else if i.1 ≤ 2 * N + 2 * T then p.d (i.1 - (2 * N + T))
  else if i.1 ≤ 2 * N + 2 * T + R then p.eps (i.1 - (2 * N + 2 * T))
  else p.delta (i.1 - (2 * N + 2 * T + R))

/-- Convert a primal SOCP vector `X : Fin (paperPrimalDim N T R) → ℝ` to `FullConvexPoint`. -/
def vecToFullConvexPoint {N T R : ℕ} (x : Fin (paperPrimalDim N T R) → ℝ) :
    FullConvexPoint N T R where
  omega := x ⟨0, by simp [paperPrimalDim]⟩
  w := fun j ↦ if h : 1 ≤ j ∧ j ≤ N then x ⟨j, by simp [paperPrimalDim]; omega⟩ else 0
  v := fun j ↦ if h : 1 ≤ j ∧ j ≤ N then x ⟨N + j, by simp [paperPrimalDim]; omega⟩ else 0
  c := fun k ↦ if h : 1 ≤ k ∧ k ≤ T then x ⟨2 * N + k, by simp [paperPrimalDim]; omega⟩ else 0
  d := fun k ↦ if h : 1 ≤ k ∧ k ≤ T then x ⟨2 * N + T + k, by simp [paperPrimalDim]; omega⟩ else 0
  eps := fun m ↦ if h : 1 ≤ m ∧ m ≤ R then
    x ⟨2 * N + 2 * T + m, by simp [paperPrimalDim]; omega⟩ else 0
  delta := fun m ↦ if h : 1 ≤ m ∧ m ≤ R then
    x ⟨2 * N + 2 * T + R + m, by simp [paperPrimalDim]; omega⟩ else 0

@[simp] theorem fullConvexPointToVec_vecToFullConvexPoint {N T R : ℕ}
    (x : Fin (paperPrimalDim N T R) → ℝ) : fullConvexPointToVec (vecToFullConvexPoint x) = x := by
  ext ⟨i, hi⟩; have hi' : i < 2 * N + 2 * T + 2 * R + 1 := hi
  simp only [fullConvexPointToVec, vecToFullConvexPoint]
  by_cases h0 : i = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : i ≤ N
    · have hc : 1 ≤ i ∧ i ≤ N := ⟨Nat.pos_of_ne_zero h0, h1⟩
      rw [ite_eq_right h0, ite_eq_left h1, dite_eq_left hc]
    · by_cases h2 : i ≤ 2 * N
      · have hc : 1 ≤ i - N ∧ i - N ≤ N := ⟨by omega, by omega⟩
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, dite_eq_left hc]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · by_cases h3 : i ≤ 2 * N + T
        · have hc : 1 ≤ i - 2 * N ∧ i - 2 * N ≤ T := ⟨by omega, by omega⟩
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, dite_eq_left hc]
          exact congrArg x (Fin.ext (by dsimp; omega))
        · by_cases h4 : i ≤ 2 * N + 2 * T
          · have hc : 1 ≤ i - (2 * N + T) ∧ i - (2 * N + T) ≤ T := ⟨by omega, by omega⟩
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_left h4, dite_eq_left hc]
            exact congrArg x (Fin.ext (by dsimp; omega))
          · by_cases h5 : i ≤ 2 * N + 2 * T + R
            · have hc : 1 ≤ i - (2 * N + 2 * T) ∧ i - (2 * N + 2 * T) ≤ R := ⟨by omega, by omega⟩
              rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                ite_eq_right h4, ite_eq_left h5, dite_eq_left hc]
              exact congrArg x (Fin.ext (by dsimp; omega))
            · have hc : 1 ≤ i - (2 * N + 2 * T + R) ∧ i - (2 * N + 2 * T + R) ≤ R :=
                ⟨by omega, by omega⟩
              rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                ite_eq_right h4, ite_eq_right h5, dite_eq_left hc]
              exact congrArg x (Fin.ext (by dsimp; omega))

private lemma linearMap_dotProduct {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    (fun j ↦ L (Pi.single j 1)) ⬝ᵥ x = L x := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma sum_Icc_one_eq_sum_fin {n : ℕ} (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i : Fin n, f (i.1 + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih, Fin.sum_univ_castSucc]
                 simp [Fin.val_castSucc]

private lemma sum_fin_congr {n m : ℕ} (h : n = m) (f : ℕ → ℝ) :
    ∑ i : Fin n, f i.1 = ∑ i : Fin m, f i.1 := Fintype.sum_equiv (finCongr h) _ _ fun _ ↦ rfl

private noncomputable def coordLin (N T R k : ℕ) : (Fin (paperPrimalDim N T R) → ℝ) →ₗ[ℝ] ℝ :=
  if h : k < paperPrimalDim N T R then LinearMap.proj ⟨k, h⟩ else 0

private lemma coordLin_single (N T R k : ℕ) (j : Fin (paperPrimalDim N T R)) :
    coordLin N T R k (Pi.single j (1 : ℝ)) = if k = j.1 then 1 else 0 := by
  by_cases h : k < paperPrimalDim N T R
  · simp [coordLin, h, Pi.single_apply, Fin.ext_iff, eq_comm]
  · simp [coordLin, h, show k ≠ j.1 by omega]

private lemma coordLin_toVec {N T R k : ℕ} (hk : k < paperPrimalDim N T R)
    (p : FullConvexPoint N T R) : coordLin N T R k (fullConvexPointToVec p) =
      if k = 0 then p.omega else if k ≤ N then p.w k
      else if k ≤ 2 * N then p.v (k - N) else if k ≤ 2 * N + T then p.c (k - 2 * N)
      else if k ≤ 2 * N + 2 * T then p.d (k - (2 * N + T))
      else if k ≤ 2 * N + 2 * T + R then p.eps (k - (2 * N + 2 * T))
      else p.delta (k - (2 * N + 2 * T + R)) := by
  simp only [coordLin, hk, ↓reduceDIte, LinearMap.proj_apply, fullConvexPointToVec]

private lemma coordLin_toVec_zero {N T R : ℕ} (p : FullConvexPoint N T R) :
    coordLin N T R 0 (fullConvexPointToVec p) = p.omega := by
  rw [coordLin_toVec (by simp [paperPrimalDim])]; simp

private lemma coordLin_toVec_w {N T R : ℕ} (p : FullConvexPoint N T R) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 N) : coordLin N T R j (fullConvexPointToVec p) = p.w j := by
  rw [Finset.mem_Icc] at hj; rw [coordLin_toVec (by simp [paperPrimalDim]; omega)]
  split_ifs <;> first | rfl | omega

private lemma coordLin_toVec_v {N T R : ℕ} (p : FullConvexPoint N T R) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 N) : coordLin N T R (N + j) (fullConvexPointToVec p) = p.v j := by
  rw [Finset.mem_Icc] at hj; rw [coordLin_toVec (by simp [paperPrimalDim]; omega)]
  split_ifs <;> first | omega | (congr 1; omega)

private lemma coordLin_toVec_c {N T R : ℕ} (p : FullConvexPoint N T R) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 T) : coordLin N T R (2 * N + k) (fullConvexPointToVec p) = p.c k := by
  rw [Finset.mem_Icc] at hk; rw [coordLin_toVec (by simp [paperPrimalDim]; omega)]
  split_ifs <;> first | omega | (congr 1; omega)

private lemma coordLin_toVec_d {N T R : ℕ} (p : FullConvexPoint N T R) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 T) :
    coordLin N T R (2 * N + T + k) (fullConvexPointToVec p) = p.d k := by
  rw [Finset.mem_Icc] at hk; rw [coordLin_toVec (by simp [paperPrimalDim]; omega)]
  split_ifs <;> first | omega | (congr 1; omega)

private lemma coordLin_toVec_eps {N T R : ℕ} (p : FullConvexPoint N T R) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 R) :
    coordLin N T R (2 * N + 2 * T + m) (fullConvexPointToVec p) = p.eps m := by
  rw [Finset.mem_Icc] at hm; rw [coordLin_toVec (by simp [paperPrimalDim]; omega)]
  split_ifs <;> first | omega | (congr 1; omega)

private lemma coordLin_toVec_delta {N T R : ℕ} (p : FullConvexPoint N T R) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 R) :
    coordLin N T R (2 * N + 2 * T + R + m) (fullConvexPointToVec p) = p.delta m := by
  rw [Finset.mem_Icc] at hm; rw [coordLin_toVec (by simp [paperPrimalDim]; omega)]
  split_ifs <;> first | omega | (congr 1; omega)

/-- Helper `S_m = sin(m π / 2) / (m π)` used in `coscone` and sine Fourier constraints. -/
noncomputable def cosS (m : ℕ) : ℝ := Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)
theorem cosS_def (m : ℕ) : cosS m = Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi) := by rfl

/-- Repaired tail-error bound `d_ep[i, m]` using odd frequency `2 m - 1` (`\eqref{fullep}`). -/
noncomputable def paperEpBound (T m : ℕ) : ℝ :=
  (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
    (2 * ((2 * m - 1 : ℕ) : ℝ) / (Real.pi * Real.sqrt (6 * (T : ℝ) ^ 3)))
theorem paperEpBound_def (T m : ℕ) :
    paperEpBound T m = (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
      (2 * ((2 * m - 1 : ℕ) : ℝ) / (Real.pi * Real.sqrt (6 * (T : ℝ) ^ 3))) := by rfl

/-- Repaired tail-error bound `d_del[i, m]` using odd frequency `2 m - 1` (`\eqref{fulldel}`). -/
noncomputable def paperDelBound (T m : ℕ) : ℝ :=
  (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) * (4 / (Real.pi * Real.sqrt (2 * (T : ℝ))))
theorem paperDelBound_def (T m : ℕ) :
    paperDelBound T m = (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
      (4 / (Real.pi * Real.sqrt (2 * (T : ℝ)))) := by rfl

private noncomputable def aStarLin (N T R m : ℕ) : (Fin (paperPrimalDim N T R) → ℝ) →ₗ[ℝ] ℝ :=
  if Even m then (1 / 2 : ℝ) • coordLin N T R (2 * N + m / 2)
  else coordLin N T R (2 * N + 2 * T + (m + 1) / 2) +
    (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) •
      ∑ k ∈ Finset.Icc 1 T, ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) •
        coordLin N T R (2 * N + k)

private noncomputable def bLin (N T R m : ℕ) : (Fin (paperPrimalDim N T R) → ℝ) →ₗ[ℝ] ℝ :=
  if Even m then (1 / 2 : ℝ) • coordLin N T R (2 * N + T + m / 2)
  else coordLin N T R (2 * N + 2 * T + R + (m + 1) / 2) +
    (4 / Real.pi) • ∑ k ∈ Finset.Icc 1 T,
      (((k : ℝ) * (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2)) /
        ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) • coordLin N T R (2 * N + T + k)

private noncomputable def wvLin (N T R : ℕ) (α β : ℕ → ℝ) :
    (Fin (paperPrimalDim N T R) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j ∈ Finset.Icc 1 N, (α j • coordLin N T R j + β j • coordLin N T R (N + j))

private lemma wvLin_toVec {N T R : ℕ} (α β : ℕ → ℝ) (p : FullConvexPoint N T R) :
    wvLin N T R α β (fullConvexPointToVec p) =
      ∑ j ∈ Finset.Icc 1 N, (α j * p.w j + β j * p.v j) := by
  simp only [wvLin, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [coordLin_toVec_w p hj, coordLin_toVec_v p hj]

private noncomputable def fcosLBLin (N T R m : ℕ) :=
  (stepLen N / 2) • wvLin N T R (fun j ↦ lipschitzCosLower N j m) (fun j ↦ lipschitzCosLower N j m)

private lemma aStarLin_toVec {N T R : ℕ} (hRT : R ≤ T) (p : FullConvexPoint N T R) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 (2 * R)) :
    aStarLin N T R m (fullConvexPointToVec p) = fullConvexAStar T p m := by
  rw [Finset.mem_Icc] at hm; rw [aStarLin, fullConvexAStar_apply]; by_cases hev : Even m
  · simp only [hev, ↓reduceIte, LinearMap.smul_apply, smul_eq_mul]
    rw [coordLin_toVec_c p (Finset.mem_Icc.mpr ⟨by obtain ⟨r, rfl⟩ := hev; omega, by omega⟩)]
  · simp only [hev, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul]
    rw [coordLin_toVec_eps p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ by rw [coordLin_toVec_c p hk]

private lemma bLin_toVec {N T R : ℕ} (hRT : R ≤ T) (p : FullConvexPoint N T R) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 (2 * R)) :
    bLin N T R m (fullConvexPointToVec p) = fullConvexB T p m := by
  rw [Finset.mem_Icc] at hm; rw [bLin, fullConvexB_apply]; by_cases hev : Even m
  · simp only [hev, ↓reduceIte, LinearMap.smul_apply, smul_eq_mul]
    rw [coordLin_toVec_d p (Finset.mem_Icc.mpr ⟨by obtain ⟨r, rfl⟩ := hev; omega, by omega⟩)]
  · simp only [hev, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul]
    rw [coordLin_toVec_delta p (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ by rw [coordLin_toVec_d p hk]

/-- Enumeration of all non-eliminated (`k ≠ 0` or inequality-retained) blocks in Table 7 of
Appendix II.1. -/
inductive PaperRemBlock (N T R : ℕ) where
  /-- Cosine Fourier second-order cone block `coscone[m]` (`0 ≤ m < 2R`). -/
  | coscone (m : Fin (2 * R))
  /-- Parseval `L^2` norm block `par`. -/
  | par
  /-- Lower bound `0 ≤ Ω - w_{j+1}` (`wbnd[1, j+1]`). -/
  | wbnd1 (j : Fin N)
  /-- Lower bound `0 ≤ Ω - v_{j+1}` (`vbnd[1, j+1]`). -/
  | vbnd1 (j : Fin N)
  /-- Mass equality split `sum[1], sum[2]`. -/
  | sum (i : Fin 2)
  /-- Lower mean bound block `mean`. -/
  | mean
  /-- Upper second-moment bound block `mome`. -/
  | mome
  /-- Lower sine Fourier bound `sin-lower[m+1]`. -/
  | sinLower (m : Fin (2 * R))
  /-- Upper sine Fourier bound `sin-upper[m+1]`. -/
  | sinUpper (m : Fin (2 * R))
  /-- Lower bound `-2 / π ≤ c_{k+1}` (`ckbnd[1, k+1]`). -/
  | ckbnd1 (k : Fin T)
  /-- Lower bound `-2 / π ≤ d_{k+1}` (`dkbnd[1, k+1]`). -/
  | dkbnd1 (k : Fin T)
  /-- Box bounds `p₁ ≤ c₁` and `c₁ ≤ p₂` (`c1bnd[1], c1bnd[2]`). -/
  | c1bnd (i : Fin 2)
  /-- Box bounds `q₁ ≤ d₁` and `d₁ ≤ q₂` (`d1bnd[1], d1bnd[2]`). -/
  | d1bnd (i : Fin 2)
  /-- Lower cosine tail bound `ep[1, m+1]`. -/
  | ep1 (m : Fin R)
  /-- Lower sine tail bound `del[1, m+1]`. -/
  | del1 (m : Fin R)
  /-- Second cosine mode upper bound `cosup`. -/
  | cosup

private abbrev PaperRemSum (N T R : ℕ) :=
  ((Fin (2 * R) ⊕ Fin 1) ⊕ (Fin N ⊕ Fin N)) ⊕ ((Fin 2 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin (2 * R))) ⊕
    ((Fin (2 * R) ⊕ Fin T) ⊕ (Fin T ⊕ Fin 2)) ⊕ ((Fin 2 ⊕ Fin R) ⊕ (Fin R ⊕ Fin 1))

private def paperRemBlockEquivSum (N T R : ℕ) : PaperRemBlock N T R ≃ PaperRemSum N T R where
  toFun
    | .coscone m => .inl (.inl (.inl m)) | .par => .inl (.inl (.inr 0))
    | .wbnd1 j => .inl (.inr (.inl j)) | .vbnd1 j => .inl (.inr (.inr j))
    | .sum i => .inr (.inl (.inl (.inl i))) | .mean => .inr (.inl (.inl (.inr 0)))
    | .mome => .inr (.inl (.inr (.inl 0))) | .sinLower m => .inr (.inl (.inr (.inr m)))
    | .sinUpper m => .inr (.inr (.inl (.inl (.inl m))))
    | .ckbnd1 k => .inr (.inr (.inl (.inl (.inr k))))
    | .dkbnd1 k => .inr (.inr (.inl (.inr (.inl k))))
    | .c1bnd i => .inr (.inr (.inl (.inr (.inr i))))
    | .d1bnd i => .inr (.inr (.inr (.inl (.inl i))))
    | .ep1 m => .inr (.inr (.inr (.inl (.inr m))))
    | .del1 m => .inr (.inr (.inr (.inr (.inl m)))) | .cosup => .inr (.inr (.inr (.inr (.inr 0))))
  invFun
    | .inl (.inl (.inl m)) => .coscone m | .inl (.inl (.inr _)) => .par
    | .inl (.inr (.inl j)) => .wbnd1 j | .inl (.inr (.inr j)) => .vbnd1 j
    | .inr (.inl (.inl (.inl i))) => .sum i | .inr (.inl (.inl (.inr _))) => .mean
    | .inr (.inl (.inr (.inl _))) => .mome | .inr (.inl (.inr (.inr m))) => .sinLower m
    | .inr (.inr (.inl (.inl (.inl m)))) => .sinUpper m
    | .inr (.inr (.inl (.inl (.inr k)))) => .ckbnd1 k
    | .inr (.inr (.inl (.inr (.inl k)))) => .dkbnd1 k
    | .inr (.inr (.inl (.inr (.inr i)))) => .c1bnd i
    | .inr (.inr (.inr (.inl (.inl i)))) => .d1bnd i
    | .inr (.inr (.inr (.inl (.inr m)))) => .ep1 m
    | .inr (.inr (.inr (.inr (.inl m)))) => .del1 m | .inr (.inr (.inr (.inr (.inr _)))) => .cosup
  left_inv x := by cases x <;> rfl
  right_inv x := by
    have h1 : ∀ u : Fin 1, u = 0 := fun u ↦ Subsingleton.elim u 0
    rcases x with ((m | u) | (j | j)) | ((i | u) | (u | m)) | ((m | k) | (k | i)) |
      ((i | m) | (m | u)) <;> simp [h1]

private def fin22 {a b c d : ℕ} : (Fin a ⊕ Fin b) ⊕ (Fin c ⊕ Fin d) ≃ Fin ((a + b) + (c + d)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

private def paperRemBlockEquiv (N T R : ℕ) : PaperRemBlock N T R ≃ Fin (paperRemBlockCount N T R) :=
  (paperRemBlockEquivSum N T R).trans
    (((Equiv.sumCongr fin22 (Equiv.sumCongr fin22 (Equiv.sumCongr fin22 fin22))).trans
      ((Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans (finCongr (by simp [paperRemBlockCount]; omega)))

/-- Internal `Fintype` witness for `PaperRemBlock N T R`. -/
@[instance_reducible]
noncomputable def paperRemBlockFintype (N T R : ℕ) : Fintype (PaperRemBlock N T R) :=
  Fintype.ofEquiv _ (paperRemBlockEquiv N T R).symm

/-- Canonical `Fintype` instance on `PaperRemBlock N T R`. -/
noncomputable instance instFintypePaperRemBlock (N T R : ℕ) :
    Fintype (PaperRemBlock N T R) := paperRemBlockFintype N T R

private def paperBlockEquiv (N T R : ℕ) :
    Fin (paperPrimalDim N T R) ⊕ PaperRemBlock N T R ≃ Fin (paperBlockCount N T R) :=
  (Equiv.sumCongr (Equiv.refl _) (paperRemBlockEquiv N T R)).trans finSumFinEquiv

/-- Injective map selecting the `paperPrimalDim N T R` eliminated `k = 0` blocks (`Table 6`). -/
def paperElimIdx (N T R : ℕ) (j : Fin (paperPrimalDim N T R)) : Fin (paperBlockCount N T R) :=
  Fin.castAdd (paperRemBlockCount N T R) j

/-- Injective map embedding non-eliminated Table 7 blocks `PaperRemBlock N T R` into
`Fin (paperBlockCount N T R)`. -/
def paperRemIdx (N T R : ℕ) (r : PaperRemBlock N T R) : Fin (paperBlockCount N T R) :=
  paperBlockEquiv N T R (.inr r)

private lemma paperElimIdx_eq (N T R : ℕ) (j : Fin (paperPrimalDim N T R)) :
    paperElimIdx N T R j = paperBlockEquiv N T R (.inl j) := rfl

/-- Injectivity of `paperElimIdx N T R`. -/
theorem paperElimIdx_inj (N T R : ℕ) : Function.Injective (paperElimIdx N T R) :=
  Fin.castAdd_injective _ _

/-- Injectivity of `paperRemIdx N T R`. -/
theorem paperRemIdx_inj (N T R : ℕ) : Function.Injective (paperRemIdx N T R) :=
  fun _ _ h ↦ Sum.inr.inj ((paperBlockEquiv N T R).injective h)

/-- Every remaining block index `paperRemIdx N T R r` lies outside `image (paperElimIdx N T R)`. -/
theorem paperRemIdx_not_mem_image_paperElimIdx (N T R : ℕ) (r : PaperRemBlock N T R) :
    paperRemIdx N T R r ∉ Finset.univ.image (paperElimIdx N T R) := by
  rw [Finset.mem_image]
  rintro ⟨j, _, hj⟩
  exact absurd ((paperBlockEquiv N T R).injective (paperElimIdx_eq N T R j ▸ hj)) (by simp)

/-- Equivalence between universal quantification outside `image (paperElimIdx N T R)` and
quantification over `PaperRemBlock N T R`. -/
theorem forall_not_mem_image_paperElimIdx_iff {N T R : ℕ}
    (P : Fin (paperBlockCount N T R) → Prop) :
    (∀ i ∉ Finset.univ.image (paperElimIdx N T R), P i) ↔
      ∀ r : PaperRemBlock N T R, P (paperRemIdx N T R r) := by
  refine ⟨fun h r ↦ h _ (paperRemIdx_not_mem_image_paperElimIdx N T R r), fun h i hi ↦ ?_⟩
  rcases hsym : (paperBlockEquiv N T R).symm i with j | r
  · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
      by rw [paperElimIdx_eq, ← hsym, (paperBlockEquiv N T R).apply_symm_apply]⟩) hi
  · rw [show i = paperRemIdx N T R r by
      simp [paperRemIdx, ← hsym, (paperBlockEquiv N T R).apply_symm_apply]]
    exact h r

/-- Expansion of a sum over `PaperRemBlock N T R` by block family. -/
theorem sum_paperRemBlock {N T R : ℕ} (f : PaperRemBlock N T R → ℝ) :
    ∑ r : PaperRemBlock N T R, f r =
      (∑ m : Fin (2 * R), f (.coscone m)) + f .par +
      (∑ j : Fin N, f (.wbnd1 j)) + (∑ j : Fin N, f (.vbnd1 j)) +
      (∑ i : Fin 2, f (.sum i)) + f .mean + f .mome +
      (∑ m : Fin (2 * R), f (.sinLower m)) + (∑ m : Fin (2 * R), f (.sinUpper m)) +
      (∑ k : Fin T, f (.ckbnd1 k)) + (∑ k : Fin T, f (.dkbnd1 k)) +
      (∑ i : Fin 2, f (.c1bnd i)) + (∑ i : Fin 2, f (.d1bnd i)) +
      (∑ m : Fin R, f (.ep1 m)) + (∑ m : Fin R, f (.del1 m)) + f .cosup := by
  rw [Fintype.sum_equiv (paperRemBlockEquivSum N T R) f
    (fun s ↦ f ((paperRemBlockEquivSum N T R).symm s)) (fun _ ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one]
  dsimp only [paperRemBlockEquivSum, Equiv.coe_fn_symm_mk]; ring

/-- Reindexing a sum over `Finset.univ \ image (paperElimIdx N T R)` as a sum over
`PaperRemBlock N T R`. -/
theorem sum_sdiff_paperElimIdx {N T R : ℕ} (g : Fin (paperBlockCount N T R) → ℝ) :
    ∑ i ∈ Finset.univ \ Finset.univ.image (paperElimIdx N T R), g i =
      ∑ r : PaperRemBlock N T R, g (paperRemIdx N T R r) := by
  symm; refine Finset.sum_bij (fun r _ ↦ paperRemIdx N T R r)
    (fun r _ ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, paperRemIdx_not_mem_image_paperElimIdx N T R r⟩)
    (fun r₁ _ r₂ _ h ↦ paperRemIdx_inj N T R h) (fun i hi ↦ ?_)
    (fun _ _ ↦ rfl)
  rw [Finset.mem_sdiff, Finset.mem_image] at hi
  rcases h : (paperBlockEquiv N T R).symm i with j | r
  · exact absurd ⟨j, Finset.mem_univ _, by
      rw [paperElimIdx_eq, ← h, (paperBlockEquiv N T R).apply_symm_apply]⟩ hi.2
  · exact ⟨r, Finset.mem_univ _, by simp [paperRemIdx, ← h]⟩

/-! ### Appendix I SOCP primal data and exact equivalence with `IsFullConvexFeasible` -/

/-- Objective vector `Φ` for the Appendix I primal SOCP (`Φ_0 = 1`, `Φ_j = 0` for `j ≥ 1`). -/
def paperPhi (N T R : ℕ) : Fin (paperPrimalDim N T R) → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
theorem paperPhi_def (N T R : ℕ) : paperPhi N T R = fun j ↦ if j.1 = 0 then 1 else 0 := by rfl
@[simp] theorem paperPhi_apply (N T R : ℕ) (j : Fin (paperPrimalDim N T R)) :
    paperPhi N T R j = if j.1 = 0 then 1 else 0 := by simp [paperPhi]

/-- Primal objective `Φ ⬝ᵥ fullConvexPointToVec p = p.omega`. -/
theorem paperPhi_dotProduct_fullConvexPointToVec {N T R : ℕ} (p : FullConvexPoint N T R) :
    paperPhi N T R ⬝ᵥ fullConvexPointToVec p = p.omega := by
  have hphi : paperPhi N T R = fun j ↦ coordLin N T R 0 (Pi.single j 1) := by
    ext j; rw [coordLin_single, paperPhi_apply]; simp [eq_comm]
  rw [hphi, linearMap_dotProduct, coordLin_toVec_zero]

private noncomputable def elimCLin (N T R : ℕ) (j : Fin (paperPrimalDim N T R)) :
    (Fin (paperPrimalDim N T R) → ℝ) →ₗ[ℝ] ℝ :=
  if j.1 = 0 then -coordLin N T R 0
  else if j.1 ≤ 2 * N then coordLin N T R j.1 else -coordLin N T R j.1

private noncomputable def elimD (N T R : ℕ) (j : Fin (paperPrimalDim N T R)) : ℝ :=
  if j.1 = 0 then 1 else if j.1 ≤ 2 * N then 0 else if j.1 ≤ 2 * N + 2 * T then 2 / Real.pi
  else if j.1 ≤ 2 * N + 2 * T + R then paperEpBound T (j.1 - (2 * N + 2 * T))
  else paperDelBound T (j.1 - (2 * N + 2 * T + R))

private def remBlockDim (N T R : ℕ) : PaperRemBlock N T R → ℕ
  | .coscone _ => 3 | .par => 2 * T | _ => 0

private noncomputable def remALin (N T R : ℕ) :
    PaperRemBlock N T R → ℕ → (Fin (paperPrimalDim N T R) → ℝ) →ₗ[ℝ] ℝ
  | .coscone m, 0 =>
    cosS (m.1 + 1) • aStarLin N T R (m.1 + 1) - (1 / 4 : ℝ) • fcosLBLin N T R (m.1 + 1)
  | .coscone m, 1 => aStarLin N T R (m.1 + 1)
  | .coscone m, _ => bLin N T R (m.1 + 1)
  | .par, r => if r < T then coordLin N T R (2 * N + (r + 1))
    else coordLin N T R (2 * N + T + (r - T + 1))
  | _, _ => 0

private noncomputable def remB (N T R : ℕ) : PaperRemBlock N T R → ℕ → ℝ
  | .coscone m, 0 => -1 / 2 + (cosS (m.1 + 1)) ^ 2 | .coscone m, 1 => cosS (m.1 + 1) | _, _ => 0

private noncomputable def remCLin (N T R : ℕ) :
    PaperRemBlock N T R → (Fin (paperPrimalDim N T R) → ℝ) →ₗ[ℝ] ℝ
  | .coscone m =>
    cosS (m.1 + 1) • aStarLin N T R (m.1 + 1) - (1 / 4 : ℝ) • fcosLBLin N T R (m.1 + 1)
  | .par => 0
  | .wbnd1 j => coordLin N T R 0 - coordLin N T R (j.1 + 1)
  | .vbnd1 j => coordLin N T R 0 - coordLin N T R (N + (j.1 + 1))
  | .sum i => if i.1 = 0 then wvLin N T R (fun _ ↦ 1) (fun _ ↦ 1)
    else -wvLin N T R (fun _ ↦ 1) (fun _ ↦ 1)
  | .mean => stepLen N • wvLin N T R (fun j ↦ (j : ℝ)) (fun j ↦ -((j : ℝ) - 1))
  | .mome => -(stepLen N ^ 2) • wvLin N T R (fun j ↦ ((j : ℝ) - 1) ^ 2) (fun j ↦ ((j : ℝ) - 1) ^ 2)
  | .sinLower m => (-4 * cosS (m.1 + 1)) • bLin N T R (m.1 + 1) - (stepLen N / 2) •
    wvLin N T R (fun j ↦ lipschitzSinLower N j (m.1 + 1)) (fun j ↦ -lipschitzSinUpper N j (m.1 + 1))
  | .sinUpper m => (4 * cosS (m.1 + 1)) • bLin N T R (m.1 + 1) + (stepLen N / 2) •
    wvLin N T R (fun j ↦ lipschitzSinUpper N j (m.1 + 1)) (fun j ↦ -lipschitzSinLower N j (m.1 + 1))
  | .ckbnd1 k => coordLin N T R (2 * N + (k.1 + 1))
  | .dkbnd1 k => coordLin N T R (2 * N + T + (k.1 + 1))
  | .c1bnd i => if i.1 = 0 then coordLin N T R (2 * N + 1) else -coordLin N T R (2 * N + 1)
  | .d1bnd i => if i.1 = 0 then coordLin N T R (2 * N + T + 1) else -coordLin N T R (2 * N + T + 1)
  | .ep1 m => coordLin N T R (2 * N + 2 * T + (m.1 + 1))
  | .del1 m => coordLin N T R (2 * N + 2 * T + R + (m.1 + 1))
  | .cosup => (stepLen N / 2) • wvLin N T R (fun j ↦ lipschitzCosUpper N j 2)
    (fun j ↦ lipschitzCosUpper N j 2)

private noncomputable def remD (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) : PaperRemBlock N T R → ℝ
  | .coscone m => 1 / 2 + (cosS (m.1 + 1)) ^ 2 | .par => 1 / Real.sqrt 2
  | .wbnd1 _ => 0 | .vbnd1 _ => 0 | .sum i => if i.1 = 0 then -(N : ℝ) / 2 else (N : ℝ) / 2
  | .mean => -h₁ * (N : ℝ) / 2 | .mome => (2 / 3 + h₂ ^ 2 / 2) * ((N : ℝ) / 2)
  | .sinLower _ => 0 | .sinUpper _ => 0 | .ckbnd1 _ => 2 / Real.pi | .dkbnd1 _ => 2 / Real.pi
  | .c1bnd i => if i.1 = 0 then -p₁ else p₂ | .d1bnd i => if i.1 = 0 then -q₁ else q₂
  | .ep1 m => paperEpBound T (m.1 + 1) | .del1 m => paperDelBound T (m.1 + 1)
  | .cosup => (1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2))

/-- Second-order cone block dimensions `k_i` for Appendix I (`0` on eliminated blocks). -/
def paperBlockDim (N T R : ℕ) (i : Fin (paperBlockCount N T R)) : ℕ :=
  match (paperBlockEquiv N T R).symm i with | .inl _ => 0 | .inr b => remBlockDim N T R b

/-- Constraint matrix `A_i` for the Appendix I primal SOCP. -/
noncomputable def paperA (N T R : ℕ) (i : Fin (paperBlockCount N T R)) :
    Fin (paperBlockDim N T R i) → Fin (paperPrimalDim N T R) → ℝ := fun r j ↦
  match (paperBlockEquiv N T R).symm i with
  | .inl _ => 0 | .inr b => remALin N T R b r.1 (Pi.single j 1)

/-- Constraint shift `b_i` for the Appendix I primal SOCP. -/
noncomputable def paperB (N T R : ℕ) (i : Fin (paperBlockCount N T R)) :
    Fin (paperBlockDim N T R i) → ℝ := fun r ↦
  match (paperBlockEquiv N T R).symm i with | .inl _ => 0 | .inr b => remB N T R b r.1

/-- Linear constraint vector `c_i` for the Appendix I primal SOCP. -/
noncomputable def paperC (N T R : ℕ) (i : Fin (paperBlockCount N T R)) :
    Fin (paperPrimalDim N T R) → ℝ := fun j ↦
  match (paperBlockEquiv N T R).symm i with
  | .inl e => elimCLin N T R e (Pi.single j 1) | .inr b => remCLin N T R b (Pi.single j 1)

/-- Constant offset `d_i` for the Appendix I primal SOCP. -/
noncomputable def paperD (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (i : Fin (paperBlockCount N T R)) : ℝ :=
  match (paperBlockEquiv N T R).symm i with
  | .inl e => elimD N T R e | .inr b => remD N T R h₁ h₂ p₁ p₂ q₁ q₂ b

private lemma paperBlockDim_rem (N T R : ℕ) (b : PaperRemBlock N T R) :
    paperBlockDim N T R (paperRemIdx N T R b) = remBlockDim N T R b := by
  simp [paperBlockDim, paperRemIdx]

private lemma paperC_elim_dot {N T R : ℕ} (e : Fin (paperPrimalDim N T R))
    (x : Fin (paperPrimalDim N T R) → ℝ) :
    paperC N T R (paperElimIdx N T R e) ⬝ᵥ x = elimCLin N T R e x := by
  have hc : paperC N T R (paperElimIdx N T R e) = fun j ↦ elimCLin N T R e (Pi.single j 1) := by
    ext j; simp [paperC, paperElimIdx_eq]
  rw [hc, linearMap_dotProduct]

private lemma paperC_rem_dot {N T R : ℕ} (b : PaperRemBlock N T R)
    (x : Fin (paperPrimalDim N T R) → ℝ) :
    paperC N T R (paperRemIdx N T R b) ⬝ᵥ x = remCLin N T R b x := by
  have hc : paperC N T R (paperRemIdx N T R b) = fun j ↦ remCLin N T R b (Pi.single j 1) := by
    ext j; simp [paperC, paperRemIdx]
  rw [hc, linearMap_dotProduct]

private lemma paperA_rem_dot {N T R : ℕ} (b : PaperRemBlock N T R)
    (r : Fin (paperBlockDim N T R (paperRemIdx N T R b))) (x : Fin (paperPrimalDim N T R) → ℝ) :
    paperA N T R (paperRemIdx N T R b) r ⬝ᵥ x = remALin N T R b r.1 x := by
  have ha : paperA N T R (paperRemIdx N T R b) r = fun j ↦ remALin N T R b r.1 (Pi.single j 1) := by
    ext j; simp [paperA, paperRemIdx]
  rw [ha, linearMap_dotProduct]

/-- Every eliminated Table 6 block has cone dimension `0`. -/
@[simp] theorem paperBlockDim_paperElimIdx (N T R : ℕ) (e : Fin (paperPrimalDim N T R)) :
    paperBlockDim N T R (paperElimIdx N T R e) = 0 := by
  simp [paperBlockDim, paperElimIdx_eq]

/-- Diagonal entry `paperC N T R (paperElimIdx N T R e) e` is `±1`. -/
theorem paperC_paperElimIdx_self (N T R : ℕ) (e : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperElimIdx N T R e) e =
      if e.1 = 0 then -1 else if e.1 ≤ 2 * N then 1 else -1 := by
  simp only [paperC, paperElimIdx_eq, Equiv.symm_apply_apply, elimCLin]
  split_ifs with h0 h2N
  · simp [coordLin_single, h0]
  · simp [coordLin_single]
  · simp [coordLin_single]

/-- Nonvanishing diagonal entry `paperC N T R (paperElimIdx N T R e) e ≠ 0`. -/
theorem paperC_paperElimIdx_self_ne_zero (N T R : ℕ) (e : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperElimIdx N T R e) e ≠ 0 := by
  rw [paperC_paperElimIdx_self]; split_ifs <;> norm_num

/-- Off-diagonal entries `paperC N T R (paperElimIdx N T R e) e'` vanish for `e' ≠ e`. -/
theorem paperC_paperElimIdx_ne (N T R : ℕ) {e e' : Fin (paperPrimalDim N T R)}
    (hne : e' ≠ e) : paperC N T R (paperElimIdx N T R e) e' = 0 := by
  have hval : e.1 ≠ e'.1 := fun h ↦ hne (Fin.ext h.symm)
  simp only [paperC, paperElimIdx_eq, Equiv.symm_apply_apply, elimCLin]
  split_ifs with h0 h2N
  · simp [coordLin_single, show 0 ≠ e'.1 by omega]
  · simp [coordLin_single, hval]
  · simp [coordLin_single, hval]

/-- Explicit constant offset `paperD` on each eliminated Table 6 block. -/
theorem paperD_paperElimIdx (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (e : Fin (paperPrimalDim N T R)) :
    paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperElimIdx N T R e) =
      if e.1 = 0 then 1 else if e.1 ≤ 2 * N then 0 else if e.1 ≤ 2 * N + 2 * T then 2 / Real.pi
      else if e.1 ≤ 2 * N + 2 * T + R then paperEpBound T (e.1 - (2 * N + 2 * T))
      else paperDelBound T (e.1 - (2 * N + 2 * T + R)) := by
  simp [paperD, paperElimIdx_eq, elimD]

/-- Second-order cone block dimension `paperBlockDim` on each remaining Table 7 block. -/
@[simp] theorem paperBlockDim_paperRemIdx (N T R : ℕ) (b : PaperRemBlock N T R) :
    paperBlockDim N T R (paperRemIdx N T R b) =
      match b with | .coscone _ => 3 | .par => 2 * T | _ => 0 := by
  cases b <;> simp [paperBlockDim, paperRemIdx, remBlockDim]

/-- Shift vector `paperB` on each remaining Table 7 block. -/
@[simp] theorem paperB_paperRemIdx (N T R : ℕ) (b : PaperRemBlock N T R)
    (r : Fin (paperBlockDim N T R (paperRemIdx N T R b))) :
    paperB N T R (paperRemIdx N T R b) r =
      match b with
      | .coscone m =>
        if r.1 = 0 then -1 / 2 + (cosS (m.1 + 1)) ^ 2
        else if r.1 = 1 then cosS (m.1 + 1) else 0
      | _ => 0 := by
  cases b
  case coscone m =>
    simp only [paperB, paperRemIdx, Equiv.symm_apply_apply, remB]
    rcases r with ⟨r, hr⟩
    have hr' : r < 3 := by simp only [paperBlockDim_paperRemIdx] at hr; exact hr
    interval_cases r <;> simp
  all_goals simp [paperB, paperRemIdx, remB]

/-- Constant offset `paperD` on each remaining Table 7 block. -/
@[simp] theorem paperD_paperRemIdx (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (b : PaperRemBlock N T R) :
    paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperRemIdx N T R b) =
      match b with
      | .coscone m => 1 / 2 + (cosS (m.1 + 1)) ^ 2
      | .par => 1 / Real.sqrt 2
      | .wbnd1 _ => 0 | .vbnd1 _ => 0
      | .sum i => if i.1 = 0 then -(N : ℝ) / 2 else (N : ℝ) / 2
      | .mean => -h₁ * (N : ℝ) / 2
      | .mome => (2 / 3 + h₂ ^ 2 / 2) * ((N : ℝ) / 2)
      | .sinLower _ => 0 | .sinUpper _ => 0
      | .ckbnd1 _ => 2 / Real.pi | .dkbnd1 _ => 2 / Real.pi
      | .c1bnd i => if i.1 = 0 then -p₁ else p₂
      | .d1bnd i => if i.1 = 0 then -q₁ else q₂
      | .ep1 m => paperEpBound T (m.1 + 1) | .del1 m => paperDelBound T (m.1 + 1)
      | .cosup => (1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2)) := by
  cases b <;> simp [paperD, paperRemIdx, remD]

/-- Explicit entries of `paperC` on `.wbnd1` blocks. -/
theorem paperC_paperRemIdx_wbnd1 (N T R : ℕ) (i : Fin N) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R (.wbnd1 i)) j =
      (if j.1 = 0 then (1 : ℝ) else 0) - (if i.1 + 1 = j.1 then 1 else 0) := by
  simp [paperC, paperRemIdx, remCLin, coordLin_single, eq_comm]

/-- Explicit entries of `paperC` on `.vbnd1` blocks. -/
theorem paperC_paperRemIdx_vbnd1 (N T R : ℕ) (i : Fin N) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R (.vbnd1 i)) j =
      (if j.1 = 0 then (1 : ℝ) else 0) - (if N + (i.1 + 1) = j.1 then 1 else 0) := by
  simp [paperC, paperRemIdx, remCLin, coordLin_single, eq_comm]

/-- Explicit entries of `paperC` on `.sum` blocks. -/
theorem paperC_paperRemIdx_sum (N T R : ℕ) (s : Fin 2) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R (.sum s)) j =
      (if s.1 = 0 then (1 : ℝ) else -1) *
        (if 1 ≤ j.1 ∧ j.1 ≤ 2 * N then 1 else 0) := by
  have hwv : wvLin N T R (fun _ ↦ 1) (fun _ ↦ 1) (Pi.single j 1) =
      if 1 ≤ j.1 ∧ j.1 ≤ 2 * N then 1 else 0 := by
    simp only [wvLin, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, one_mul, coordLin_single]
    by_cases hj0 : j.1 = 0
    · have hcond : ¬ (1 ≤ j.1 ∧ j.1 ≤ 2 * N) := by omega
      rw [ite_eq_right hcond]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        simp [show k ≠ j.1 by omega, show N + k ≠ j.1 by omega]
    · by_cases hjN : j.1 ≤ N
      · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
        have hcond : 1 ≤ j.1 ∧ j.1 ≤ 2 * N := ⟨hj1, hjN.trans (by omega)⟩
        have hne : N + j.1 ≠ j.1 := by omega
        rw [ite_eq_left hcond]
        rw [Finset.sum_eq_single j.1 (fun k hk_mem hk ↦ by
          rw [Finset.mem_Icc] at hk_mem
          simp [hk, show N + k ≠ j.1 by omega])
          (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hj1, hjN⟩) h)]
        simp only [↓reduceIte, hne, add_zero]
      · by_cases hj2N : j.1 ≤ 2 * N
        · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
          have hcond : 1 ≤ j.1 ∧ j.1 ≤ 2 * N := ⟨hj1, hj2N⟩
          have hne : j.1 - N ≠ j.1 := by omega
          have heq : N + (j.1 - N) = j.1 := by omega
          rw [ite_eq_left hcond]
          rw [Finset.sum_eq_single (j.1 - N) (fun k hk_mem hk ↦ by
            rw [Finset.mem_Icc] at hk_mem
            simp [show k ≠ j.1 by omega, show N + k ≠ j.1 by omega])
            (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
          simp only [hne, ↓reduceIte, heq, zero_add]
        · have hcond : ¬ (1 ≤ j.1 ∧ j.1 ≤ 2 * N) := by omega
          rw [ite_eq_right hcond]
          exact Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            simp [show k ≠ j.1 by omega, show N + k ≠ j.1 by omega]
  rw [paperC, paperRemIdx]
  simp only [Equiv.symm_apply_apply, remCLin]
  by_cases hs : s.1 = 0 <;> simp only [hs, ↓reduceIte, hwv, one_mul, LinearMap.neg_apply,
    neg_one_mul]

/-- Explicit entries of `paperC` on `.par` block (`0`). -/
theorem paperC_paperRemIdx_par (N T R : ℕ) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R .par) j = 0 := by
  simp [paperC, paperRemIdx, remCLin]

/-- Explicit entries of `paperC` on `.c1bnd` blocks. -/
theorem paperC_paperRemIdx_c1bnd (N T R : ℕ) (i : Fin 2) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R (.c1bnd i)) j =
      if i.1 = 0 then (if 2 * N + 1 = j.1 then 1 else 0)
      else -(if 2 * N + 1 = j.1 then 1 else 0) := by
  simp only [paperC, paperRemIdx, Equiv.symm_apply_apply, remCLin]
  by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceIte, LinearMap.neg_apply, coordLin_single]

/-- Explicit entries of `paperC` on `.d1bnd` blocks. -/
theorem paperC_paperRemIdx_d1bnd (N T R : ℕ) (i : Fin 2) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R (.d1bnd i)) j =
      if i.1 = 0 then (if 2 * N + T + 1 = j.1 then 1 else 0)
      else -(if 2 * N + T + 1 = j.1 then 1 else 0) := by
  simp only [paperC, paperRemIdx, Equiv.symm_apply_apply, remCLin]
  by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceIte, LinearMap.neg_apply, coordLin_single]

/-- Explicit entries of `paperC` on `.ckbnd1` blocks. -/
theorem paperC_paperRemIdx_ckbnd1 (N T R : ℕ) (k : Fin T) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R (.ckbnd1 k)) j =
      if 2 * N + (k.1 + 1) = j.1 then 1 else 0 := by
  simp [paperC, paperRemIdx, remCLin, coordLin_single]

/-- Explicit entries of `paperC` on `.dkbnd1` blocks. -/
theorem paperC_paperRemIdx_dkbnd1 (N T R : ℕ) (k : Fin T) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R (.dkbnd1 k)) j =
      if 2 * N + T + (k.1 + 1) = j.1 then 1 else 0 := by
  simp [paperC, paperRemIdx, remCLin, coordLin_single]

/-- Explicit entries of `paperC` on `.ep1` blocks. -/
theorem paperC_paperRemIdx_ep1 (N T R : ℕ) (m : Fin R) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R (.ep1 m)) j =
      if 2 * N + 2 * T + (m.1 + 1) = j.1 then 1 else 0 := by
  simp [paperC, paperRemIdx, remCLin, coordLin_single]

/-- Explicit entries of `paperC` on `.del1` blocks. -/
theorem paperC_paperRemIdx_del1 (N T R : ℕ) (m : Fin R) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R (.del1 m)) j =
      if 2 * N + 2 * T + R + (m.1 + 1) = j.1 then 1 else 0 := by
  simp [paperC, paperRemIdx, remCLin, coordLin_single]

/-- Explicit entries of `paperC` on `.cosup` block. -/
theorem paperC_paperRemIdx_cosup (N T R : ℕ) (j : Fin (paperPrimalDim N T R)) :
    paperC N T R (paperRemIdx N T R .cosup) j =
      if 1 ≤ j.1 ∧ j.1 ≤ N then (stepLen N / 2) * lipschitzCosUpper N j.1 2
      else if N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N then (stepLen N / 2) * lipschitzCosUpper N (j.1 - N) 2
      else 0 := by
  have hwv : wvLin N T R (fun j ↦ lipschitzCosUpper N j 2)
      (fun j ↦ lipschitzCosUpper N j 2) (Pi.single j 1) =
      if 1 ≤ j.1 ∧ j.1 ≤ N then lipschitzCosUpper N j.1 2
      else if N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N then lipschitzCosUpper N (j.1 - N) 2 else 0 := by
    simp only [wvLin, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, coordLin_single]
    by_cases hj0 : j.1 = 0
    · have h1 : ¬ (1 ≤ j.1 ∧ j.1 ≤ N) := by omega
      have h2 : ¬ (N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N) := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        simp [show k ≠ j.1 by omega, show N + k ≠ j.1 by omega]
    · by_cases hjN : j.1 ≤ N
      · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
        have hcond : 1 ≤ j.1 ∧ j.1 ≤ N := ⟨hj1, hjN⟩
        have hne : N + j.1 ≠ j.1 := by omega
        rw [ite_eq_left hcond]
        rw [Finset.sum_eq_single j.1 (fun k hk_mem hk ↦ by
          rw [Finset.mem_Icc] at hk_mem
          simp [hk, show N + k ≠ j.1 by omega])
          (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hj1, hjN⟩) h)]
        simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero]
      · by_cases hj2N : j.1 ≤ 2 * N
        · have h1 : ¬ (1 ≤ j.1 ∧ j.1 ≤ N) := by omega
          have h2 : N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N := ⟨by omega, hj2N⟩
          have hne : j.1 - N ≠ j.1 := by omega
          have heq : N + (j.1 - N) = j.1 := by omega
          rw [ite_eq_right h1, ite_eq_left h2]
          rw [Finset.sum_eq_single (j.1 - N) (fun k hk_mem hk ↦ by
            rw [Finset.mem_Icc] at hk_mem
            simp [show k ≠ j.1 by omega, show N + k ≠ j.1 by omega])
            (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
          simp only [hne, ↓reduceIte, heq, mul_one, mul_zero, zero_add]
        · have h1 : ¬ (1 ≤ j.1 ∧ j.1 ≤ N) := by omega
          have h2 : ¬ (N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N) := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
          exact Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            simp [show k ≠ j.1 by omega, show N + k ≠ j.1 by omega]
  rw [paperC, paperRemIdx]
  simp only [Equiv.symm_apply_apply, remCLin, LinearMap.smul_apply, smul_eq_mul, hwv]
  split_ifs <;> ring

private lemma coscone_soc_iff {m : ℕ} {aStar b fcosLB : ℝ} :
    (0 ≤ cosS m * aStar - 1 / 4 * fcosLB + (1 / 2 + cosS m ^ 2) ∧
      (cosS m * aStar - 1 / 4 * fcosLB + (-1 / 2 + cosS m ^ 2)) ^ 2 +
        (aStar + cosS m) ^ 2 + b ^ 2 ≤
        (cosS m * aStar - 1 / 4 * fcosLB + (1 / 2 + cosS m ^ 2)) ^ 2) ↔
    fcosLB ≤ (4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) * (aStar + cosS m) -
      2 * ((aStar + cosS m) ^ 2 + b ^ 2) := by
  rw [show 4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi) = 4 * cosS m by
    rw [cosS_def]; ring]
  set r := cosS m * aStar - 1 / 4 * fcosLB + (1 / 2 + cosS m ^ 2)
  have hid : r ^ 2 - ((r - 1) ^ 2 + (aStar + cosS m) ^ 2 + b ^ 2) =
      (1 / 2 : ℝ) *
        (4 * cosS m * (aStar + cosS m) - 2 * ((aStar + cosS m) ^ 2 + b ^ 2) - fcosLB) := by
    dsimp [r]; ring
  rw [show cosS m * aStar - 1 / 4 * fcosLB + (-1 / 2 + cosS m ^ 2) = r - 1 by dsimp [r]; ring]
  refine ⟨fun h ↦ by linarith [hid, h.2],
    fun _ ↦ ⟨by nlinarith [sq_nonneg (aStar + cosS m), sq_nonneg b], by linarith [hid]⟩⟩

private lemma elim_val_eq {N T R : ℕ} (p : FullConvexPoint N T R) (e : Fin (paperPrimalDim N T R)) :
    elimCLin N T R e (fullConvexPointToVec p) + elimD N T R e =
      if e.1 = 0 then 1 - p.omega else if e.1 ≤ N then p.w e.1
      else if e.1 ≤ 2 * N then p.v (e.1 - N)
      else if e.1 ≤ 2 * N + T then 2 / Real.pi - p.c (e.1 - 2 * N)
      else if e.1 ≤ 2 * N + 2 * T then 2 / Real.pi - p.d (e.1 - (2 * N + T))
      else if e.1 ≤ 2 * N + 2 * T + R then
        paperEpBound T (e.1 - (2 * N + 2 * T)) - p.eps (e.1 - (2 * N + 2 * T))
      else paperDelBound T (e.1 - (2 * N + 2 * T + R)) - p.delta (e.1 - (2 * N + 2 * T + R)) := by
  rw [elimCLin, elimD]; have hlt := e.isLt
  by_cases h0 : e.1 = 0
  · simp [h0, coordLin_toVec_zero]; ring
  · simp only [h0, ↓reduceIte]
    by_cases h1 : e.1 ≤ N
    · simp [h0, h1, show e.1 ≤ 2 * N by omega, coordLin_toVec hlt]
    · by_cases h2 : e.1 ≤ 2 * N
      · simp [h0, h1, h2, coordLin_toVec hlt]
      · simp only [h2, ↓reduceIte, LinearMap.neg_apply, coordLin_toVec hlt]
        by_cases h3 : e.1 ≤ 2 * N + T
        · simp [h0, h1, h3, show e.1 ≤ 2 * N + 2 * T by omega]; ring
        · by_cases h4 : e.1 ≤ 2 * N + 2 * T
          · simp [h0, h1, h3, h4]; ring
          · by_cases h5 : e.1 ≤ 2 * N + 2 * T + R
            · simp [h0, h1, h3, h4, h5]; ring
            · simp [h0, h1, h3, h4, h5]; ring

private lemma paperSOCPPrimal_elim_iff {N T R : ℕ} (p : FullConvexPoint N T R) :
    (∀ e : Fin (paperPrimalDim N T R),
      0 ≤ elimCLin N T R e (fullConvexPointToVec p) + elimD N T R e) ↔
      p.omega ≤ 1 ∧ (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ 0 ≤ p.v j) ∧
        (∀ k ∈ Finset.Icc 1 T, p.c k ≤ 2 / Real.pi ∧ p.d k ≤ 2 / Real.pi) ∧
        (∀ m ∈ Finset.Icc 1 R, p.eps m ≤ paperEpBound T m ∧ p.delta m ≤ paperDelBound T m) := by
  simp_rw [elim_val_eq]; have hdim := paperPrimalDim_def N T R; constructor
  · intro he; have h0 := he ⟨0, by omega⟩; simp only [↓reduceIte] at h0
    refine ⟨by linarith, fun j hj ↦ ?_, fun k hk ↦ ?_, fun m hm ↦ ?_⟩
    · rw [Finset.mem_Icc] at hj
      have hw := he ⟨j, by omega⟩; have hv := he ⟨N + j, by omega⟩
      simp only [show j ≠ 0 by omega, ↓reduceIte, hj.2] at hw
      simp only [show N + j ≠ 0 by omega, show ¬ N + j ≤ N by omega,
        show N + j ≤ 2 * N by omega, ↓reduceIte, show N + j - N = j by omega] at hv
      exact ⟨hw, hv⟩
    · rw [Finset.mem_Icc] at hk
      have hc := he ⟨2 * N + k, by omega⟩; have hd := he ⟨2 * N + T + k, by omega⟩
      simp only [show 2 * N + k ≠ 0 by omega, show ¬ 2 * N + k ≤ N by omega,
        show ¬ 2 * N + k ≤ 2 * N by omega, show 2 * N + k ≤ 2 * N + T by omega, ↓reduceIte,
        show 2 * N + k - 2 * N = k by omega] at hc
      simp only [show 2 * N + T + k ≠ 0 by omega, show ¬ 2 * N + T + k ≤ N by omega,
        show ¬ 2 * N + T + k ≤ 2 * N by omega, show ¬ 2 * N + T + k ≤ 2 * N + T by omega,
        show 2 * N + T + k ≤ 2 * N + 2 * T by omega, ↓reduceIte,
        show 2 * N + T + k - (2 * N + T) = k by omega] at hd
      exact ⟨by linarith, by linarith⟩
    · rw [Finset.mem_Icc] at hm
      have hep := he ⟨2 * N + 2 * T + m, by omega⟩
      have hdel := he ⟨2 * N + 2 * T + R + m, by omega⟩
      simp only [show 2 * N + 2 * T + m ≠ 0 by omega, show ¬ 2 * N + 2 * T + m ≤ N by omega,
        show ¬ 2 * N + 2 * T + m ≤ 2 * N by omega, show ¬ 2 * N + 2 * T + m ≤ 2 * N + T by omega,
        show ¬ 2 * N + 2 * T + m ≤ 2 * N + 2 * T by omega,
        show 2 * N + 2 * T + m ≤ 2 * N + 2 * T + R by omega, ↓reduceIte,
        show 2 * N + 2 * T + m - (2 * N + 2 * T) = m by omega] at hep
      simp only [show 2 * N + 2 * T + R + m ≠ 0 by omega,
        show ¬ 2 * N + 2 * T + R + m ≤ N by omega, show ¬ 2 * N + 2 * T + R + m ≤ 2 * N by omega,
        show ¬ 2 * N + 2 * T + R + m ≤ 2 * N + T by omega,
        show ¬ 2 * N + 2 * T + R + m ≤ 2 * N + 2 * T by omega,
        show ¬ 2 * N + 2 * T + R + m ≤ 2 * N + 2 * T + R by omega, ↓reduceIte,
        show 2 * N + 2 * T + R + m - (2 * N + 2 * T + R) = m by omega] at hdel
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨ho, hwv, hcd, hep⟩ e
    have he' : e.1 < 2 * N + 2 * T + 2 * R + 1 := by rw [← hdim]; exact e.isLt
    split_ifs with h0 h1 h2 h3 h4 h5
    · linarith
    · exact (hwv e.1 (Finset.mem_Icc.mpr ⟨by omega, h1⟩)).1
    · exact (hwv (e.1 - N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
    · linarith [(hcd (e.1 - 2 * N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1]
    · linarith [(hcd (e.1 - (2 * N + T)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]
    · linarith [(hep (e.1 - (2 * N + 2 * T)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1]
    · linarith [(hep (e.1 - (2 * N + 2 * T + R)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]

private lemma sum_remPar_eq {N T R : ℕ} (p : FullConvexPoint N T R) :
    (∑ r : Fin (2 * T),
        (remALin N T R .par r.1 (fullConvexPointToVec p) + remB N T R .par r.1) ^ 2) =
      ∑ k ∈ Finset.Icc 1 T, ((p.c k) ^ 2 + (p.d k) ^ 2) := by
  rw [sum_fin_congr (by ring : 2 * T = T + T)
      (fun r ↦ (remALin N T R .par r (fullConvexPointToVec p) + remB N T R .par r) ^ 2),
    Fin.sum_univ_add]
  have h1 : (∑ k : Fin T, (remALin N T R .par (Fin.castAdd T k).1 (fullConvexPointToVec p) +
      remB N T R .par (Fin.castAdd T k).1) ^ 2) = ∑ k ∈ Finset.Icc 1 T, (p.c k) ^ 2 := by
    rw [sum_Icc_one_eq_sum_fin]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [remALin, remB, k.isLt, coordLin_toVec_c p (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)]
  have h2 : (∑ k : Fin T, (remALin N T R .par (Fin.natAdd T k).1 (fullConvexPointToVec p) +
      remB N T R .par (Fin.natAdd T k).1) ^ 2) = ∑ k ∈ Finset.Icc 1 T, (p.d k) ^ 2 := by
    rw [sum_Icc_one_eq_sum_fin]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_natAdd, remALin, remB, show ¬ T + k.1 < T by omega, ↓reduceIte, add_zero,
      show T + k.1 - T + 1 = k.1 + 1 by omega]
    rw [coordLin_toVec_d p (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)]
  rw [h1, h2, Finset.sum_add_distrib]

private lemma rem_mean_iff {N T R : ℕ} (hN : 0 < N) (h₁ : ℝ) (p : FullConvexPoint N T R) :
    (0 ≤ stepLen N * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) * p.w j + -((j : ℝ) - 1) * p.v j) +
        -h₁ * (N : ℝ) / 2) ↔
      h₁ ≤ (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) := by
  have hL := stepLen_pos hN; have hNL := mul_stepLen_eq_two hN
  set S := ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j)
  rw [show ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) * p.w j + -((j : ℝ) - 1) * p.v j) = S from
    Finset.sum_congr rfl fun _ _ ↦ by ring, ← mul_nonneg_iff_of_pos_left hL]
  have hid : stepLen N * (stepLen N * S + -h₁ * (N : ℝ) / 2) = (stepLen N) ^ 2 * S - h₁ := by
    calc _ = (stepLen N) ^ 2 * S - h₁ * ((N : ℝ) * stepLen N / 2) := by ring
      _ = _ := by rw [hNL]; ring
  rw [hid, sub_nonneg]

private lemma rem_mome_iff {N T R : ℕ} (hN : 0 < N) (h₂ : ℝ) (p : FullConvexPoint N T R) :
    (0 ≤ -(stepLen N ^ 2) * ∑ j ∈ Finset.Icc 1 N, (((j : ℝ) - 1) ^ 2 * p.w j +
          ((j : ℝ) - 1) ^ 2 * p.v j) + (2 / 3 + h₂ ^ 2 / 2) * ((N : ℝ) / 2)) ↔
      (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
        2 / 3 + h₂ ^ 2 / 2 := by
  have hL := stepLen_pos hN; have hNL := mul_stepLen_eq_two hN
  set S := ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j)
  rw [show ∑ j ∈ Finset.Icc 1 N, (((j : ℝ) - 1) ^ 2 * p.w j + ((j : ℝ) - 1) ^ 2 * p.v j) = S from
    Finset.sum_congr rfl fun _ _ ↦ by ring, ← mul_nonneg_iff_of_pos_left hL]
  have hid : stepLen N * (-(stepLen N ^ 2) * S + (2 / 3 + h₂ ^ 2 / 2) * ((N : ℝ) / 2)) =
      (2 / 3 + h₂ ^ 2 / 2) - (stepLen N) ^ 3 * S := by
    calc _ = (2 / 3 + h₂ ^ 2 / 2) * ((N : ℝ) * stepLen N / 2) - (stepLen N) ^ 3 * S := by ring
      _ = _ := by rw [hNL]; ring
  rw [hid, sub_nonneg]

private lemma rem_sum_iff {N T R : ℕ} (hN : 0 < N) (p : FullConvexPoint N T R) :
    (0 ≤ ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) + -(N : ℝ) / 2 ∧
        0 ≤ -(∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j)) + (N : ℝ) / 2) ↔
      stepLen N * ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) = 1 := by
  have hL := stepLen_pos hN; have hNL := mul_stepLen_eq_two hN
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hmass ↦ ?_⟩
  · have hS : ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) = (N : ℝ) / 2 := by linarith
    rw [hS, ← mul_div_assoc, mul_comm (stepLen N), hNL]; norm_num
  · have hS : ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) = (N : ℝ) / 2 :=
      mul_left_cancel₀ hL.ne' (by rw [hmass, ← mul_div_assoc, mul_comm (stepLen N), hNL]; norm_num)
    exact ⟨by linarith, by linarith⟩

private lemma socp_dim0_iff {d : ℕ} (hd : d = 0) (v : Fin d → ℝ) (c : ℝ) :
    (0 ≤ c ∧ ∑ r : Fin d, (v r) ^ 2 ≤ c ^ 2) ↔ 0 ≤ c := by subst hd; simp [sq_nonneg]

private lemma rem_coscone_eval {N T R : ℕ} (hRT : R ≤ T) (p : FullConvexPoint N T R)
    (m : Fin (2 * R)) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) :
    (0 ≤ remCLin N T R (.coscone m) (fullConvexPointToVec p) +
        remD N T R h₁ h₂ p₁ p₂ q₁ q₂ (.coscone m) ∧
      ∑ r : Fin (remBlockDim N T R (.coscone m)),
        (remALin N T R (.coscone m) r.1 (fullConvexPointToVec p) +
          remB N T R (.coscone m) r.1) ^ 2 ≤
        (remCLin N T R (.coscone m) (fullConvexPointToVec p) +
          remD N T R h₁ h₂ p₁ p₂ q₁ q₂ (.coscone m)) ^ 2) ↔
    (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j (m.1 + 1) * (p.w j + p.v j) ≤
      (4 * Real.sin (((m.1 + 1 : ℕ) : ℝ) * Real.pi / 2) / (((m.1 + 1 : ℕ) : ℝ) * Real.pi)) *
        fullConvexA T p (m.1 + 1) -
        2 * ((fullConvexA T p (m.1 + 1)) ^ 2 + (fullConvexB T p (m.1 + 1)) ^ 2) := by
  have hm : m.1 + 1 ∈ Finset.Icc 1 (2 * R) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  change (0 ≤ _ ∧ ∑ r : Fin 3, _ ≤ _) ↔ _
  rw [Fin.sum_univ_three]
  simp only [remALin, remB, remCLin, remD, fcosLBLin, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, wvLin_toVec, aStarLin_toVec hRT p hm,
    bLin_toVec hRT p hm, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  rw [show ∑ j ∈ Finset.Icc 1 N, (lipschitzCosLower N j (m.1 + 1) * p.w j +
    lipschitzCosLower N j (m.1 + 1) * p.v j) = ∑ j ∈ Finset.Icc 1 N,
    lipschitzCosLower N j (m.1 + 1) * (p.w j + p.v j) from Finset.sum_congr rfl fun _ _ ↦ by ring]
  have ha := fullConvexA_eq_fullConvexAStar_add p (Finset.mem_Icc.mp hm).1
  rw [show Real.sin (Real.pi * ((m.1 + 1 : ℕ) : ℝ) / 2) / (((m.1 + 1 : ℕ) : ℝ) * Real.pi) =
    cosS (m.1 + 1) by rw [cosS_def]; ring_nf] at ha
  rw [ha]; exact coscone_soc_iff

/-- Exact equivalence between repaired Section 5 feasibility `IsFullConvexFeasible` on `p` and
Appendix I SOCP primal feasibility `IsGeneralSOCPPrimalFeasible` on `fullConvexPointToVec p`,
under `0 < N`, `1 ≤ R`, and `R ≤ T`. -/
theorem isFullConvexFeasible_iff_paperSOCPPrimalFeasible {N T R : ℕ} (hN : 0 < N)
    (hR : 1 ≤ R) (hRT : R ≤ T) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) (p : FullConvexPoint N T R) :
    IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p ↔
      IsGeneralSOCPPrimalFeasible (paperBlockDim N T R) (paperA N T R) (paperB N T R)
        (paperC N T R) (paperD N T R h₁ h₂ p₁ p₂ q₁ q₂) (fullConvexPointToVec p) := by
  have hT1 : 1 ≤ T := hR.trans hRT
  rw [isGeneralSOCPPrimalFeasible_def, ← (paperBlockEquiv N T R).forall_congr_right]
  simp_rw [Sum.forall, mem_secondOrderCone_socpPair_iff_sq]
  have helim_rew : (∀ e : Fin (paperPrimalDim N T R),
      0 ≤ paperC N T R (paperBlockEquiv N T R (.inl e)) ⬝ᵥ fullConvexPointToVec p +
          paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperBlockEquiv N T R (.inl e)) ∧
        ∑ r : Fin (paperBlockDim N T R (paperBlockEquiv N T R (.inl e))),
          (paperA N T R (paperBlockEquiv N T R (.inl e)) r ⬝ᵥ fullConvexPointToVec p +
            paperB N T R (paperBlockEquiv N T R (.inl e)) r) ^ 2 ≤
          (paperC N T R (paperBlockEquiv N T R (.inl e)) ⬝ᵥ fullConvexPointToVec p +
            paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperBlockEquiv N T R (.inl e))) ^ 2) ↔
      p.omega ≤ 1 ∧ (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ 0 ≤ p.v j) ∧
        (∀ k ∈ Finset.Icc 1 T, p.c k ≤ 2 / Real.pi ∧ p.d k ≤ 2 / Real.pi) ∧
        (∀ m ∈ Finset.Icc 1 R, p.eps m ≤ paperEpBound T m ∧ p.delta m ≤ paperDelBound T m) := by
    rw [← paperSOCPPrimal_elim_iff p]; refine forall_congr' fun e ↦ ?_
    have hsum0 : (∑ r : Fin (paperBlockDim N T R (paperBlockEquiv N T R (.inl e))),
        (paperA N T R (paperBlockEquiv N T R (.inl e)) r ⬝ᵥ fullConvexPointToVec p +
          paperB N T R (paperBlockEquiv N T R (.inl e)) r) ^ 2) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ absurd (lt_of_lt_of_eq r.isLt
        (by simp [paperBlockDim])) (Nat.not_lt_zero _)
    rw [hsum0, ← paperElimIdx_eq, paperC_elim_dot,
      show paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperElimIdx N T R e) =
        elimD N T R e from by simp [paperD, paperElimIdx_eq]]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, sq_nonneg _⟩⟩
  have hrem_rew (b : PaperRemBlock N T R) :
      (0 ≤ paperC N T R (paperBlockEquiv N T R (.inr b)) ⬝ᵥ fullConvexPointToVec p +
          paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperBlockEquiv N T R (.inr b)) ∧
        ∑ r : Fin (paperBlockDim N T R (paperBlockEquiv N T R (.inr b))),
          (paperA N T R (paperBlockEquiv N T R (.inr b)) r ⬝ᵥ fullConvexPointToVec p +
            paperB N T R (paperBlockEquiv N T R (.inr b)) r) ^ 2 ≤
          (paperC N T R (paperBlockEquiv N T R (.inr b)) ⬝ᵥ fullConvexPointToVec p +
            paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperBlockEquiv N T R (.inr b))) ^ 2) ↔
      (0 ≤ remCLin N T R b (fullConvexPointToVec p) + remD N T R h₁ h₂ p₁ p₂ q₁ q₂ b ∧
        ∑ r : Fin (remBlockDim N T R b),
          (remALin N T R b r.1 (fullConvexPointToVec p) + remB N T R b r.1) ^ 2 ≤
          (remCLin N T R b (fullConvexPointToVec p) + remD N T R h₁ h₂ p₁ p₂ q₁ q₂ b) ^ 2) := by
    change (0 ≤ paperC N T R (paperRemIdx N T R b) ⬝ᵥ fullConvexPointToVec p +
          paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperRemIdx N T R b) ∧
        ∑ r : Fin (paperBlockDim N T R (paperRemIdx N T R b)),
          (paperA N T R (paperRemIdx N T R b) r ⬝ᵥ fullConvexPointToVec p +
            paperB N T R (paperRemIdx N T R b) r) ^ 2 ≤
          (paperC N T R (paperRemIdx N T R b) ⬝ᵥ fullConvexPointToVec p +
            paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperRemIdx N T R b)) ^ 2) ↔ _
    have hC : paperC N T R (paperRemIdx N T R b) ⬝ᵥ fullConvexPointToVec p =
        remCLin N T R b (fullConvexPointToVec p) := paperC_rem_dot b (fullConvexPointToVec p)
    have hD : paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperRemIdx N T R b) =
        remD N T R h₁ h₂ p₁ p₂ q₁ q₂ b := by simp [paperD, paperRemIdx]
    have hsum : (∑ r : Fin (paperBlockDim N T R (paperRemIdx N T R b)),
        (paperA N T R (paperRemIdx N T R b) r ⬝ᵥ fullConvexPointToVec p +
          paperB N T R (paperRemIdx N T R b) r) ^ 2) =
        ∑ r : Fin (remBlockDim N T R b),
          (remALin N T R b r.1 (fullConvexPointToVec p) + remB N T R b r.1) ^ 2 := by
      refine Fintype.sum_equiv (finCongr (paperBlockDim_rem N T R b)) _ _ fun r ↦ ?_
      rw [paperA_rem_dot]
      simp [paperB, paperRemIdx]; rfl
    rw [hC, hD, hsum]
  have hsinL_eq (m : Fin (2 * R)) :
      (remCLin N T R (.sinLower m)) (fullConvexPointToVec p) +
          remD N T R h₁ h₂ p₁ p₂ q₁ q₂ (.sinLower m) =
        -(4 / (((m.1 + 1 : ℕ) : ℝ) * Real.pi)) * Real.sin (((m.1 + 1 : ℕ) : ℝ) * Real.pi / 2) *
          fullConvexB T p (m.1 + 1) - (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
            (lipschitzSinLower N j (m.1 + 1) * p.w j -
              lipschitzSinUpper N j (m.1 + 1) * p.v j) := by
    have hm : m.1 + 1 ∈ Finset.Icc 1 (2 * R) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [remCLin, remD, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      wvLin_toVec, bLin_toVec hRT p hm, cosS_def, add_zero]
    rw [show ∑ j ∈ Finset.Icc 1 N, (lipschitzSinLower N j (m.1 + 1) * p.w j +
        -lipschitzSinUpper N j (m.1 + 1) * p.v j) = ∑ j ∈ Finset.Icc 1 N,
        (lipschitzSinLower N j (m.1 + 1) * p.w j - lipschitzSinUpper N j (m.1 + 1) * p.v j)
      from Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hsinU_eq (m : Fin (2 * R)) :
      (remCLin N T R (.sinUpper m)) (fullConvexPointToVec p) +
          remD N T R h₁ h₂ p₁ p₂ q₁ q₂ (.sinUpper m) =
        (4 / (((m.1 + 1 : ℕ) : ℝ) * Real.pi)) * Real.sin (((m.1 + 1 : ℕ) : ℝ) * Real.pi / 2) *
          fullConvexB T p (m.1 + 1) + (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
            (lipschitzSinUpper N j (m.1 + 1) * p.w j -
              lipschitzSinLower N j (m.1 + 1) * p.v j) := by
    have hm : m.1 + 1 ∈ Finset.Icc 1 (2 * R) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [remCLin, remD, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      wvLin_toVec, bLin_toVec hRT p hm, cosS_def, add_zero]
    rw [show ∑ j ∈ Finset.Icc 1 N, (lipschitzSinUpper N j (m.1 + 1) * p.w j +
        -lipschitzSinLower N j (m.1 + 1) * p.v j) = ∑ j ∈ Finset.Icc 1 N,
        (lipschitzSinUpper N j (m.1 + 1) * p.w j - lipschitzSinLower N j (m.1 + 1) * p.v j)
      from Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hcosup_eq : (remCLin N T R .cosup) (fullConvexPointToVec p) +
        remD N T R h₁ h₂ p₁ p₂ q₁ q₂ .cosup =
      (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosUpper N j 2 * (p.w j + p.v j) +
        (1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2)) := by
    simp only [remCLin, remD, LinearMap.smul_apply, smul_eq_mul, wvLin_toVec]
    rw [show ∑ j ∈ Finset.Icc 1 N, (lipschitzCosUpper N j 2 * p.w j +
        lipschitzCosUpper N j 2 * p.v j) = ∑ j ∈ Finset.Icc 1 N,
        lipschitzCosUpper N j 2 * (p.w j + p.v j) from Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [helim_rew, isFullConvexFeasible_iff]; simp_rw [hrem_rew]
  constructor
  · rintro ⟨hwv, ho, hmass, hmean, hmome, hcos, hsinL, hsinU, hep, hdel, hcd, hpar, h1, hcosup⟩
    refine ⟨⟨ho, fun j hj ↦ ⟨(hwv j hj).1, (hwv j hj).2.2.1⟩,
        fun k hk ↦ ⟨(abs_le.mp (hcd k hk).1).2, (abs_le.mp (hcd k hk).2).2⟩,
        fun m hm ↦ ⟨(abs_le.mp (hep m hm)).2, (abs_le.mp (hdel m hm)).2⟩⟩, fun b ↦ ?_⟩
    cases b with
    | coscone m =>
      exact (rem_coscone_eval hRT p m h₁ h₂ p₁ p₂ q₁ q₂).mpr
        (hcos (m.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩))
    | par =>
      rw [show remBlockDim N T R (.par : PaperRemBlock N T R) = 2 * T from rfl, sum_remPar_eq]
      simp only [remCLin, remD, LinearMap.zero_apply, zero_add,
        show ((1 / Real.sqrt 2 : ℝ) ^ 2) = 1 / 2 by norm_num]; exact ⟨by positivity, hpar⟩
    | wbnd1 j =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.wbnd1 j) = 0)]
      simp only [remCLin, remD, LinearMap.sub_apply, coordLin_toVec_zero,
        coordLin_toVec_w p (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩), add_zero]
      linarith [(hwv (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)).2.1]
    | vbnd1 j =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.vbnd1 j) = 0)]
      simp only [remCLin, remD, LinearMap.sub_apply, coordLin_toVec_zero,
        coordLin_toVec_v p (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩), add_zero]
      linarith [(hwv (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)).2.2.2]
    | sum i =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.sum i) = 0)]
      fin_cases i
      · simp only [remCLin, remD, ↓reduceIte, wvLin_toVec, one_mul]
        exact ((rem_sum_iff hN p).mpr hmass).1
      · simp only [remCLin, remD, one_ne_zero, ↓reduceIte,
          LinearMap.neg_apply, wvLin_toVec, one_mul]
        exact ((rem_sum_iff hN p).mpr hmass).2
    | mean =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R .mean = 0)]
      simp only [remCLin, remD, LinearMap.smul_apply, smul_eq_mul, wvLin_toVec]
      exact (rem_mean_iff hN h₁ p).mpr hmean
    | mome =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R .mome = 0)]
      simp only [remCLin, remD, LinearMap.smul_apply, smul_eq_mul, wvLin_toVec]
      exact (rem_mome_iff hN h₂ p).mpr hmome
    | sinLower m =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.sinLower m) = 0), hsinL_eq m]
      linarith [hsinL (m.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩)]
    | sinUpper m =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.sinUpper m) = 0), hsinU_eq m]
      linarith [hsinU (m.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩)]
    | ckbnd1 k =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.ckbnd1 k) = 0)]
      simp only [remCLin, remD, coordLin_toVec_c p (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)]
      linarith [(abs_le.mp (hcd (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)).1).1]
    | dkbnd1 k =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.dkbnd1 k) = 0)]
      simp only [remCLin, remD, coordLin_toVec_d p (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)]
      linarith [(abs_le.mp (hcd (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)).2).1]
    | c1bnd i =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.c1bnd i) = 0)]
      fin_cases i
      · simp only [remCLin, remD, ↓reduceIte,
          coordLin_toVec_c p (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)]
        linarith [h1.1]
      · simp only [remCLin, remD, one_ne_zero, ↓reduceIte,
          LinearMap.neg_apply, coordLin_toVec_c p (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)]
        linarith [h1.2.1]
    | d1bnd i =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.d1bnd i) = 0)]
      fin_cases i
      · simp only [remCLin, remD, ↓reduceIte,
          coordLin_toVec_d p (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)]
        linarith [h1.2.2.1]
      · simp only [remCLin, remD, one_ne_zero, ↓reduceIte,
          LinearMap.neg_apply, coordLin_toVec_d p (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)]
        linarith [h1.2.2.2]
    | ep1 m =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.ep1 m) = 0)]
      simp only [remCLin, remD, coordLin_toVec_eps p (Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩)]
      linarith [show -paperEpBound T (m.1 + 1) ≤ p.eps (m.1 + 1) by
        rw [paperEpBound_def]
        exact (abs_le.mp (hep (m.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩))).1]
    | del1 m =>
      rw [socp_dim0_iff (rfl : remBlockDim N T R (.del1 m) = 0)]
      simp only [remCLin, remD, coordLin_toVec_delta p (Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩)]
      linarith [show -paperDelBound T (m.1 + 1) ≤ p.delta (m.1 + 1) by
        rw [paperDelBound_def]
        exact (abs_le.mp (hdel (m.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩))).1]
    | cosup => rw [socp_dim0_iff (rfl : remBlockDim N T R .cosup = 0), hcosup_eq]; linarith
  · rintro ⟨⟨ho, hwv0, hcdU, hepU⟩, hb⟩
    have hs0 := (hb (.sum 0)).1; have hs1 := (hb (.sum 1)).1
    simp only [remCLin, remD, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      LinearMap.neg_apply, wvLin_toVec, one_mul] at hs0 hs1
    have hmean := (hb .mean).1
    simp only [remCLin, remD, LinearMap.smul_apply, smul_eq_mul, wvLin_toVec] at hmean
    have hmome := (hb .mome).1
    simp only [remCLin, remD, LinearMap.smul_apply, smul_eq_mul, wvLin_toVec] at hmome
    have hpar := (hb .par).2; change ∑ r : Fin (2 * T), _ ≤ _ at hpar
    rw [sum_remPar_eq] at hpar
    simp only [remCLin, remD, LinearMap.zero_apply, zero_add,
      show ((1 / Real.sqrt 2 : ℝ) ^ 2) = 1 / 2 by norm_num] at hpar
    have hc10 := (hb (.c1bnd 0)).1; have hc11 := (hb (.c1bnd 1)).1
    have hd10 := (hb (.d1bnd 0)).1; have hd11 := (hb (.d1bnd 1)).1
    simp only [remCLin, remD, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      LinearMap.neg_apply, coordLin_toVec_c p (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩),
      coordLin_toVec_d p (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)] at hc10 hc11 hd10 hd11
    have hcosup := (hb .cosup).1; rw [hcosup_eq] at hcosup
    refine ⟨fun j hj ↦ ?_, ho, (rem_sum_iff hN p).mp ⟨hs0, hs1⟩, (rem_mean_iff hN h₁ p).mp hmean,
      (rem_mome_iff hN h₂ p).mp hmome, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_,
      fun m hm ↦ ?_, fun k hk ↦ ?_, hpar, ⟨by linarith, by linarith, by linarith, by linarith⟩,
      by linarith⟩
    · rw [Finset.mem_Icc] at hj
      have hw := (hb (.wbnd1 ⟨j - 1, by omega⟩)).1; have hv := (hb (.vbnd1 ⟨j - 1, by omega⟩)).1
      simp only [remCLin, remD, LinearMap.sub_apply, coordLin_toVec_zero, Nat.sub_add_cancel hj.1,
        coordLin_toVec_w p (Finset.mem_Icc.mpr hj),
        coordLin_toVec_v p (Finset.mem_Icc.mpr hj), add_zero] at hw hv
      exact ⟨(hwv0 j (Finset.mem_Icc.mpr hj)).1, by linarith,
        (hwv0 j (Finset.mem_Icc.mpr hj)).2, by linarith⟩
    · rw [Finset.mem_Icc] at hm
      simpa [Nat.sub_add_cancel hm.1] using
        (rem_coscone_eval hRT p ⟨m - 1, by omega⟩ h₁ h₂ p₁ p₂ q₁ q₂).mp
          (hb (.coscone ⟨m - 1, by omega⟩))
    · rw [Finset.mem_Icc] at hm
      have hs := (hb (.sinLower ⟨m - 1, by omega⟩)).1
      rw [hsinL_eq ⟨m - 1, by omega⟩] at hs; simp only [Nat.sub_add_cancel hm.1] at hs; linarith
    · rw [Finset.mem_Icc] at hm
      have hs := (hb (.sinUpper ⟨m - 1, by omega⟩)).1
      rw [hsinU_eq ⟨m - 1, by omega⟩] at hs; simp only [Nat.sub_add_cancel hm.1] at hs; linarith
    · rw [Finset.mem_Icc] at hm
      have he := (hb (.ep1 ⟨m - 1, by omega⟩)).1
      simp only [remCLin, remD, Nat.sub_add_cancel hm.1,
        coordLin_toVec_eps p (Finset.mem_Icc.mpr hm)] at he
      exact abs_le.mpr ⟨by rw [← paperEpBound_def]; linarith, (hepU m (Finset.mem_Icc.mpr hm)).1⟩
    · rw [Finset.mem_Icc] at hm
      have hd := (hb (.del1 ⟨m - 1, by omega⟩)).1
      simp only [remCLin, remD, Nat.sub_add_cancel hm.1,
        coordLin_toVec_delta p (Finset.mem_Icc.mpr hm)] at hd
      exact abs_le.mpr ⟨by rw [← paperDelBound_def]; linarith, (hepU m (Finset.mem_Icc.mpr hm)).2⟩
    · rw [Finset.mem_Icc] at hk
      have hc := (hb (.ckbnd1 ⟨k - 1, by omega⟩)).1; have hd := (hb (.dkbnd1 ⟨k - 1, by omega⟩)).1
      simp only [remCLin, remD, Nat.sub_add_cancel hk.1, coordLin_toVec_c p (Finset.mem_Icc.mpr hk),
        coordLin_toVec_d p (Finset.mem_Icc.mpr hk)] at hc hd
      exact ⟨abs_le.mpr ⟨by linarith, (hcdU k (Finset.mem_Icc.mpr hk)).1⟩,
        abs_le.mpr ⟨by linarith, (hcdU k (Finset.mem_Icc.mpr hk)).2⟩⟩

/-- Counterexample at `N = 4, T = 1, R = 1` on a genuine box-, unit-mass-, moment-, and
Parseval-feasible point showing literal Table 5 `coscone` is strictly weaker at `m = 2` than
`\eqref{fullcos}` (`fcosLB2 = √2 / 5 - π / 8 ∈ (-1/8, -1/16)`). -/
theorem not_literal_table5_coscone :
    let p : FullConvexPoint 4 1 1 :=
      { omega := 1,
        w := fun j ↦ if j = 1 then 9 / 10 else if j = 2 then 1 / 10 else 0,
        v := fun j ↦ if j = 1 then 9 / 10 else if j = 2 then 1 / 10 else 0,
        c := fun k ↦ if k = 1 then 1 / 2 else 0,
        d := 0, eps := 0, delta := 0 }
    let fcosLB2 : ℝ :=
      (stepLen 4 / 2) * ∑ j ∈ Finset.Icc 1 4, lipschitzCosLower 4 j 2 * (p.w j + p.v j)
    let lhs2 : ℝ := cosS 2 * fullConvexAStar 1 p 2 - fcosLB2 / 2
    (∀ j ∈ Finset.Icc 1 4, 0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega) ∧
      p.omega ≤ 1 ∧
      stepLen 4 * ∑ j ∈ Finset.Icc 1 4, (p.w j + p.v j) = 1 ∧
      0 ≤ stepLen 4 ^ 2 *
        ∑ j ∈ Finset.Icc (1 : ℕ) 4, ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) ∧
      stepLen 4 ^ 3 * ∑ j ∈ Finset.Icc (1 : ℕ) 4, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
        2 / 3 + (0 : ℝ) ^ 2 / 2 ∧
      (∀ k ∈ Finset.Icc 1 1, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi) ∧
      ∑ k ∈ Finset.Icc 1 1, (p.c k ^ 2 + p.d k ^ 2) ≤ 1 / 2 ∧
      (0 ≤ p.c 1 ∧ p.c 1 ≤ 1 / 2 ∧ 0 ≤ p.d 1 ∧ p.d 1 ≤ 0) ∧
      socpPair (lhs2 + (1 / 2 + 2 * cosS 2 ^ 2))
          ![lhs2 + (-1 / 2 + 2 * cosS 2 ^ 2), fullConvexAStar 1 p 2 + cosS 2, fullConvexB 1 p 2] ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) ∧
      ¬ (fcosLB2 ≤ (4 * Real.sin ((2 : ℝ) * Real.pi / 2) / ((2 : ℝ) * Real.pi)) *
          fullConvexA 1 p 2 - 2 * ((fullConvexA 1 p 2) ^ 2 + (fullConvexB 1 p 2) ^ 2)) := by
  intro p fcosLB2 lhs2
  have hsum4 : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.Icc (1 : ℕ) 4, g j = g 1 + g 2 + g 3 + g 4 := by
    intro g
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  have hL4 : stepLen 4 = 1 / 2 := by rw [stepLen_apply]; norm_num
  have hS2 : cosS 2 = 0 := by
    rw [cosS_def, show ((2 : ℕ) : ℝ) * Real.pi / 2 = Real.pi by push_cast; ring,
      Real.sin_pi, zero_div]
  have ha2star : fullConvexAStar 1 p 2 = 1 / 4 := by
    simp [fullConvexAStar_apply, p]; norm_num
  have ha2 : fullConvexA 1 p 2 = 1 / 4 := by
    simp [fullConvexA_apply, p]; norm_num
  have hb2 : fullConvexB 1 p 2 = 0 := by simp [fullConvexB_apply, p]
  have hbox : ∀ j ∈ Finset.Icc 1 4,
      0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega := by
    intro j _; dsimp [p]; split_ifs <;> norm_num
  have hmass : stepLen 4 * ∑ j ∈ Finset.Icc 1 4, (p.w j + p.v j) = 1 := by
    rw [hL4, hsum4]; norm_num [p]
  have hm1 : 0 ≤ stepLen 4 ^ 2 *
      ∑ j ∈ Finset.Icc (1 : ℕ) 4, ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) := by
    rw [hL4, hsum4]; norm_num [p]
  have hm2 : stepLen 4 ^ 3 * ∑ j ∈ Finset.Icc (1 : ℕ) 4, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
      2 / 3 + (0 : ℝ) ^ 2 / 2 := by
    rw [hL4, hsum4]; norm_num [p]
  have hcd : ∀ k ∈ Finset.Icc 1 1, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi := by
    intro k hk
    rw [Finset.Icc_self, Finset.mem_singleton] at hk; subst hk
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    refine ⟨?_, by simp only [p, Pi.zero_apply, abs_zero]; positivity⟩
    simp only [p, ↓reduceIte, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [le_div_iff₀ Real.pi_pos]; linarith
  have hpar : ∑ k ∈ Finset.Icc 1 1, (p.c k ^ 2 + p.d k ^ 2) ≤ 1 / 2 := by
    rw [Finset.Icc_self, Finset.sum_singleton]; norm_num [p]
  have hcos1 : lipschitzCosLower 4 1 2 = Real.sqrt 2 / 2 - Real.pi / 4 := by
    rw [lipschitzCosLower_apply, hL4]; push_cast
    rw [show Real.pi * 2 * (1 / 2) * (1 - 1 / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    ring
  have hcos2 : lipschitzCosLower 4 2 2 = -(Real.sqrt 2 / 2) - Real.pi / 4 := by
    rw [lipschitzCosLower_apply, hL4]; push_cast
    rw [show Real.pi * 2 * (1 / 2) * (2 - 1 / 2) / 2 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  have hfcos : fcosLB2 = Real.sqrt 2 / 5 - Real.pi / 8 := by
    dsimp [fcosLB2]
    rw [hL4, hsum4]
    simp only [p, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff, add_zero, mul_zero]
    rw [hcos1, hcos2]; ring
  have hsqrt_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqrt_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  refine ⟨hbox, by norm_num [p], hmass, hm1, hm2, hcd, hpar, by norm_num [p], ?_, ?_⟩
  · rw [mem_secondOrderCone_socpPair_iff_sq]
    refine ⟨by dsimp [lhs2]; rw [hS2, hfcos]; linarith, ?_⟩
    rw [Fin.sum_univ_three]; dsimp [lhs2]; rw [hS2, ha2star, hb2, hfcos]
    nlinarith
  · rw [hfcos, ha2, hb2, show (2 : ℝ) * Real.pi / 2 = Real.pi by ring, Real.sin_pi]
    norm_num; linarith

/-- Counterexample at `N = 8, T = 1, R = 1` on a genuine box-, unit-mass-, moment-, and
Parseval-feasible point (`p₂ = 1 / 2, q₁ = q₂ = 0`) showing literal Table 5
`d_cosup = (N / 2) * (p_2^2 + max q_1^2 q_2^2)` fails to imply `\eqref{fullA1}`. -/
theorem not_literal_table5_d_cosup :
    let p : FullConvexPoint 8 1 1 :=
      { omega := 1,
        w := fun j ↦ if j = 4 ∨ j = 5 then 1 else 0,
        v := fun j ↦ if j = 4 ∨ j = 5 then 1 else 0,
        c := 0, d := 0, eps := 0, delta := 0 }
    let fcosUB2 : ℝ :=
      (stepLen 8 / 2) * ∑ j ∈ Finset.Icc 1 8, lipschitzCosUpper 8 j 2 * (p.w j + p.v j)
    (∀ j ∈ Finset.Icc 1 8, 0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega) ∧
      p.omega ≤ 1 ∧
      stepLen 8 * ∑ j ∈ Finset.Icc 1 8, (p.w j + p.v j) = 1 ∧
      0 ≤ stepLen 8 ^ 2 *
        ∑ j ∈ Finset.Icc (1 : ℕ) 8, ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) ∧
      stepLen 8 ^ 3 * ∑ j ∈ Finset.Icc (1 : ℕ) 8, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
        2 / 3 + (1 : ℝ) ^ 2 / 2 ∧
      (∀ k ∈ Finset.Icc 1 1, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi) ∧
      ∑ k ∈ Finset.Icc 1 1, (p.c k ^ 2 + p.d k ^ 2) ≤ 1 / 2 ∧
      (0 ≤ p.c 1 ∧ p.c 1 ≤ 1 / 2 ∧ 0 ≤ p.d 1 ∧ p.d 1 ≤ 0) ∧
      0 ≤ fcosUB2 + ((8 : ℝ) / 2) * ((1 / 2 : ℝ) ^ 2 + max ((0 : ℝ) ^ 2) ((0 : ℝ) ^ 2)) ∧
      ¬ (-(1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 + max ((0 : ℝ) ^ 2) ((0 : ℝ) ^ 2)) ≤ fcosUB2) := by
  intro p fcosUB2
  have hsum8 : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.Icc (1 : ℕ) 8, g j =
      g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
    intro g
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 8),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 7),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 6),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 5),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  have hL8 : stepLen 8 = 1 / 4 := by rw [stepLen_apply]; norm_num
  have hbox : ∀ j ∈ Finset.Icc 1 8,
      0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega := by
    intro j _; dsimp [p]; split_ifs <;> norm_num
  have hmass : stepLen 8 * ∑ j ∈ Finset.Icc 1 8, (p.w j + p.v j) = 1 := by
    rw [hL8, hsum8]; norm_num [p]
  have hm1 : 0 ≤ stepLen 8 ^ 2 *
      ∑ j ∈ Finset.Icc (1 : ℕ) 8, ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) := by
    rw [hL8, hsum8]; norm_num [p]
  have hm2 : stepLen 8 ^ 3 * ∑ j ∈ Finset.Icc (1 : ℕ) 8, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
      2 / 3 + (1 : ℝ) ^ 2 / 2 := by
    rw [hL8, hsum8]; norm_num [p]
  have hcd : ∀ k ∈ Finset.Icc 1 1, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi := by
    intro k _; simp only [p, Pi.zero_apply, abs_zero]; exact ⟨by positivity, by positivity⟩
  have hpar : ∑ k ∈ Finset.Icc 1 1, (p.c k ^ 2 + p.d k ^ 2) ≤ 1 / 2 := by
    rw [Finset.Icc_self, Finset.sum_singleton]; norm_num [p]
  have hcos4 : lipschitzCosUpper 8 4 2 = -Real.cos (Real.pi / 8) + Real.pi / 8 := by
    rw [lipschitzCosUpper_apply, hL8]; push_cast
    rw [show Real.pi * 2 * (1 / 4) * (4 - 1 / 2) / 2 = Real.pi - Real.pi / 8 by ring,
      Real.cos_pi_sub]
    ring
  have hcos5 : lipschitzCosUpper 8 5 2 = -Real.cos (Real.pi / 8) + Real.pi / 8 := by
    rw [lipschitzCosUpper_apply, hL8]; push_cast
    rw [show Real.pi * 2 * (1 / 4) * (5 - 1 / 2) / 2 = 2 * Real.pi - (Real.pi - Real.pi / 8) by
      ring, Real.cos_two_pi_sub, Real.cos_pi_sub]
    ring
  have hfcos : fcosUB2 = (-Real.cos (Real.pi / 8) + Real.pi / 8) / 2 := by
    dsimp [fcosUB2]
    rw [hL8, hsum8]
    simp only [p, ↓reduceIte, Nat.reduceEqDiff, or_self, or_true, true_or, add_zero, mul_zero]
    rw [hcos4, hcos5]; ring
  have hcos_le1 : Real.cos (Real.pi / 8) ≤ 1 := Real.cos_le_one _
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / 8) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hsqrt_lo : (14 / 10 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  refine ⟨hbox, by norm_num [p], hmass, hm1, hm2, hcd, hpar, by norm_num [p], ?_, ?_⟩
  · rw [hfcos, show ((8 : ℝ) / 2) * ((1 / 2 : ℝ) ^ 2 + max ((0 : ℝ) ^ 2) ((0 : ℝ) ^ 2)) = 1 by
      norm_num]
    linarith
  · rw [hfcos, show -(1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 + max ((0 : ℝ) ^ 2) ((0 : ℝ) ^ 2)) = -1 / 8 by
      norm_num]
    linarith

end Papers.arxiv_2201_05704
