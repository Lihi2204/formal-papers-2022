module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa Donat, Sergio López Ureña, "A
   Multiresolution approach to solve large-scale optimization problems", arXiv:2207.12136,
   https://arxiv.org/abs/2207.12136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Finset.Interval

/-!
# Harten's Linear Multiresolution Framework

Formalization of Harten's linear multiresolution framework (MRF) from Section 2
of Donat and López-Ureña, `arXiv:2207.12136`: nested discrete spaces $\mathbb{R}^{N_k}$
(`Fin (dim k) → ℝ` with the `ℓ_∞` norm), linear decimation and prediction operators satisfying the
consistency relation $D_{k+1}^k P_k^{k+1} = I_k$, complementary detail
extraction and lifting operators, iterated prediction and decimation, the linear multiresolution
transforms $M_{m,j}$, Property S, and level-$\ell_1$ inverse stability bounds.

## Main declarations

* `Papers.arxiv_2207_12136.LinearMultiresolution`: Harten's linear MRF tower on `k : ℕ`.
* `Papers.arxiv_2207_12136.LinearMultiresolution.predIter`,
  `Papers.arxiv_2207_12136.LinearMultiresolution.decimIter`: iterated prediction $P_m^j$ and
  iterated decimation $D_j^m$ for $m \le j$.
* `Papers.arxiv_2207_12136.LinearMultiresolution.MRCoeffs`,
  `Papers.arxiv_2207_12136.LinearMultiresolution.mrTransform`: continuous linear equivalence
  $M_{m,j} : \mathbb{R}^{N_j} \simeq \mathbb{R}^{N_m} \times \prod_{r=m}^{j-1}
  \mathbb{R}^{N_{r+1}-N_r}$ together with splitting (`mrTransform_split`) and pure-prediction
  characterization (`mrTransform_symm_zero_iff`).
* `Papers.arxiv_2207_12136.LinearMultiresolution.HasPropertySUpTo`,
  `Papers.arxiv_2207_12136.LinearMultiresolution.HasPropertyS`: Property S
  and its consequences (injectivity and boundedness of $P_m^j$).
* `Papers.arxiv_2207_12136.LinearMultiresolution.mrTransformInv_norm_le`: level-$\ell_1$
  stability bound for $M_{m,j}^{-1}$ under Property S.

## Source correspondence

`MRoptimization_final.tex`:
* , , : `LinearMultiresolution`,
  `detailMap`, `mrTransform`.
* , : `mrTransform_split`, `mrTransform_fst`,
  `mrTransform_snd`.
*  (Definition, Property S): `HasPropertyS`, `HasPropertySUpTo`.
*  (Remark): `predIter_self`, `mrTransform_predIter`,
  `mrTransform_symm_zero_iff`.

## Formalization notes

The prose claim  (that Property S implies a uniform bound
$\|M_{m,j}^{-1}\|_\infty \le \tilde{C}$ independent of $m,j,L$) does not hold in the unweighted
$\ell_\infty$ norm; see `Papers.arxiv_2207_12136.Errata` and `Papers/arxiv_2207_12136/README.md`.
Here we prove the sharp level-$\ell_1$ bound `mrTransformInv_norm_le` and fixed-horizon inverse
bound `mrTransformInv_norm_le_fixed`.
-/

public section

namespace Papers.arxiv_2207_12136

open scoped BigOperators

/-- Harten's linear multiresolution framework (MRF) over resolution levels `k : ℕ`:
at each level `k`, discrete data live in `Fin (dim k) → ℝ` with `dim k < dim (k + 1)`, equipped
with linear decimation `decim k : ℝ^{N_{k+1}} → ℝ^{N_k}`, linear prediction
`pred k : ℝ^{N_k} → ℝ^{N_{k+1}}`, detail extraction `extract k : ℝ^{N_{k+1}} → ℝ^{N_{k+1}-N_k}`,
and detail lifting `liftDetail k : ℝ^{N_{k+1}-N_k} → ℝ^{N_{k+1}}` satisfying the consistency
relation `decim k (pred k z) = z` and direct-sum complementarity. -/
structure LinearMultiresolution where
  /-- Dimension `N_k` of the discrete space at resolution level `k`. -/
  dim : ℕ → ℕ
  /-- Detail dimension `N_{k+1} - N_k` between levels `k` and `k + 1`. -/
  detailDim : ℕ → ℕ
  /-- Strict dimension monotonicity `N_k < N_{k+1}`. -/
  dim_lt : ∀ k : ℕ, dim k < dim (k + 1)
  /-- Exact dimension decomposition `N_{k+1} = N_k + detailDim k`. -/
  dim_succ_eq : ∀ k : ℕ, dim (k + 1) = dim k + detailDim k
  /-- Linear decimation operator `D_{k+1}^k : ℝ^{N_{k+1}} → ℝ^{N_k}`. -/
  decim : ∀ k : ℕ, (Fin (dim (k + 1)) → ℝ) →L[ℝ] (Fin (dim k) → ℝ)
  /-- Linear prediction operator `P_k^{k+1} : ℝ^{N_k} → ℝ^{N_{k+1}}`. -/
  pred : ∀ k : ℕ, (Fin (dim k) → ℝ) →L[ℝ] (Fin (dim (k + 1)) → ℝ)
  /-- Linear detail-extraction operator `G_{k+1}^k : ℝ^{N_{k+1}} → ℝ^{detailDim k}`. -/
  extract : ∀ k : ℕ, (Fin (dim (k + 1)) → ℝ) →L[ℝ] (Fin (detailDim k) → ℝ)
  /-- Linear detail-lifting operator `E_k^{k+1} : ℝ^{detailDim k} → ℝ^{N_{k+1}}`. -/
  liftDetail : ∀ k : ℕ, (Fin (detailDim k) → ℝ) →L[ℝ] (Fin (dim (k + 1)) → ℝ)
  /-- Consistency relation `D_{k+1}^k P_k^{k+1} = I_k`. -/
  decim_comp_pred : ∀ k : ℕ, ∀ z : Fin (dim k) → ℝ, decim k (pred k z) = z
  /-- Detail error lies in the kernel of decimation: `D_{k+1}^k E_k^{k+1} = 0`. -/
  decim_comp_liftDetail : ∀ k : ℕ, ∀ d : Fin (detailDim k) → ℝ, decim k (liftDetail k d) = 0
  /-- Predictions carry zero details: `G_{k+1}^k P_k^{k+1} = 0`. -/
  extract_comp_pred : ∀ k : ℕ, ∀ z : Fin (dim k) → ℝ, extract k (pred k z) = 0
  /-- Detail lifting is a right inverse of detail extraction: `G_{k+1}^k E_k^{k+1} = I`. -/
  extract_comp_liftDetail : ∀ k : ℕ, ∀ d : Fin (detailDim k) → ℝ, extract k (liftDetail k d) = d
  /-- Exact two-scale reconstruction `P_k^{k+1} D_{k+1}^k z + E_k^{k+1} G_{k+1}^k z = z`. -/
  reconstruct_eq : ∀ k : ℕ, ∀ z : Fin (dim (k + 1)) → ℝ,
    pred k (decim k z) + liftDetail k (extract k z) = z

namespace LinearMultiresolution

section Dimensions

variable (M : LinearMultiresolution)

/-- Strict positivity of `M.dim k` for all `k ≥ 1`. -/
theorem dim_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < M.dim k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact lt_of_le_of_lt (Nat.zero_le _) (M.dim_lt m)

/-- Monotonicity of `M.dim` across levels `m ≤ j`. -/
theorem dim_le_of_le {m j : ℕ} (hmj : m ≤ j) : M.dim m ≤ M.dim j := by
  induction j with
  | zero => obtain rfl := Nat.le_zero.mp hmj; exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hmj with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (M.dim_lt j).le

end Dimensions

section IteratedOperators

/-- Iterated prediction operator `P_m^j : ℝ^{N_m} → ℝ^{N_j}` for `m ≤ j`. -/
noncomputable def predIter (M : LinearMultiresolution) (m : ℕ) :
    ∀ j : ℕ, m ≤ j → (Fin (M.dim m) → ℝ) →L[ℝ] (Fin (M.dim j) → ℝ)
  | 0, h => by
    obtain rfl : m = 0 := Nat.le_zero.mp h
    exact ContinuousLinearMap.id ℝ _
  | j + 1, h =>
    if hmj : m ≤ j then
      (M.pred j).comp (predIter M m j hmj)
    else by
      obtain rfl : m = j + 1 := by omega
      exact ContinuousLinearMap.id ℝ _

/-- `P_m^m = I_m`. -/
@[simp, grind =]
theorem predIter_self (M : LinearMultiresolution) (m : ℕ) :
    M.predIter m m le_rfl = ContinuousLinearMap.id ℝ _ := by
  cases m with
  | zero => rfl
  | succ m =>
    have hnot : ¬(m + 1 ≤ m) := Nat.not_succ_le_self m
    simp [predIter, hnot]

/-- Proof-irrelevance for `predIter` in the `m ≤ j` proof argument. -/
theorem predIter_congr_le (M : LinearMultiresolution) {m j : ℕ} (h₁ h₂ : m ≤ j) :
    M.predIter m j h₁ = M.predIter m j h₂ := rfl

/-- Right recurrence `P_m^{j+1} = P_j^{j+1} ∘ P_m^j` for `m ≤ j`. -/
theorem predIter_succ_right (M : LinearMultiresolution) {m j : ℕ} (hmj : m ≤ j) :
    M.predIter m (j + 1) (hmj.trans j.le_succ) = (M.pred j).comp (M.predIter m j hmj) := by
  simp [predIter, hmj]

/-- One-step prediction `P_m^{m+1} = M.pred m`. -/
@[simp]
theorem predIter_succ (M : LinearMultiresolution) (m : ℕ) :
    M.predIter m (m + 1) m.le_succ = M.pred m := by
  rw [M.predIter_succ_right le_rfl, M.predIter_self, ContinuousLinearMap.comp_id]

/-- Composition identity `P_m^j ∘ P_ℓ^m = P_ℓ^j` for `ℓ ≤ m ≤ j`. -/
theorem predIter_comp (M : LinearMultiresolution) {ℓ m j : ℕ} (hℓm : ℓ ≤ m) (hmj : m ≤ j) :
    (M.predIter m j hmj).comp (M.predIter ℓ m hℓm) = M.predIter ℓ j (hℓm.trans hmj) := by
  induction j with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmj
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓm
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hmj with rfl | hlt
    · simp
    · have hmj' : m ≤ j := Nat.lt_succ_iff.mp hlt
      have hℓj' : ℓ ≤ j := hℓm.trans hmj'
      rw [M.predIter_succ_right hmj', M.predIter_succ_right hℓj',
        ContinuousLinearMap.comp_assoc, ih hmj']

/-- Pointwise composition `P_m^j (P_ℓ^m z) = P_ℓ^j z`. -/
theorem predIter_predIter (M : LinearMultiresolution) {ℓ m j : ℕ} (hℓm : ℓ ≤ m) (hmj : m ≤ j)
    (z : Fin (M.dim ℓ) → ℝ) :
    M.predIter m j hmj (M.predIter ℓ m hℓm z) = M.predIter ℓ j (hℓm.trans hmj) z := by
  exact congrArg (fun T ↦ T z) (M.predIter_comp hℓm hmj)

/-- Left recurrence `P_{m+1}^j ∘ P_m^{m+1} = P_m^j` for `m + 1 ≤ j`. -/
theorem predIter_succ_left (M : LinearMultiresolution) {m j : ℕ} (hmj : m + 1 ≤ j) :
    (M.predIter (m + 1) j hmj).comp (M.pred m) = M.predIter m j (Nat.le_of_succ_le hmj) := by
  rw [← M.predIter_succ m, M.predIter_comp m.le_succ hmj]

/-- Iterated decimation operator `D_j^m : ℝ^{N_j} → ℝ^{N_m}` for `m ≤ j`. -/
noncomputable def decimIter (M : LinearMultiresolution) (m : ℕ) :
    ∀ j : ℕ, m ≤ j → (Fin (M.dim j) → ℝ) →L[ℝ] (Fin (M.dim m) → ℝ)
  | 0, h => by
    obtain rfl : m = 0 := Nat.le_zero.mp h
    exact ContinuousLinearMap.id ℝ _
  | j + 1, h =>
    if hmj : m ≤ j then
      (decimIter M m j hmj).comp (M.decim j)
    else by
      obtain rfl : m = j + 1 := by omega
      exact ContinuousLinearMap.id ℝ _

/-- `D_m^m = I_m`. -/
@[simp, grind =]
theorem decimIter_self (M : LinearMultiresolution) (m : ℕ) :
    M.decimIter m m le_rfl = ContinuousLinearMap.id ℝ _ := by
  cases m with
  | zero => rfl
  | succ m =>
    have hnot : ¬(m + 1 ≤ m) := Nat.not_succ_le_self m
    simp [decimIter, hnot]

/-- Right recurrence `D_{j+1}^m = D_j^m ∘ D_{j+1}^j` for `m ≤ j`. -/
theorem decimIter_succ_right (M : LinearMultiresolution) {m j : ℕ} (hmj : m ≤ j) :
    M.decimIter m (j + 1) (hmj.trans j.le_succ) = (M.decimIter m j hmj).comp (M.decim j) := by
  simp [decimIter, hmj]

/-- One-step decimation `D_{m+1}^m = M.decim m`. -/
@[simp]
theorem decimIter_succ (M : LinearMultiresolution) (m : ℕ) :
    M.decimIter m (m + 1) m.le_succ = M.decim m := by
  rw [M.decimIter_succ_right le_rfl, M.decimIter_self, ContinuousLinearMap.id_comp]

/-- Composition identity `D_m^ℓ ∘ D_j^m = D_j^ℓ` for `ℓ ≤ m ≤ j`. -/
theorem decimIter_comp (M : LinearMultiresolution) {ℓ m j : ℕ} (hℓm : ℓ ≤ m) (hmj : m ≤ j) :
    (M.decimIter ℓ m hℓm).comp (M.decimIter m j hmj) = M.decimIter ℓ j (hℓm.trans hmj) := by
  induction j with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmj
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓm
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hmj with rfl | hlt
    · simp
    · have hmj' : m ≤ j := Nat.lt_succ_iff.mp hlt
      have hℓj' : ℓ ≤ j := hℓm.trans hmj'
      rw [M.decimIter_succ_right hmj', M.decimIter_succ_right hℓj',
        ← ContinuousLinearMap.comp_assoc, ih hmj']

/-- Pointwise composition `D_m^ℓ (D_j^m z) = D_j^ℓ z`. -/
theorem decimIter_decimIter (M : LinearMultiresolution) {ℓ m j : ℕ} (hℓm : ℓ ≤ m) (hmj : m ≤ j)
    (z : Fin (M.dim j) → ℝ) :
    M.decimIter ℓ m hℓm (M.decimIter m j hmj z) = M.decimIter ℓ j (hℓm.trans hmj) z := by
  exact congrArg (fun T ↦ T z) (M.decimIter_comp hℓm hmj)

/-- Left recurrence `D_{m+1}^m ∘ D_j^{m+1} = D_j^m` for `m + 1 ≤ j`. -/
theorem decimIter_succ_left (M : LinearMultiresolution) {m j : ℕ} (hmj : m + 1 ≤ j) :
    (M.decim m).comp (M.decimIter (m + 1) j hmj) = M.decimIter m j (Nat.le_of_succ_le hmj) := by
  rw [← M.decimIter_succ m, M.decimIter_comp m.le_succ hmj]

/-- Iterated consistency `D_j^m (P_m^j z) = z`. -/
@[simp]
theorem decimIter_predIter (M : LinearMultiresolution) {m j : ℕ} (hmj : m ≤ j)
    (z : Fin (M.dim m) → ℝ) :
    M.decimIter m j hmj (M.predIter m j hmj z) = z := by
  induction j with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmj
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hmj with rfl | hlt
    · simp
    · have hmj' : m ≤ j := Nat.lt_succ_iff.mp hlt
      rw [M.decimIter_succ_right hmj', M.predIter_succ_right hmj']
      simp only [ContinuousLinearMap.comp_apply, M.decim_comp_pred]
      exact ih hmj'

/-- Decimation kills lifted details from strictly higher levels:
`D_j^m (P_{r+1}^j (E_r^{r+1} d)) = 0` whenever `m ≤ r` and `r + 1 ≤ j`. -/
@[simp]
theorem decimIter_predIter_liftDetail (M : LinearMultiresolution) {m r j : ℕ}
    (hmr : m ≤ r) (hrj : r + 1 ≤ j) (d : Fin (M.detailDim r) → ℝ) :
    M.decimIter m j (hmr.trans (Nat.le_of_succ_le hrj))
      (M.predIter (r + 1) j hrj (M.liftDetail r d)) = 0 := by
  rw [← M.decimIter_decimIter (Nat.le_succ_of_le hmr) hrj,
    M.decimIter_predIter hrj, M.decimIter_succ_right hmr]
  simp only [ContinuousLinearMap.comp_apply, M.decim_comp_liftDetail, map_zero]

end IteratedOperators

section MultiresolutionTransform

/-- Detail extraction at level `r` from fine-level data at level `j` (`r + 1 ≤ j`):
`d^r(z^j) = G_{r+1}^r (D_j^{r+1} z^j)`. -/
noncomputable def detailMap (M : LinearMultiresolution) (r j : ℕ) (hrj : r + 1 ≤ j) :
    (Fin (M.dim j) → ℝ) →L[ℝ] (Fin (M.detailDim r) → ℝ) :=
  (M.extract r).comp (M.decimIter (r + 1) j hrj)

/-- Definitional unfolding of `detailMap`. -/
theorem detailMap_def (M : LinearMultiresolution) (r j : ℕ) (hrj : r + 1 ≤ j) :
    M.detailMap r j hrj = (M.extract r).comp (M.decimIter (r + 1) j hrj) := by
  rfl

/-- Pointwise evaluation of `detailMap`. -/
@[simp, grind =]
theorem detailMap_apply (M : LinearMultiresolution) (r j : ℕ) (hrj : r + 1 ≤ j)
    (z : Fin (M.dim j) → ℝ) :
    M.detailMap r j hrj z = M.extract r (M.decimIter (r + 1) j hrj z) := by
  rfl

/-- Detail compatibility along decimation:
`d^r(D_j^k z^j) = d^r(z^j)` for `r + 1 ≤ k ≤ j`. -/
theorem detailMap_decimIter (M : LinearMultiresolution) {r k j : ℕ}
    (hrk : r + 1 ≤ k) (hkj : k ≤ j) (z : Fin (M.dim j) → ℝ) :
    M.detailMap r k hrk (M.decimIter k j hkj z) =
      M.detailMap r j (hrk.trans hkj) z := by
  simp only [detailMap_apply, M.decimIter_decimIter hrk hkj]

/-- Detail extraction vanishes on coarse predictions from level `m ≤ r`:
`d^r(P_m^j c) = 0` for `m ≤ r` and `r + 1 ≤ j`. -/
theorem detailMap_predIter (M : LinearMultiresolution) {m r j : ℕ}
    (hmr : m ≤ r) (hrj : r + 1 ≤ j) (c : Fin (M.dim m) → ℝ) :
    M.detailMap r j hrj (M.predIter m j (hmr.trans (Nat.le_of_succ_le hrj)) c) = 0 := by
  have hm_r1 : m ≤ r + 1 := Nat.le_succ_of_le hmr
  rw [detailMap_apply, ← M.predIter_predIter hm_r1 hrj c, M.decimIter_predIter hrj,
    M.predIter_succ_right hmr]
  exact M.extract_comp_pred r _

/-- Detail extraction vanishes on lifted details from strictly coarser levels `s < r`:
`d^r(P_{s+1}^j (E_s^{s+1} d)) = 0` when `s + 1 ≤ r` and `r + 1 ≤ j`. -/
theorem detailMap_predIter_liftDetail_of_lt (M : LinearMultiresolution) {s r j : ℕ}
    (hsr : s < r) (hrj : r + 1 ≤ j) (d : Fin (M.detailDim s) → ℝ) :
    M.detailMap r j hrj
      (M.predIter (s + 1) j (Nat.le_trans hsr (Nat.le_of_succ_le hrj)) (M.liftDetail s d)) =
      0 := by
  have hs1_r1 : s + 1 ≤ r + 1 := Nat.succ_le_succ hsr.le
  rw [detailMap_apply, ← M.predIter_predIter hs1_r1 hrj, M.decimIter_predIter hrj,
    M.predIter_succ_right hsr]
  exact M.extract_comp_pred r _

/-- Detail extraction recovers a lifted detail at the matching level `r`. -/
theorem detailMap_predIter_liftDetail_self (M : LinearMultiresolution) {r j : ℕ}
    (hrj : r + 1 ≤ j) (d : Fin (M.detailDim r) → ℝ) :
    M.detailMap r j hrj (M.predIter (r + 1) j hrj (M.liftDetail r d)) = d := by
  rw [detailMap_apply, M.decimIter_predIter hrj, M.extract_comp_liftDetail]

/-- Detail extraction vanishes on lifted details from strictly finer levels `r < s`:
`d^r(P_{s+1}^j (E_s^{s+1} d)) = 0` when `r < s` and `s + 1 ≤ j`. -/
theorem detailMap_predIter_liftDetail_of_gt (M : LinearMultiresolution) {r s j : ℕ}
    (hrs : r < s) (hsj : s + 1 ≤ j) (d : Fin (M.detailDim s) → ℝ) :
    M.detailMap r j (hrs.trans hsj) (M.predIter (s + 1) j hsj (M.liftDetail s d)) = 0 := by
  rw [detailMap_apply, M.decimIter_predIter_liftDetail hrs hsj d, map_zero]

/-- Multiresolution representation space between levels `m` and `j`:
`ℝ^{N_m} × ∏_{r ∈ [m, j)} ℝ^{detailDim r}`, equipped with the product `ℓ_∞` norm. -/
abbrev MRCoeffs (M : LinearMultiresolution) (m j : ℕ) : Type :=
  (Fin (M.dim m) → ℝ) × (∀ r : ↥(Finset.Ico m j), Fin (M.detailDim r.1) → ℝ)

private lemma mem_Ico_succ_of_mem {m j : ℕ} (r : ↥(Finset.Ico m j)) : r.1 + 1 ≤ j := by
  have hr := Finset.mem_Ico.mp r.2
  omega

private lemma mem_Ico_le_of_mem {m j : ℕ} (r : ↥(Finset.Ico m j)) : m ≤ r.1 :=
  (Finset.mem_Ico.mp r.2).1

/-- Forward continuous linear multiresolution transform `M_{m,j} : ℝ^{N_j} → MRCoeffs M m j`. -/
noncomputable def mrTransformFwd (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j) :
    (Fin (M.dim j) → ℝ) →L[ℝ] M.MRCoeffs m j :=
  ContinuousLinearMap.prod
    (M.decimIter m j hmj)
    (ContinuousLinearMap.pi fun r : ↥(Finset.Ico m j) ↦
      M.detailMap r.1 j (mem_Ico_succ_of_mem r))

/-- Inverse continuous linear multiresolution transform `M_{m,j}^{-1} : MRCoeffs M m j → ℝ^{N_j}`,
given explicitly by `P_m^j c + ∑_{r ∈ [m, j)} P_{r+1}^j (E_r^{r+1} d^r)`. -/
noncomputable def mrTransformInv (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j) :
    M.MRCoeffs m j →L[ℝ] (Fin (M.dim j) → ℝ) :=
  (M.predIter m j hmj).comp (ContinuousLinearMap.fst ℝ _ _) +
    ∑ r : ↥(Finset.Ico m j),
      ((M.predIter (r.1 + 1) j (mem_Ico_succ_of_mem r)).comp (M.liftDetail r.1)).comp
        ((ContinuousLinearMap.proj r).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Evaluation of `mrTransformInv` on `(c, d)`. -/
@[simp, grind =]
theorem mrTransformInv_apply (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j)
    (v : M.MRCoeffs m j) :
    M.mrTransformInv m j hmj v =
      M.predIter m j hmj v.1 +
        ∑ r : ↥(Finset.Ico m j),
          M.predIter (r.1 + 1) j (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
            (M.liftDetail r.1 (v.2 r)) := by
  simp [mrTransformInv]

private lemma mrTransform_telescoping (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j)
    (z : Fin (M.dim j) → ℝ) :
    M.predIter m j hmj (M.decimIter m j hmj z) +
      ∑ r ∈ Finset.Ico m j,
        (if hr : r + 1 ≤ j then
          M.predIter (r + 1) j hr (M.liftDetail r (M.detailMap r j hr z))
        else 0) = z := by
  induction j with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmj
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hmj with rfl | hlt
    · simp
    · have hmj' : m ≤ j := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hmj']
      have h_split : ∀ r ∈ Finset.Ico m j,
          (if hr : r + 1 ≤ j + 1 then
            M.predIter (r + 1) (j + 1) hr (M.liftDetail r (M.detailMap r (j + 1) hr z))
          else 0) =
          M.pred j (if hr' : r + 1 ≤ j then
            M.predIter (r + 1) j hr' (M.liftDetail r (M.detailMap r j hr' (M.decim j z)))
          else 0) := by
        intro r hr
        have hr_le : r + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_Ico.mp hr).2
        have hr_le' : r + 1 ≤ j + 1 := hr_le.trans j.le_succ
        simp only [hr_le', hr_le, ↓reduceDIte, M.predIter_succ_right hr_le,
          ContinuousLinearMap.comp_apply]
        have hdm := (M.detailMap_decimIter hr_le j.le_succ z).symm
        rw [M.decimIter_succ] at hdm
        rw [hdm]
      rw [Finset.sum_congr rfl h_split, ← map_sum]
      have ih' := ih hmj' (M.decim j z)
      rw [M.predIter_succ_right hmj', M.decimIter_succ_right hmj']
      simp only [ContinuousLinearMap.comp_apply]
      rw [← add_assoc, ← map_add, ih']
      simp only [le_rfl, ↓reduceDIte, predIter_self, ContinuousLinearMap.id_apply,
        detailMap_apply, decimIter_self]
      exact M.reconstruct_eq j z

private lemma mrTransform_left_inv (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j)
    (z : Fin (M.dim j) → ℝ) :
    M.mrTransformInv m j hmj (M.mrTransformFwd m j hmj z) = z := by
  rw [mrTransformInv_apply]
  simp only [mrTransformFwd, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
  have hsum :
      (∑ r : ↥(Finset.Ico m j),
        M.predIter (r.1 + 1) j (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
          (M.liftDetail r.1 (M.detailMap r.1 j (mem_Ico_succ_of_mem r) z))) =
      ∑ r ∈ Finset.Ico m j,
        (if hr : r + 1 ≤ j then
          M.predIter (r + 1) j hr (M.liftDetail r (M.detailMap r j hr z))
        else 0) := by
    rw [← Finset.sum_coe_sort (Finset.Ico m j)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [mem_Ico_succ_of_mem r, ↓reduceDIte]
  rw [hsum]
  exact M.mrTransform_telescoping m j hmj z

private lemma mrTransform_right_inv (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j)
    (v : M.MRCoeffs m j) :
    M.mrTransformFwd m j hmj (M.mrTransformInv m j hmj v) = v := by
  apply Prod.ext
  · simp only [mrTransformFwd, ContinuousLinearMap.prod_apply, mrTransformInv_apply, map_add,
      map_sum, Prod.fst_add, Prod.fst_sum, M.decimIter_predIter]
    have hzero : ∀ r : ↥(Finset.Ico m j),
        M.decimIter m j hmj
          (M.predIter (r.1 + 1) j (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
            (M.liftDetail r.1 (v.2 r))) = 0 :=
      fun r ↦ M.decimIter_predIter_liftDetail (mem_Ico_le_of_mem r) (mem_Ico_succ_of_mem r) (v.2 r)
    simp [hzero]
  · funext i
    simp only [mrTransformFwd, ContinuousLinearMap.prod_apply, mrTransformInv_apply, map_add,
      map_sum, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
      ContinuousLinearMap.pi_apply]
    rw [M.detailMap_predIter (mem_Ico_le_of_mem i) (mem_Ico_succ_of_mem i), zero_add,
      Finset.sum_eq_single i]
    · simp only [M.detailMap_predIter_liftDetail_self]
    · intro r _ hri
      rcases lt_trichotomy r.1 i.1 with hlt | heq | hgt
      · exact M.detailMap_predIter_liftDetail_of_lt hlt (mem_Ico_succ_of_mem i) (v.2 r)
      · exact absurd (Subtype.ext heq) hri
      · exact M.detailMap_predIter_liftDetail_of_gt hgt (mem_Ico_succ_of_mem r) (v.2 r)
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Continuous linear multiresolution transform `M_{m,j} : ℝ^{N_j} ≃L[ℝ] MRCoeffs M m j`
for `m ≤ j`. -/
noncomputable def mrTransform (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j) :
    (Fin (M.dim j) → ℝ) ≃L[ℝ] M.MRCoeffs m j :=
  ContinuousLinearEquiv.equivOfInverse
    (M.mrTransformFwd m j hmj)
    (M.mrTransformInv m j hmj)
    (M.mrTransform_left_inv m j hmj)
    (M.mrTransform_right_inv m j hmj)

/-- Definitional expansion of `mrTransform`. -/
theorem mrTransform_def (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j) :
    (M.mrTransform m j hmj : (Fin (M.dim j) → ℝ) → M.MRCoeffs m j) =
      M.mrTransformFwd m j hmj := by
  ext z
  · rfl
  · rfl

/-- First component of `M_{m,j} z^j` is `D_j^m z^j`. -/
@[simp, grind =]
theorem mrTransform_fst (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j)
    (z : Fin (M.dim j) → ℝ) :
    (M.mrTransform m j hmj z).1 = M.decimIter m j hmj z := by
  rfl

/-- Detail component at level `r` of `M_{m,j} z^j` is `M.detailMap r.1 j _ z^j`. -/
@[simp, grind =]
theorem mrTransform_snd (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j)
    (z : Fin (M.dim j) → ℝ) (r : ↥(Finset.Ico m j)) :
    (M.mrTransform m j hmj z).2 r =
      M.detailMap r.1 j (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2) z := by
  rfl

/-- Inverse transform evaluation `(M_{m,j})^{-1} (c, d) = P_m^j c + ∑ P_{r+1}^j E_r^{r+1} d^r`. -/
@[simp, grind =]
theorem mrTransform_symm_apply (M : LinearMultiresolution) (m j : ℕ) (hmj : m ≤ j)
    (v : M.MRCoeffs m j) :
    (M.mrTransform m j hmj).symm v =
      M.predIter m j hmj v.1 +
        ∑ r : ↥(Finset.Ico m j),
          M.predIter (r.1 + 1) j (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
            (M.liftDetail r.1 (v.2 r)) :=
  M.mrTransformInv_apply m j hmj v

/-- Applying `M_{k,L}` to a coarse prediction `P_k^L c` yields `(c, 0)`. -/
@[simp]
theorem mrTransform_predIter (M : LinearMultiresolution) (k L : ℕ) (hkL : k ≤ L)
    (c : Fin (M.dim k) → ℝ) :
    M.mrTransform k L hkL (M.predIter k L hkL c) = (c, 0) := by
  apply Prod.ext
  · simp
  · funext i
    exact M.detailMap_predIter (mem_Ico_le_of_mem i) (mem_Ico_succ_of_mem i) c

/-- Adding a coarse perturbation `P_k^L ε` shifts only the coarse component of `M_{k,L}`. -/
theorem mrTransform_add_predIter (M : LinearMultiresolution) (k L : ℕ) (hkL : k ≤ L)
    (z : Fin (M.dim L) → ℝ) (ε : Fin (M.dim k) → ℝ) :
    M.mrTransform k L hkL (z + M.predIter k L hkL ε) =
      ((M.mrTransform k L hkL z).1 + ε, (M.mrTransform k L hkL z).2) := by
  apply Prod.ext
  · simp
  · funext i
    simp

/-- Equivalent form of : `z = P_k^L c ↔ M_{k,L} z = (c, 0)`. -/
theorem mrTransform_eq_zero_iff (M : LinearMultiresolution) (k L : ℕ) (hkL : k ≤ L)
    (z : Fin (M.dim L) → ℝ) (c : Fin (M.dim k) → ℝ) :
    z = M.predIter k L hkL c ↔ M.mrTransform k L hkL z = (c, 0) := by
  constructor
  · rintro rfl; exact M.mrTransform_predIter k L hkL c
  · intro h
    have := congrArg (M.mrTransform k L hkL).symm h
    simpa using this

/-- Equivalent characterization via inverse transform. -/
theorem mrTransform_symm_zero_iff (M : LinearMultiresolution) (k L : ℕ) (hkL : k ≤ L)
    (z : Fin (M.dim L) → ℝ) (c : Fin (M.dim k) → ℝ) :
    z = (M.mrTransform k L hkL).symm (c, 0) ↔ z = M.predIter k L hkL c := by
  simp

/-- Multilevel splitting relation: for `ℓ ≤ k ≤ L`, the coarse component
of `M_{ℓ,L} z` is the coarse component of `M_{ℓ,k} (D_L^k z)`, and the detail components match
`M_{ℓ,k} (D_L^k z)` on `[ℓ, k)` and `M_{k,L} z` on `[k, L)`. -/
theorem mrTransform_split (M : LinearMultiresolution) {ℓ k L : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L)
    (z : Fin (M.dim L) → ℝ) :
    (M.mrTransform ℓ L (hℓk.trans hkL) z).1 = (M.mrTransform ℓ k hℓk (M.decimIter k L hkL z)).1 ∧
      (∀ (r : ℕ) (hr₁ : r ∈ Finset.Ico ℓ k) (hr₂ : r ∈ Finset.Ico ℓ L),
        (M.mrTransform ℓ L (hℓk.trans hkL) z).2 ⟨r, hr₂⟩ =
          (M.mrTransform ℓ k hℓk (M.decimIter k L hkL z)).2 ⟨r, hr₁⟩) ∧
      (∀ (r : ℕ) (hr₁ : r ∈ Finset.Ico k L) (hr₂ : r ∈ Finset.Ico ℓ L),
        (M.mrTransform ℓ L (hℓk.trans hkL) z).2 ⟨r, hr₂⟩ =
          (M.mrTransform k L hkL z).2 ⟨r, hr₁⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [M.decimIter_decimIter hℓk hkL z]
  · intro r hr₁ hr₂
    simp only [mrTransform_snd]
    exact (M.detailMap_decimIter (mem_Ico_succ_of_mem ⟨r, hr₁⟩) hkL z).symm
  · intro r hr₁ hr₂
    simp only [mrTransform_snd]

end MultiresolutionTransform

section PropertyS

/-- **Property S** up to resolution level `L`:
there exist constants `d₁, d₂ > 0` such that `d₁ ‖z‖ ≤ ‖P_ℓ^k z‖ ≤ d₂ ‖z‖` for all
`0 ≤ ℓ < k ≤ L` and `z : ℝ^{N_ℓ}`. -/
def HasPropertySUpTo (M : LinearMultiresolution) (L : ℕ) (d₁ d₂ : ℝ) : Prop :=
  0 < d₁ ∧ 0 < d₂ ∧ ∀ ℓ k : ℕ, ℓ < k → k ≤ L → (hℓk : ℓ ≤ k) →
    ∀ z : Fin (M.dim ℓ) → ℝ,
      d₁ * ‖z‖ ≤ ‖M.predIter ℓ k hℓk z‖ ∧ ‖M.predIter ℓ k hℓk z‖ ≤ d₂ * ‖z‖

/-- Full **Property S** across all resolution levels `0 ≤ ℓ < k`. -/
def HasPropertyS (M : LinearMultiresolution) (d₁ d₂ : ℝ) : Prop :=
  0 < d₁ ∧ 0 < d₂ ∧ ∀ ℓ k : ℕ, ℓ < k → (hℓk : ℓ ≤ k) →
    ∀ z : Fin (M.dim ℓ) → ℝ,
      d₁ * ‖z‖ ≤ ‖M.predIter ℓ k hℓk z‖ ∧ ‖M.predIter ℓ k hℓk z‖ ≤ d₂ * ‖z‖

/-- Definitional unfolding of `HasPropertySUpTo`. -/
theorem hasPropertySUpTo_def (M : LinearMultiresolution) (L : ℕ) (d₁ d₂ : ℝ) :
    M.HasPropertySUpTo L d₁ d₂ ↔
      0 < d₁ ∧ 0 < d₂ ∧ ∀ ℓ k : ℕ, ℓ < k → k ≤ L → (hℓk : ℓ ≤ k) →
        ∀ z : Fin (M.dim ℓ) → ℝ,
          d₁ * ‖z‖ ≤ ‖M.predIter ℓ k hℓk z‖ ∧ ‖M.predIter ℓ k hℓk z‖ ≤ d₂ * ‖z‖ := Iff.rfl

/-- Characterization of `HasPropertySUpTo`. -/
@[simp, grind =]
theorem hasPropertySUpTo_iff (M : LinearMultiresolution) (L : ℕ) (d₁ d₂ : ℝ) :
    M.HasPropertySUpTo L d₁ d₂ ↔
      0 < d₁ ∧ 0 < d₂ ∧ ∀ ℓ k : ℕ, ℓ < k → k ≤ L → (hℓk : ℓ ≤ k) →
        ∀ z : Fin (M.dim ℓ) → ℝ,
          d₁ * ‖z‖ ≤ ‖M.predIter ℓ k hℓk z‖ ∧ ‖M.predIter ℓ k hℓk z‖ ≤ d₂ * ‖z‖ := Iff.rfl

/-- Definitional unfolding of `HasPropertyS`. -/
theorem hasPropertyS_def (M : LinearMultiresolution) (d₁ d₂ : ℝ) :
    M.HasPropertyS d₁ d₂ ↔
      0 < d₁ ∧ 0 < d₂ ∧ ∀ ℓ k : ℕ, ℓ < k → (hℓk : ℓ ≤ k) →
        ∀ z : Fin (M.dim ℓ) → ℝ,
          d₁ * ‖z‖ ≤ ‖M.predIter ℓ k hℓk z‖ ∧ ‖M.predIter ℓ k hℓk z‖ ≤ d₂ * ‖z‖ := Iff.rfl

/-- Characterization of `HasPropertyS`. -/
@[simp, grind =]
theorem hasPropertyS_iff (M : LinearMultiresolution) (d₁ d₂ : ℝ) :
    M.HasPropertyS d₁ d₂ ↔
      0 < d₁ ∧ 0 < d₂ ∧ ∀ ℓ k : ℕ, ℓ < k → (hℓk : ℓ ≤ k) →
        ∀ z : Fin (M.dim ℓ) → ℝ,
          d₁ * ‖z‖ ≤ ‖M.predIter ℓ k hℓk z‖ ∧ ‖M.predIter ℓ k hℓk z‖ ≤ d₂ * ‖z‖ := Iff.rfl

/-- Full `HasPropertyS` restricts to `HasPropertySUpTo L` for every `L`. -/
theorem HasPropertyS.upTo {M : LinearMultiresolution} {d₁ d₂ : ℝ}
    (hS : M.HasPropertyS d₁ d₂) (L : ℕ) : M.HasPropertySUpTo L d₁ d₂ :=
  ⟨hS.1, hS.2.1, fun ℓ k hlt _ hℓk z ↦ hS.2.2 ℓ k hlt hℓk z⟩

/-- Monotonicity of `HasPropertySUpTo` when decreasing the top level. -/
theorem HasPropertySUpTo.mono {M : LinearMultiresolution} {L L' : ℕ} {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L' d₁ d₂) (hLL' : L ≤ L') : M.HasPropertySUpTo L d₁ d₂ :=
  ⟨hS.1, hS.2.1, fun ℓ k hlt hk hℓk z ↦ hS.2.2 ℓ k hlt (hk.trans hLL') hℓk z⟩

/-- Lower norm bound for `P_ℓ^k` including `ℓ = k` (with constant `min d₁ 1 > 0`). -/
theorem HasPropertySUpTo.norm_le_predIter {M : LinearMultiresolution} {L : ℕ} {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L d₁ d₂) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L)
    (z : Fin (M.dim ℓ) → ℝ) :
    min d₁ 1 * ‖z‖ ≤ ‖M.predIter ℓ k hℓk z‖ := by
  rcases eq_or_lt_of_le hℓk with rfl | hlt
  · simp only [predIter_self, ContinuousLinearMap.id_apply]
    exact mul_le_of_le_one_left (norm_nonneg z) (min_le_right d₁ 1)
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left d₁ 1) (norm_nonneg z))
      (hS.2.2 ℓ k hlt hkL hℓk z).1

/-- Upper norm bound for `P_ℓ^k` including `ℓ = k` (with constant `max d₂ 1 > 0`). -/
theorem HasPropertySUpTo.predIter_norm_le {M : LinearMultiresolution} {L : ℕ} {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L d₁ d₂) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L)
    (z : Fin (M.dim ℓ) → ℝ) :
    ‖M.predIter ℓ k hℓk z‖ ≤ max d₂ 1 * ‖z‖ := by
  rcases eq_or_lt_of_le hℓk with rfl | hlt
  · simp only [predIter_self, ContinuousLinearMap.id_apply]
    exact le_mul_of_one_le_left (norm_nonneg z) (le_max_right d₂ 1)
  · exact le_trans (hS.2.2 ℓ k hlt hkL hℓk z).2
      (mul_le_mul_of_nonneg_right (le_max_left d₂ 1) (norm_nonneg z))

/-- Injectivity of `P_ℓ^k` for all `ℓ ≤ k ≤ L` under `HasPropertySUpTo L`. -/
theorem HasPropertySUpTo.injective_predIter {M : LinearMultiresolution} {L : ℕ} {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L d₁ d₂) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L) :
    Function.Injective (M.predIter ℓ k hℓk) := by
  intro x y hxy
  have hmin : 0 < min d₁ 1 := lt_min hS.1 zero_lt_one
  have h0 : min d₁ 1 * ‖x - y‖ ≤ 0 := by
    have h1 := hS.norm_le_predIter hℓk hkL (x - y)
    rwa [map_sub, hxy, sub_self, norm_zero] at h1
  have hnorm : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hmin
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Level-`ℓ_1` stability bound for `M_{m,j}^{-1}` under Property S:
`‖M_{m,j}^{-1} (c, d)‖ ≤ max d₂ 1 * (‖c‖ + ∑ r : Ico m j, ‖E_r^{r+1} (d r)‖)`. -/
theorem mrTransformInv_norm_le {M : LinearMultiresolution} {L : ℕ} {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L d₁ d₂) {m j : ℕ} (hmj : m ≤ j) (hjL : j ≤ L)
    (v : M.MRCoeffs m j) :
    ‖(M.mrTransform m j hmj).symm v‖ ≤
      max d₂ 1 * (‖v.1‖ + ∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1 (v.2 r)‖) := by
  rw [mrTransform_symm_apply]
  have h1 : ‖M.predIter m j hmj v.1‖ ≤ max d₂ 1 * ‖v.1‖ :=
    hS.predIter_norm_le hmj hjL v.1
  have h2 :
      ‖∑ r : ↥(Finset.Ico m j),
          M.predIter (r.1 + 1) j (mem_Ico_succ_of_mem r) (M.liftDetail r.1 (v.2 r))‖ ≤
        max d₂ 1 * ∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1 (v.2 r)‖ := by
    calc
      ‖∑ r : ↥(Finset.Ico m j),
          M.predIter (r.1 + 1) j (mem_Ico_succ_of_mem r) (M.liftDetail r.1 (v.2 r))‖
          ≤ ∑ r : ↥(Finset.Ico m j),
              ‖M.predIter (r.1 + 1) j (mem_Ico_succ_of_mem r) (M.liftDetail r.1 (v.2 r))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ r : ↥(Finset.Ico m j), max d₂ 1 * ‖M.liftDetail r.1 (v.2 r)‖ :=
            Finset.sum_le_sum fun r _ ↦
              hS.predIter_norm_le (mem_Ico_succ_of_mem r) hjL (M.liftDetail r.1 (v.2 r))
      _ = max d₂ 1 * ∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1 (v.2 r)‖ :=
            (Finset.mul_sum _ _ _).symm
  calc
    ‖M.predIter m j hmj v.1 +
        ∑ r : ↥(Finset.Ico m j),
          M.predIter (r.1 + 1) j (mem_Ico_succ_of_mem r) (M.liftDetail r.1 (v.2 r))‖
        ≤ ‖M.predIter m j hmj v.1‖ +
            ‖∑ r : ↥(Finset.Ico m j),
              M.predIter (r.1 + 1) j (mem_Ico_succ_of_mem r) (M.liftDetail r.1 (v.2 r))‖ :=
          norm_add_le _ _
    _ ≤ max d₂ 1 * ‖v.1‖ +
          max d₂ 1 * ∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1 (v.2 r)‖ :=
        add_le_add h1 h2
    _ = max d₂ 1 * (‖v.1‖ + ∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1 (v.2 r)‖) := by ring

/-- Fixed-horizon inverse stability bound: for fixed `L`, there exists `C_inv > 0` independent of
`m` and `j` (`m ≤ j ≤ L`) such that `‖M_{m,j}^{-1} v‖ ≤ C_inv * ‖v‖`. -/
theorem mrTransformInv_norm_le_fixed (M : LinearMultiresolution) {L : ℕ} {d₁ d₂ : ℝ}
    (hS : M.HasPropertySUpTo L d₁ d₂) :
    ∃ C_inv : ℝ, 0 < C_inv ∧ ∀ (m j : ℕ) (hmj : m ≤ j), j ≤ L → ∀ (v : M.MRCoeffs m j),
      ‖(M.mrTransform m j hmj).symm v‖ ≤ C_inv * ‖v‖ := by
  let B : ℝ := 1 + ∑ r : Fin L, ‖M.liftDetail r.1‖
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ r : Fin L, ‖M.liftDetail r.1‖ := Finset.sum_nonneg fun r _ ↦ norm_nonneg _
    linarith
  refine ⟨max d₂ 1 * (1 + B),
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1)) (by linarith),
    fun m j hmj hjL v ↦ ?_⟩
  have h_inv := mrTransformInv_norm_le hS hmj hjL v
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv2 : ∀ r : ↥(Finset.Ico m j), ‖v.2 r‖ ≤ ‖v‖ := fun r ↦
    (norm_le_pi_norm v.2 r).trans (norm_snd_le v)
  have hsum_lift :
      (∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1 (v.2 r)‖) ≤ B * ‖v‖ := by
    have h1 : (∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1 (v.2 r)‖) ≤
        ∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1‖ * ‖v‖ :=
      Finset.sum_le_sum fun r _ ↦
        (M.liftDetail r.1).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_left (hv2 r) (norm_nonneg _))
    rw [← Finset.sum_mul] at h1
    have h2 : (∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1‖) ≤ B := by
      rw [Finset.sum_coe_sort (Finset.Ico m j) (fun r ↦ ‖M.liftDetail r‖)]
      have hsub : Finset.Ico m j ⊆ Finset.range L := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        exact Finset.mem_range.mpr (lt_of_lt_of_le hr.2 hjL)
      have h3 : (∑ r ∈ Finset.Ico m j, ‖M.liftDetail r‖) ≤
          ∑ r ∈ Finset.range L, ‖M.liftDetail r‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      have h4 : (∑ r ∈ Finset.range L, ‖M.liftDetail r‖) =
          ∑ r : Fin L, ‖M.liftDetail r.1‖ := (Fin.sum_univ_eq_sum_range _ L).symm
      rw [h4] at h3
      dsimp [B]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  have hmax : 0 ≤ max d₂ 1 := le_trans zero_le_one (le_max_right d₂ 1)
  calc
    ‖(M.mrTransform m j hmj).symm v‖
        ≤ max d₂ 1 * (‖v.1‖ + ∑ r : ↥(Finset.Ico m j), ‖M.liftDetail r.1 (v.2 r)‖) := h_inv
    _ ≤ max d₂ 1 * (‖v‖ + B * ‖v‖) := by gcongr
    _ = max d₂ 1 * (1 + B) * ‖v‖ := by ring

end PropertyS

end LinearMultiresolution

end Papers.arxiv_2207_12136
