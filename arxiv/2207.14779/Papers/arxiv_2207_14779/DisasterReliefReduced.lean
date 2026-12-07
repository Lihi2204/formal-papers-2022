module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v2),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14779.DisasterReliefAggregated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Reduced `MSILP` Embedding of `(HDR^A)` (`Section 4.2`–`4.3`)

This module formalizes the canonical reduced `MSILP` embedding `HDRProgram.toReducedAggMSILP`
for Castro, Bodur, and Song (`arXiv:2207.14779v2`) under standard Lean axioms:

1. **Packing and `unitStageAgg`**: `unitStageAgg`, `HDRProgram.packAggZ`,
   `HDRProgram.unpackAggZ`, and `HDRProgram.liftAggZToUnit` flatten `agg.VarIdx × Fin nL` binary
   vectors into root integer vectors under `unitStageAgg T`.
2. **Reduced `MSILP` embedding and Bellman equivalence**: `HDRProgram.toReducedAggMSILP`
   eliminates continuous capacity variables $x^C_n$ via `unrolledCapacityReal` and proves exact
   equivalence with `H.repairedHDRAggVal agg`, `H.toMSILP.aggRootVal agg`, and the Table 1 chain
   (`repairedHDRAggVal_chain`).
3. **Domain-level `2SLDR` API**: characterizes `(H.toReducedAggMSILP agg).IsLDRFirstStageFeasible`,
   `IsLDRNodeSubproblemFeasible`, `ldrFirstStageCost`, and `ldrNodeVal` under `unitStageAgg T`.

## Main declarations

* `Papers.arxiv_2207_14779.unitStageAgg`,
  `Papers.arxiv_2207_14779.HDRProgram.toReducedAggMSILP`.
* `Papers.arxiv_2207_14779.HDRProgram.toReducedAggMSILP_aggRootVal_eq_repairedHDRAggVal`,
  `Papers.arxiv_2207_14779.HDRProgram.repairedHDRAggVal_eq_aggRootVal`,
  `Papers.arxiv_2207_14779.HDRProgram.repairedHDRAggVal_chain`.
* `Papers.arxiv_2207_14779.HDRProgram.toReducedAggMSILP_isLDRFirstStageFeasible_iff`,
  `Papers.arxiv_2207_14779.HDRProgram.toReducedAggMSILP_isLDRNodeSubproblemFeasible_iff`,
  `Papers.arxiv_2207_14779.HDRProgram.toReducedAggMSILP_ldrFirstStageCost_eq`,
  `Papers.arxiv_2207_14779.HDRProgram.toReducedAggMSILP_ldrNodeVal_eq`.

## Source correspondence

* `\label{aggregated-HDR}`, `\label{dr_aggre:capacity2}`
  (`sec-application.tex`, Sections 4.2–4.3 of `arXiv:2207.14779v2`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Single-Group Aggregation and Index Packing Helpers -/

/-- Canonical single-group-per-stage `StageAggregation` used when all aggregated binary variables
`zA` are packed into a root integer vector of `HDRProgram.toReducedAggMSILP`. -/
@[expose] def unitStageAgg {N : Type*} [Fintype N] [DecidableEq N] (T : ScenarioTree N) :
    StageAggregation T where
  numGroups _ := 1
  groupIdx _ := ⟨0, Nat.zero_lt_one⟩

@[simp]
theorem unitStageAgg_numGroups {N : Type*} [Fintype N] [DecidableEq N] (T : ScenarioTree N)
    (t : Fin T.horizon) : (unitStageAgg T).numGroups t = 1 := rfl

@[simp]
theorem unitStageAgg_groupIdx {N : Type*} [Fintype N] [DecidableEq N] (T : ScenarioTree N)
    (n : N) : (unitStageAgg T).groupIdx n = ⟨0, Nat.zero_lt_one⟩ := rfl

private lemma comp_symm_dotProduct_agg {α : Type*} [Fintype α] {m : ℕ} (e : α ≃ Fin m)
    (u v : α → ℝ) : (u ∘ e.symm) ⬝ᵥ (v ∘ e.symm) = u ⬝ᵥ v := by
  simp only [dotProduct, Function.comp_apply]
  exact Equiv.sum_comp e.symm (fun a ↦ u a * v a)

private lemma reindex_mulVec_comp_symm_agg {ρ κ : Type*} [Fintype κ] {m k : ℕ}
    (eR : ρ ≃ Fin m) (eC : κ ≃ Fin k) (M : Matrix ρ κ ℝ) (v : κ → ℝ) :
    (Matrix.reindex eR eC M) *ᵥ (v ∘ eC.symm) = (M *ᵥ v) ∘ eR.symm := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Equiv.sum_comp eC.symm (fun c ↦ M (eR.symm r) c * v c)

private lemma le_comp_symm_iff_agg {ρ : Type*} {m : ℕ} (eR : ρ ≃ Fin m) {u v : ρ → ℝ} :
    u ∘ eR.symm ≤ v ∘ eR.symm ↔ ∀ r : ρ, u r ≤ v r := by
  rw [Pi.le_def]
  exact ⟨fun h r ↦ by simpa using h (eR r), fun h i ↦ h (eR.symm i)⟩

private lemma packHDRLocal_dotProduct {nI nJ : ℕ} (v₁ v₂ : Fin nJ → ℝ)
    (y₁ y₂ : Matrix (Fin nI) (Fin nJ) ℝ) (w₁ w₂ : Fin nI → ℝ) :
    packHDRLocal v₁ y₁ w₁ ⬝ᵥ packHDRLocal v₂ y₂ w₂ =
      v₁ ⬝ᵥ v₂ + (∑ i : Fin nI, ∑ j : Fin nJ, y₁ i j * y₂ i j) + w₁ ⬝ᵥ w₂ := by
  rw [packHDRLocal_def, packHDRLocal_def, comp_symm_dotProduct_agg]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]

private noncomputable def aggFlatIdxEquiv {N : Type*} [Fintype N] [DecidableEq N]
    {T : ScenarioTree N} (agg : StageAggregation T) (nL : ℕ) :
    (agg.VarIdx × Fin nL) ≃ Fin (nL * agg.totalGroups) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, agg.card_varIdx, Fintype.card_fin, mul_comm])

private abbrev RedZRootRowIdx (N : Type*) (nL : ℕ) : Type _ :=
  ((N × Fin nL) ⊕ (N × Fin nL)) ⊕ (N ⊕ (N × Fin nL))

private noncomputable def redZRootRowEquiv (N : Type*) [Fintype N] (nL : ℕ) :
    RedZRootRowIdx N nL ≃ Fin ((Fintype.card N * nL + Fintype.card N * nL) +
      (Fintype.card N + Fintype.card N * nL)) :=
  Fintype.equivFinOfCardEq (by simp [RedZRootRowIdx, Fintype.card_sum, Fintype.card_prod])

private abbrev RedLinkRowIdx (nI nJ : ℕ) : Type :=
  ((Fin nI ⊕ Fin nJ) ⊕ HDRLocalIdx nI nJ) ⊕ (Fin nJ ⊕ Fin nJ)

private def redLinkRowEquiv (nI nJ : ℕ) :
    RedLinkRowIdx nI nJ ≃ Fin (((nI + nJ) + (nJ + nI * nJ + nI)) + (nJ + nJ)) :=
  (((finSumFinEquiv.sumCongr (hdrLocalEquiv nI nJ)).trans finSumFinEquiv).sumCongr
    finSumFinEquiv).trans finSumFinEquiv

namespace HDRProgram

section ReducedMSILP

variable {N : Type*} [Fintype N] [DecidableEq N] {T : ScenarioTree N} {nI nJ nL : ℕ}

/-- Packs an aggregated binary family `zA : agg.VarIdx → Fin nL → α` into a single flat vector
indexed by `Fin (nL * agg.totalGroups)`. -/
noncomputable def packAggZ (agg : StageAggregation T) {α : Type*}
    (zA : agg.VarIdx → Fin nL → α) : Fin (nL * agg.totalGroups) → α :=
  (fun p : agg.VarIdx × Fin nL ↦ zA p.1 p.2) ∘ (aggFlatIdxEquiv agg nL).symm

/-- Unpacks a flat vector `Fin (nL * agg.totalGroups) → α` into an aggregated family
`agg.VarIdx → Fin nL → α`. -/
noncomputable def unpackAggZ (agg : StageAggregation T) {α : Type*}
    (zFlat : Fin (nL * agg.totalGroups) → α) : agg.VarIdx → Fin nL → α :=
  fun idx ℓ ↦ zFlat (aggFlatIdxEquiv agg nL (idx, ℓ))

@[simp]
theorem unpackAggZ_packAggZ (agg : StageAggregation T) {α : Type*}
    (zA : agg.VarIdx → Fin nL → α) :
    unpackAggZ agg (packAggZ agg zA) = zA := by
  ext idx ℓ; simp [packAggZ, unpackAggZ]

@[simp]
theorem packAggZ_unpackAggZ (agg : StageAggregation T) {α : Type*}
    (zFlat : Fin (nL * agg.totalGroups) → α) :
    packAggZ agg (unpackAggZ agg zFlat) = zFlat := by
  ext k
  simp only [packAggZ, unpackAggZ, Function.comp_apply, Prod.mk.eta, Equiv.apply_symm_apply]

@[simp]
theorem intVecToReal_packAggZ (agg : StageAggregation T) (zA : agg.VarIdx → Fin nL → ℤ) :
    intVecToReal (packAggZ agg zA) = packAggZ agg (fun idx ↦ intVecToReal (zA idx)) := by
  ext k; rfl

/-- Lifts a single aggregated integer family `zA : agg.VarIdx → Fin nL → ℤ` to a constant
`unitStageAgg T`-indexed integer family for `toReducedAggMSILP`. -/
noncomputable def liftAggZToUnit (agg : StageAggregation T) (zA : agg.VarIdx → Fin nL → ℤ) :
    (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℤ :=
  fun _ ↦ packAggZ agg zA

@[simp]
theorem unpackAggZ_liftAggZToUnit (agg : StageAggregation T) (zA : agg.VarIdx → Fin nL → ℤ)
    (idx : (unitStageAgg T).VarIdx) :
    unpackAggZ agg (liftAggZToUnit agg zA idx) = zA := by
  simp [liftAggZToUnit]

private noncomputable def redZHRoot (agg : StageAggregation T) :
    Matrix (RedZRootRowIdx N nL) (agg.VarIdx × Fin nL) ℝ :=
  Matrix.of fun r p ↦ match r with
    | Sum.inl (Sum.inl (m, ℓ)) => if agg.phi m = p.1 ∧ ℓ = p.2 then 1 else 0
    | Sum.inl (Sum.inr (m, ℓ)) => if agg.phi m = p.1 ∧ ℓ = p.2 then -1 else 0
    | Sum.inr (Sum.inl m) => if agg.phi m = p.1 then -1 else 0
    | Sum.inr (Sum.inr (m, ℓ)) =>
      if m = T.root then (if agg.phi m = p.1 ∧ ℓ = p.2 then 1 else 0)
      else (if agg.phi m = p.1 ∧ ℓ = p.2 then 1 else 0) -
        (if agg.phi (T.parent m) = p.1 ∧ ℓ = p.2 then 1 else 0)

private def redZgRoot : RedZRootRowIdx N nL → ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => -1
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr _) => 0

private def redZEqMat (k : ℕ) : Matrix (Fin (k + k)) (Fin k) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin k))
    (Matrix.of fun r j ↦ match r with
      | Sum.inl j' => if j' = j then 1 else 0
      | Sum.inr j' => if j' = j then -1 else 0)

private def redLinkCMat : Matrix (RedLinkRowIdx nI nJ) (Fin nJ) ℝ :=
  Matrix.of fun r j' ↦ match r with
    | Sum.inr (Sum.inl j) => if j = j' then 1 else 0
    | Sum.inr (Sum.inr j) => if j = j' then -1 else 0
    | _ => 0

private def redLinkAMat (isRoot : Bool) : Matrix (RedLinkRowIdx nI nJ) (Fin nJ) ℝ :=
  if isRoot then 0 else redLinkCMat

private def redLinkDMat (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) (n : N) :
    Matrix (RedLinkRowIdx nI nJ) (agg.VarIdx × Fin nL) ℝ :=
  Matrix.of fun r p ↦ match r with
    | Sum.inl (Sum.inl (Sum.inr j)) =>
      ((((T.pathNodes n).erase n).filter (fun n' ↦ agg.phi n' = p.1)).card : ℝ) * H.capInc j p.2
    | _ => 0

private def redLinkEMat : Matrix (RedLinkRowIdx nI nJ) (HDRLocalIdx nI nJ) ℝ :=
  Matrix.of fun r u ↦ match r with
    | Sum.inl (Sum.inl (Sum.inl i)) => match u with
      | Sum.inl (Sum.inr (i', _)) => if i = i' then 1 else 0
      | Sum.inr i' => if i = i' then 1 else 0
      | _ => 0
    | Sum.inl (Sum.inl (Sum.inr j)) => match u with
      | Sum.inl (Sum.inl j') => if j = j' then -1 else 0
      | _ => 0
    | Sum.inl (Sum.inr u₀) => if u₀ = u then 1 else 0
    | Sum.inr (Sum.inl j) => match u with
      | Sum.inl (Sum.inl j') => if j = j' then -1 else 0
      | Sum.inl (Sum.inr (_, j')) => if j = j' then 1 else 0
      | _ => 0
    | Sum.inr (Sum.inr j) => match u with
      | Sum.inl (Sum.inl j') => if j = j' then 1 else 0
      | Sum.inl (Sum.inr (_, j')) => if j = j' then -1 else 0
      | _ => 0

private def redLinkbVec (H : HDRProgram N T nI nJ nL) (n : N) : RedLinkRowIdx nI nJ → ℝ
  | Sum.inl (Sum.inl (Sum.inl i)) => H.demand n i
  | Sum.inl (Sum.inl (Sum.inr j)) => -H.initCap j
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inl j) => if n = T.root then H.initInv j else 0
  | Sum.inr (Sum.inr j) => if n = T.root then -H.initInv j else 0

private abbrev redZRowDim (agg : StageAggregation T) (nL : ℕ) (n : N) : ℕ :=
  if n = T.root then
    (Fintype.card N * nL + Fintype.card N * nL) + (Fintype.card N + Fintype.card N * nL)
  else nL * agg.totalGroups + nL * agg.totalGroups

private lemma redZRootRowDim_eq (agg : StageAggregation T) (nL : ℕ) :
    (Fintype.card N * nL + Fintype.card N * nL) + (Fintype.card N + Fintype.card N * nL) =
      redZRowDim agg nL T.root := by
  simp [redZRowDim]

private lemma redZNonRootRowDim_eq (agg : StageAggregation T) (nL : ℕ) {n : N} (hn : n ≠ T.root) :
    nL * agg.totalGroups + nL * agg.totalGroups = redZRowDim agg nL n := by
  simp [redZRowDim, hn]

/-! ### 2. Canonical Reduced `MSILP` Embedding and Bellman Equivalence -/

/-- Reduced aggregated `MSILP` representing `(HDR^A)` with continuous state dimension `nJ`
(inventory `xInv : Fin nJ → ℝ` only) and `xCap` eliminated via `unrolledCapacityReal`. Under
`unitStageAgg T`, its `(P^A)` and `(P^L)` values match repaired `(HDR^A)` and `2SLDR`
(`sec-application.tex`, Sections 4.2–4.3). -/
noncomputable def toReducedAggMSILP (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) :
    MSILP N T nJ (nJ + nI * nJ + nI) (nL * agg.totalGroups) where
  mZ := redZRowDim agg nL
  mX _ := nJ
  mAll _ := ((nI + nJ) + (nJ + nI * nJ + nI)) + (nJ + nJ)
  c n := if n = T.root then
      (fun p ↦ (∑ m ∈ Finset.univ.filter (fun m ↦ agg.phi m = p.1), T.prob m) * H.modCost p.2) ∘
        (aggFlatIdxEquiv agg nL).symm
    else 0
  d _ := H.invCost
  h n := packHDRLocal (H.prodCost n) (H.transCost n) H.shortageCost
  H n :=
    if hn : n = T.root then
      Matrix.reindex
        ((redZRootRowEquiv N nL).trans (finCongr (hn ▸ redZRootRowDim_eq agg nL)))
        (aggFlatIdxEquiv agg nL) (redZHRoot agg)
    else
      Matrix.reindex (finCongr (redZNonRootRowDim_eq agg nL hn)) (Equiv.refl _)
        (redZEqMat (nL * agg.totalGroups))
  G n :=
    if hn : n = T.root then 0
    else
      Matrix.reindex (finCongr (redZNonRootRowDim_eq agg nL hn)) (Equiv.refl _)
        (redZEqMat (nL * agg.totalGroups))
  g n :=
    if hn : n = T.root then
      redZgRoot ∘ ((redZRootRowEquiv N nL).trans (finCongr (hn ▸ redZRootRowDim_eq agg nL))).symm
    else 0
  J _ := 1
  F _ := 0
  f _ := 0
  C _ := Matrix.reindex (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ)) redLinkCMat
  A n := Matrix.reindex (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ)) (redLinkAMat (n = T.root))
  D n := Matrix.reindex (redLinkRowEquiv nI nJ) (aggFlatIdxEquiv agg nL) (H.redLinkDMat agg n)
  B _ := 0
  E _ := Matrix.reindex (redLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) redLinkEMat
  b n := H.redLinkbVec n ∘ (redLinkRowEquiv nI nJ).symm

@[simp]
theorem toReducedAggMSILP_mX (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) (n : N) :
    (H.toReducedAggMSILP agg).mX n = nJ := by rfl

@[simp]
theorem toReducedAggMSILP_mAll (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) (n : N) :
    (H.toReducedAggMSILP agg).mAll n = ((nI + nJ) + (nJ + nI * nJ + nI)) + (nJ + nJ) := by rfl

@[simp]
theorem toReducedAggMSILP_d (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) (n : N) :
    (H.toReducedAggMSILP agg).d n = H.invCost := by rfl

@[simp]
theorem toReducedAggMSILP_h (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) (n : N) :
    (H.toReducedAggMSILP agg).h n =
      packHDRLocal (H.prodCost n) (H.transCost n) H.shortageCost := by rfl

@[simp]
theorem toReducedAggMSILP_c_of_ne_root (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    {n : N} (hn : n ≠ T.root) :
    (H.toReducedAggMSILP agg).c n = 0 := by
  change (if n = T.root then _ else 0) = 0
  simp [hn]

private lemma redZRoot_iff (agg : StageAggregation T) (zFlat : Fin (nL * agg.totalGroups) → ℤ) :
    (let zA := unpackAggZ (α := ℤ) agg zFlat;
      redZgRoot ∘ ((redZRootRowEquiv N nL).trans (finCongr (redZRootRowDim_eq agg nL))).symm ≤
        (Matrix.reindex ((redZRootRowEquiv N nL).trans (finCongr (redZRootRowDim_eq agg nL)))
          (aggFlatIdxEquiv agg nL) (redZHRoot agg)) *ᵥ intVecToReal zFlat ↔
        (∀ n : N, ∑ ℓ, (zA (agg.phi n) ℓ : ℝ) ≤ 1) ∧
        (∀ n : N, n ≠ T.root → ∀ ℓ, zA (agg.phi (T.parent n)) ℓ ≤ zA (agg.phi n) ℓ) ∧
        (∀ n : N, Optimization.IsBinaryVec (intVecToReal (zA (agg.phi n))))) := by
  intro zA
  have hpack : intVecToReal zFlat =
      (fun p : agg.VarIdx × Fin nL ↦ (zA p.1 p.2 : ℝ)) ∘ (aggFlatIdxEquiv agg nL).symm := by
    ext k; simp [zA, unpackAggZ, intVecToReal_apply]
  let eR := (redZRootRowEquiv N nL).trans (finCongr (redZRootRowDim_eq agg nL))
  rw [hpack, reindex_mulVec_comp_symm_agg eR (aggFlatIdxEquiv agg nL) (redZHRoot agg),
    le_comp_symm_iff_agg eR]
  have hpair : ∀ (v : agg.VarIdx) (ℓ : Fin nL),
      ∑ p : agg.VarIdx × Fin nL, (if v = p.1 ∧ ℓ = p.2 then (1 : ℝ) else 0) * (zA p.1 p.2 : ℝ) =
        (zA v ℓ : ℝ) := fun v ℓ ↦ by
    rw [Finset.sum_eq_single (v, ℓ)]
    · simp
    · intro p _ hne
      have : ¬(v = p.1 ∧ ℓ = p.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpair_neg : ∀ (v : agg.VarIdx) (ℓ : Fin nL),
      ∑ p : agg.VarIdx × Fin nL, (if v = p.1 ∧ ℓ = p.2 then (-1 : ℝ) else 0) * (zA p.1 p.2 : ℝ) =
        -(zA v ℓ : ℝ) := fun v ℓ ↦ by
    rw [Finset.sum_eq_single (v, ℓ)]
    · simp
    · intro p _ hne
      have : ¬(v = p.1 ∧ ℓ = p.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrow1 : ∀ (m : N) (ℓ : Fin nL),
      (redZHRoot agg *ᵥ fun p ↦ (zA p.1 p.2 : ℝ)) (Sum.inl (Sum.inl (m, ℓ))) =
        (zA (agg.phi m) ℓ : ℝ) := fun m ℓ ↦ hpair (agg.phi m) ℓ
  have hrow2 : ∀ (m : N) (ℓ : Fin nL),
      (redZHRoot agg *ᵥ fun p ↦ (zA p.1 p.2 : ℝ)) (Sum.inl (Sum.inr (m, ℓ))) =
        -(zA (agg.phi m) ℓ : ℝ) := fun m ℓ ↦ hpair_neg (agg.phi m) ℓ
  have hrow3 : ∀ m : N,
      (redZHRoot agg *ᵥ fun p ↦ (zA p.1 p.2 : ℝ)) (Sum.inr (Sum.inl m)) =
        -∑ ℓ, (zA (agg.phi m) ℓ : ℝ) := fun m ↦ by
    simp only [Matrix.mulVec, dotProduct, redZHRoot, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (agg.phi m)]
    · simp [Finset.sum_neg_distrib]
    · intro idx _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrow4 : ∀ (m : N) (ℓ : Fin nL),
      (redZHRoot agg *ᵥ fun p ↦ (zA p.1 p.2 : ℝ)) (Sum.inr (Sum.inr (m, ℓ))) =
        if m = T.root then (zA (agg.phi m) ℓ : ℝ)
        else (zA (agg.phi m) ℓ : ℝ) - (zA (agg.phi (T.parent m)) ℓ : ℝ) := fun m ℓ ↦ by
    by_cases hm : m = T.root
    · simp only [hm, ↓reduceIte, Matrix.mulVec, dotProduct, redZHRoot, Matrix.of_apply]
      exact hpair (agg.phi T.root) ℓ
    · simp only [hm, ↓reduceIte, Matrix.mulVec, dotProduct, redZHRoot, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib]
      rw [hpair (agg.phi m) ℓ, hpair (agg.phi (T.parent m)) ℓ]
  simp only [Sum.forall, Prod.forall, redZgRoot, hrow1, hrow2, hrow3, hrow4]
  constructor
  · rintro ⟨⟨h0, h1⟩, hsum, hmon⟩
    refine ⟨fun n ↦ by linarith [hsum n], fun n hn ℓ ↦ ?_, fun n ↦
      isBinaryVec_intVecToReal_iff.mpr fun ℓ ↦ ⟨h0 n ℓ, by linarith [h1 n ℓ]⟩⟩
    have hm := hmon n ℓ; simp only [hn, ↓reduceIte] at hm
    exact Int.cast_le (R := ℝ).mp (by linarith)
  · rintro ⟨hsum, hmon, hbin⟩
    have hb := fun n ℓ ↦ isBinaryVec_intVecToReal_iff.mp (hbin n) ℓ
    refine ⟨⟨fun n ℓ ↦ (hb n ℓ).1, fun n ℓ ↦ by linarith [(hb n ℓ).2]⟩,
      fun n ↦ by linarith [hsum n], fun n ℓ ↦ ?_⟩
    by_cases hn : n = T.root
    · simp only [hn, ↓reduceIte]; exact (hb T.root ℓ).1
    · simp only [hn, ↓reduceIte]
      have := Int.cast_le (R := ℝ).mpr (hmon n hn ℓ); linarith

private lemma redZNode_iff (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    {n : N} (hn : n ≠ T.root) (zP zN : Fin (nL * agg.totalGroups) → ℝ) :
    (H.toReducedAggMSILP agg).IsNodeZFeasibleReal n zP zN ↔ zP = zN := by
  rw [MSILP.isNodeZFeasibleReal_def]
  simp only [Pi.le_def, Pi.add_apply]
  simp only [toReducedAggMSILP, hn, ↓reduceDIte, Pi.zero_apply, add_zero]
  let e := finSumFinEquiv.trans (finCongr (redZNonRootRowDim_eq agg nL hn))
  have hre : ∀ v : Fin (nL * agg.totalGroups) → ℝ,
      (Matrix.reindex (finCongr (redZNonRootRowDim_eq agg nL hn)) (Equiv.refl _)
        (redZEqMat (nL * agg.totalGroups))) *ᵥ v =
      (Sum.elim v (-v)) ∘ e.symm := fun v ↦ by
    ext r
    simp only [redZEqMat, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Function.comp_apply, e, Equiv.symm_trans_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    rcases finSumFinEquiv.symm ((finCongr _).symm r) with j | j <;>
      simp [Finset.sum_ite_eq]
  simp only [hre zP, hre zN, Function.comp_apply]
  rw [e.symm.forall_congr_left]
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, neg_le_neg_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ funext fun j ↦ le_antisymm (h1 j) (h2 j),
    fun h ↦ h ▸ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩

private lemma redLinkD_eval (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) (n : N)
    (zAReal : agg.VarIdx → Fin nL → ℝ) :
    let dvec := H.redLinkDMat agg n *ᵥ fun p : agg.VarIdx × Fin nL ↦ zAReal p.1 p.2
    (∀ i, dvec (Sum.inl (Sum.inl (Sum.inl i))) = 0) ∧
    (∀ j, dvec (Sum.inl (Sum.inl (Sum.inr j))) =
      ∑ n' ∈ (T.pathNodes n).erase n, (H.capInc *ᵥ zAReal (agg.phi n')) j) ∧
    (∀ u, dvec (Sum.inl (Sum.inr u)) = 0) ∧
    (∀ j, dvec (Sum.inr (Sum.inl j)) = 0) ∧
    (∀ j, dvec (Sum.inr (Sum.inr j)) = 0) := by
  refine ⟨fun _ ↦ by simp [Matrix.mulVec, dotProduct, redLinkDMat], fun j ↦ ?_,
    fun _ ↦ by simp [Matrix.mulVec, dotProduct, redLinkDMat],
    fun _ ↦ by simp [Matrix.mulVec, dotProduct, redLinkDMat],
    fun _ ↦ by simp [Matrix.mulVec, dotProduct, redLinkDMat]⟩
  simp only [Matrix.mulVec, dotProduct, redLinkDMat, Matrix.of_apply, Fintype.sum_prod_type]
  have hfiber : ∀ idx : agg.VarIdx,
      ∑ ℓ : Fin nL,
        ((((T.pathNodes n).erase n).filter (fun n' ↦ agg.phi n' = idx)).card : ℝ) *
          H.capInc j ℓ * zAReal idx ℓ =
      ∑ n' ∈ ((T.pathNodes n).erase n).filter (fun n' ↦ agg.phi n' = idx),
        ∑ ℓ : Fin nL, H.capInc j ℓ * zAReal (agg.phi n') ℓ := fun idx ↦ by
    have hconst : ∑ n' ∈ ((T.pathNodes n).erase n).filter (fun n' ↦ agg.phi n' = idx),
        ∑ ℓ : Fin nL, H.capInc j ℓ * zAReal (agg.phi n') ℓ =
      ∑ n' ∈ ((T.pathNodes n).erase n).filter (fun n' ↦ agg.phi n' = idx),
        ∑ ℓ : Fin nL, H.capInc j ℓ * zAReal idx ℓ :=
      Finset.sum_congr rfl fun n' hn' ↦ by rw [(Finset.mem_filter.mp hn').2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [Finset.sum_congr rfl fun idx _ ↦ hfiber idx]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private lemma redLinkCE_eval (xI v : Fin nJ → ℝ) (y : Matrix (Fin nI) (Fin nJ) ℝ)
    (w : Fin nI → ℝ) :
    let rhs := redLinkCMat *ᵥ xI +
      redLinkEMat *ᵥ Sum.elim (Sum.elim v (fun p ↦ y p.1 p.2)) w
    (∀ i, rhs (Sum.inl (Sum.inl (Sum.inl i))) = (∑ j, y i j) + w i) ∧
    (∀ j, rhs (Sum.inl (Sum.inl (Sum.inr j))) = -v j) ∧
    (∀ u, rhs (Sum.inl (Sum.inr u)) = Sum.elim (Sum.elim v (fun p ↦ y p.1 p.2)) w u) ∧
    (∀ j, rhs (Sum.inr (Sum.inl j)) = xI j - v j + ∑ i, y i j) ∧
    (∀ j, rhs (Sum.inr (Sum.inr j)) = -(xI j - v j + ∑ i, y i j)) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun u ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, redLinkCMat, redLinkEMat, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    congr 1; rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
  · simp [Pi.add_apply, Matrix.mulVec, dotProduct, redLinkCMat, redLinkEMat, Fintype.sum_sum_type]
  · simp [Pi.add_apply, Matrix.mulVec, dotProduct, redLinkCMat, redLinkEMat, Finset.sum_ite_eq]
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, redLinkCMat, redLinkEMat, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, ite_mul, one_mul, neg_one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, redLinkCMat, redLinkEMat, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, ite_mul, one_mul, neg_one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]
    ring

private lemma redLinkRoot_iff (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    (xInvR vR : Fin nJ → ℝ) (yR : Matrix (Fin nI) (Fin nJ) ℝ) (wR : Fin nI → ℝ)
    (zAReal : agg.VarIdx → Fin nL → ℝ) :
    H.redLinkbVec T.root ∘ (redLinkRowEquiv nI nJ).symm ≤
      (Matrix.reindex (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ)) redLinkCMat) *ᵥ xInvR +
      (Matrix.reindex (redLinkRowEquiv nI nJ) (aggFlatIdxEquiv agg nL)
        (H.redLinkDMat agg T.root)) *ᵥ packAggZ agg zAReal +
      (Matrix.reindex (redLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) redLinkEMat) *ᵥ
        packHDRLocal vR yR wR ↔
      (∀ i, H.demand T.root i ≤ (∑ j, yR i j) + wR i) ∧
      (∀ j, xInvR j = H.initInv j - (∑ i, yR i j) + vR j) ∧
      (∀ j, vR j ≤ H.initCap j) ∧
      (∀ j, 0 ≤ vR j) ∧ (∀ i, 0 ≤ wR i) ∧ (∀ i j, 0 ≤ yR i j) := by
  rw [packHDRLocal_def]
  have hC := reindex_mulVec_comp_symm_agg (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ))
    redLinkCMat xInvR
  have hD := reindex_mulVec_comp_symm_agg (redLinkRowEquiv nI nJ) (aggFlatIdxEquiv agg nL)
    (H.redLinkDMat agg T.root) (fun p ↦ zAReal p.1 p.2)
  have hE := reindex_mulVec_comp_symm_agg (redLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ)
    redLinkEMat (Sum.elim (Sum.elim vR (fun p ↦ yR p.1 p.2)) wR)
  change H.redLinkbVec T.root ∘ (redLinkRowEquiv nI nJ).symm ≤
    (Matrix.reindex (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ)) redLinkCMat) *ᵥ
      (xInvR ∘ (Equiv.refl (Fin nJ)).symm) +
    (Matrix.reindex (redLinkRowEquiv nI nJ) (aggFlatIdxEquiv agg nL)
      (H.redLinkDMat agg T.root)) *ᵥ
      ((fun p ↦ zAReal p.1 p.2) ∘ (aggFlatIdxEquiv agg nL).symm) +
    (Matrix.reindex (redLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) redLinkEMat) *ᵥ
      (Sum.elim (Sum.elim vR (fun p ↦ yR p.1 p.2)) wR ∘ (hdrLocalEquiv nI nJ).symm) ↔ _
  rw [hC, hD, hE]
  have hR : (redLinkCMat *ᵥ xInvR) ∘ (redLinkRowEquiv nI nJ).symm +
      (H.redLinkDMat agg T.root *ᵥ fun p ↦ zAReal p.1 p.2) ∘ (redLinkRowEquiv nI nJ).symm +
      (redLinkEMat *ᵥ Sum.elim (Sum.elim vR (fun p ↦ yR p.1 p.2)) wR) ∘
        (redLinkRowEquiv nI nJ).symm =
      (redLinkCMat *ᵥ xInvR +
        redLinkEMat *ᵥ Sum.elim (Sum.elim vR (fun p ↦ yR p.1 p.2)) wR +
        H.redLinkDMat agg T.root *ᵥ fun p ↦ zAReal p.1 p.2) ∘
        (redLinkRowEquiv nI nJ).symm := by
    ext r; simp only [Pi.add_apply, Function.comp_apply]; ring
  rw [hR, le_comp_symm_iff_agg]
  obtain ⟨hdem, hprod, hloc, heqp, heqn⟩ := redLinkCE_eval xInvR vR yR wR
  obtain ⟨hD1, hD2, hD3, hD4, hD5⟩ := H.redLinkD_eval agg T.root zAReal
  simp only [T.pathNodes_root, Finset.erase_singleton, Finset.sum_empty] at hD2
  simp only [Sum.forall, Prod.forall, Pi.add_apply, redLinkbVec, ↓reduceIte]
  simp only [← Pi.add_apply, hdem, hprod, hloc, heqp, heqn, hD1, hD2, hD3, hD4, hD5, add_zero,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨⟨hd, hp⟩, ⟨hv, hy⟩, hw⟩, hi1, hi2⟩
    exact ⟨hd, fun j ↦ by linarith [hi1 j, hi2 j], fun j ↦ by linarith [hp j], hv, hw, hy⟩
  · rintro ⟨hd, hi, hp, hv, hw, hy⟩
    exact ⟨⟨⟨hd, fun j ↦ by linarith [hp j]⟩, ⟨hv, hy⟩, hw⟩,
      fun j ↦ by linarith [hi j], fun j ↦ by linarith [hi j]⟩

private lemma redLinkNode_iff (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    {n : N} (hn : n ≠ T.root) (xInvP xInvN vN : Fin nJ → ℝ) (yN : Matrix (Fin nI) (Fin nJ) ℝ)
    (wN : Fin nI → ℝ) (zP zN : Fin (nL * agg.totalGroups) → ℝ) :
    (Matrix.reindex (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ)) (redLinkAMat (n = T.root))) *ᵥ
        xInvP +
      (0 : Matrix _ (Fin (nL * agg.totalGroups)) ℝ) *ᵥ zP +
      H.redLinkbVec n ∘ (redLinkRowEquiv nI nJ).symm ≤
      (Matrix.reindex (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ)) redLinkCMat) *ᵥ xInvN +
      (Matrix.reindex (redLinkRowEquiv nI nJ) (aggFlatIdxEquiv agg nL) (H.redLinkDMat agg n)) *ᵥ
        zN +
      (Matrix.reindex (redLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) redLinkEMat) *ᵥ
        packHDRLocal vN yN wN ↔
      (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
      (∀ j, xInvN j = xInvP j - (∑ i, yN i j) + vN j) ∧
      (∀ j, vN j ≤ H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n,
        (H.capInc *ᵥ unpackAggZ agg zN (agg.phi n')) j) ∧
      (∀ j, 0 ≤ vN j) ∧ (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j) := by
  let zAReal := unpackAggZ agg zN
  have hzpack : zN = (fun p : agg.VarIdx × Fin nL ↦ zAReal p.1 p.2) ∘
      (aggFlatIdxEquiv agg nL).symm := (packAggZ_unpackAggZ agg zN).symm
  rw [Matrix.zero_mulVec, add_zero, packHDRLocal_def, hzpack]
  have hA := reindex_mulVec_comp_symm_agg (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ))
    (redLinkAMat (n = T.root)) xInvP
  have hC := reindex_mulVec_comp_symm_agg (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ))
    redLinkCMat xInvN
  have hD := reindex_mulVec_comp_symm_agg (redLinkRowEquiv nI nJ) (aggFlatIdxEquiv agg nL)
    (H.redLinkDMat agg n) (fun p ↦ zAReal p.1 p.2)
  have hE := reindex_mulVec_comp_symm_agg (redLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ)
    redLinkEMat (Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN)
  change (Matrix.reindex (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ))
      (redLinkAMat (n = T.root))) *ᵥ
      (xInvP ∘ (Equiv.refl (Fin nJ)).symm) + H.redLinkbVec n ∘ (redLinkRowEquiv nI nJ).symm ≤
    (Matrix.reindex (redLinkRowEquiv nI nJ) (Equiv.refl (Fin nJ)) redLinkCMat) *ᵥ
      (xInvN ∘ (Equiv.refl (Fin nJ)).symm) +
    (Matrix.reindex (redLinkRowEquiv nI nJ) (aggFlatIdxEquiv agg nL) (H.redLinkDMat agg n)) *ᵥ
      ((fun p ↦ zAReal p.1 p.2) ∘ (aggFlatIdxEquiv agg nL).symm) +
    (Matrix.reindex (redLinkRowEquiv nI nJ) (hdrLocalEquiv nI nJ) redLinkEMat) *ᵥ
      (Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN ∘ (hdrLocalEquiv nI nJ).symm) ↔ _
  rw [hA, hC, hD, hE]
  have hL : (redLinkAMat (n = T.root) *ᵥ xInvP) ∘ (redLinkRowEquiv nI nJ).symm +
      H.redLinkbVec n ∘ (redLinkRowEquiv nI nJ).symm =
      (redLinkAMat (n = T.root) *ᵥ xInvP + H.redLinkbVec n) ∘ (redLinkRowEquiv nI nJ).symm := rfl
  have hR : (redLinkCMat *ᵥ xInvN) ∘ (redLinkRowEquiv nI nJ).symm +
      (H.redLinkDMat agg n *ᵥ fun p ↦ zAReal p.1 p.2) ∘ (redLinkRowEquiv nI nJ).symm +
      (redLinkEMat *ᵥ Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN) ∘
        (redLinkRowEquiv nI nJ).symm =
      (redLinkCMat *ᵥ xInvN +
        redLinkEMat *ᵥ Sum.elim (Sum.elim vN (fun p ↦ yN p.1 p.2)) wN +
        H.redLinkDMat agg n *ᵥ fun p ↦ zAReal p.1 p.2) ∘
        (redLinkRowEquiv nI nJ).symm := by
    ext r; simp only [Pi.add_apply, Function.comp_apply]; ring
  rw [hL, hR, le_comp_symm_iff_agg]
  have hdec : decide (n = T.root) = false := decide_eq_false hn
  rw [hdec]
  obtain ⟨hdem, hprod, hloc, heqp, heqn⟩ := redLinkCE_eval xInvN vN yN wN
  obtain ⟨hD1, hD2, hD3, hD4, hD5⟩ := H.redLinkD_eval agg n zAReal
  have hA_inl : ∀ r : (Fin nI ⊕ Fin nJ) ⊕ HDRLocalIdx nI nJ,
      (redLinkAMat (nI := nI) false *ᵥ xInvP) (Sum.inl r) = 0 := fun r ↦ by
    simp [Matrix.mulVec, dotProduct, redLinkAMat, redLinkCMat]
  have hAp : ∀ j, (redLinkAMat (nI := nI) false *ᵥ xInvP) (Sum.inr (Sum.inl j)) = xInvP j :=
    fun j ↦ by simp [Matrix.mulVec, dotProduct, redLinkAMat, redLinkCMat]
  have hAn : ∀ j, (redLinkAMat (nI := nI) false *ᵥ xInvP) (Sum.inr (Sum.inr j)) = -xInvP j :=
    fun j ↦ by simp [Matrix.mulVec, dotProduct, redLinkAMat, redLinkCMat]
  simp only [Sum.forall, Prod.forall, Pi.add_apply, redLinkbVec, hn, ↓reduceIte, hA_inl, hAp, hAn,
    zero_add, add_zero]
  simp only [← Pi.add_apply, hdem, hprod, hloc, heqp, heqn, hD1, hD2, hD3, hD4, hD5, add_zero,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨⟨hd, hp⟩, ⟨hv, hy⟩, hw⟩, hi1, hi2⟩
    have hp' : ∀ j, -H.initCap j ≤ -vN j + ∑ n' ∈ (T.pathNodes n).erase n,
        (H.capInc *ᵥ unpackAggZ agg zN (agg.phi n')) j := fun j ↦ by
      simpa only [zAReal] using hp j
    rw [hzpack] at hp'
    exact ⟨hd, fun j ↦ by linarith [hi1 j, hi2 j], fun j ↦ by linarith [hp' j], hv, hw, hy⟩
  · rintro ⟨hd, hi, hp, hv, hw, hy⟩
    have hp' : ∀ j, vN j ≤ H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n,
        (H.capInc *ᵥ zAReal (agg.phi n')) j := fun j ↦ by
      simpa only [← hzpack, zAReal] using hp j
    exact ⟨⟨⟨hd, fun j ↦ by linarith [hp' j]⟩, ⟨hv, hy⟩, hw⟩,
      fun j ↦ by linarith [hi j], fun j ↦ by linarith [hi j]⟩

/-- First-stage feasibility characterization of `H.toReducedAggMSILP agg` under `unitStageAgg T`. -/
theorem toReducedAggMSILP_isAggFirstStageFeasible_iff (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) (xInvR : Fin nJ → ℝ) (yR : Fin (nJ + nI * nJ + nI) → ℝ)
    (zU : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℤ) :
    (H.toReducedAggMSILP agg).IsAggFirstStageFeasible (unitStageAgg T) xInvR yR zU ↔
      H.IsRepairedHDRAggFirstStageFeasible agg xInvR (unpackHDRProd yR) (unpackHDRTrans yR)
        (unpackHDRShort yR) (unpackAggZ agg (zU ((unitStageAgg T).phi T.root))) ∧
      ∀ n : N, zU ((unitStageAgg T).phi n) = zU ((unitStageAgg T).phi T.root) := by
  rw [MSILP.isAggFirstStageFeasible_def, MSILP.isRootFeasible_def, MSILP.isRootFeasibleReal_def,
    H.isRepairedHDRAggFirstStageFeasible_def]
  have hZconst : (∀ n, n ≠ T.root →
      (H.toReducedAggMSILP agg).IsNodeZFeasibleReal n
        (intVecToReal (zU ((unitStageAgg T).phi (T.parent n))))
        (intVecToReal (zU ((unitStageAgg T).phi n)))) ↔
      ∀ n : N, zU ((unitStageAgg T).phi n) = zU ((unitStageAgg T).phi T.root) := by
    constructor
    · intro h n
      suffices ∀ s : ℕ, ∀ m : N, (T.stage m).val = s →
          zU ((unitStageAgg T).phi m) = zU ((unitStageAgg T).phi T.root) from
        this (T.stage n).val n rfl
      intro s
      induction s with
      | zero =>
        intro m hm; rw [T.stage_val_eq_zero_iff.mp hm]
      | succ s ih =>
        intro m hm
        have hne : m ≠ T.root := fun hr ↦ by rw [hr, T.stage_root_val] at hm; omega
        have hpar : (T.stage (T.parent m)).val = s := by have := T.stage_parent m hne; omega
        have heqR := (H.redZNode_iff agg hne _ _).mp (h m hne)
        have heqZ : zU ((unitStageAgg T).phi (T.parent m)) = zU ((unitStageAgg T).phi m) := by
          ext k; exact Int.cast_inj.mp (congrFun heqR k)
        exact heqZ.symm.trans (ih (T.parent m) hpar)
    · intro h n hn
      rw [H.redZNode_iff agg hn, h (T.parent n), h n]
  have hrootZ : (H.toReducedAggMSILP agg).g T.root ≤
      (H.toReducedAggMSILP agg).H T.root *ᵥ
        intVecToReal (zU ((unitStageAgg T).phi T.root)) ↔
      (∀ n : N, ∑ ℓ, (unpackAggZ (α := ℤ) agg (zU ((unitStageAgg T).phi T.root))
          (agg.phi n) ℓ : ℝ) ≤ 1) ∧
      (∀ n : N, n ≠ T.root → ∀ ℓ,
        unpackAggZ agg (zU ((unitStageAgg T).phi T.root)) (agg.phi (T.parent n)) ℓ ≤
          unpackAggZ agg (zU ((unitStageAgg T).phi T.root)) (agg.phi n) ℓ) ∧
      (∀ n : N, Optimization.IsBinaryVec
        (intVecToReal (unpackAggZ agg (zU ((unitStageAgg T).phi T.root)) (agg.phi n)))) := by
    simp only [toReducedAggMSILP, ↓reduceDIte]
    exact redZRoot_iff agg (zU ((unitStageAgg T).phi T.root))
  have hrootX : (H.toReducedAggMSILP agg).f T.root ≤
      (H.toReducedAggMSILP agg).J T.root *ᵥ xInvR ↔ ∀ j, 0 ≤ xInvR j := by
    rw [Pi.le_def]
    simp only [toReducedAggMSILP, Pi.zero_apply, Matrix.one_mulVec]
  have hrootL : (H.toReducedAggMSILP agg).b T.root ≤
      (H.toReducedAggMSILP agg).C T.root *ᵥ xInvR +
      (H.toReducedAggMSILP agg).D T.root *ᵥ intVecToReal (zU ((unitStageAgg T).phi T.root)) +
      (H.toReducedAggMSILP agg).E T.root *ᵥ yR ↔
      (∀ i, H.demand T.root i ≤ (∑ j, unpackHDRTrans yR i j) + unpackHDRShort yR i) ∧
      (∀ j, xInvR j = H.initInv j - (∑ i, unpackHDRTrans yR i j) + unpackHDRProd yR j) ∧
      (∀ j, unpackHDRProd yR j ≤ H.initCap j) ∧
      (∀ j, 0 ≤ unpackHDRProd yR j) ∧ (∀ i, 0 ≤ unpackHDRShort yR i) ∧
      (∀ i j, 0 ≤ unpackHDRTrans yR i j) := by
    have hL := H.redLinkRoot_iff agg xInvR (unpackHDRProd yR) (unpackHDRTrans yR)
      (unpackHDRShort yR) (fun idx ↦ intVecToReal (unpackAggZ agg
        (zU ((unitStageAgg T).phi T.root)) idx))
    rw [packHDRLocal_unpack, ← intVecToReal_packAggZ, packAggZ_unpackAggZ] at hL
    exact hL
  rw [hZconst, hrootZ, hrootX, hrootL]
  tauto

/-- Non-root continuous node feasibility characterization of `H.toReducedAggMSILP agg`. -/
theorem toReducedAggMSILP_isNodeContFeasible_iff (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) {n : N} (hn : n ≠ T.root)
    (xInvP xInvN : Fin nJ → ℝ) (zP zN : Fin (nL * agg.totalGroups) → ℝ)
    (yN : Fin (nJ + nI * nJ + nI) → ℝ) :
    (H.toReducedAggMSILP agg).IsNodeContFeasible n xInvP zP zN xInvN yN ↔
      H.IsRepairedHDRAggNodeFeasible agg n xInvP (unpackAggZ agg zN) xInvN
        (unpackHDRProd yN) (unpackHDRTrans yN) (unpackHDRShort yN) := by
  rw [MSILP.isNodeContFeasible_def, H.isRepairedHDRAggNodeFeasible_def]
  have hx : (H.toReducedAggMSILP agg).F n *ᵥ xInvP + (H.toReducedAggMSILP agg).f n ≤
      (H.toReducedAggMSILP agg).J n *ᵥ xInvN ↔ ∀ j, 0 ≤ xInvN j := by
    simp only [Pi.le_def, Pi.add_apply]
    simp only [toReducedAggMSILP, Matrix.zero_mulVec, Pi.zero_apply, zero_add, Matrix.one_mulVec]
  have hL := H.redLinkNode_iff agg hn xInvP xInvN (unpackHDRProd yN) (unpackHDRTrans yN)
    (unpackHDRShort yN) zP zN
  rw [packHDRLocal_unpack] at hL
  have hlink : (H.toReducedAggMSILP agg).A n *ᵥ xInvP + (H.toReducedAggMSILP agg).B n *ᵥ zP +
      (H.toReducedAggMSILP agg).b n ≤
      (H.toReducedAggMSILP agg).C n *ᵥ xInvN + (H.toReducedAggMSILP agg).D n *ᵥ zN +
      (H.toReducedAggMSILP agg).E n *ᵥ yN ↔ _ := hL
  rw [hx, hlink]; tauto

/-- Continuous stage cost equality for `H.toReducedAggMSILP agg`. -/
theorem toReducedAggMSILP_nodeContCost_eq (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    (n : N) (xInvN : Fin nJ → ℝ) (yN : Fin (nJ + nI * nJ + nI) → ℝ) :
    (H.toReducedAggMSILP agg).nodeContCost n xInvN yN =
      H.hdrNodeContCost n xInvN (unpackHDRProd yN) (unpackHDRTrans yN) (unpackHDRShort yN) := by
  rw [MSILP.nodeContCost_def, toReducedAggMSILP_d, toReducedAggMSILP_h, H.hdrNodeContCost_eq_dot,
    packHDRLocal_unpack]

/-- Root modality cost equality for `H.toReducedAggMSILP agg`. -/
theorem toReducedAggMSILP_rootModCost_eq (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    (zFlat : Fin (nL * agg.totalGroups) → ℤ) :
    (H.toReducedAggMSILP agg).c T.root ⬝ᵥ intVecToReal zFlat =
      ∑ n : N, T.prob n *
        ∑ ℓ, (unpackAggZ (α := ℤ) agg zFlat (agg.phi n) ℓ : ℝ) * H.modCost ℓ := by
  have hpack : intVecToReal zFlat =
      (fun p : agg.VarIdx × Fin nL ↦ (unpackAggZ (α := ℤ) agg zFlat p.1 p.2 : ℝ)) ∘
        (aggFlatIdxEquiv agg nL).symm := by
    ext k; simp [unpackAggZ, intVecToReal_apply]
  have hc : (H.toReducedAggMSILP agg).c T.root =
      (fun p ↦ (∑ m ∈ Finset.univ.filter (fun m ↦ agg.phi m = p.1), T.prob m) *
        H.modCost p.2) ∘ (aggFlatIdxEquiv agg nL).symm := by
    simp only [toReducedAggMSILP, ↓reduceIte]
  rw [hc, hpack, comp_symm_dotProduct_agg]
  simp only [dotProduct, Fintype.sum_prod_type]
  have hfiber : ∀ idx : agg.VarIdx,
      ∑ ℓ : Fin nL, (∑ m ∈ Finset.univ.filter (fun m ↦ agg.phi m = idx), T.prob m) *
        H.modCost ℓ * (unpackAggZ (α := ℤ) agg zFlat idx ℓ : ℝ) =
      ∑ m ∈ Finset.univ.filter (fun m ↦ agg.phi m = idx),
        T.prob m * ∑ ℓ : Fin nL, (unpackAggZ (α := ℤ) agg zFlat (agg.phi m) ℓ : ℝ) *
          H.modCost ℓ := by
    intro idx
    have hconst : ∀ m ∈ Finset.univ.filter (fun m ↦ agg.phi m = idx),
        T.prob m * ∑ ℓ : Fin nL, (unpackAggZ (α := ℤ) agg zFlat (agg.phi m) ℓ : ℝ) *
          H.modCost ℓ =
        T.prob m * ∑ ℓ : Fin nL, (unpackAggZ (α := ℤ) agg zFlat idx ℓ : ℝ) * H.modCost ℓ :=
      fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [Finset.sum_congr rfl fun idx _ ↦ hfiber idx]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Exact cost-to-go equivalence between `H.toReducedAggMSILP agg` (under `unitStageAgg T`) and
`H.repairedHDRAggCostToGo agg` whenever the flat binary vector is constant across nodes. -/
theorem toReducedAggMSILP_aggCostToGo_eq (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T)
    {n : N} (hn : n ≠ T.root) (xInvPar : Fin nJ → ℝ) (zAReal : agg.VarIdx → Fin nL → ℝ) :
    (H.toReducedAggMSILP agg).aggCostToGo (unitStageAgg T) n xInvPar
        (fun _ ↦ packAggZ agg zAReal) =
      H.repairedHDRAggCostToGo agg n xInvPar zAReal := by
  suffices ∀ d : ℕ, ∀ m : N, m ≠ T.root → T.horizon - 1 - (T.stage m).val = d →
      ∀ xIP : Fin nJ → ℝ,
        (H.toReducedAggMSILP agg).aggCostToGo (unitStageAgg T) m xIP
            (fun _ ↦ packAggZ agg zAReal) =
          H.repairedHDRAggCostToGo agg m xIP zAReal from
    this _ n hn rfl xInvPar
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hm hd xIP
    rw [MSILP.aggCostToGo_def, H.repairedHDRAggCostToGo_def]
    congr 1; ext val; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨xIN, yN, hf, rfl⟩
      rw [H.toReducedAggMSILP_isNodeContFeasible_iff agg hm, unpackAggZ_packAggZ] at hf
      refine ⟨xIN, unpackHDRProd yN, unpackHDRTrans yN, unpackHDRShort yN, hf, ?_⟩
      rw [H.toReducedAggMSILP_nodeContCost_eq agg m xIN yN]
      congr 1
      refine upperSum_congr rfl fun n' hn' ↦ ?_
      have hlt : T.horizon - 1 - (T.stage n').val < d := by
        have h1 := T.stage_of_mem_children hn'
        have h2 := T.stage_lt_horizon_of_mem_children hn'
        omega
      rw [ih _ hlt n' (T.mem_children.mp hn').1 rfl xIN]
    · rintro ⟨xIN, vN, yN, wN, hf, rfl⟩
      refine ⟨xIN, packHDRLocal vN yN wN, ?_, ?_⟩
      · rw [H.toReducedAggMSILP_isNodeContFeasible_iff agg hm, unpackAggZ_packAggZ,
          unpackHDRProd_packHDRLocal, unpackHDRTrans_packHDRLocal, unpackHDRShort_packHDRLocal]
        exact hf
      · rw [H.toReducedAggMSILP_nodeContCost_eq agg m xIN, unpackHDRProd_packHDRLocal,
          unpackHDRTrans_packHDRLocal, unpackHDRShort_packHDRLocal]
        congr 1
        refine upperSum_congr rfl fun n' hn' ↦ ?_
        have hlt : T.horizon - 1 - (T.stage n').val < d := by
          have h1 := T.stage_of_mem_children hn'
          have h2 := T.stage_lt_horizon_of_mem_children hn'
          omega
        rw [ih _ hlt n' (T.mem_children.mp hn').1 rfl xIN]

/-- Exact nested root-value equivalence between `H.toReducedAggMSILP agg` (under `unitStageAgg T`)
and `H.repairedHDRAggVal agg`. -/
theorem toReducedAggMSILP_aggRootVal_eq_repairedHDRAggVal (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) :
    (H.toReducedAggMSILP agg).aggRootVal (unitStageAgg T) = H.repairedHDRAggVal agg := by
  rw [MSILP.aggRootVal_def, H.repairedHDRAggVal_def]
  congr 1; ext val; simp only [Set.mem_ofPred_eq]
  have hsumC : ∀ zU : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℤ,
      ∑ n : N, T.prob n *
        ((H.toReducedAggMSILP agg).c n ⬝ᵥ intVecToReal (zU ((unitStageAgg T).phi n))) =
      ∑ n : N, T.prob n *
        ∑ ℓ, (unpackAggZ (α := ℤ) agg (zU ((unitStageAgg T).phi T.root))
          (agg.phi n) ℓ : ℝ) * H.modCost ℓ := fun zU ↦ by
    rw [Finset.sum_eq_single T.root]
    · rw [T.prob_root, one_mul, H.toReducedAggMSILP_rootModCost_eq agg]
    · intro n _ hn; rw [H.toReducedAggMSILP_c_of_ne_root agg hn, zero_dotProduct, mul_zero]
    · intro h; exact (h (Finset.mem_univ T.root)).elim
  constructor
  · rintro ⟨xIR, yR, zU, hf, rfl⟩
    obtain ⟨hfs, hconst⟩ := (H.toReducedAggMSILP_isAggFirstStageFeasible_iff agg _ _ _).mp hf
    let zA := unpackAggZ agg (zU ((unitStageAgg T).phi T.root))
    refine ⟨xIR, unpackHDRProd yR, unpackHDRTrans yR, unpackHDRShort yR, zA, hfs, ?_⟩
    rw [hsumC zU, H.toReducedAggMSILP_nodeContCost_eq agg T.root xIR yR]
    congr 1
    refine upperSum_congr rfl fun n hn ↦ ?_
    have hzfun : (fun idx : (unitStageAgg T).VarIdx ↦ intVecToReal (zU idx)) =
        fun _ ↦ packAggZ agg (fun idx ↦ intVecToReal (zA idx)) := by
      ext ⟨t, ⟨k, hk⟩⟩ i
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      obtain ⟨m, hm⟩ := T.stageNodes_nonempty t
      have hphi : (⟨t, ⟨k, hk⟩⟩ : (unitStageAgg T).VarIdx) = (unitStageAgg T).phi m := by
        subst hk0
        exact Sigma.ext (T.mem_stageNodes.mp hm).symm (heq_of_eq rfl)
      rw [hphi, hconst m, ← intVecToReal_packAggZ, packAggZ_unpackAggZ]
    rw [hzfun, H.toReducedAggMSILP_aggCostToGo_eq agg (T.mem_children.mp hn).1 xIR]
  · rintro ⟨xIR, vR, yR, wR, zA, hf, rfl⟩
    refine ⟨xIR, packHDRLocal vR yR wR, liftAggZToUnit agg zA, ?_, ?_⟩
    · rw [H.toReducedAggMSILP_isAggFirstStageFeasible_iff agg, unpackHDRProd_packHDRLocal,
        unpackHDRTrans_packHDRLocal, unpackHDRShort_packHDRLocal, unpackAggZ_liftAggZToUnit]
      exact ⟨hf, fun _ ↦ rfl⟩
    · rw [hsumC (liftAggZToUnit agg zA), unpackAggZ_liftAggZToUnit,
        H.toReducedAggMSILP_nodeContCost_eq agg T.root xIR, unpackHDRProd_packHDRLocal,
        unpackHDRTrans_packHDRLocal, unpackHDRShort_packHDRLocal]
      congr 1
      refine upperSum_congr rfl fun n hn ↦ ?_
      have hzfun : (fun idx : (unitStageAgg T).VarIdx ↦
          intVecToReal (liftAggZToUnit agg zA idx)) =
          fun _ ↦ packAggZ agg (fun idx ↦ intVecToReal (zA idx)) := by
        ext idx k; rw [liftAggZToUnit, intVecToReal_packAggZ]
      rw [hzfun, H.toReducedAggMSILP_aggCostToGo_eq agg (T.mem_children.mp hn).1 xIR]

/-- Exact extensive-form optimal value equivalence between `H.toReducedAggMSILP agg` (under
`unitStageAgg T`) and `H.repairedHDRAggExtensiveVal agg`. -/
theorem toReducedAggMSILP_aggExtensiveVal_eq_repairedHDRAggExtensiveVal
    (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) :
    (H.toReducedAggMSILP agg).aggExtensiveVal (unitStageAgg T) =
      H.repairedHDRAggExtensiveVal agg := by
  rw [MSILP.aggExtensiveVal_def, H.repairedHDRAggExtensiveVal_def]
  congr 1; ext val; simp only [Set.mem_ofPred_eq]
  have hobj_eq : ∀ pol : AggMSILPPolicy N (unitStageAgg T) nJ (nJ + nI * nJ + nI)
      (nL * agg.totalGroups),
      (H.toReducedAggMSILP agg).aggExtensiveObj (unitStageAgg T) pol =
        H.repairedHDRAggObj agg
          ⟨pol.x, fun n ↦ unpackHDRProd (pol.y n), fun n ↦ unpackHDRTrans (pol.y n),
            fun n ↦ unpackHDRShort (pol.y n),
            unpackAggZ agg (pol.zA ((unitStageAgg T).phi T.root))⟩ := fun pol ↦ by
    rw [MSILP.aggExtensiveObj_def, H.repairedHDRAggObj_def]
    have hsplit : ∑ n : N, T.prob n * (H.toReducedAggMSILP agg).nodeStageCost n (pol.x n)
          (pol.y n) (pol.zA ((unitStageAgg T).phi n)) =
        (∑ n : N, T.prob n * ((H.toReducedAggMSILP agg).c n ⬝ᵥ
          intVecToReal (pol.zA ((unitStageAgg T).phi n)))) +
        ∑ n : N, T.prob n * (H.toReducedAggMSILP agg).nodeContCost n (pol.x n) (pol.y n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [MSILP.nodeStageCost_def, mul_add]
    rw [hsplit, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [H.toReducedAggMSILP_nodeContCost_eq agg n]
    · rw [Finset.sum_eq_single T.root]
      · rw [T.prob_root, one_mul, H.toReducedAggMSILP_rootModCost_eq agg]
      · intro n _ hn; rw [H.toReducedAggMSILP_c_of_ne_root agg hn, zero_dotProduct, mul_zero]
      · intro h; exact (h (Finset.mem_univ T.root)).elim
  constructor
  · rintro ⟨pol, hf, rfl⟩
    obtain ⟨hfs, hnodes⟩ := (MSILP.isAggExtensiveFeasible_def _ _ _).mp hf
    obtain ⟨hfsH, hconst⟩ := (H.toReducedAggMSILP_isAggFirstStageFeasible_iff agg _ _ _).mp hfs
    let polH : HDRAggPolicy N agg nI nJ nL :=
      ⟨pol.x, fun n ↦ unpackHDRProd (pol.y n), fun n ↦ unpackHDRTrans (pol.y n),
        fun n ↦ unpackHDRShort (pol.y n), unpackAggZ agg (pol.zA ((unitStageAgg T).phi T.root))⟩
    refine ⟨polH, ?_, congrArg Real.toEReal (hobj_eq pol)⟩
    rw [H.isRepairedHDRAggFeasible_def]
    refine ⟨hfsH, fun n hn ↦ ?_⟩
    have hc := (H.toReducedAggMSILP_isNodeContFeasible_iff agg hn _ _ _ _ _).mp (hnodes n hn)
    have hzn : unpackAggZ agg (intVecToReal (pol.zA ((unitStageAgg T).phi n))) =
        fun idx ↦ intVecToReal (polH.zA idx) := by
      ext idx ℓ
      simp only [polH, unpackAggZ, intVecToReal_apply, hconst n]
    rwa [hzn] at hc
  · rintro ⟨polH, hf, rfl⟩
    let pol : AggMSILPPolicy N (unitStageAgg T) nJ (nJ + nI * nJ + nI) (nL * agg.totalGroups) :=
      ⟨polH.xInv, fun n ↦ packHDRLocal (polH.v n) (polH.y n) (polH.w n),
        liftAggZToUnit agg polH.zA⟩
    obtain ⟨hfsH, hnodesH⟩ := (H.isRepairedHDRAggFeasible_def agg polH).mp hf
    refine ⟨pol, ?_, ?_⟩
    · rw [MSILP.isAggExtensiveFeasible_def]
      refine ⟨?_, fun n hn ↦ ?_⟩
      · rw [H.toReducedAggMSILP_isAggFirstStageFeasible_iff agg]
        simpa [pol] using ⟨hfsH, fun _ ↦ rfl⟩
      · rw [H.toReducedAggMSILP_isNodeContFeasible_iff agg hn]
        simpa [pol, liftAggZToUnit, intVecToReal_packAggZ] using hnodesH n hn
    · congr 1
      have h1 := (hobj_eq pol).symm
      have hpol_eq :
          (⟨pol.x, fun n ↦ unpackHDRProd (pol.y n), fun n ↦ unpackHDRTrans (pol.y n),
            fun n ↦ unpackHDRShort (pol.y n),
            unpackAggZ agg (pol.zA ((unitStageAgg T).phi T.root))⟩ :
            HDRAggPolicy N agg nI nJ nL) = polH := by
        ext n <;> simp [pol]
      rwa [hpol_eq] at h1

/-- Bellman-extensive equivalence for repaired `(HDR^A)`. -/
theorem repairedHDRAggVal_eq_repairedHDRAggExtensiveVal (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) :
    H.repairedHDRAggVal agg = H.repairedHDRAggExtensiveVal agg := by
  rw [← H.toReducedAggMSILP_aggRootVal_eq_repairedHDRAggVal agg,
    MSILP.aggRootVal_eq_aggExtensiveVal,
    H.toReducedAggMSILP_aggExtensiveVal_eq_repairedHDRAggExtensiveVal agg]

/-- Exact equivalence between repaired `(HDR^A)` and the canonical aggregated MSILP
`H.toMSILP.aggRootVal agg` (`sec-application.tex`, Section 4.2). -/
theorem repairedHDRAggVal_eq_aggRootVal (H : HDRProgram N T nI nJ nL) (agg : StageAggregation T) :
    H.repairedHDRAggVal agg = H.toMSILP.aggRootVal agg := by
  rw [H.repairedHDRAggVal_eq_repairedHDRAggExtensiveVal agg,
    H.repairedHDRAggExtensiveVal_eq_aggExtensiveVal agg,
    ← MSILP.aggRootVal_eq_aggExtensiveVal]

/-- Exact equivalence between `(H.toReducedAggMSILP agg).aggRootVal (unitStageAgg T)` and
`H.toMSILP.aggRootVal agg`. -/
theorem toReducedAggMSILP_aggRootVal_eq_aggRootVal (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) :
    (H.toReducedAggMSILP agg).aggRootVal (unitStageAgg T) = H.toMSILP.aggRootVal agg :=
  (H.toReducedAggMSILP_aggRootVal_eq_repairedHDRAggVal agg).trans
    (H.repairedHDRAggVal_eq_aggRootVal agg)

/-- Table 1 optimal-value hierarchy inherited directly by repaired `(HDR^A)` on any
`MarkovScenarioTree`:
$$Q_{\mathsf{r}}(\mathrm{HDR}) = Q^A_{\mathsf{r}}(\mathrm{FH}) \le Q^A_{\mathsf{r}}(\mathrm{MM})
  \le Q^A_{\mathsf{r}}(\mathrm{PM}) \le Q^A_{\mathsf{r}}(\mathrm{MA}) \le
  Q^A_{\mathsf{r}}(\mathrm{HN}).$$ -/
theorem repairedHDRAggVal_chain {s : ℕ} (M : MarkovScenarioTree N s)
    (H : HDRProgram N M.tree nI nJ nL) {sBar : ℕ} (hsBar : sBar ≤ s) :
    H.hdrNestedRootVal = H.repairedHDRAggVal M.fhAgg ∧
      H.repairedHDRAggVal M.fhAgg ≤ H.repairedHDRAggVal M.mmAgg ∧
      H.repairedHDRAggVal M.mmAgg ≤ H.repairedHDRAggVal (M.pmAgg sBar hsBar) ∧
      H.repairedHDRAggVal (M.pmAgg sBar hsBar) ≤ H.repairedHDRAggVal M.maAgg ∧
      H.repairedHDRAggVal M.maAgg ≤ H.repairedHDRAggVal M.hnAgg := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := M.aggRootVal_chain H.toMSILP hsBar
  simp only [H.repairedHDRAggVal_eq_aggRootVal, H.hdrNestedRootVal_eq_toMSILP]
  exact ⟨h1.trans h2, h3, h4, h5, h6⟩

/-! ### 3. Domain-Level `2SLDR` API for `H.toReducedAggMSILP agg` -/

/-- Domain-level characterization of `(H.toReducedAggMSILP agg).IsLDRFirstStageFeasible` under
`unitStageAgg T` for any inventory linear decision rule `xInvOfμ`. -/
theorem toReducedAggMSILP_isLDRFirstStageFeasible_iff (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ)
    (yR : Fin (nJ + nI * nJ + nI) → ℝ) (μ : Param)
    (zU : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℤ) :
    (H.toReducedAggMSILP agg).IsLDRFirstStageFeasible (unitStageAgg T) xInvOfμ yR μ zU ↔
      H.IsRepairedHDRAggFirstStageFeasible agg (xInvOfμ μ T.root) (unpackHDRProd yR)
        (unpackHDRTrans yR) (unpackHDRShort yR)
        (unpackAggZ agg (zU ((unitStageAgg T).phi T.root))) ∧
      (∀ n : N, zU ((unitStageAgg T).phi n) = zU ((unitStageAgg T).phi T.root)) ∧
      (∀ n : N, n ≠ T.root → ∀ j : Fin nJ, 0 ≤ xInvOfμ μ n j) := by
  rw [MSILP.isLDRFirstStageFeasible_def, H.toReducedAggMSILP_isAggFirstStageFeasible_iff agg]
  have hx : (∀ n, n ≠ T.root →
      (H.toReducedAggMSILP agg).F n *ᵥ xInvOfμ μ (T.parent n) + (H.toReducedAggMSILP agg).f n ≤
        (H.toReducedAggMSILP agg).J n *ᵥ xInvOfμ μ n) ↔
      ∀ n : N, n ≠ T.root → ∀ j : Fin nJ, 0 ≤ xInvOfμ μ n j := by
    refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
    simp only [Pi.le_def, Pi.add_apply]
    simp only [toReducedAggMSILP, Matrix.zero_mulVec, Pi.zero_apply, zero_add, Matrix.one_mulVec]
  rw [hx]; tauto

/-- Domain-level characterization of `(H.toReducedAggMSILP agg).IsLDRNodeSubproblemFeasible`
under `unitStageAgg T` for any inventory linear decision rule `xInvOfμ`. -/
theorem toReducedAggMSILP_isLDRNodeSubproblemFeasible_iff (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ)
    {n : N} (hn : n ≠ T.root) (μ : Param)
    (zUReal : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℝ)
    (yN : Fin (nJ + nI * nJ + nI) → ℝ) :
    (H.toReducedAggMSILP agg).IsLDRNodeSubproblemFeasible (unitStageAgg T) xInvOfμ n μ zUReal yN ↔
      (∀ i, H.demand n i ≤ (∑ j, unpackHDRTrans yN i j) + unpackHDRShort yN i) ∧
      (∀ j, xInvOfμ μ n j = xInvOfμ μ (T.parent n) j - (∑ i, unpackHDRTrans yN i j) +
        unpackHDRProd yN j) ∧
      (∀ j, unpackHDRProd yN j ≤ H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n,
        (H.capInc *ᵥ unpackAggZ agg (zUReal ((unitStageAgg T).phi n)) (agg.phi n')) j) ∧
      (∀ j, 0 ≤ unpackHDRProd yN j) ∧ (∀ i, 0 ≤ unpackHDRShort yN i) ∧
      (∀ i j, 0 ≤ unpackHDRTrans yN i j) := by
  rw [MSILP.isLDRNodeSubproblemFeasible_def]
  have hL := H.redLinkNode_iff agg hn (xInvOfμ μ (T.parent n)) (xInvOfμ μ n)
    (unpackHDRProd yN) (unpackHDRTrans yN) (unpackHDRShort yN)
    (zUReal ((unitStageAgg T).phi (T.parent n))) (zUReal ((unitStageAgg T).phi n))
  rw [packHDRLocal_unpack] at hL
  exact hL

/-- Domain-level formula for `(H.toReducedAggMSILP agg).ldrFirstStageCost (unitStageAgg T)`
when `zU` is constant across `unitStageAgg T`. -/
theorem toReducedAggMSILP_ldrFirstStageCost_eq (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ)
    (yR : Fin (nJ + nI * nJ + nI) → ℝ) (μ : Param)
    (zU : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℤ) :
    (H.toReducedAggMSILP agg).ldrFirstStageCost (unitStageAgg T) xInvOfμ yR μ zU =
      (∑ n : N, T.prob n * (H.invCost ⬝ᵥ xInvOfμ μ n +
          ∑ ℓ, (unpackAggZ (α := ℤ) agg (zU ((unitStageAgg T).phi T.root))
            (agg.phi n) ℓ : ℝ) * H.modCost ℓ)) +
        (H.prodCost T.root ⬝ᵥ unpackHDRProd yR +
          (∑ i, ∑ j, H.transCost T.root i j * unpackHDRTrans yR i j) +
          H.shortageCost ⬝ᵥ unpackHDRShort yR) := by
  rw [MSILP.ldrFirstStageCost_def]
  have hZ : ∑ n : N, T.prob n *
        ((H.toReducedAggMSILP agg).c n ⬝ᵥ intVecToReal (zU ((unitStageAgg T).phi n))) =
      ∑ n : N, T.prob n *
        ∑ ℓ, (unpackAggZ (α := ℤ) agg (zU ((unitStageAgg T).phi T.root))
          (agg.phi n) ℓ : ℝ) * H.modCost ℓ := by
    rw [Finset.sum_eq_single T.root]
    · rw [T.prob_root, one_mul, H.toReducedAggMSILP_rootModCost_eq agg]
    · intro n _ hn; rw [H.toReducedAggMSILP_c_of_ne_root agg hn, zero_dotProduct, mul_zero]
    · intro h; exact (h (Finset.mem_univ T.root)).elim
  have hX : ∑ n : N, T.prob n *
        ((H.toReducedAggMSILP agg).c n ⬝ᵥ intVecToReal (zU ((unitStageAgg T).phi n)) +
          (H.toReducedAggMSILP agg).d n ⬝ᵥ xInvOfμ μ n) =
      (∑ n : N, T.prob n *
        ((H.toReducedAggMSILP agg).c n ⬝ᵥ intVecToReal (zU ((unitStageAgg T).phi n)))) +
      ∑ n : N, T.prob n * (H.invCost ⬝ᵥ xInvOfμ μ n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [H.toReducedAggMSILP_d, mul_add]
  have hY : (H.toReducedAggMSILP agg).h T.root ⬝ᵥ yR =
      H.prodCost T.root ⬝ᵥ unpackHDRProd yR +
        (∑ i, ∑ j, H.transCost T.root i j * unpackHDRTrans yR i j) +
        H.shortageCost ⬝ᵥ unpackHDRShort yR := by
    rw [H.toReducedAggMSILP_h, ← packHDRLocal_unpack yR, packHDRLocal_dotProduct]
    simp [packHDRLocal_unpack]
  rw [hX, hZ, hY, ← Finset.sum_add_distrib]
  have hsum : ∑ n : N, (T.prob n * ∑ ℓ,
        (unpackAggZ (α := ℤ) agg (zU ((unitStageAgg T).phi T.root)) (agg.phi n) ℓ : ℝ) *
          H.modCost ℓ +
        T.prob n * (H.invCost ⬝ᵥ xInvOfμ μ n)) =
      ∑ n : N, T.prob n * (H.invCost ⬝ᵥ xInvOfμ μ n +
        ∑ ℓ, (unpackAggZ (α := ℤ) agg (zU ((unitStageAgg T).phi T.root))
          (agg.phi n) ℓ : ℝ) * H.modCost ℓ) :=
    Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum]

/-- Domain-level formula for `(H.toReducedAggMSILP agg).ldrNodeVal (unitStageAgg T)` at non-root
node `n` for any inventory linear decision rule `xInvOfμ`. -/
theorem toReducedAggMSILP_ldrNodeVal_eq (H : HDRProgram N T nI nJ nL)
    (agg : StageAggregation T) {Param : Type*} (xInvOfμ : Param → N → Fin nJ → ℝ)
    {n : N} (hn : n ≠ T.root) (μ : Param)
    (zUReal : (unitStageAgg T).VarIdx → Fin (nL * agg.totalGroups) → ℝ) :
    (H.toReducedAggMSILP agg).ldrNodeVal (unitStageAgg T) xInvOfμ n μ zUReal =
      sInf (Real.toEReal '' { val : ℝ | ∃ (vN : Fin nJ → ℝ)
          (yN : Matrix (Fin nI) (Fin nJ) ℝ) (wN : Fin nI → ℝ),
        (∀ i, H.demand n i ≤ (∑ j, yN i j) + wN i) ∧
        (∀ j, xInvOfμ μ n j = xInvOfμ μ (T.parent n) j - (∑ i, yN i j) + vN j) ∧
        (∀ j, vN j ≤ H.initCap j + ∑ n' ∈ (T.pathNodes n).erase n,
          (H.capInc *ᵥ unpackAggZ agg (zUReal ((unitStageAgg T).phi n)) (agg.phi n')) j) ∧
        (∀ j, 0 ≤ vN j) ∧ (∀ i, 0 ≤ wN i) ∧ (∀ i j, 0 ≤ yN i j) ∧
        val = H.prodCost n ⬝ᵥ vN + (∑ i, ∑ j, H.transCost n i j * yN i j) +
          H.shortageCost ⬝ᵥ wN }) := by
  rw [MSILP.ldrNodeVal_def]
  congr 1; ext val; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨yNode, hf, rfl⟩, rfl⟩
    refine ⟨(H.toReducedAggMSILP agg).h n ⬝ᵥ yNode,
      ⟨unpackHDRProd yNode, unpackHDRTrans yNode, unpackHDRShort yNode, ?_⟩, rfl⟩
    have hf' := (H.toReducedAggMSILP_isLDRNodeSubproblemFeasible_iff agg xInvOfμ hn μ zUReal
      yNode).mp hf
    refine ⟨hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2.1, hf'.2.2.2.2.1, hf'.2.2.2.2.2, ?_⟩
    rw [H.toReducedAggMSILP_h, ← packHDRLocal_unpack yNode, packHDRLocal_dotProduct]
    simp [packHDRLocal_unpack]
  · rintro ⟨r, ⟨vN, yN, wN, hd, hi, hp, hv, hw, hy, rfl⟩, rfl⟩
    refine ⟨_, ⟨packHDRLocal vN yN wN, ?_, ?_⟩, rfl⟩
    · rw [H.toReducedAggMSILP_isLDRNodeSubproblemFeasible_iff agg xInvOfμ hn μ zUReal,
        unpackHDRProd_packHDRLocal, unpackHDRTrans_packHDRLocal, unpackHDRShort_packHDRLocal]
      exact ⟨hd, hi, hp, hv, hw, hy⟩
    · rw [H.toReducedAggMSILP_h, packHDRLocal_dotProduct]

end ReducedMSILP

end HDRProgram

end Papers.arxiv_2207_14779
