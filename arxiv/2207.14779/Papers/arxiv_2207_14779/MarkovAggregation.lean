module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v1),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14779.MarkovScenarioTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Markov Chain Structural Policy Aggregations (`Table 1`)

This module formalizes Section 2.4 (including Table 1) and the Markov chain specialization of
Section 2.5 of Castro, Bodur, and Song (`arXiv:2207.14779v1`) under standard Lean axioms:

1. **Integer linear history transformations** (`tailProjMatrix`, `hnMatrix`, `maMatrix`,
   `mmMatrix`, `pmMatrix`, `fhMatrix`, `MarkovScenarioTree.matrixAggregation`): all five Table 1
   transformations (`HN`, `MA`, `MM`, `PM`, `FH`) as explicit integer matrices
   $\Phi_t \in \mathbb{Z}^{d_t \times st}$ acting on flattened MC histories
   $m^t(n) \in \mathbb{R}^{st}$, together with exact Table 1 within-stage equivalence
   characterizations (`hnAgg_phi_eq_iff`, `maAgg_phi_eq_iff`, `mmAgg_phi_eq_iff`,
   `pmAgg_phi_eq_iff`, `fhAgg_phi_eq_iff`).
2. **Refinement hierarchy and optimal-value inequality chain**
   (`MarkovScenarioTree.aggRootVal_chain`):
   $$Q_{\mathsf{r}} = Q^R_{\mathsf{r}} = Q^A_{\mathsf{r}}(\mathrm{FH}) \le
     Q^A_{\mathsf{r}}(\mathrm{MM}) \le Q^A_{\mathsf{r}}(\mathrm{PM}) \le
     Q^A_{\mathsf{r}}(\mathrm{MA}) \le Q^A_{\mathsf{r}}(\mathrm{HN}).$$
3. **Stage group-count identities** (`hnAgg_numGroups`, `maAgg_numGroups`, `mmAgg_numGroups`,
   `pmAgg_numGroups`, `fhAgg_numGroups`) for `HN`, `MA`, `MM`, `PM`, and `FH`.

## Main declarations

* `Papers.arxiv_2207_14779.hnMatrix`, `Papers.arxiv_2207_14779.maMatrix`,
  `Papers.arxiv_2207_14779.mmMatrix`, `Papers.arxiv_2207_14779.pmMatrix`,
  `Papers.arxiv_2207_14779.fhMatrix`: integer transformation matrices of Table 1.
* `Papers.arxiv_2207_14779.MarkovScenarioTree.hnAgg`,
  `Papers.arxiv_2207_14779.MarkovScenarioTree.maAgg`,
  `Papers.arxiv_2207_14779.MarkovScenarioTree.mmAgg`,
  `Papers.arxiv_2207_14779.MarkovScenarioTree.pmAgg`,
  `Papers.arxiv_2207_14779.MarkovScenarioTree.fhAgg`: induced `StageAggregation` policies.
* `Papers.arxiv_2207_14779.MarkovScenarioTree.aggRootVal_chain`: full optimal-value inequality
  chain across `(P)`, `(P^R)`, `FH`, `MM`, `PM`, `MA`, and `HN`.

## Source correspondence

* `\label{eq:generalRestricition}`, `\label{tab:transformations}`
  (`sec-modeling.tex`, Sections 2.4–2.5 of `arXiv:2207.14779v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_14779

/-! ### 1. Table 1 Integer Transformation Matrices -/

/-- Tail-block projection matrix $[\mathbf{0}^{q \times (D - q)} \mid \mathbb{I}^{q \times q}] \in
\mathbb{Z}^{q \times D}$ extracting the last `q` coordinates of a `D`-dimensional vector. -/
def tailProjMatrix (D q : ℕ) : Matrix (Fin q) (Fin D) ℤ :=
  Matrix.of fun i j ↦ if (D - q) + i.val = j.val then 1 else 0

/-- Definitional unfolding of `tailProjMatrix`. -/
theorem tailProjMatrix_def (D q : ℕ) (i : Fin q) (j : Fin D) :
    tailProjMatrix D q i j = if (D - q) + i.val = j.val then 1 else 0 := rfl

@[simp]
theorem tailProjMatrix_cast_mulVec {D q : ℕ} (hq : q ≤ D) (v : Fin D → ℝ) (i : Fin q) :
    ((tailProjMatrix D q).map (Int.cast : ℤ → ℝ) *ᵥ v) i =
      v ⟨(D - q) + i.val, by omega⟩ := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, tailProjMatrix_def]
  let idx : Fin D := ⟨(D - q) + i.val, by omega⟩
  rw [Finset.sum_eq_single idx]
  · simp [idx]
  · intro j _ hj
    have hne : (D - q) + i.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ idx)).elim

/-- Here-and-Now (`HN`) transformation matrix $\mathbf{0}^{1 \times st}$. -/
def hnMatrix (s : ℕ) {horizon : ℕ} (t : Fin horizon) :
    Matrix (Fin 1) (Fin ((t.val + 1) * s)) ℤ := 0

/-- Markovian (`MA`) transformation matrix
$[\mathbf{0}^{s \times s(t-1)} \mid \mathbb{I}^{s \times s}]$. -/
def maMatrix (s : ℕ) {horizon : ℕ} (t : Fin horizon) :
    Matrix (Fin s) (Fin ((t.val + 1) * s)) ℤ :=
  tailProjMatrix ((t.val + 1) * s) s

/-- Dimension of the Double Markovian (`MM`) transformed vector at $0$-based stage `t`
($s$ at stage $1$, $2s$ at stages $t \ge 2$). -/
def mmDim (s : ℕ) {horizon : ℕ} (t : Fin horizon) : ℕ :=
  if t.val = 0 then s else 2 * s

/-- Double Markovian (`MM`) transformation matrix
$[\mathbf{0}^{2s \times s(t-2)} \mid \mathbb{I}^{2s \times 2s}]$. -/
def mmMatrix (s : ℕ) {horizon : ℕ} (t : Fin horizon) :
    Matrix (Fin (mmDim s t)) (Fin ((t.val + 1) * s)) ℤ :=
  tailProjMatrix ((t.val + 1) * s) (mmDim s t)

/-- Dimension of the Partial Markovian (`PM`) transformed vector at $0$-based stage `t`
($s$ at stage $1$, $\bar{s} + s$ at stages $t \ge 2$). -/
def pmDim (s sBar : ℕ) {horizon : ℕ} (t : Fin horizon) : ℕ :=
  if t.val = 0 then s else sBar + s

/-- Partial Markovian (`PM`) transformation matrix
$[\mathbf{0}^{(\bar{s}+s) \times (st - \bar{s} - s)} \mid
  \mathbb{I}^{(\bar{s}+s) \times (\bar{s}+s)}]$. -/
def pmMatrix (s sBar : ℕ) {horizon : ℕ} (t : Fin horizon) :
    Matrix (Fin (pmDim s sBar t)) (Fin ((t.val + 1) * s)) ℤ :=
  tailProjMatrix ((t.val + 1) * s) (pmDim s sBar t)

/-- Full History (`FH`) transformation matrix $\mathbb{I}^{st \times st}$. -/
def fhMatrix (s : ℕ) {horizon : ℕ} (t : Fin horizon) :
    Matrix (Fin ((t.val + 1) * s)) (Fin ((t.val + 1) * s)) ℤ := 1

/-- Extracts the last `sBar` attributes $\bar{m} \in \mathbb{R}^{\bar{s}}$ of an MC state vector
$m \in \mathbb{R}^s$ (`sec-modeling.tex`, Section 2.4). -/
def lastAttrs {s : ℕ} (sBar : ℕ) (hsBar : sBar ≤ s) (m : Fin s → ℝ) : Fin sBar → ℝ :=
  fun i ↦ m ⟨(s - sBar) + i.val, by omega⟩

/-- Definitional unfolding of `lastAttrs`. -/
theorem lastAttrs_def {s : ℕ} (sBar : ℕ) (hsBar : sBar ≤ s) (m : Fin s → ℝ) (i : Fin sBar) :
    lastAttrs sBar hsBar m i = m ⟨(s - sBar) + i.val, by omega⟩ := rfl

@[simp, grind =]
theorem lastAttrs_apply {s : ℕ} (sBar : ℕ) (hsBar : sBar ≤ s) (m : Fin s → ℝ) (i : Fin sBar) :
    lastAttrs sBar hsBar m i = m ⟨(s - sBar) + i.val, by omega⟩ := rfl

/-! ### 2. Matrix-Induced Stage Aggregations and Table 1 Characterizations -/

namespace MarkovScenarioTree

section Aggregations

variable {N : Type*} [Fintype N] [DecidableEq N] {s : ℕ} (M : MarkovScenarioTree N s)

/-- Evaluates an integer transformation matrix $\Phi_t$ on the MC history of node `n` in stage `t`.
-/
def applyStageMatrix {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ)
    (t : Fin M.tree.horizon) (n : N) (hn : M.tree.stage n = t) : Fin (d t) → ℝ :=
  (Φ t).map (Int.cast : ℤ → ℝ) *ᵥ
    fun idx ↦ M.mcHistoryVec n ⟨idx.val, by rw [hn]; exact idx.isLt⟩

/-- Finite set of distinct transformed MC history vectors $\Phi_t m^t(n)$ realized at stage `t`. -/
noncomputable def stageMatrixImage {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ)
    (t : Fin M.tree.horizon) : Finset (Fin (d t) → ℝ) :=
  let _ : DecidableEq (Fin (d t) → ℝ) := Classical.decEq _
  (M.tree.stageNodes t).attach.image fun ⟨n, hn⟩ ↦
    M.applyStageMatrix Φ t n (M.tree.mem_stageNodes.mp hn)

/-- Every node's transformed history vector lies in `M.stageMatrixImage Φ t`. -/
theorem applyStageMatrix_mem {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ)
    {t : Fin M.tree.horizon} (n : N) (hn : M.tree.stage n = t) :
    M.applyStageMatrix Φ t n hn ∈ M.stageMatrixImage Φ t := by
  let _ : DecidableEq (Fin (d t) → ℝ) := Classical.decEq _
  exact @Finset.mem_image _ _ (Classical.decEq _)
    (fun ⟨u, hu⟩ ↦ M.applyStageMatrix Φ t u (M.tree.mem_stageNodes.mp hu))
    (M.tree.stageNodes t).attach _ |>.mpr
      ⟨⟨n, M.tree.mem_stageNodes.mpr hn⟩, Finset.mem_attach _ _, rfl⟩

/-- Canonical `StageAggregation` induced by a family of integer history transformation matrices
$\Phi_t \in \mathbb{Z}^{d_t \times st}$. -/
noncomputable def matrixAggregation {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ) :
    StageAggregation M.tree where
  numGroups t := Fintype.card ↥(M.stageMatrixImage Φ t)
  groupIdx n :=
    (Fintype.equivFin ↥(M.stageMatrixImage Φ (M.tree.stage n)))
      ⟨M.applyStageMatrix Φ (M.tree.stage n) n rfl, M.applyStageMatrix_mem Φ n rfl⟩

/-- Number of aggregated groups at stage `t` under `matrixAggregation Φ`. -/
theorem matrixAggregation_numGroups {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ)
    (t : Fin M.tree.horizon) :
    (M.matrixAggregation Φ).numGroups t = (M.stageMatrixImage Φ t).card :=
  Fintype.card_coe (M.stageMatrixImage Φ t)

private noncomputable def phiAt {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ)
    (t : Fin M.tree.horizon) (v : Fin (d t) → ℝ) (hv : v ∈ M.stageMatrixImage Φ t) :
    (M.matrixAggregation Φ).VarIdx :=
  ⟨t, (Fintype.equivFin ↥(M.stageMatrixImage Φ t)) ⟨v, hv⟩⟩

private theorem matrixAggregation_phi_eq_phiAt {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ)
    {t : Fin M.tree.horizon} (n : N) (hn : M.tree.stage n = t) :
    (M.matrixAggregation Φ).phi n =
      phiAt M Φ t (M.applyStageMatrix Φ t n hn) (M.applyStageMatrix_mem Φ n hn) := by
  subst hn; rfl

/-- Two nodes in stage `t` share the same aggregated variable group under `matrixAggregation Φ`
if and only if their transformed history vectors $\Phi_t m^t(n)$ and $\Phi_t m^t(n')$ coincide. -/
theorem matrixAggregation_phi_eq_iff {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ)
    {t : Fin M.tree.horizon} {n n' : N} (hn : M.tree.stage n = t) (hn' : M.tree.stage n' = t) :
    (M.matrixAggregation Φ).phi n = (M.matrixAggregation Φ).phi n' ↔
      M.applyStageMatrix Φ t n hn = M.applyStageMatrix Φ t n' hn' := by
  rw [matrixAggregation_phi_eq_phiAt M Φ n hn, matrixAggregation_phi_eq_phiAt M Φ n' hn']
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (fun x ↦ (⟨t, (Fintype.equivFin _) x⟩ :
      (M.matrixAggregation Φ).VarIdx)) (Subtype.ext h)⟩
  have h2 : (Fintype.equivFin ↥(M.stageMatrixImage Φ t)) ⟨M.applyStageMatrix Φ t n hn,
      M.applyStageMatrix_mem Φ n hn⟩ =
    (Fintype.equivFin ↥(M.stageMatrixImage Φ t)) ⟨M.applyStageMatrix Φ t n' hn',
      M.applyStageMatrix_mem Φ n' hn'⟩ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact Subtype.mk.inj ((Equiv.apply_eq_iff_eq _).mp h2)

/-- Here-and-Now (`HN`) stage aggregation induced by `hnMatrix`. -/
noncomputable def hnAgg : StageAggregation M.tree :=
  M.matrixAggregation (hnMatrix s)

/-- Markovian (`MA`) stage aggregation induced by `maMatrix`. -/
noncomputable def maAgg : StageAggregation M.tree :=
  M.matrixAggregation (maMatrix s)

/-- Double Markovian (`MM`) stage aggregation induced by `mmMatrix`. -/
noncomputable def mmAgg : StageAggregation M.tree :=
  M.matrixAggregation (mmMatrix s)

/-- Partial Markovian (`PM`) stage aggregation induced by `pmMatrix` for $\bar{s} \le s$. -/
noncomputable def pmAgg (sBar : ℕ) (_hsBar : sBar ≤ s) : StageAggregation M.tree :=
  M.matrixAggregation (pmMatrix s sBar)

/-- Full History (`FH`) stage aggregation induced by `fhMatrix`. -/
noncomputable def fhAgg : StageAggregation M.tree :=
  M.matrixAggregation (fhMatrix s)

/-- Table 1 (`HN`): any two nodes share the same aggregated variable group iff they lie in the
same stage. -/
theorem hnAgg_phi_eq_iff {n n' : N} :
    M.hnAgg.phi n = M.hnAgg.phi n' ↔ M.tree.stage n = M.tree.stage n' := by
  refine ⟨fun h ↦ (StageAggregation.phi_eq_iff.mp h).1, fun hst ↦ ?_⟩
  rw [hnAgg, M.matrixAggregation_phi_eq_iff (hnMatrix s) rfl hst.symm]
  ext i; simp [applyStageMatrix, hnMatrix]

/-- Table 1 (`MA`): two nodes in stage `t` share the same aggregated group iff $m_t(n) = m_t(n')$.
-/
theorem maAgg_phi_eq_iff {t : Fin M.tree.horizon} {n n' : N}
    (hn : M.tree.stage n = t) (hn' : M.tree.stage n' = t) :
    M.maAgg.phi n = M.maAgg.phi n' ↔ M.mcState n = M.mcState n' := by
  rw [maAgg, M.matrixAggregation_phi_eq_iff (maMatrix s) hn hn']
  have heval : ∀ (u : N) (hu : M.tree.stage u = t),
      M.applyStageMatrix (maMatrix s) t u hu = M.mcState u := fun u hu ↦ by
    ext j
    have hq : s ≤ (t.val + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos _)
    rw [applyStageMatrix, maMatrix, tailProjMatrix_cast_mulVec hq]
    have hsub : (t.val + 1) * s - s + j.val = (M.tree.stage u).val * s + j.val := by
      have h1 : (t.val + 1) * s = t.val * s + s := by ring
      rw [h1, Nat.add_sub_cancel, hu]
    have e := M.mcHistoryVec_block u le_rfl j
    simp only [M.tree.ancAt_stage_eq_self] at e
    exact (congrArg (M.mcHistoryVec u) (Fin.ext hsub)).trans e
  rw [heval n hn, heval n' hn']

/-- Table 1 (`PM`): two nodes in stage `t` share the same aggregated group iff their current MC
states coincide and the last `sBar` attributes of their parent MC states coincide. -/
theorem pmAgg_phi_eq_iff {sBar : ℕ} (hsBar : sBar ≤ s) {t : Fin M.tree.horizon} {n n' : N}
    (hn : M.tree.stage n = t) (hn' : M.tree.stage n' = t) :
    (M.pmAgg sBar hsBar).phi n = (M.pmAgg sBar hsBar).phi n' ↔
      M.mcState n = M.mcState n' ∧
        lastAttrs sBar hsBar (M.mcState (M.tree.parent n)) =
          lastAttrs sBar hsBar (M.mcState (M.tree.parent n')) := by
  rcases t with ⟨_ | m, ht⟩
  · have hnr : n = M.tree.root := M.tree.stage_val_eq_zero_iff.mp (congrArg Fin.val hn)
    have hn'r : n' = M.tree.root := M.tree.stage_val_eq_zero_iff.mp (congrArg Fin.val hn')
    subst hnr hn'r; simp
  · rw [pmAgg, M.matrixAggregation_phi_eq_iff (pmMatrix s sBar) hn hn']
    let t : Fin M.tree.horizon := ⟨m + 1, ht⟩
    have hdim : pmDim s sBar t = sBar + s := by simp [pmDim, t]
    have hmul : (m + 1 + 1) * s = m * s + s + s := by ring
    have hq : pmDim s sBar t ≤ (t.val + 1) * s := by
      change pmDim s sBar t ≤ (m + 1 + 1) * s
      rw [hdim, hmul]; omega
    have hbase : (t.val + 1) * s - pmDim s sBar t = m * s + (s - sBar) := by
      change (m + 1 + 1) * s - pmDim s sBar t = m * s + (s - sBar)
      rw [hdim, hmul]; omega
    have heval_cur : ∀ (u : N) (hu : M.tree.stage u = t) (j : Fin s),
        M.applyStageMatrix (pmMatrix s sBar) t u hu ⟨sBar + j.val, by rw [hdim]; omega⟩ =
          M.mcState u j := fun u hu j ↦ by
      simp only [applyStageMatrix, pmMatrix, tailProjMatrix_cast_mulVec hq]
      have hu_val : (M.tree.stage u).val = m + 1 := congrArg Fin.val hu
      have hidx : (t.val + 1) * s - pmDim s sBar t + (sBar + j.val) =
          (M.tree.stage u).val * s + j.val := by
        rw [hbase, hu_val]
        have : (m + 1) * s = m * s + s := by ring
        omega
      have e := M.mcHistoryVec_block u le_rfl j
      simp only [M.tree.ancAt_stage_eq_self] at e
      exact (congrArg (M.mcHistoryVec u) (Fin.ext hidx)).trans e
    have heval_par : ∀ (u : N) (hu : M.tree.stage u = t) (i : Fin sBar),
        M.applyStageMatrix (pmMatrix s sBar) t u hu ⟨i.val, by rw [hdim]; omega⟩ =
          lastAttrs sBar hsBar (M.mcState (M.tree.parent u)) i := fun u hu i ↦ by
      have hu_val : (M.tree.stage u).val = m + 1 := congrArg Fin.val hu
      have hne : u ≠ M.tree.root := fun hr ↦ by rw [hr, M.tree.stage_root_val] at hu_val; omega
      let j : Fin s := ⟨(s - sBar) + i.val, by omega⟩
      simp only [applyStageMatrix, pmMatrix, tailProjMatrix_cast_mulVec hq, lastAttrs_apply]
      have hidx : (t.val + 1) * s - pmDim s sBar t + i.val =
          ((M.tree.stage u).val - 1) * s + j.val := by
        rw [hbase, hu_val]; dsimp [j]; omega
      have e := M.mcHistoryVec_block u (τ := (M.tree.stage u).val - 1) (Nat.sub_le _ _) j
      simp only [M.tree.ancAt_pred_stage_eq_parent hne] at e
      exact (congrArg (M.mcHistoryVec u) (Fin.ext hidx)).trans e
    constructor
    · intro heq
      exact ⟨funext fun j ↦ (heval_cur n hn j).symm.trans
          ((congrFun heq ⟨sBar + j.val, by rw [hdim]; omega⟩).trans (heval_cur n' hn' j)),
        funext fun i ↦ (heval_par n hn i).symm.trans
          ((congrFun heq ⟨i.val, by rw [hdim]; omega⟩).trans (heval_par n' hn' i))⟩
    · rintro ⟨hmc, hpar⟩
      ext r
      have hr : r.val < sBar + s := hdim ▸ r.isLt
      by_cases hrs : r.val < sBar
      · have hr_lt : r.val < pmDim s sBar t := r.isLt
        have hr_eq : r = ⟨r.val, hr_lt⟩ := rfl
        rw [hr_eq, heval_par n hn ⟨r.val, hrs⟩, heval_par n' hn' ⟨r.val, hrs⟩, hpar]
      · let j : Fin s := ⟨r.val - sBar, by omega⟩
        have hj_lt : sBar + j.val < pmDim s sBar t := hdim.symm ▸ (by dsimp [j]; omega)
        have hr_eq : r = ⟨sBar + j.val, hj_lt⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hr_eq, heval_cur n hn j, heval_cur n' hn' j, hmc]

/-- Table 1 (`MM`): two nodes in stage `t` share the same aggregated group iff both their current
MC states and their parent MC states coincide. -/
theorem mmAgg_phi_eq_iff {t : Fin M.tree.horizon} {n n' : N}
    (hn : M.tree.stage n = t) (hn' : M.tree.stage n' = t) :
    M.mmAgg.phi n = M.mmAgg.phi n' ↔
      M.mcState n = M.mcState n' ∧
        M.mcState (M.tree.parent n) = M.mcState (M.tree.parent n') := by
  have hd : mmDim s t = pmDim s s t := by simp [mmDim, pmDim, two_mul]
  have hval : ∀ (u : N) (hu : M.tree.stage u = t) (k : ℕ) (hk₁ : k < mmDim s t)
      (hk₂ : k < pmDim s s t),
      M.applyStageMatrix (mmMatrix s) t u hu ⟨k, hk₁⟩ =
        M.applyStageMatrix (pmMatrix s s) t u hu ⟨k, hk₂⟩ := fun u hu k hk₁ hk₂ ↦ by
    simp only [applyStageMatrix, mmMatrix, pmMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply,
      tailProjMatrix_def, hd]
  have hmat : M.mmAgg.phi n = M.mmAgg.phi n' ↔
      (M.pmAgg s le_rfl).phi n = (M.pmAgg s le_rfl).phi n' := by
    rw [mmAgg, pmAgg, M.matrixAggregation_phi_eq_iff _ hn hn',
      M.matrixAggregation_phi_eq_iff _ hn hn']
    constructor <;> intro heq <;> ext r
    · rw [← hval n hn r.val (hd.symm ▸ r.isLt) r.isLt,
        ← hval n' hn' r.val (hd.symm ▸ r.isLt) r.isLt]
      exact congrFun heq ⟨r.val, hd.symm ▸ r.isLt⟩
    · rw [hval n hn r.val r.isLt (hd ▸ r.isLt), hval n' hn' r.val r.isLt (hd ▸ r.isLt)]
      exact congrFun heq ⟨r.val, hd ▸ r.isLt⟩
  have hlast : ∀ v : Fin s → ℝ, lastAttrs s le_rfl v = v := fun v ↦ by
    ext i; simp [lastAttrs_apply]
  rw [hmat, M.pmAgg_phi_eq_iff le_rfl hn hn', hlast, hlast]

/-- Table 1 (`FH`): two nodes share the same Full History aggregated group iff `n = n'`. -/
theorem fhAgg_phi_eq_iff {n n' : N} :
    M.fhAgg.phi n = M.fhAgg.phi n' ↔ n = n' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hst : M.tree.stage n = M.tree.stage n' := (StageAggregation.phi_eq_iff.mp h).1
  rw [fhAgg, M.matrixAggregation_phi_eq_iff (fhMatrix s) rfl hst.symm] at h
  refine M.history_inj n n' hst fun τ hτ ↦ funext fun j ↦ ?_
  have hj := congrFun h ⟨τ * s + j.val, by
    calc τ * s + j.val < τ * s + s := Nat.add_lt_add_left j.isLt _
      _ = (τ + 1) * s := by ring
      _ ≤ ((M.tree.stage n).val + 1) * s := Nat.mul_le_mul_right s (by omega)⟩
  simp only [applyStageMatrix, fhMatrix, Matrix.map_one _ Int.cast_zero Int.cast_one,
    Matrix.one_mulVec] at hj
  have e1 := M.mcHistoryVec_block n hτ j
  have e2 := M.mcHistoryVec_block n' (hst ▸ hτ) j
  exact e1.symm.trans (hj.trans e2)

/-- `fhAgg.phi` is injective on scenario-tree nodes. -/
theorem fhAgg_phi_injective : Function.Injective M.fhAgg.phi :=
  fun _ _ h ↦ M.fhAgg_phi_eq_iff.mp h

/-! ### 3. Refinement Chain and Optimal-Value Inequality Hierarchy -/

/-- `FH` refines `MM`. -/
theorem fhAgg_refines_mmAgg : M.fhAgg.Refines M.mmAgg :=
  fun _ _ h ↦ congrArg M.mmAgg.phi (M.fhAgg_phi_eq_iff.mp h)

/-- `MM` refines `PM` for every $\bar{s} \le s$. -/
theorem mmAgg_refines_pmAgg {sBar : ℕ} (hsBar : sBar ≤ s) :
    M.mmAgg.Refines (M.pmAgg sBar hsBar) := by
  intro n n' h
  have hst : M.tree.stage n = M.tree.stage n' := (StageAggregation.phi_eq_iff.mp h).1
  obtain ⟨hmc, hpar⟩ := (M.mmAgg_phi_eq_iff rfl hst.symm).mp h
  exact (M.pmAgg_phi_eq_iff hsBar rfl hst.symm).mpr ⟨hmc, congrArg (lastAttrs sBar hsBar) hpar⟩

/-- `PM` refines `MA` for every $\bar{s} \le s$. -/
theorem pmAgg_refines_maAgg {sBar : ℕ} (hsBar : sBar ≤ s) :
    (M.pmAgg sBar hsBar).Refines M.maAgg := by
  intro n n' h
  have hst : M.tree.stage n = M.tree.stage n' := (StageAggregation.phi_eq_iff.mp h).1
  obtain ⟨hmc, _⟩ := (M.pmAgg_phi_eq_iff hsBar rfl hst.symm).mp h
  exact (M.maAgg_phi_eq_iff rfl hst.symm).mpr hmc

/-- `MA` refines `HN`. -/
theorem maAgg_refines_hnAgg : M.maAgg.Refines M.hnAgg :=
  fun _ _ h ↦ M.hnAgg_phi_eq_iff.mpr (StageAggregation.phi_eq_iff.mp h).1

/-- Full History (`FH`) aggregation achieves the exact optimal value of `(P)` and `(P^R)`
(`sec-modeling.tex`, Section 2.4). -/
theorem fhAgg_aggRootVal_eq {k r ℓ : ℕ} (P : MSILP N M.tree k r ℓ) :
    P.aggRootVal M.fhAgg = P.nestedRootVal ∧ P.aggRootVal M.fhAgg = P.partiallyExtendedRootVal :=
  ⟨P.aggRootVal_eq_nestedRootVal_of_injective M.fhAgg M.fhAgg_phi_injective,
   P.aggRootVal_eq_partiallyExtendedRootVal_of_injective M.fhAgg M.fhAgg_phi_injective⟩

/-- Complete optimal-value hierarchy across `(P)`, `(P^R)`, `FH`, `MM`, `PM`, `MA`, and `HN`
for any MSILP over a Markov scenario tree:
$$Q_{\mathsf{r}} = Q^R_{\mathsf{r}} = Q^A_{\mathsf{r}}(\mathrm{FH}) \le
  Q^A_{\mathsf{r}}(\mathrm{MM}) \le Q^A_{\mathsf{r}}(\mathrm{PM}) \le
  Q^A_{\mathsf{r}}(\mathrm{MA}) \le Q^A_{\mathsf{r}}(\mathrm{HN}).$$ -/
theorem aggRootVal_chain {k r ℓ : ℕ} (P : MSILP N M.tree k r ℓ) {sBar : ℕ} (hsBar : sBar ≤ s) :
    P.nestedRootVal = P.partiallyExtendedRootVal ∧
      P.partiallyExtendedRootVal = P.aggRootVal M.fhAgg ∧
      P.aggRootVal M.fhAgg ≤ P.aggRootVal M.mmAgg ∧
      P.aggRootVal M.mmAgg ≤ P.aggRootVal (M.pmAgg sBar hsBar) ∧
      P.aggRootVal (M.pmAgg sBar hsBar) ≤ P.aggRootVal M.maAgg ∧
      P.aggRootVal M.maAgg ≤ P.aggRootVal M.hnAgg :=
  ⟨P.partiallyExtendedRootVal_eq_nestedRootVal.symm,
   (M.fhAgg_aggRootVal_eq P).2.symm,
   P.aggRootVal_mono_refines M.fhAgg_refines_mmAgg,
   P.aggRootVal_mono_refines (M.mmAgg_refines_pmAgg hsBar),
   P.aggRootVal_mono_refines (M.pmAgg_refines_maAgg hsBar),
   P.aggRootVal_mono_refines M.maAgg_refines_hnAgg⟩

/-! ### 4. Stage Group-Count Formulas for `HN`, `MA`, `MM`, `PM`, and `FH` -/

private theorem card_stageMatrixImage_eq_card_image {d : Fin M.tree.horizon → ℕ}
    (Φ : ∀ t : Fin M.tree.horizon, Matrix (Fin (d t)) (Fin ((t.val + 1) * s)) ℤ)
    (t : Fin M.tree.horizon) {α : Type*} [DecidableEq α] (f : N → α)
    (hiff : ∀ {n n' : N}, M.tree.stage n = t → M.tree.stage n' = t →
      ((M.matrixAggregation Φ).phi n = (M.matrixAggregation Φ).phi n' ↔ f n = f n')) :
    (M.matrixAggregation Φ).numGroups t = ((M.tree.stageNodes t).image f).card := by
  rw [M.matrixAggregation_numGroups]
  let _ : DecidableEq (Fin (d t) → ℝ) := Classical.decEq _
  let g : ↥(M.tree.stageNodes t) → Fin (d t) → ℝ :=
    fun ⟨u, hu⟩ ↦ M.applyStageMatrix Φ t u (M.tree.mem_stageNodes.mp hu)
  let img := @Finset.image _ _ (Classical.decEq _) g (M.tree.stageNodes t).attach
  change img.card = ((M.tree.stageNodes t).image f).card
  refine Finset.card_bij
    (fun v hv ↦ f (Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mp hv)).1)
    (fun v hv ↦ Finset.mem_image_of_mem f
      (Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mp hv)).2)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
    (fun a ha ↦ ?_)
  · let x₁ := Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v₁ |>.mp hv₁)
    let x₂ := Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v₂ |>.mp hv₂)
    obtain ⟨_, h1⟩ :=
      Classical.choose_spec (@Finset.mem_image _ _ (Classical.decEq _) g _ v₁ |>.mp hv₁)
    obtain ⟨_, h2⟩ :=
      Classical.choose_spec (@Finset.mem_image _ _ (Classical.decEq _) g _ v₂ |>.mp hv₂)
    have hphi := (hiff (M.tree.mem_stageNodes.mp x₁.2)
      (M.tree.mem_stageNodes.mp x₂.2)).mpr heq
    have happ := (M.matrixAggregation_phi_eq_iff Φ
      (M.tree.mem_stageNodes.mp x₁.2) (M.tree.mem_stageNodes.mp x₂.2)).mp hphi
    exact h1.symm.trans (happ.trans h2)
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    let v := M.applyStageMatrix Φ t n (M.tree.mem_stageNodes.mp hn)
    have hv : v ∈ img := @Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mpr
      ⟨⟨n, hn⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨v, hv, ?_⟩
    let x := Classical.choose (@Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mp hv)
    obtain ⟨_, hx⟩ :=
      Classical.choose_spec (@Finset.mem_image _ _ (Classical.decEq _) g _ v |>.mp hv)
    have hphi := (M.matrixAggregation_phi_eq_iff Φ
      (M.tree.mem_stageNodes.mp x.2) (M.tree.mem_stageNodes.mp hn)).mpr hx
    exact (hiff (M.tree.mem_stageNodes.mp x.2) (M.tree.mem_stageNodes.mp hn)).mp hphi

@[simp]
theorem hnAgg_numGroups (t : Fin M.tree.horizon) : M.hnAgg.numGroups t = 1 := by
  rw [hnAgg, card_stageMatrixImage_eq_card_image M (hnMatrix s) t (fun _ : N ↦ (0 : ℕ))
    (fun hn hn' ↦ ⟨fun _ ↦ rfl, fun _ ↦ M.hnAgg_phi_eq_iff.mpr (hn.trans hn'.symm)⟩)]
  obtain ⟨n₀, hn₀⟩ := M.tree.stageNodes_nonempty t
  have himg : (M.tree.stageNodes t).image (fun _ : N ↦ (0 : ℕ)) = {0} := by
    ext u; simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨n₀, hn₀, h.symm⟩⟩
  rw [himg, Finset.card_singleton]

@[simp]
theorem hnAgg_totalGroups : M.hnAgg.totalGroups = M.tree.horizon := by
  simp [StageAggregation.totalGroups_def]

/-- Number of `MA` groups at stage `t` equals the number of distinct reachable MC states at `t`. -/
theorem maAgg_numGroups (t : Fin M.tree.horizon) [DecidableEq (Fin s → ℝ)] :
    M.maAgg.numGroups t = ((M.tree.stageNodes t).image M.mcState).card :=
  card_stageMatrixImage_eq_card_image M (maMatrix s) t M.mcState
    (fun hn hn' ↦ M.maAgg_phi_eq_iff hn hn')

/-- Number of `MM` groups at stage `t` equals the number of distinct `(m_t(n), m_{t-1}(a(n)))`
pairs at stage `t`. -/
theorem mmAgg_numGroups (t : Fin M.tree.horizon) [DecidableEq (Fin s → ℝ)] :
    M.mmAgg.numGroups t =
      ((M.tree.stageNodes t).image (fun n ↦ (M.mcState n, M.mcState (M.tree.parent n)))).card :=
  card_stageMatrixImage_eq_card_image M (mmMatrix s) t
    (fun n ↦ (M.mcState n, M.mcState (M.tree.parent n)))
    (fun hn hn' ↦ (M.mmAgg_phi_eq_iff hn hn').trans
      ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩)

/-- Number of `PM` groups at stage `t` equals the number of distinct `(m_t(n), m̄_{t-1}(a(n)))`
pairs at stage `t`. -/
theorem pmAgg_numGroups {sBar : ℕ} (hsBar : sBar ≤ s) (t : Fin M.tree.horizon)
    [DecidableEq (Fin s → ℝ)] [DecidableEq (Fin sBar → ℝ)] :
    (M.pmAgg sBar hsBar).numGroups t =
      ((M.tree.stageNodes t).image
        (fun n ↦ (M.mcState n, lastAttrs sBar hsBar (M.mcState (M.tree.parent n))))).card :=
  card_stageMatrixImage_eq_card_image M (pmMatrix s sBar) t
    (fun n ↦ (M.mcState n, lastAttrs sBar hsBar (M.mcState (M.tree.parent n))))
    (fun hn hn' ↦ (M.pmAgg_phi_eq_iff hsBar hn hn').trans
      ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩)

@[simp]
theorem fhAgg_numGroups (t : Fin M.tree.horizon) :
    M.fhAgg.numGroups t = (M.tree.stageNodes t).card := by
  rw [fhAgg, card_stageMatrixImage_eq_card_image M (fhMatrix s) t id
    (fun _ _ ↦ M.fhAgg_phi_eq_iff), Finset.image_id]

@[simp]
theorem fhAgg_totalGroups : M.fhAgg.totalGroups = Fintype.card N := by
  rw [StageAggregation.totalGroups_def]
  simp only [fhAgg_numGroups]
  simpa using M.tree.sum_stageNodes (fun _ : N ↦ (1 : ℕ))

end Aggregations

end MarkovScenarioTree

end Papers.arxiv_2207_14779
