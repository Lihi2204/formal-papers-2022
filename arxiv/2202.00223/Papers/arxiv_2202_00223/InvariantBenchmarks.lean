module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.Activations

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identifying Positively Invariant Sets and Preliminary Trajectory Bounds

This module formalizes Subsections 4.2 and the
first half of Subsection 4.3 of `arXiv:2202.00223v1`
(`arXiv:2202.00223`) under standard Lean axioms:

* Seed and extremal states $\mathbf{y}^{\zeta,\delta}, \hat{\mathbf{y}}^{\zeta,\delta},
  \tilde{\mathbf{y}}^{\zeta,\delta}, \mathbf{z}^{\zeta,\delta}, \hat{\mathbf{z}}^{\zeta,\delta},
  \tilde{\mathbf{z}}^{\zeta,\delta}$;
* Index sets $\Delta(\zeta)$ and $\Psi$ (`\eqref{th1_def1}`), derived benchmarks
  $\eta, \eta', \zeta'$ (`\eqref{th1_def2}`–`\eqref{th1_def4}`), and candidate invariant set
  $\mathcal{I}_{\zeta,\delta}$ (`\eqref{th1_def5}`);
* Structural benchmark inequalities showing $(\zeta, \eta, \eta', \zeta') \in \Omega$ and
  $\delta \le \zeta'$ whenever $(\zeta, \delta) \in \Psi$;
* Preliminary conditional trajectory lemmas.

## Main declarations

* `Papers.arxiv_2202_00223.ySeed`, `Papers.arxiv_2202_00223.DeltaSet`,
  `Papers.arxiv_2202_00223.yHat`, `Papers.arxiv_2202_00223.yTilde`,
  `Papers.arxiv_2202_00223.PsiSet`: Subsection 4.2 seed states and acceptable index pairs.
* `Papers.arxiv_2202_00223.etaBench`, `Papers.arxiv_2202_00223.etaCoordBench`,
  `Papers.arxiv_2202_00223.zSeed`, `Papers.arxiv_2202_00223.zHat`,
  `Papers.arxiv_2202_00223.zTilde`, `Papers.arxiv_2202_00223.zetaCoordBench`,
  `Papers.arxiv_2202_00223.ISetPsi`: derived benchmarks $\eta, \eta', \zeta'$ and set
  $\mathcal{I}_{\zeta,\delta}$.
* `Papers.arxiv_2202_00223.isQuadruple_of_mem_PsiSet`,
  `Papers.arxiv_2202_00223.delta_le_zetaCoordBench`: $(\zeta, \eta, \eta', \zeta') \in \Omega$
  and $\delta \le \zeta'$ for $(\zeta, \delta) \in \Psi$.
* `Papers.arxiv_2202_00223.lem15`, `Papers.arxiv_2202_00223.lem2`,
  `Papers.arxiv_2202_00223.lem90`, `Papers.arxiv_2202_00223.lem9`: conditional trajectory
  bounds under $x^{\mathtt{a}}(t) \ge \zeta$ on $\{0, \dots, T\}$.

## Formalization Notes

* In Lemma  (`main.tex` line 919 of `arXiv:2202.00223v1`), the displayed
  conclusion prints macro `\o` ($x^{\mathtt{b}}(t) \le \eta'$, an anticoordinating benchmark
  compared against a coordinating benchmark) instead of `\oo` ($x^{\mathtt{c}}(t) \le \eta'$).
  Lines 713, 939–951 (proof of Lemma ), and Lemma  confirm that the
  intended statement is $x^{\mathtt{c}}(t) \le \eta'$, formalized here as
  `benchC (traj t) ≤ etaCoordBench P ζ δ` in `lem90`.
-/

@[expose] public section

namespace Papers.arxiv_2202_00223

/-! ### Subsection 4.2: Identifying Positively Invariant Sets -/

/-- Seed state $\mathbf{y}^{\zeta,\delta}$ with the first $\zeta$ anticoordinator types and first
$\delta$ coordinator types playing $\mathtt{A}$. -/
def ySeed (P : Population) (ζ δ : ℕ) : State P where
  xAnti i := if i.val < ζ then P.nAnti i else 0
  xCoord j := if j.val < δ then P.nCoord j else 0
  hxAnti i := by split_ifs <;> simp
  hxCoord j := by split_ifs <;> simp

@[simp] theorem ySeed_xAnti (P : Population) (ζ δ : ℕ) (i : Fin P.b) :
    (ySeed P ζ δ).xAnti i = if i.val < ζ then P.nAnti i else 0 := rfl

@[simp] theorem ySeed_xCoord (P : Population) (ζ δ : ℕ) (j : Fin P.b') :
    (ySeed P ζ δ).xCoord j = if j.val < δ then P.nCoord j else 0 := rfl

theorem ySeed_sum_xAnti (P : Population) (ζ δ : ℕ) :
    ∑ i, (ySeed P ζ δ).xAnti i = P.sumNAntiLt ζ := by
  change (∑ i : Fin P.b, if i.val < ζ then P.nAnti i else 0) =
    ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), P.nAnti i
  rw [Finset.sum_filter]

theorem ySeed_sum_xCoord (P : Population) (ζ δ : ℕ) :
    ∑ j, (ySeed P ζ δ).xCoord j = P.sumNCoordLt δ := by
  change (∑ j : Fin P.b', if j.val < δ then P.nCoord j else 0) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < δ), P.nCoord j
  rw [Finset.sum_filter]

@[simp] theorem ySeed_numA (P : Population) (ζ δ : ℕ) :
    (ySeed P ζ δ).numA = P.sumNAntiLt ζ + P.sumNCoordLt δ := by
  rw [State.numA_def, ySeed_sum_xAnti, ySeed_sum_xCoord]

/-- Acceptable coordinator approximations $\Delta(\zeta) \subseteq \{0, \dots, b'\}$. -/
def DeltaSet (P : Population) (ζ : ℕ) : Set ℕ :=
  { δ | δ ≤ P.b' ∧
    P.tauCoordExt δ + 1 ≤ ((P.sumNAntiLt ζ + P.sumNCoordLt δ : ℕ) : ℝ) ∧
    ((P.sumNAntiLt ζ + P.sumNCoordLt δ : ℕ) : ℝ) ≤ P.tauAntiExt ζ + 1 }

theorem DeltaSet_def (P : Population) (ζ : ℕ) :
    DeltaSet P ζ = { δ | δ ≤ P.b' ∧
      P.tauCoordExt δ + 1 ≤ ((P.sumNAntiLt ζ + P.sumNCoordLt δ : ℕ) : ℝ) ∧
      ((P.sumNAntiLt ζ + P.sumNCoordLt δ : ℕ) : ℝ) ≤ P.tauAntiExt ζ + 1 } := rfl

@[simp] theorem mem_DeltaSet_iff (P : Population) (ζ δ : ℕ) :
    δ ∈ DeltaSet P ζ ↔ δ ≤ P.b' ∧
      P.tauCoordExt δ + 1 ≤ ((P.sumNAntiLt ζ + P.sumNCoordLt δ : ℕ) : ℝ) ∧
      ((P.sumNAntiLt ζ + P.sumNCoordLt δ : ℕ) : ℝ) ≤ P.tauAntiExt ζ + 1 := Iff.rfl

/-- State $\hat{\mathbf{y}}^{\zeta,\delta} = \overleftarrow{\mathbf{a}}(\mathbf{y}^{\zeta,\delta})$
after anticoordinating right-to-left activation on $\mathbf{y}^{\zeta,\delta}$. -/
noncomputable def yHat (P : Population) (ζ δ : ℕ) : State P :=
  antiRTL (ySeed P ζ δ)

theorem yHat_def (P : Population) (ζ δ : ℕ) : yHat P ζ δ = antiRTL (ySeed P ζ δ) := rfl

@[simp] theorem yHat_xCoord (P : Population) (ζ δ : ℕ) :
    (yHat P ζ δ).xCoord = (ySeed P ζ δ).xCoord :=
  antiRTL_xCoord (ySeed P ζ δ)

theorem yHat_sum_xCoord (P : Population) (ζ δ : ℕ) :
    ∑ j, (yHat P ζ δ).xCoord j = P.sumNCoordLt δ := by
  rw [yHat_xCoord, ySeed_sum_xCoord]

/-- State $\tilde{\mathbf{y}}^{\zeta,\delta} =
\overleftarrow{\mathbf{c}}(\overleftarrow{\mathbf{a}}(\mathbf{y}^{\zeta,\delta}))$. -/
noncomputable def yTilde (P : Population) (ζ δ : ℕ) : State P :=
  coordRTL (yHat P ζ δ)

theorem yTilde_def (P : Population) (ζ δ : ℕ) : yTilde P ζ δ = coordRTL (yHat P ζ δ) := rfl

@[simp] theorem yTilde_xAnti (P : Population) (ζ δ : ℕ) :
    (yTilde P ζ δ).xAnti = (yHat P ζ δ).xAnti :=
  coordRTL_xAnti (yHat P ζ δ)

/-- Acceptable index pairs $\Psi$ (`\eqref{th1_def1}`). -/
def PsiSet (P : Population) : Set (ℕ × ℕ) :=
  { p | p.1 ≤ P.b ∧ p.2 ∈ DeltaSet P p.1 ∧
    P.tauAntiExt (p.1 + 1) < ((yTilde P p.1 p.2).numA : ℝ) ∧
    ((yTilde P p.1 p.2).numA : ℝ) ≤ P.tauAntiExt p.1 + 1 }

theorem PsiSet_def (P : Population) :
    PsiSet P = { p | p.1 ≤ P.b ∧ p.2 ∈ DeltaSet P p.1 ∧
      P.tauAntiExt (p.1 + 1) < ((yTilde P p.1 p.2).numA : ℝ) ∧
      ((yTilde P p.1 p.2).numA : ℝ) ≤ P.tauAntiExt p.1 + 1 } := rfl

@[simp] theorem mem_PsiSet_iff (P : Population) (p : ℕ × ℕ) :
    p ∈ PsiSet P ↔ p.1 ≤ P.b ∧ p.2 ∈ DeltaSet P p.1 ∧
      P.tauAntiExt (p.1 + 1) < ((yTilde P p.1 p.2).numA : ℝ) ∧
      ((yTilde P p.1 p.2).numA : ℝ) ≤ P.tauAntiExt p.1 + 1 := Iff.rfl

/-- Anticoordinating $\mathtt{B}$-fixed benchmark $\eta =
\overleftarrow{a}^{\mathtt{b}}(\mathbf{y}^{\zeta,\delta})$ (`\eqref{th1_def2}`). -/
noncomputable def etaBench (P : Population) (ζ δ : ℕ) : ℕ :=
  benchB (yHat P ζ δ)

theorem etaBench_def (P : Population) (ζ δ : ℕ) : etaBench P ζ δ = benchB (yHat P ζ δ) := rfl

/-- Coordinating $\mathtt{B}$-fixed benchmark $\eta' =
\overleftarrow{c}^{\mathtt{c}}(\overleftarrow{\mathbf{a}}(\mathbf{y}^{\zeta,\delta}))$
(`\eqref{th1_def3}`). -/
noncomputable def etaCoordBench (P : Population) (ζ δ : ℕ) : ℕ :=
  benchC (yTilde P ζ δ)

theorem etaCoordBench_def (P : Population) (ζ δ : ℕ) :
    etaCoordBench P ζ δ = benchC (yTilde P ζ δ) := rfl

/-- Seed state $\mathbf{z}^{\zeta,\delta}$ where all wandering and $\mathtt{A}$-fixed types play
$\mathtt{A}$. -/
noncomputable def zSeed (P : Population) (ζ δ : ℕ) : State P where
  xAnti i := if i.val < etaBench P ζ δ - 1 then P.nAnti i else 0
  xCoord j := if j.val < etaCoordBench P ζ δ - 1 then P.nCoord j else 0
  hxAnti i := by split_ifs <;> simp
  hxCoord j := by split_ifs <;> simp

@[simp] theorem zSeed_xAnti (P : Population) (ζ δ : ℕ) (i : Fin P.b) :
    (zSeed P ζ δ).xAnti i = if i.val < etaBench P ζ δ - 1 then P.nAnti i else 0 := rfl

@[simp] theorem zSeed_xCoord (P : Population) (ζ δ : ℕ) (j : Fin P.b') :
    (zSeed P ζ δ).xCoord j = if j.val < etaCoordBench P ζ δ - 1 then P.nCoord j else 0 := rfl

theorem zSeed_sum_xAnti (P : Population) (ζ δ : ℕ) :
    ∑ i, (zSeed P ζ δ).xAnti i = P.sumNAntiLt (etaBench P ζ δ - 1) := by
  change (∑ i : Fin P.b, if i.val < etaBench P ζ δ - 1 then P.nAnti i else 0) =
    ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < etaBench P ζ δ - 1), P.nAnti i
  rw [Finset.sum_filter]

theorem zSeed_sum_xCoord (P : Population) (ζ δ : ℕ) :
    ∑ j, (zSeed P ζ δ).xCoord j = P.sumNCoordLt (etaCoordBench P ζ δ - 1) := by
  change (∑ j : Fin P.b', if j.val < etaCoordBench P ζ δ - 1 then P.nCoord j else 0) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < etaCoordBench P ζ δ - 1), P.nCoord j
  rw [Finset.sum_filter]

@[simp] theorem zSeed_numA (P : Population) (ζ δ : ℕ) :
    (zSeed P ζ δ).numA =
      P.sumNAntiLt (etaBench P ζ δ - 1) + P.sumNCoordLt (etaCoordBench P ζ δ - 1) := by
  rw [State.numA_def, zSeed_sum_xAnti, zSeed_sum_xCoord]

/-- State $\hat{\mathbf{z}}^{\zeta,\delta} =
\overrightarrow{\mathbf{a}}^{\zeta+1}(\mathbf{z}^{\zeta,\delta})$. -/
noncomputable def zHat (P : Population) (ζ δ : ℕ) : State P :=
  antiLTRFrom (ζ + 1) (zSeed P ζ δ)

theorem zHat_def (P : Population) (ζ δ : ℕ) :
    zHat P ζ δ = antiLTRFrom (ζ + 1) (zSeed P ζ δ) := rfl

@[simp] theorem zHat_xCoord (P : Population) (ζ δ : ℕ) :
    (zHat P ζ δ).xCoord = (zSeed P ζ δ).xCoord :=
  antiLTRFrom_xCoord (ζ + 1) (zSeed P ζ δ)

theorem zHat_sum_xCoord (P : Population) (ζ δ : ℕ) :
    ∑ j, (zHat P ζ δ).xCoord j = P.sumNCoordLt (etaCoordBench P ζ δ - 1) := by
  rw [zHat_xCoord, zSeed_sum_xCoord]

/-- State $\tilde{\mathbf{z}}^{\zeta,\delta} =
\overrightarrow{\mathbf{c}}(\hat{\mathbf{z}}^{\zeta,\delta})$. -/
noncomputable def zTilde (P : Population) (ζ δ : ℕ) : State P :=
  coordLTR (zHat P ζ δ)

theorem zTilde_def (P : Population) (ζ δ : ℕ) : zTilde P ζ δ = coordLTR (zHat P ζ δ) := rfl

@[simp] theorem zTilde_xAnti (P : Population) (ζ δ : ℕ) :
    (zTilde P ζ δ).xAnti = (zHat P ζ δ).xAnti :=
  coordLTR_xAnti (zHat P ζ δ)

/-- Tightened coordinating $\mathtt{A}$-fixed benchmark $\zeta' =
\overrightarrow{c}^{\mathtt{d}}(\overrightarrow{\mathbf{a}}^{\zeta+1}(\mathbf{z}^{\zeta,\delta}))$
(`\eqref{th1_def4}`). -/
noncomputable def zetaCoordBench (P : Population) (ζ δ : ℕ) : ℕ :=
  benchD (zTilde P ζ δ)

theorem zetaCoordBench_def (P : Population) (ζ δ : ℕ) :
    zetaCoordBench P ζ δ = benchD (zTilde P ζ δ) := rfl

/-- Candidate positively invariant set $\mathcal{I}_{\zeta,\delta} =
\mathcal{I}_{\zeta,\eta,\eta',\zeta'}$ (`\eqref{th1_def5}`). -/
noncomputable def ISetPsi (P : Population) (ζ δ : ℕ) : Set (State P) :=
  ISet P ζ (etaBench P ζ δ) (etaCoordBench P ζ δ) (zetaCoordBench P ζ δ)

theorem ISetPsi_def (P : Population) (ζ δ : ℕ) :
    ISetPsi P ζ δ = ISet P ζ (etaBench P ζ δ) (etaCoordBench P ζ δ) (zetaCoordBench P ζ δ) := rfl

@[simp] theorem mem_ISetPsi_iff (P : Population) (ζ δ : ℕ) (x : State P) :
    x ∈ ISetPsi P ζ δ ↔
      x ∈ ISet P ζ (etaBench P ζ δ) (etaCoordBench P ζ δ) (zetaCoordBench P ζ δ) := Iff.rfl

/-- Number $M = \sum_{j=1}^\delta n'_j$ of $\mathtt{A}$-playing coordinators in
$\mathbf{y}^{\zeta,\delta}$. -/
def MCount (P : Population) (δ : ℕ) : ℕ :=
  P.sumNCoordLt δ

theorem MCount_def (P : Population) (δ : ℕ) : MCount P δ = P.sumNCoordLt δ := rfl

/-- Number $N = \sum_{j=1}^{\eta'-1} n'_j$ of $\mathtt{A}$-playing coordinators in
$\tilde{\mathbf{y}}^{\zeta,\delta}$ and $\hat{\mathbf{z}}^{\zeta,\delta}$. -/
noncomputable def NCount (P : Population) (ζ δ : ℕ) : ℕ :=
  P.sumNCoordLt (etaCoordBench P ζ δ - 1)

theorem NCount_def (P : Population) (ζ δ : ℕ) :
    NCount P ζ δ = P.sumNCoordLt (etaCoordBench P ζ δ - 1) := rfl

/-! ### Structural Properties of Benchmarks for $(\zeta, \delta) \in \Psi$ -/

section Structural

variable {P : Population} {ζ δ : ℕ}

private lemma sumNAntiLt_mono {m1 m2 : ℕ} (h : m1 ≤ m2) :
    P.sumNAntiLt m1 ≤ P.sumNAntiLt m2 :=
  Finset.sum_le_sum_of_subset fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

private lemma sumNCoordLt_mono {m1 m2 : ℕ} (h : m1 ≤ m2) :
    P.sumNCoordLt m1 ≤ P.sumNCoordLt m2 :=
  Finset.sum_le_sum_of_subset fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega

theorem yHat_xAnti_of_lt (hpsi : (ζ, δ) ∈ PsiSet P) {i : Fin P.b} (hi : i.val < ζ) :
    (yHat P ζ δ).xAnti i = P.nAnti i := by
  rcases hpsi with ⟨hζ, ⟨_, _, hhi⟩, _, _⟩
  exact (antiRTL_preserves_prefix (ySeed P ζ δ) hζ (fun r hr ↦ by simp [hr])
    (by simpa [ySeed_numA] using hhi)).2.1 i hi

theorem zeta_le_benchA_yHat (hpsi : (ζ, δ) ∈ PsiSet P) : ζ ≤ benchA (yHat P ζ δ) :=
  (le_benchA_iff (yHat P ζ δ) hpsi.1).mpr fun _ hi ↦ yHat_xAnti_of_lt hpsi hi

/-- For $(\zeta, \delta) \in \Psi$, $\zeta < \eta$. -/
theorem zeta_lt_etaBench (hpsi : (ζ, δ) ∈ PsiSet P) : ζ < etaBench P ζ δ :=
  lt_of_le_of_lt (zeta_le_benchA_yHat hpsi) (benchB_spec (yHat P ζ δ)).1

theorem etaBench_le_succ_b (P : Population) (ζ δ : ℕ) : etaBench P ζ δ ≤ P.b + 1 :=
  (benchB_spec (yHat P ζ δ)).2.1

theorem etaCoordBench_le_succ_b' (P : Population) (ζ δ : ℕ) : etaCoordBench P ζ δ ≤ P.b' + 1 :=
  (benchC_spec (yTilde P ζ δ)).2.1

theorem ySeed_le_yHat_xAnti (hpsi : (ζ, δ) ∈ PsiSet P) (i : Fin P.b) :
    (ySeed P ζ δ).xAnti i ≤ (yHat P ζ δ).xAnti i := by
  by_cases hi : i.val < ζ
  · simp [hi, yHat_xAnti_of_lt hpsi hi]
  · simp [hi]

theorem ySeed_numA_le_yHat_numA (hpsi : (ζ, δ) ∈ PsiSet P) :
    (ySeed P ζ δ).numA ≤ (yHat P ζ δ).numA := by
  rw [State.numA_def, State.numA_def, yHat_xCoord]
  exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ ySeed_le_yHat_xAnti hpsi i) _

theorem yTilde_xCoord_eq (P : Population) (ζ δ : ℕ) (j : Fin P.b') :
    (yTilde P ζ δ).xCoord j = if j.val < etaCoordBench P ζ δ - 1 then P.nCoord j else 0 := by
  have hstr := coordRTL_structure (yHat P ζ δ)
  have heq : etaCoordBench P ζ δ = benchD (coordRTL (yHat P ζ δ)) + 1 := hstr.1
  by_cases hj : j.val < etaCoordBench P ζ δ - 1
  · simp [hj, yTilde_def, hstr.2.1 j (by omega)]
  · simp [hj, yTilde_def, hstr.2.2.1 j (by omega)]

theorem yTilde_sum_xCoord (P : Population) (ζ δ : ℕ) :
    ∑ j, (yTilde P ζ δ).xCoord j = NCount P ζ δ := by
  rw [NCount_def]
  change ∑ j, (yTilde P ζ δ).xCoord j =
    ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < etaCoordBench P ζ δ - 1), P.nCoord j
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ yTilde_xCoord_eq P ζ δ j

theorem delta_lt_etaCoordBench (hpsi : (ζ, δ) ∈ PsiSet P) : δ < etaCoordBench P ζ δ := by
  rcases hpsi with ⟨hζ, ⟨hδ, hδ_lo, hδ_hi⟩, hlo, hhi⟩
  have hy_ge : ((P.sumNAntiLt ζ + P.sumNCoordLt δ : ℕ) : ℝ) ≤ ((yHat P ζ δ).numA : ℝ) := by
    have h1 := ySeed_numA_le_yHat_numA ⟨hζ, ⟨hδ, hδ_lo, hδ_hi⟩, hlo, hhi⟩
    rw [ySeed_numA] at h1
    exact_mod_cast h1
  have hpref : ∀ m ≤ δ, coordRTLPrefix m (yHat P ζ δ) = yHat P ζ δ := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < P.b' := by omega
      rw [coordRTLPrefix_succ _ hm_lt, ih (by omega)]
      let jm : Fin P.b' := ⟨m, hm_lt⟩
      have hjm_n : (yHat P ζ δ).xCoord jm = P.nCoord jm := by
        rw [yHat_xCoord, ySeed_xCoord]; simp [jm, show m < δ by omega]
      have hτ : P.tauCoord jm + 1 ≤ ((yHat P ζ δ).numA : ℝ) := by
        have h1 : P.tauCoordExt (m + 1) ≤ P.tauCoordExt δ :=
          P.tauCoordExt_monoOn (by omega) (by omega)
        have h2 : P.tauCoordExt (m + 1) = P.tauCoord jm := P.tauCoordExt_succ jm
        linarith
      exact updateAllCoord_eq_self_of_xCoord_eq_nCoord jm (yHat P ζ δ) hjm_n hτ
  have hle_d : δ ≤ benchD (yTilde P ζ δ) := by
    rw [le_benchD_iff (yTilde P ζ δ) hδ]
    intro j hj
    have hd_eq := hpref δ le_rfl
    have hstep : ∀ m, δ ≤ m → m ≤ P.b' →
        (coordRTLPrefix m (yHat P ζ δ)).xCoord j = P.nCoord j := by
      intro m hdm hmb
      induction m, hdm using Nat.le_induction with
      | base => rw [hd_eq, yHat_xCoord, ySeed_xCoord]; simp [hj]
      | succ m hdm ih =>
        have hm_lt : m < P.b' := by omega
        rw [coordRTLPrefix_succ _ hm_lt, updateAllCoord_xCoord_ne ⟨m, hm_lt⟩ _
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)]
        exact ih (by omega)
    simpa [yTilde_def, coordRTL_def] using hstep P.b' hδ le_rfl
  exact lt_of_le_of_lt hle_d (benchC_spec (yTilde P ζ δ)).1

theorem yTilde_numA_lt_tauCoordExt_etaCoordBench (P : Population) (ζ δ : ℕ) :
    ((yTilde P ζ δ).numA : ℝ) < P.tauCoordExt (etaCoordBench P ζ δ) := by
  have hle := etaCoordBench_le_succ_b' P ζ δ
  have hge1 : 1 ≤ etaCoordBench P ζ δ := by
    rw [etaCoordBench_def]; have := (benchC_spec (yTilde P ζ δ)).1; omega
  by_cases hlt : etaCoordBench P ζ δ ≤ P.b'
  · have hstr : ((yTilde P ζ δ).numA : ℝ) <
        P.tauCoord ⟨etaCoordBench P ζ δ - 1, by omega⟩ :=
      (coordRTL_structure (yHat P ζ δ)).2.2.2.1 hlt
    have hτ := P.tauCoordExt_succ ⟨etaCoordBench P ζ δ - 1, by omega⟩
    rw [show etaCoordBench P ζ δ - 1 + 1 = etaCoordBench P ζ δ by omega] at hτ
    linarith
  · rw [P.tauCoordExt_of_gt (by omega)]
    have : ((yTilde P ζ δ).numA : ℝ) ≤ (P.totalPop : ℝ) :=
      by exact_mod_cast (yTilde P ζ δ).numA_le_totalPop
    linarith

/-- For $(\zeta, \delta) \in \Psi$, $\tau_\eta < A(\mathbf{y}^{\zeta,\delta})$. -/
theorem tauAntiExt_etaBench_lt_ySeed_numA (hpsi : (ζ, δ) ∈ PsiSet P) :
    P.tauAntiExt (etaBench P ζ δ) < ((ySeed P ζ δ).numA : ℝ) := by
  have hgt_ζ := zeta_lt_etaBench hpsi
  have hle_b := etaBench_le_succ_b P ζ δ
  have hη_def := etaBench_def P ζ δ
  by_cases hηb : etaBench P ζ δ ≤ P.b
  · have hfix : ∀ m ≤ P.b - etaBench P ζ δ,
        antiRTLSteps m (ySeed P ζ δ) = ySeed P ζ δ := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < P.b := by omega
        rw [antiRTLSteps_succ _ hm_lt, ih (by omega)]
        let rm : Fin P.b := ⟨P.b - 1 - m, by omega⟩
        have hrm0 : (ySeed P ζ δ).xAnti rm = 0 := by simp [rm]; omega
        have hend0 : (updateAllAnti rm (ySeed P ζ δ)).xAnti rm = 0 := by
          rw [← ih (by omega), ← antiRTLSteps_succ _ hm_lt,
            ← antiRTLSteps_agree_of_ge (ySeed P ζ δ) (m := m + 1) (k := P.b) (by omega)
              (by dsimp [rm]; omega), ← antiRTL_def, ← yHat_def]
          exact (benchB_spec (yHat P ζ δ)).2.2 rm (by dsimp [rm]; omega)
        by_contra hneq
        have hle_τ : ((ySeed P ζ δ).numA : ℝ) ≤ P.tauAnti rm := by
          by_contra hgt
          exact hneq (updateAllAnti_eq_self_of_xAnti_eq_zero rm _ hrm0 (not_le.mp hgt))
        rcases (updateAllAnti_le rm (ySeed P ζ δ) hle_τ).2.2 with ⟨hn | hfl, hbal⟩
        · have := P.hnAnti rm; omega
        · have : ((ySeed P ζ δ).numA : ℤ) ≤ ⌊P.tauAnti rm⌋ := Int.le_floor.mpr hle_τ
          omega
    let rη : Fin P.b := ⟨etaBench P ζ δ - 1, by omega⟩
    have hstep := antiRTLSteps_one_based (ySeed P ζ δ) (k := etaBench P ζ δ) (by omega) hηb
    rw [hfix _ le_rfl] at hstep
    have hr0 : (ySeed P ζ δ).xAnti rη = 0 := by simp [rη]; omega
    have hend0 : (updateAllAnti rη (ySeed P ζ δ)).xAnti rη = 0 := by
      change (updateAllAnti ⟨etaBench P ζ δ - 1, _⟩ (ySeed P ζ δ)).xAnti rη = 0
      rw [← hstep, ← antiRTLSteps_agree_of_ge (ySeed P ζ δ) (m := P.b + 1 - etaBench P ζ δ)
        (k := P.b) (by omega) (by dsimp [rη]; omega), ← antiRTL_def, ← yHat_def]
      exact (benchB_spec (yHat P ζ δ)).2.2 rη (by dsimp [rη]; omega)
    have hτ_eq : P.tauAntiExt (etaBench P ζ δ) = P.tauAnti rη := by
      have h := P.tauAntiExt_succ rη
      rwa [show rη.val + 1 = etaBench P ζ δ by dsimp [rη]; omega] at h
    rw [hτ_eq]
    by_contra hle_τ
    rcases (updateAllAnti_le rη (ySeed P ζ δ) (not_lt.mp hle_τ)).2.2 with ⟨hn | hfl, hbal⟩
    · have := P.hnAnti rη; omega
    · have : ((ySeed P ζ δ).numA : ℤ) ≤ ⌊P.tauAnti rη⌋ := Int.le_floor.mpr (not_lt.mp hle_τ)
      omega
  · rw [P.tauAntiExt_of_gt (by omega)]
    have : (0 : ℝ) ≤ ((ySeed P ζ δ).numA : ℝ) := Nat.cast_nonneg _
    linarith

theorem ySeed_numA_le_zSeed_numA (hpsi : (ζ, δ) ∈ PsiSet P) :
    (ySeed P ζ δ).numA ≤ (zSeed P ζ δ).numA := by
  have h1 := zeta_lt_etaBench hpsi
  have h2 := delta_lt_etaCoordBench hpsi
  rw [ySeed_numA, zSeed_numA]
  exact Nat.add_le_add (sumNAntiLt_mono (by omega)) (sumNCoordLt_mono (by omega))

theorem yTilde_numA_le_zSeed_numA (P : Population) (ζ δ : ℕ) :
    (yTilde P ζ δ).numA ≤ (zSeed P ζ δ).numA := by
  have hη_def := etaBench_def P ζ δ
  rw [State.numA_def, State.numA_def, yTilde_sum_xCoord, zSeed_sum_xCoord, NCount_def]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
  rw [yTilde_xAnti, zSeed_xAnti]
  by_cases hi : i.val < etaBench P ζ δ - 1
  · simp [hi, (yHat P ζ δ).hxAnti i]
  · simp [hi, (benchB_spec (yHat P ζ δ)).2.2 i (by omega)]

/-- For $(\zeta, \delta) \in \Psi$, types $i \ge \eta$ remain at $0$ in
$\hat{\mathbf{z}}^{\zeta,\delta}$. -/
theorem zHat_xAnti_eq_zero_of_ge (hpsi : (ζ, δ) ∈ PsiSet P) (i : Fin P.b)
    (hi : etaBench P ζ δ ≤ i.val + 1) : (zHat P ζ δ).xAnti i = 0 := by
  have hη1 : 1 ≤ etaBench P ζ δ := by have := zeta_lt_etaBench hpsi; omega
  have hηb : etaBench P ζ δ ≤ P.b := by have := i.isLt; omega
  have hτ_lt : P.tauAnti ⟨etaBench P ζ δ - 1, by omega⟩ < ((zSeed P ζ δ).numA : ℝ) := by
    have h1 := tauAntiExt_etaBench_lt_ySeed_numA hpsi
    have h2 : P.tauAntiExt (etaBench P ζ δ) = P.tauAnti ⟨etaBench P ζ δ - 1, by omega⟩ := by
      have h := P.tauAntiExt_succ ⟨etaBench P ζ δ - 1, by omega⟩
      rwa [show etaBench P ζ δ - 1 + 1 = etaBench P ζ δ by omega] at h
    have h3 : ((ySeed P ζ δ).numA : ℝ) ≤ ((zSeed P ζ δ).numA : ℝ) :=
      by exact_mod_cast ySeed_numA_le_zSeed_numA hpsi
    linarith
  exact (antiLTRFrom_preserves_suffix (zSeed P ζ δ) (ζ + 1) hη1 hηb
    (fun r hr ↦ by simp; omega) hτ_lt).1 i hi

theorem zHat_xAnti_of_lt (hpsi : (ζ, δ) ∈ PsiSet P) {i : Fin P.b} (hi : i.val < ζ) :
    (zHat P ζ δ).xAnti i = P.nAnti i := by
  have hlt := zeta_lt_etaBench hpsi
  rw [zHat_def, antiLTRFrom_xAnti_of_lt _ (by omega), zSeed_xAnti]
  simp [show i.val < etaBench P ζ δ - 1 by omega]

theorem zeta_le_benchA_zHat (hpsi : (ζ, δ) ∈ PsiSet P) : ζ ≤ benchA (zHat P ζ δ) :=
  (le_benchA_iff (zHat P ζ δ) hpsi.1).mpr fun _ hi ↦ zHat_xAnti_of_lt hpsi hi

theorem benchB_zHat_le_etaBench (hpsi : (ζ, δ) ∈ PsiSet P) :
    benchB (zHat P ζ δ) ≤ etaBench P ζ δ := by
  have h1 : 1 ≤ etaBench P ζ δ := by have := zeta_lt_etaBench hpsi; omega
  exact (benchB_le_iff (zHat P ζ δ) h1 (etaBench_le_succ_b P ζ δ)).mpr
    (zHat_xAnti_eq_zero_of_ge hpsi)

/-- For $(\zeta, \delta) \in \Psi$, $A(\hat{\mathbf{z}}^{\zeta,\delta}) \le
A(\tilde{\mathbf{y}}^{\zeta,\delta})$. -/
theorem zHat_numA_le_yTilde_numA (hpsi : (ζ, δ) ∈ PsiSet P) :
    (zHat P ζ δ).numA ≤ (yTilde P ζ δ).numA := by
  have hgt_ζ := zeta_lt_etaBench hpsi
  have hη_le := etaBench_le_succ_b P ζ δ
  rcases eq_or_lt_of_le (by omega : ζ + 1 ≤ etaBench P ζ δ) with heq | hlt
  · have hsame : zHat P ζ δ = yTilde P ζ δ := by
      ext k
      · by_cases hk : k.val < ζ
        · rw [zHat_xAnti_of_lt hpsi hk, yTilde_xAnti, yHat_xAnti_of_lt hpsi hk]
        · rw [zHat_xAnti_eq_zero_of_ge hpsi k (by omega), yTilde_xAnti,
            (benchB_spec (yHat P ζ δ)).2.2 k (by rw [← etaBench_def]; omega)]
      · rw [zHat_xCoord, zSeed_xCoord, yTilde_xCoord_eq]
    rw [hsame]
  · have hζ_lt_b : ζ < P.b := by omega
    have hfl_yt : ⌊P.tauAnti ⟨ζ, hζ_lt_b⟩⌋ + 1 ≤ ((yTilde P ζ δ).numA : ℤ) := by
      have hlo := hpsi.2.2.1
      rw [P.tauAntiExt_succ ⟨ζ, hζ_lt_b⟩] at hlo
      exact Int.add_one_le_of_lt (Int.floor_lt.mpr hlo)
    have hfl_zs : ⌊P.tauAnti ⟨ζ, hζ_lt_b⟩⌋ + 1 ≤ ((zSeed P ζ δ).numA : ℤ) :=
      le_trans hfl_yt (by exact_mod_cast yTilde_numA_le_zSeed_numA P ζ δ)
    have hinv : ∀ m (hm : m + ζ + 1 ≤ etaBench P ζ δ),
        let zm := antiLTRRange ζ m (zSeed P ζ δ)
        ⌊P.tauAnti ⟨if m = 0 then ζ else ζ + m - 1, by split_ifs <;> omega⟩⌋ +
          1 ≤ (zm.numA : ℤ) ∧
          ((∀ r : Fin P.b, ζ ≤ r.val → r.val < ζ + m → zm.xAnti r = 0) ∨
            (zm.numA : ℤ) ≤ ⌊P.tauAnti ⟨ζ, hζ_lt_b⟩⌋ + 1) := by
      intro m hm; induction m with
      | zero =>
        simp only [antiLTRRange_zero, ↓reduceIte]
        exact ⟨hfl_zs, Or.inl fun _ h1 h2 ↦ by omega⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨hge_m, hdisj⟩
        set zm := antiLTRRange ζ m (zSeed P ζ δ)
        have hstep_lt : ζ + m < P.b := by omega
        let km : Fin P.b := ⟨ζ + m, hstep_lt⟩
        have hτ_le : P.tauAnti km ≤ P.tauAnti
            ⟨if m = 0 then ζ else ζ + m - 1, by split_ifs <;> omega⟩ := by
          rcases eq_or_lt_of_le (by split_ifs <;> omega :
              (if m = 0 then ζ else ζ + m - 1) ≤ ζ + m) with he | hlt'
          · exact (Fin.ext (by dsimp [km]; omega) :
              (⟨if m = 0 then ζ else ζ + m - 1, by split_ifs <;> omega⟩ : Fin P.b) = km) ▸ le_rfl
          · exact (P.tauAnti_strictAnti (Fin.mk_lt_mk.mpr hlt')).le
        have hkm_ge : ⌊P.tauAnti km⌋ + 1 ≤ (zm.numA : ℤ) :=
          le_trans (Int.add_le_add_right (Int.floor_mono hτ_le) 1) hge_m
        have hupd := updateAllAnti_numA_ge_of_ge km zm hkm_ge
        have hτ0 : ⌊P.tauAnti km⌋ + 1 ≤ ⌊P.tauAnti ⟨ζ, hζ_lt_b⟩⌋ + 1 := by
          refine Int.add_le_add_right (Int.floor_mono ?_) 1
          rcases eq_or_ne m 0 with rfl | hm0
          · exact le_rfl
          · exact (P.tauAnti_strictAnti (Fin.mk_lt_mk.mpr (by omega))).le
        change ⌊P.tauAnti ⟨if m + 1 = 0 then ζ else ζ + (m + 1) - 1, _⟩⌋ + 1 ≤
          ((antiLTRRange ζ (m + 1) (zSeed P ζ δ)).numA : ℤ) ∧ _
        rw [antiLTRRange_succ _ hstep_lt]
        have hfin : (⟨if m + 1 = 0 then ζ else ζ + (m + 1) - 1, by split_ifs <;> omega⟩ :
            Fin P.b) = km := Fin.ext (by simp [km])
        rw [hfin]
        refine ⟨hupd.2, ?_⟩
        rcases hdisj with hall0 | hle_fl
        · by_cases hgt : P.tauAnti km + 1 < (zm.numA : ℝ)
          · rcases (updateAllAnti_gt km zm hgt).2.2.1 with hk0 | hfl_eq
            · left; intro r hr1 hr2
              rcases eq_or_lt_of_le (by omega : r.val ≤ ζ + m) with hre | hrlt
              · exact (Fin.ext hre : r = km) ▸ hk0
              · rw [updateAllAnti_xAnti_ne km zm (fun e ↦ by
                  have := congrArg Fin.val e; dsimp [km] at this; omega)]
                exact hall0 r hr1 hrlt
            · exact Or.inr (hfl_eq.le.trans hτ0)
          · have hgt0 : P.tauAnti km < (zm.numA : ℝ) := by
              have : (⌊P.tauAnti km⌋ : ℝ) + 1 ≤ (zm.numA : ℝ) := by exact_mod_cast hkm_ge
              linarith [Int.lt_floor_add_one (P.tauAnti km)]
            exact Or.inr ((updateAllAnti_eq_self km zm hgt0 (not_lt.mp hgt)).2.le.trans hτ0)
        · exact Or.inr (le_trans (by exact_mod_cast hupd.1) hle_fl)
    have htail : ∀ d, etaBench P ζ δ - 1 - ζ + d ≤ P.b - ζ →
        antiLTRRange ζ (etaBench P ζ δ - 1 - ζ + d) (zSeed P ζ δ) =
          antiLTRRange ζ (etaBench P ζ δ - 1 - ζ) (zSeed P ζ δ) := by
      intro d hd; induction d with
      | zero => rfl
      | succ d ih =>
        have hlt_d : ζ + (etaBench P ζ δ - 1 - ζ + d) < P.b := by omega
        rw [show etaBench P ζ δ - 1 - ζ + (d + 1) = (etaBench P ζ δ - 1 - ζ + d) + 1 by omega,
          antiLTRRange_succ _ hlt_d, ih (by omega)]
        set z0 := antiLTRRange ζ (etaBench P ζ δ - 1 - ζ) (zSeed P ζ δ)
        let kd : Fin P.b := ⟨ζ + (etaBench P ζ δ - 1 - ζ + d), hlt_d⟩
        have hkd0 : z0.xAnti kd = 0 := by
          rw [antiLTRRange_xAnti_of_not_mem _ (Or.inr (by dsimp [kd]; omega)), zSeed_xAnti]
          simp [kd]; omega
        have hη_b : etaBench P ζ δ ≤ P.b := by omega
        have hτ_lt : P.tauAnti kd < (z0.numA : ℝ) := by
          have hkd_le : P.tauAnti kd ≤ P.tauAnti ⟨etaBench P ζ δ - 1, by omega⟩ := by
            rcases eq_or_lt_of_le (by dsimp [kd]; omega :
                etaBench P ζ δ - 1 ≤ kd.val) with he | hlt'
            · exact (Fin.ext he : (⟨etaBench P ζ δ - 1, by omega⟩ : Fin P.b) = kd) ▸ le_rfl
            · exact (P.tauAnti_strictAnti (Fin.mk_lt_mk.mpr hlt')).le
          have hpres : P.tauAnti ⟨etaBench P ζ δ - 1, by omega⟩ < (z0.numA : ℝ) := by
            have hge := (hinv (etaBench P ζ δ - 1 - ζ) (by omega)).1
            have hidx : (⟨if etaBench P ζ δ - 1 - ζ = 0 then ζ
                else ζ + (etaBench P ζ δ - 1 - ζ) - 1, by split_ifs <;> omega⟩ : Fin P.b) =
                ⟨etaBench P ζ δ - 2, by omega⟩ := Fin.ext (by dsimp; split_ifs <;> omega)
            rw [hidx] at hge
            have hge_r : (⌊P.tauAnti ⟨etaBench P ζ δ - 2, by omega⟩⌋ : ℝ) + 1 ≤ (z0.numA : ℝ) :=
              by exact_mod_cast hge
            have hst := P.tauAnti_strictAnti
              (Fin.mk_lt_mk.mpr (by omega) :
                (⟨etaBench P ζ δ - 2, by omega⟩ : Fin P.b) < ⟨etaBench P ζ δ - 1, by omega⟩)
            linarith [Int.lt_floor_add_one (P.tauAnti ⟨etaBench P ζ δ - 2, by omega⟩)]
          linarith
        exact updateAllAnti_eq_self_of_xAnti_eq_zero kd z0 hkd0 hτ_lt
    have hzhat_eq : zHat P ζ δ = antiLTRRange ζ (etaBench P ζ δ - 1 - ζ) (zSeed P ζ δ) := by
      rw [zHat_def, antiLTRFrom_def, show ζ + 1 - 1 = ζ by omega,
        show P.b + 1 - (ζ + 1) = (etaBench P ζ δ - 1 - ζ) + (P.b - (etaBench P ζ δ - 1)) by omega]
      exact htail (P.b - (etaBench P ζ δ - 1)) (by omega)
    rcases (hinv (etaBench P ζ δ - 1 - ζ) (by omega)).2 with hall0 | hle_fl
    · rw [State.numA_def, State.numA_def, zHat_sum_xCoord, yTilde_sum_xCoord, NCount_def]
      refine Nat.add_le_add_right (Finset.sum_le_sum fun r _ ↦ ?_) _
      rw [yTilde_xAnti]
      by_cases hr : r.val < ζ
      · rw [zHat_xAnti_of_lt hpsi hr, yHat_xAnti_of_lt hpsi hr]
      · by_cases hr2 : r.val < ζ + (etaBench P ζ δ - 1 - ζ)
        · rw [hzhat_eq, hall0 r (by omega) hr2]; exact Nat.zero_le _
        · rw [zHat_xAnti_eq_zero_of_ge hpsi r (by omega)]
          exact Nat.zero_le _
    · rw [← hzhat_eq] at hle_fl
      exact_mod_cast le_trans hle_fl hfl_yt

/-- For $(\zeta, \delta) \in \Psi$, $\zeta' < \eta'$. -/
theorem zetaCoordBench_lt_etaCoordBench (hpsi : (ζ, δ) ∈ PsiSet P) :
    zetaCoordBench P ζ δ < etaCoordBench P ζ δ := by
  have hη'_le := etaCoordBench_le_succ_b' P ζ δ
  have hζ'_le := benchD_le (zTilde P ζ δ)
  rcases eq_or_lt_of_le hη'_le with heq | hlt
  · rw [zetaCoordBench_def, heq]; omega
  · have hη'1 : 1 ≤ etaCoordBench P ζ δ := by have := delta_lt_etaCoordBench hpsi; omega
    let j0 : Fin P.b' := ⟨etaCoordBench P ζ δ - 1, by omega⟩
    have hz_lt : ((zHat P ζ δ).numA : ℝ) < P.tauCoord j0 := by
      have h1 : ((zHat P ζ δ).numA : ℝ) ≤ ((yTilde P ζ δ).numA : ℝ) :=
        by exact_mod_cast zHat_numA_le_yTilde_numA hpsi
      have h2 := yTilde_numA_lt_tauCoordExt_etaCoordBench P ζ δ
      have h3 := P.tauCoordExt_succ j0
      rw [show j0.val + 1 = etaCoordBench P ζ δ by dsimp [j0]; omega] at h3
      linarith
    have hfix : ∀ m ≤ P.b' + 1 - etaCoordBench P ζ δ,
        coordLTRSteps m (zHat P ζ δ) = zHat P ζ δ := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < P.b' := by omega
        rw [coordLTRSteps_succ _ hm_lt, ih (by omega)]
        let jm : Fin P.b' := ⟨P.b' - 1 - m, by omega⟩
        have hjm0 : (zHat P ζ δ).xCoord jm = 0 := by
          rw [zHat_xCoord, zSeed_xCoord]; simp [jm]; omega
        have hτ : ((zHat P ζ δ).numA : ℝ) < P.tauCoord jm := by
          rcases eq_or_lt_of_le (by dsimp [j0, jm]; omega : j0.val ≤ jm.val) with he | hlt'
          · exact (Fin.ext he : j0 = jm) ▸ hz_lt
          · exact lt_trans hz_lt (P.tauCoord_strictMono (Fin.mk_lt_mk.mpr hlt'))
        exact updateAllCoord_eq_self_of_xCoord_eq_zero jm (zHat P ζ δ) hjm0 hτ
    have hj0_zero : (zTilde P ζ δ).xCoord j0 = 0 := by
      rw [zTilde_def, coordLTR_def,
        coordLTRSteps_agree_of_ge (zHat P ζ δ) (m := P.b' + 1 - etaCoordBench P ζ δ)
          (k := P.b') (by omega) (by dsimp [j0]; omega),
        hfix _ le_rfl, zHat_xCoord, zSeed_xCoord]
      simp [j0]
    by_contra hge
    have hj0_n := benchD_spec (zTilde P ζ δ) j0 (by rw [← zetaCoordBench_def]; dsimp [j0]; omega)
    have := P.hnCoord j0
    omega

/-- For $(\zeta, \delta) \in \Psi$, $(\zeta, \eta, \eta', \zeta') \in \Omega$. -/
theorem isQuadruple_of_mem_PsiSet (hpsi : (ζ, δ) ∈ PsiSet P) :
    IsQuadruple P ζ (etaBench P ζ δ) (etaCoordBench P ζ δ) (zetaCoordBench P ζ δ) :=
  ⟨hpsi.1, zeta_lt_etaBench hpsi, etaBench_le_succ_b P ζ δ, benchD_le (zTilde P ζ δ),
    zetaCoordBench_lt_etaCoordBench hpsi, etaCoordBench_le_succ_b' P ζ δ⟩

/-- For $(\zeta, \delta) \in \Psi$, $\delta \le \zeta'$ (first half of the proof of
Lemma ). -/
theorem delta_le_zetaCoordBench (hpsi : (ζ, δ) ∈ PsiSet P) : δ ≤ zetaCoordBench P ζ δ := by
  by_contra hlt
  have hδ_pos : 0 < δ := by omega
  have hδ_b' : δ ≤ P.b' := hpsi.2.1.1
  let jδ : Fin P.b' := ⟨δ - 1, by omega⟩
  have hjδ0 : (coordLTR (zHat P ζ δ)).xCoord jδ = 0 := by
    have hstr := (coordLTR_structure (zHat P ζ δ)).2.2.1 jδ
    have hz_def := zetaCoordBench_def P ζ δ
    rw [zTilde_def] at hz_def
    exact hstr (by dsimp [jδ]; omega)
  have hxN : ∀ k : Fin P.b', k ≤ jδ → (zHat P ζ δ).xCoord k = P.nCoord k := by
    intro k hk
    have hlt_η' := delta_lt_etaCoordBench hpsi
    have hk_lt : k.val < etaCoordBench P ζ δ - 1 := by
      have := Fin.le_def.mp hk; dsimp [jδ] at this; omega
    rw [zHat_xCoord, zSeed_xCoord]; simp [hk_lt]
  have hlt_τ := coordLTR_lt_of_zero (zHat P ζ δ) jδ hjδ0 hxN
  rw [show jδ.val + 1 = δ by dsimp [jδ]; omega] at hlt_τ
  have hanti_ge : P.sumNAntiLt ζ ≤ ∑ i, (zHat P ζ δ).xAnti i := by
    change ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), P.nAnti i ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin P.b ↦ i.val < ζ)]
    have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), (zHat P ζ δ).xAnti i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), P.nAnti i :=
      Finset.sum_congr rfl fun i hi ↦ zHat_xAnti_of_lt hpsi (Finset.mem_filter.mp hi).2
    rw [heq]; omega
  have hτ_eq : P.tauCoordExt δ = P.tauCoord jδ := by
    have h := P.tauCoordExt_succ jδ
    rwa [show jδ.val + 1 = δ by dsimp [jδ]; omega] at h
  have hδ_lo := hpsi.2.1.2.1
  have hcast : ((P.sumNAntiLt ζ + P.sumNCoordLt δ : ℕ) : ℝ) ≤
      ((∑ i, (zHat P ζ δ).xAnti i) + P.sumNCoordLt δ : ℝ) := by
    push_cast; exact_mod_cast Nat.add_le_add_right hanti_ge _
  linarith

end Structural

/-! ### Reusable One-Step Coordinate Preservation and Monotonicity Lemmas -/

section StepHelpers

variable {P : Population}

private lemma step_anti_A_eq (x : State P) (i : Fin P.b)
    (ha : (⟨.anti i, .A⟩ : Activation P).IsValid x) :
    ∃ h : 0 < x.xAnti i, step x ⟨.anti i, .A⟩ ha =
      if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B then x.subAnti i h else x := ⟨ha, rfl⟩

private lemma step_anti_B_eq (x : State P) (i : Fin P.b)
    (ha : (⟨.anti i, .B⟩ : Activation P).IsValid x) :
    ∃ h : x.xAnti i < P.nAnti i, step x ⟨.anti i, .B⟩ ha =
      if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A then x.addAnti i h else x := ⟨ha, rfl⟩

private lemma step_coord_A_eq (x : State P) (j : Fin P.b')
    (ha : (⟨.coord j, .A⟩ : Activation P).IsValid x) :
    ∃ h : 0 < x.xCoord j, step x ⟨.coord j, .A⟩ ha =
      if Activation.nextStrategy x ⟨.coord j, .A⟩ = .B then x.subCoord j h else x := ⟨ha, rfl⟩

private lemma step_coord_B_eq (x : State P) (j : Fin P.b')
    (ha : (⟨.coord j, .B⟩ : Activation P).IsValid x) :
    ∃ h : x.xCoord j < P.nCoord j, step x ⟨.coord j, .B⟩ ha =
      if Activation.nextStrategy x ⟨.coord j, .B⟩ = .A then x.addCoord j h else x := ⟨ha, rfl⟩

theorem isStep_xCoord_eq_nCoord_of_ge {x y : State P} (hstep : IsStep x y) {j : Fin P.b'}
    (hx : x.xCoord j = P.nCoord j) (hτ : P.tauCoord j + 1 ≤ (x.numA : ℝ)) :
    y.xCoord j = P.nCoord j := by
  rcases hstep with ⟨⟨k, c⟩, ha, rfl⟩
  cases k with
  | anti i =>
    cases c
    · obtain ⟨_, e⟩ := step_anti_A_eq x i ha; rw [e]; split_ifs <;> simp [hx]
    · obtain ⟨_, e⟩ := step_anti_B_eq x i ha; rw [e]; split_ifs <;> simp [hx]
  | coord l =>
    by_cases hlj : j = l
    · subst hlj; cases c
      · obtain ⟨h, e⟩ := step_coord_A_eq x j ha
        rw [e, ((lem_updateRule x).2.2.1 j h).1.mpr hτ]; simp [hx]
      · exfalso; obtain ⟨h, _⟩ := step_coord_B_eq x j ha; omega
    · cases c
      · obtain ⟨_, e⟩ := step_coord_A_eq x l ha; rw [e]; split_ifs <;> simp [hlj, hx]
      · obtain ⟨_, e⟩ := step_coord_B_eq x l ha; rw [e]; split_ifs <;> simp [hlj, hx]

theorem isStep_xCoord_eq_zero_of_lt {x y : State P} (hstep : IsStep x y) {j : Fin P.b'}
    (hx : x.xCoord j = 0) (hτ : (x.numA : ℝ) < P.tauCoord j) :
    y.xCoord j = 0 := by
  rcases hstep with ⟨⟨k, c⟩, ha, rfl⟩
  cases k with
  | anti i =>
    cases c
    · obtain ⟨_, e⟩ := step_anti_A_eq x i ha; rw [e]; split_ifs <;> simp [hx]
    · obtain ⟨_, e⟩ := step_anti_B_eq x i ha; rw [e]; split_ifs <;> simp [hx]
  | coord l =>
    by_cases hlj : j = l
    · subst hlj; cases c
      · exfalso; obtain ⟨h, _⟩ := step_coord_A_eq x j ha; omega
      · obtain ⟨_, e⟩ := step_coord_B_eq x j ha
        rw [e, ((lem_updateRule x).2.2.2 j).2.mpr hτ]; simp [hx]
    · cases c
      · obtain ⟨_, e⟩ := step_coord_A_eq x l ha; rw [e]; split_ifs <;> simp [hlj, hx]
      · obtain ⟨_, e⟩ := step_coord_B_eq x l ha; rw [e]; split_ifs <;> simp [hlj, hx]

theorem isStep_xAnti_eq_nAnti_of_le {x y : State P} (hstep : IsStep x y) {i : Fin P.b}
    (hx : x.xAnti i = P.nAnti i) (hτ : (x.numA : ℝ) ≤ P.tauAnti i + 1) :
    y.xAnti i = P.nAnti i := by
  rcases hstep with ⟨⟨k, c⟩, ha, rfl⟩
  cases k with
  | anti r =>
    by_cases hri : i = r
    · subst hri; cases c
      · obtain ⟨h, e⟩ := step_anti_A_eq x i ha
        rw [e, ((lem_updateRule x).1 i h).1.mpr hτ]; simp [hx]
      · exfalso; obtain ⟨h, _⟩ := step_anti_B_eq x i ha; omega
    · cases c
      · obtain ⟨_, e⟩ := step_anti_A_eq x r ha; rw [e]; split_ifs <;> simp [hri, hx]
      · obtain ⟨_, e⟩ := step_anti_B_eq x r ha; rw [e]; split_ifs <;> simp [hri, hx]
  | coord j =>
    cases c
    · obtain ⟨_, e⟩ := step_coord_A_eq x j ha; rw [e]; split_ifs <;> simp [hx]
    · obtain ⟨_, e⟩ := step_coord_B_eq x j ha; rw [e]; split_ifs <;> simp [hx]

theorem isStep_xAnti_eq_zero_of_gt {x y : State P} (hstep : IsStep x y) {i : Fin P.b}
    (hx : x.xAnti i = 0) (hτ : P.tauAnti i < (x.numA : ℝ)) :
    y.xAnti i = 0 := by
  rcases hstep with ⟨⟨k, c⟩, ha, rfl⟩
  cases k with
  | anti r =>
    by_cases hri : i = r
    · subst hri; cases c
      · exfalso; obtain ⟨h, _⟩ := step_anti_A_eq x i ha; omega
      · obtain ⟨_, e⟩ := step_anti_B_eq x i ha
        rw [e, ((lem_updateRule x).2.1 i).1.mpr hτ]; simp [hx]
    · cases c
      · obtain ⟨_, e⟩ := step_anti_A_eq x r ha; rw [e]; split_ifs <;> simp [hri, hx]
      · obtain ⟨_, e⟩ := step_anti_B_eq x r ha; rw [e]; split_ifs <;> simp [hri, hx]
  | coord j =>
    cases c
    · obtain ⟨_, e⟩ := step_coord_A_eq x j ha; rw [e]; split_ifs <;> simp [hx]
    · obtain ⟨_, e⟩ := step_coord_B_eq x j ha; rw [e]; split_ifs <;> simp [hx]

theorem isStep_xAnti_le_of_gt {x y : State P} (hstep : IsStep x y) {i : Fin P.b}
    (hτ : P.tauAnti i < (x.numA : ℝ)) : y.xAnti i ≤ x.xAnti i := by
  rcases hstep with ⟨⟨k, c⟩, ha, rfl⟩
  cases k with
  | anti r =>
    by_cases hri : i = r
    · subst hri; cases c
      · obtain ⟨_, e⟩ := step_anti_A_eq x i ha; rw [e]; split_ifs <;> simp
      · obtain ⟨_, e⟩ := step_anti_B_eq x i ha
        rw [e, ((lem_updateRule x).2.1 i).1.mpr hτ]; simp
    · cases c
      · obtain ⟨_, e⟩ := step_anti_A_eq x r ha; rw [e]; split_ifs <;> simp [hri]
      · obtain ⟨_, e⟩ := step_anti_B_eq x r ha; rw [e]; split_ifs <;> simp [hri]
  | coord j =>
    cases c
    · obtain ⟨_, e⟩ := step_coord_A_eq x j ha; rw [e]; split_ifs <;> simp
    · obtain ⟨_, e⟩ := step_coord_B_eq x j ha; rw [e]; split_ifs <;> simp

theorem isStep_xAnti_ge_of_le {x y : State P} (hstep : IsStep x y) {i : Fin P.b}
    (hτ : (x.numA : ℝ) ≤ P.tauAnti i + 1) : x.xAnti i ≤ y.xAnti i := by
  rcases hstep with ⟨⟨k, c⟩, ha, rfl⟩
  cases k with
  | anti r =>
    by_cases hri : i = r
    · subst hri; cases c
      · obtain ⟨h, e⟩ := step_anti_A_eq x i ha
        rw [e, ((lem_updateRule x).1 i h).1.mpr hτ]; simp
      · obtain ⟨_, e⟩ := step_anti_B_eq x i ha; rw [e]; split_ifs <;> simp
    · cases c
      · obtain ⟨_, e⟩ := step_anti_A_eq x r ha; rw [e]; split_ifs <;> simp [hri]
      · obtain ⟨_, e⟩ := step_anti_B_eq x r ha; rw [e]; split_ifs <;> simp [hri]
  | coord j =>
    cases c
    · obtain ⟨_, e⟩ := step_coord_A_eq x j ha; rw [e]; split_ifs <;> simp
    · obtain ⟨_, e⟩ := step_coord_B_eq x j ha; rw [e]; split_ifs <;> simp

theorem sumNAntiLt_le_sum_of_benchA {x : State P} {p : ℕ} (hp : p ≤ benchA x) :
    P.sumNAntiLt p ≤ ∑ i, x.xAnti i := by
  change ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < p), P.nAnti i ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin P.b ↦ i.val < p)]
  have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < p), x.xAnti i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < p), P.nAnti i :=
    Finset.sum_congr rfl fun i hi ↦
      benchA_spec x i (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hp)
  rw [heq]; omega

theorem sumNCoordLt_le_sum_of_benchD {x : State P} {p' : ℕ} (hp' : p' ≤ benchD x) :
    P.sumNCoordLt p' ≤ ∑ j, x.xCoord j := by
  change ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < p'), P.nCoord j ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin P.b' ↦ j.val < p')]
  have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < p'), x.xCoord j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < p'), P.nCoord j :=
    Finset.sum_congr rfl fun j hj ↦
      benchD_spec x j (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hp')
  rw [heq]; omega

theorem sum_xCoord_le_sumNCoordLt_of_benchC {x : State P} {q' : ℕ} (hq' : benchC x ≤ q') :
    ∑ j, x.xCoord j ≤ P.sumNCoordLt (q' - 1) := by
  change _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < q' - 1), P.nCoord j
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin P.b' ↦ j.val < q' - 1)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < q' - 1), x.xCoord j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < q' - 1), P.nCoord j :=
    Finset.sum_le_sum fun j _ ↦ x.hxCoord j
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ ¬ j.val < q' - 1), x.xCoord j = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      (benchC_spec x).2.2 j (by have := (Finset.mem_filter.mp hj).2; omega)
  omega

end StepHelpers

/-! ### Subsection 4.3: Preliminary Conditional Trajectory Lemmas -/

section PreliminaryLemmas

variable {P : Population} {ζ δ : ℕ}

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$ and
$x^{\mathtt{a}}(t) \ge \zeta$ for all $t \le T$, then $x^{\mathtt{d}}(t) \ge \delta$ for all
$t \le T$. -/
theorem lem15 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) {T : ℕ} (hA : ∀ t ≤ T, ζ ≤ benchA (traj t)) :
    ∀ t ≤ T, δ ≤ benchD (traj t) := by
  have hδ_b' : δ ≤ P.b' := hpsi.2.1.1
  intro t ht
  induction t with
  | zero =>
    have hx0 := (mem_XSet_iff_bench (traj 0) (isQuadruple_of_mem_PsiSet hpsi)).mp
      ((mem_ISet_iff P _ _ _ _ _).mp h0).1
    exact le_trans (delta_le_zetaCoordBench hpsi) hx0.2.2.2
  | succ t ih =>
    have iht := ih (by omega)
    rw [le_benchD_iff (traj (t + 1)) hδ_b']
    intro j hj
    have hnum_ge : P.sumNAntiLt ζ + P.sumNCoordLt δ ≤ (traj t).numA := by
      rw [State.numA_def]
      exact Nat.add_le_add (sumNAntiLt_le_sum_of_benchA (hA t (by omega)))
        (sumNCoordLt_le_sum_of_benchD iht)
    have hτ : P.tauCoord j + 1 ≤ ((traj t).numA : ℝ) := by
      have h1 : P.tauCoordExt (j.val + 1) ≤ P.tauCoordExt δ :=
        P.tauCoordExt_monoOn (by omega) (by omega)
      have h2 := P.tauCoordExt_succ j
      have h3 := hpsi.2.1.2.1
      have h4 : ((P.sumNAntiLt ζ + P.sumNCoordLt δ : ℕ) : ℝ) ≤ ((traj t).numA : ℝ) :=
        by exact_mod_cast hnum_ge
      linarith
    exact isStep_xCoord_eq_nCoord_of_ge (htraj t) (benchD_spec (traj t) j (lt_of_lt_of_le hj iht))
      hτ

private lemma traj_xAnti_le_of_numA_gt {traj : ℕ → State P} (htraj : IsTrajectory traj)
    {s t : ℕ} (hst : s ≤ t) {r : ℕ} (hr : r < P.b)
    (hgt : ∀ m, s ≤ m → m < t → P.tauAnti ⟨r, hr⟩ < ((traj m).numA : ℝ))
    {k : Fin P.b} (hk : r ≤ k.val) :
    (traj t).xAnti k ≤ (traj s).xAnti k := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih =>
    have hτ : P.tauAnti k ≤ P.tauAnti ⟨r, hr⟩ := by
      rcases eq_or_lt_of_le hk with he | hlt
      · exact (Fin.ext he : (⟨r, hr⟩ : Fin P.b) = k) ▸ le_rfl
      · exact (P.tauAnti_strictAnti (Fin.mk_lt_mk.mpr hlt)).le
    have hstep := isStep_xAnti_le_of_gt (htraj t) (i := k)
      (lt_of_le_of_lt hτ (hgt t hst (Nat.lt_succ_self t)))
    exact le_trans hstep (ih fun m hsm hmt ↦ hgt m hsm (Nat.lt_succ_of_lt hmt))

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$ and
$x^{\mathtt{a}}(t) \ge \zeta$ for all $t \le T$, then
$\sum_{i=1}^b x_i(T) \le \sum_{i=1}^b \hat{y}_i$. -/
theorem lem2 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) {T : ℕ} (hA : ∀ t ≤ T, ζ ≤ benchA (traj t)) :
    ∑ i, (traj T).xAnti i ≤ ∑ i, (yHat P ζ δ).xAnti i := by
  have hD := lem15 hpsi htraj h0 hA
  have hM : ∀ t ≤ T, MCount P δ ≤ ∑ j, (traj t).xCoord j := fun t ht ↦
    sumNCoordLt_le_sum_of_benchD (hD t ht)
  set r := benchA (yHat P ζ δ)
  set η := etaBench P ζ δ
  have hr_le : r ≤ P.b := benchA_le (yHat P ζ δ)
  have hr_lt_η : r + 1 ≤ η := (benchB_spec (yHat P ζ δ)).1
  rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt_b
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : i.val < benchA (yHat P ζ δ) := by have := i.isLt; omega
    rw [benchA_spec (yHat P ζ δ) i hi]
    exact (traj T).hxAnti i
  · rcases eq_or_lt_of_le hr_lt_η with hη_eq | hr_lt2
    · have hη_b : η ≤ P.b := by omega
      have hzero_T : ∀ t ≤ T, ∀ i : Fin P.b, η ≤ i.val + 1 → (traj t).xAnti i = 0 := by
        intro t ht
        induction t with
        | zero => exact ((mem_ISet_iff P _ _ _ _ _).mp h0).1.2.1
        | succ t ih =>
          intro i hi
          have hnum_ge : (ySeed P ζ δ).numA ≤ (traj t).numA := by
            rw [ySeed_numA, State.numA_def]
            exact Nat.add_le_add (sumNAntiLt_le_sum_of_benchA (hA t (by omega)))
              (hM t (by omega))
          have hτ_lt := tauAntiExt_etaBench_lt_ySeed_numA hpsi
          have hτ_eq : P.tauAntiExt η = P.tauAnti ⟨η - 1, by omega⟩ := by
            have h := P.tauAntiExt_succ ⟨η - 1, by omega⟩
            rwa [show η - 1 + 1 = η by omega] at h
          have hτ_i : P.tauAnti i ≤ P.tauAnti ⟨η - 1, by omega⟩ := by
            rcases eq_or_lt_of_le (by omega : η - 1 ≤ i.val) with he | hlt'
            · exact (Fin.ext he : (⟨η - 1, by omega⟩ : Fin P.b) = i) ▸ le_rfl
            · exact (P.tauAnti_strictAnti (Fin.mk_lt_mk.mpr hlt')).le
          have hcast : ((ySeed P ζ δ).numA : ℝ) ≤ ((traj t).numA : ℝ) := by exact_mod_cast hnum_ge
          exact isStep_xAnti_eq_zero_of_gt (htraj t) (ih (by omega) i hi) (by linarith)
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i.val < r
      · rw [benchA_spec (yHat P ζ δ) i hi]; exact (traj T).hxAnti i
      · rw [hzero_T T le_rfl i (by omega)]; exact Nat.zero_le _
    · have hζ_le_r : ζ ≤ r := zeta_le_benchA_yHat hpsi
      have hr_ne_n : (yHat P ζ δ).xAnti ⟨r, hr_lt_b⟩ ≠ P.nAnti ⟨r, hr_lt_b⟩ := fun hN ↦ by
        have := (le_benchA_iff (yHat P ζ δ) (p := r + 1) hr_lt_b).mpr fun k hk ↦
          (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (benchA_spec (yHat P ζ δ) k)
            fun e ↦ (Fin.ext e : k = ⟨r, hr_lt_b⟩) ▸ hN
        omega
      have hr_lt_bB : r + 1 < benchB (antiRTL (ySeed P ζ δ)) := hr_lt2
      have hlem01 := lem01 (ySeed P ζ δ) (i := r + 1) (by omega) hr_lt_bB
      have hcnt_fl : (antiRTLCount (r + 1) (ySeed P ζ δ) : ℤ) =
          ⌊P.tauAnti ⟨r, hr_lt_b⟩⌋ + 1 :=
        hlem01.resolve_left (by simpa [yHat_def] using hr_ne_n)
      have hyhat_eq : (yHat P ζ δ).numA =
          antiRTLCount (r + 1) (ySeed P ζ δ) + P.sumNAntiIcc (ζ + 1) r := by
        rw [antiRTLCount_def, show P.b + 1 - (r + 1) = P.b - r by omega]
        set spre := antiRTLSteps (P.b - r) (ySeed P ζ δ)
        rw [State.numA_def, State.numA_def, yHat_xCoord, antiRTLSteps_xCoord]
        have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin P.b ↦ k.val < r) (yHat P ζ δ).xAnti).symm
        have hsplit2 := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin P.b ↦ k.val < r) spre.xAnti).symm
        have hag : ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ ¬ k.val < r),
            (yHat P ζ δ).xAnti k =
            ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ ¬ k.val < r), spre.xAnti k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
            rw [yHat_def, antiRTL_def]
            exact antiRTLSteps_agree_of_ge (ySeed P ζ δ) (by omega) (by omega)
        have hlt1 : ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < r),
            (yHat P ζ δ).xAnti k = P.sumNAntiLt ζ + P.sumNAntiIcc (ζ + 1) r := by
          have hs1 : ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < r),
              (yHat P ζ δ).xAnti k =
              ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < r), P.nAnti k :=
            Finset.sum_congr rfl fun k hk ↦
              benchA_spec (yHat P ζ δ) k (Finset.mem_filter.mp hk).2
          rw [hs1]
          change _ = (∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < ζ), P.nAnti k) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ ζ + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ r),
              P.nAnti k
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
          congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union]; omega
        have hlt2 : ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < r), spre.xAnti k =
            P.sumNAntiLt ζ := by
          have hs2 : ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < r), spre.xAnti k =
              ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < r), (ySeed P ζ δ).xAnti k :=
            Finset.sum_congr rfl fun k hk ↦ by
              have := (Finset.mem_filter.mp hk).2
              exact antiRTLSteps_xAnti_of_lt (ySeed P ζ δ) (by omega)
          rw [hs2]
          change _ = ∑ k ∈ Finset.univ.filter (fun k : Fin P.b ↦ k.val < ζ), P.nAnti k
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [ySeed_xAnti]; split_ifs <;> omega
        omega
      have hyhat_sum : ((∑ i, (yHat P ζ δ).xAnti i : ℕ) : ℤ) + MCount P δ =
          ⌊P.tauAnti ⟨r, hr_lt_b⟩⌋ + 1 + P.sumNAntiIcc (ζ + 1) r := by
        have hcast : (((yHat P ζ δ).numA : ℕ) : ℤ) =
            (antiRTLCount (r + 1) (ySeed P ζ δ) : ℤ) + P.sumNAntiIcc (ζ + 1) r := by
          rw [hyhat_eq]; push_cast; ring
        have hcast2 : (((yHat P ζ δ).numA : ℕ) : ℤ) =
            ((∑ i, (yHat P ζ δ).xAnti i : ℕ) : ℤ) + MCount P δ := by
          rw [State.numA_def, yHat_sum_xCoord, ← MCount_def]; push_cast; ring
        linarith
      let Kz : ℤ := ⌊P.tauAnti ⟨r, hr_lt_b⟩⌋ + 1
      have hK_pos : 0 < Kz := by
        have := Int.floor_nonneg.mpr (P.tauAnti_mem_Icc ⟨r, hr_lt_b⟩).1; dsimp [Kz]; omega
      let K : ℕ := Kz.toNat
      have hK_cast : (K : ℤ) = Kz := Int.toNat_of_nonneg hK_pos.le
      have hK_gt_τ : P.tauAnti ⟨r, hr_lt_b⟩ < (K : ℝ) := by
        have : (K : ℝ) = (⌊P.tauAnti ⟨r, hr_lt_b⟩⌋ : ℝ) + 1 := by
          have : (K : ℤ) = ⌊P.tauAnti ⟨r, hr_lt_b⟩⌋ + 1 := hK_cast
          exact_mod_cast this
        linarith [Int.lt_floor_add_one (P.tauAnti ⟨r, hr_lt_b⟩)]
      by_cases hT_le : (traj T).numA ≤ K
      · have h1 : (∑ i, (traj T).xAnti i) + MCount P δ ≤ (traj T).numA := by
          rw [State.numA_def]; exact Nat.add_le_add_left (hM T le_rfl) _
        have h2 : ((∑ i, (traj T).xAnti i : ℕ) : ℤ) + MCount P δ ≤ Kz := by
          rw [← hK_cast]; exact_mod_cast le_trans h1 hT_le
        have : ((∑ i, (traj T).xAnti i : ℕ) : ℤ) ≤ ∑ i, (yHat P ζ δ).xAnti i := by
          dsimp [Kz] at h2; omega
        exact_mod_cast this
      · have hsplit_xAnti : ∀ x : State P, ζ ≤ benchA x →
            ∑ i, x.xAnti i ≤ P.sumNAntiLt ζ + P.sumNAntiIcc (ζ + 1) r +
              ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ r ≤ i.val), x.xAnti i := by
          intro x _
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin P.b ↦ i.val < r)]
          have hnot : Finset.univ.filter (fun i : Fin P.b ↦ ¬ i.val < r) =
              Finset.univ.filter (fun i : Fin P.b ↦ r ≤ i.val) := by ext i; simp
          rw [hnot]
          have hs : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < r), x.xAnti i ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < r), P.nAnti i :=
            Finset.sum_le_sum fun i _ ↦ x.hxAnti i
          have hunion : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < r), P.nAnti i =
              P.sumNAntiLt ζ + P.sumNAntiIcc (ζ + 1) r := by
            change _ = (∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), P.nAnti i) +
              ∑ i ∈ Finset.univ.filter
                (fun i : Fin P.b ↦ ζ + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r), P.nAnti i
            rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union]; omega
          omega
        by_cases hex : ∃ t ≤ T, (traj t).numA ≤ K
        · let S := (Finset.range (T + 1)).filter (fun t ↦ (traj t).numA ≤ K)
          obtain ⟨t0, ht0_le, ht0K⟩ := hex
          have hSne : S.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            ht0K⟩⟩
          let s := S.max' hSne
          have hs_mem := Finset.max'_mem S hSne
          have hs_le_T : s ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Finset.mem_filter.mp hs_mem).1)
          have hs_le_K : (traj s).numA ≤ K := (Finset.mem_filter.mp hs_mem).2
          have hs_lt_T : s < T := by
            by_contra hs_ge
            have hsT : s = T := by omega
            rw [hsT] at hs_le_K
            exact hT_le hs_le_K
          have hs1_gt : K < (traj (s + 1)).numA := by
            by_contra hle
            have hmem1 : s + 1 ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), not_lt.mp hle⟩
            have := Finset.le_max' S (s + 1) hmem1; omega
          have hs_eq_K : (traj s).numA = K := by
            have := (isStep_numA_le (htraj s)).1; omega
          have hgt_after : ∀ m, s ≤ m → m < T → P.tauAnti ⟨r, hr_lt_b⟩ < ((traj m).numA : ℝ) := by
            intro m hsm hmT
            rcases eq_or_lt_of_le hsm with rfl | hslt
            · rwa [hs_eq_K]
            · have hm_gt : K < (traj m).numA := by
                by_contra hle
                have hmem : m ∈ S := Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), not_lt.mp hle⟩
                have := Finset.le_max' S m hmem; omega
              have : (K : ℝ) ≤ ((traj m).numA : ℝ) := by exact_mod_cast hm_gt.le
              linarith
          have htail_le : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ r ≤ i.val),
              (traj T).xAnti i ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ r ≤ i.val), (traj s).xAnti i :=
            Finset.sum_le_sum fun i hi ↦
              traj_xAnti_le_of_numA_gt htraj hs_le_T hr_lt_b hgt_after
                (Finset.mem_filter.mp hi).2
          have hs_anti : P.sumNAntiLt ζ +
              ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ r ≤ i.val), (traj s).xAnti i ≤
              ∑ i, (traj s).xAnti i := by
            change (∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), P.nAnti i) + _ ≤ _
            have hsA : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), P.nAnti i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < ζ), (traj s).xAnti i :=
              Finset.sum_congr rfl fun i hi ↦
                (benchA_spec (traj s) i
                  (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (hA s hs_le_T))).symm
            rw [hsA, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
            exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
          have hs_tot : (∑ i, (traj s).xAnti i) + MCount P δ ≤ K := by
            rw [← hs_eq_K, State.numA_def]
            exact Nat.add_le_add_left (hM s hs_le_T) _
          have hT_bd := hsplit_xAnti (traj T) (hA T le_rfl)
          have : ((∑ i, (traj T).xAnti i : ℕ) : ℤ) + MCount P δ ≤
              Kz + P.sumNAntiIcc (ζ + 1) r := by
            rw [← hK_cast]; exact_mod_cast (by omega :
              (∑ i, (traj T).xAnti i) + MCount P δ ≤ K + P.sumNAntiIcc (ζ + 1) r)
          have : ((∑ i, (traj T).xAnti i : ℕ) : ℤ) ≤ ∑ i, (yHat P ζ δ).xAnti i := by
            dsimp [Kz] at this; omega
          exact_mod_cast this
        · push Not at hex
          have hgt_all : ∀ m, 0 ≤ m → m < T → P.tauAnti ⟨r, hr_lt_b⟩ < ((traj m).numA : ℝ) := by
            intro m _ hmT
            have hm_gt := hex m (by omega)
            have : (K : ℝ) ≤ ((traj m).numA : ℝ) := by exact_mod_cast hm_gt.le
            linarith
          have htail_le : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ r ≤ i.val),
              (traj T).xAnti i ≤ sumXAntiIcc (traj 0) (r + 1) (η - 1) := by
            have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ r ≤ i.val),
                (traj T).xAnti i ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ r ≤ i.val), (traj 0).xAnti i :=
              Finset.sum_le_sum fun i hi ↦
                traj_xAnti_le_of_numA_gt htraj (Nat.zero_le T) hr_lt_b hgt_all
                  (Finset.mem_filter.mp hi).2
            have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ r ≤ i.val), (traj 0).xAnti i =
                sumXAntiIcc (traj 0) (r + 1) (η - 1) := by
              change _ = ∑ i ∈ Finset.univ.filter
                (fun i : Fin P.b ↦ r + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ η - 1), (traj 0).xAnti i
              rw [Finset.sum_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hi1 : r ≤ i.val
              · by_cases hi2 : i.val + 1 ≤ η - 1
                · have hc : r + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ η - 1 := ⟨by omega, hi2⟩
                  simp [hi1, hc]
                · have hz0 := ((mem_ISet_iff P _ _ _ _ _).mp h0).1.2.1 i (by omega)
                  simp [hi1, hi2, hz0]
              · simp [hi1, show ¬ r + 1 ≤ i.val + 1 by omega]
            omega
          have hcondL := (((mem_ISet_iff P _ _ _ _ _).mp h0).2 (r + 1) (by omega) (by omega)).1
          have hτ_r : P.tauAntiExt (r + 1) = P.tauAnti ⟨r, hr_lt_b⟩ :=
            P.tauAntiExt_succ ⟨r, hr_lt_b⟩
          have hcondL' : ((P.sumNCoordLt (zetaCoordBench P ζ δ) + P.sumNAntiLt ζ +
              sumXAntiIcc (traj 0) (r + 1) (η - 1) : ℕ) : ℤ) ≤ Kz := by
            change ((P.sumNCoordLt (zetaCoordBench P ζ δ) + P.sumNAntiLt ζ +
              sumXAntiIcc (traj 0) (r + 1) (η - 1) : ℕ) : ℤ) ≤ ⌊P.tauAntiExt (r + 1)⌋ + 1 at hcondL
            rwa [hτ_r] at hcondL
          have hM_le_ζ' : MCount P δ ≤ P.sumNCoordLt (zetaCoordBench P ζ δ) :=
            sumNCoordLt_mono (delta_le_zetaCoordBench hpsi)
          have hT_bd := hsplit_xAnti (traj T) (hA T le_rfl)
          have : ((∑ i, (traj T).xAnti i : ℕ) : ℤ) + MCount P δ ≤
              Kz + P.sumNAntiIcc (ζ + 1) r := by omega
          have : ((∑ i, (traj T).xAnti i : ℕ) : ℤ) ≤ ∑ i, (yHat P ζ δ).xAnti i := by
            dsimp [Kz] at this; omega
          exact_mod_cast this

/-- Lemma  (repaired from `\o` to `\oo`): if
$\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$ and $x^{\mathtt{a}}(t) \ge \zeta$ for all
$t \le T$, then $x^{\mathtt{c}}(t) \le \eta'$ for all $t \le T$. -/
theorem lem90 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) {T : ℕ} (hA : ∀ t ≤ T, ζ ≤ benchA (traj t)) :
    ∀ t ≤ T, benchC (traj t) ≤ etaCoordBench P ζ δ := by
  have hη'1 : 1 ≤ etaCoordBench P ζ δ := by have := delta_lt_etaCoordBench hpsi; omega
  have hη'b : etaCoordBench P ζ δ ≤ P.b' + 1 := etaCoordBench_le_succ_b' P ζ δ
  intro t ht
  induction t with
  | zero =>
    exact ((mem_XSet_iff_bench (traj 0) (isQuadruple_of_mem_PsiSet hpsi)).mp
      ((mem_ISet_iff P _ _ _ _ _).mp h0).1).2.2.1
  | succ t ih =>
    have iht := ih (by omega)
    rw [benchC_le_iff (traj (t + 1)) hη'1 hη'b]
    intro j hj
    have hanti_le : ∑ i, (traj t).xAnti i ≤ ∑ i, (yTilde P ζ δ).xAnti i := by
      rw [yTilde_xAnti]
      exact lem2 hpsi htraj h0 (fun s hs ↦ hA s (by omega))
    have hcoord_le : ∑ l, (traj t).xCoord l ≤ ∑ l, (yTilde P ζ δ).xCoord l := by
      rw [yTilde_sum_xCoord, NCount_def]
      exact sum_xCoord_le_sumNCoordLt_of_benchC iht
    have hnum_le : (traj t).numA ≤ (yTilde P ζ δ).numA := by
      rw [State.numA_def, State.numA_def]; exact Nat.add_le_add hanti_le hcoord_le
    have hτ_lt : ((traj t).numA : ℝ) < P.tauCoord j := by
      have h1 : ((traj t).numA : ℝ) ≤ ((yTilde P ζ δ).numA : ℝ) := by exact_mod_cast hnum_le
      have h2 := yTilde_numA_lt_tauCoordExt_etaCoordBench P ζ δ
      have h3 : P.tauCoordExt (etaCoordBench P ζ δ) ≤ P.tauCoordExt (j.val + 1) :=
        P.tauCoordExt_monoOn hj (by have := j.isLt; omega)
      have h4 := P.tauCoordExt_succ j
      linarith
    exact isStep_xCoord_eq_zero_of_lt (htraj t)
      ((benchC_le_iff (traj t) hη'1 hη'b).mp iht j hj) hτ_lt

/-- Lemma : if $\mathbf{x}(0) \in \mathcal{I}_{\zeta,\delta}$ and
$x^{\mathtt{a}}(t) \ge \zeta$ for all $t \le T$, then
$A(\mathbf{x}(t)) \le A(\tilde{\mathbf{y}}^{\zeta,\delta})$ for all $t \le T$. -/
theorem lem9 (hpsi : (ζ, δ) ∈ PsiSet P) {traj : ℕ → State P} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi P ζ δ) {T : ℕ} (hA : ∀ t ≤ T, ζ ≤ benchA (traj t)) :
    ∀ t ≤ T, (traj t).numA ≤ (yTilde P ζ δ).numA := by
  intro t ht
  have hanti : ∑ i, (traj t).xAnti i ≤ ∑ i, (yTilde P ζ δ).xAnti i := by
    rw [yTilde_xAnti]
    exact lem2 hpsi htraj h0 (fun s hs ↦ hA s (by omega))
  have hcoord : ∑ j, (traj t).xCoord j ≤ ∑ j, (yTilde P ζ δ).xCoord j := by
    rw [yTilde_sum_xCoord, NCount_def]
    exact sum_xCoord_le_sumNCoordLt_of_benchC (lem90 hpsi htraj h0 hA t ht)
  rw [State.numA_def, State.numA_def]
  exact Nat.add_le_add hanti hcoord

end PreliminaryLemmas

end Papers.arxiv_2202_00223
