module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Alston, Hamidreza Validi, Illya V.
   Hicks, "Mixed integer linear optimization formulations for learning optimal binary
   classification trees", arXiv:2206.04857 (v2), https://arxiv.org/abs/2206.04857. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2206_04857.Tree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MILO Formulations and Polytopes for Optimal Binary Classification Trees

This module defines the decision-variable spaces, linear programming relaxation polytopes
($\mathscr{P}_{\mathrm{BASE}}$, $\mathscr{P}_{\mathrm{BASE+q}}$,
$\mathscr{P}_{\mathrm{FlowOCT}}$, $\mathscr{P}_{\mathrm{MCF1}}$,
$\mathscr{P}_{\mathrm{MCF2}}$, $\mathscr{P}_{\mathrm{CUT1}}$, $\mathscr{P}_{\mathrm{CUT2}}$),
binary MILO feasibility predicates, all four implied-constraint remarks of Section 3, and a
non-degenerate intended-domain joint-feasibility witness for Alston, Validi, and Hicks
(`arXiv:2206.04857v2`).

## Main declarations

- `Papers.arxiv_2206_04857.BasePoint`, `Papers.arxiv_2206_04857.CutPoint`:
  decision-variable spaces for $(p, b, w, s)$ and $X = (p, b, w, s, q)$.
- `Papers.arxiv_2206_04857.IsBasePoint`, `Papers.arxiv_2206_04857.IsBaseQ`,
  `Papers.arxiv_2206_04857.IsFlowOCT`, `Papers.arxiv_2206_04857.IsMCF1`,
  `Papers.arxiv_2206_04857.IsMCF2`, `Papers.arxiv_2206_04857.IsCut1`,
  `Papers.arxiv_2206_04857.IsCut2`:
  exact LP relaxation constraint systems and polytopes `basePolytope`, `baseQPolytope`,
  `flowOCTPolytope`, `mcfOnePolytope`, `mcfTwoPolytope`, `cutOnePolytope`, `cutTwoPolytope`.
- `Papers.arxiv_2206_04857.IsBaseBinary`, `Papers.arxiv_2206_04857.IsCutBinary`:
  binary MILO integrality conditions using `Optimization.IsBinary`.
- `Papers.arxiv_2206_04857.base_p_binary_of_w_binary`,
  `Papers.arxiv_2206_04857.flowOCT_sum_s_le_one`,
  `Papers.arxiv_2206_04857.mcfOne_sum_s_eq_qt`,
  `Papers.arxiv_2206_04857.mcfTwo_netFlow_dest_eq_s`,
  `Papers.arxiv_2206_04857.mcfTwo_outFlow_dest_eq_zero`:
  all four Section 3 remarks (`main.tex:283-285`, `351-356`, `415-420`, `474-480`).
- `Papers.arxiv_2206_04857.standingHypotheses_nonempty`:
  non-degenerate intended-domain witness (`h = 2`, `Fin 2` datapoints/features/classes).

## Source correspondence

- `main.tex:264-285`: base model (`\ref{base_model}`), polytope $\mathscr{P}_{\mathrm{BASE}}$,
  and Remark at `main.tex:283-285`.
- `main.tex:294-356`: $\mathrm{FlowOCT}$ (`\ref{sinaFormulation}`),
  $\mathscr{P}_{\mathrm{FlowOCT}}$, and Remark `\ref{flowremark}` (proof `main.tex:1086-1104`).
- `main.tex:358-420`: $\mathrm{MCF1}$ (`\ref{mcfFormulation}`), extended base model
  $\mathrm{BASE+q}$ and $\mathscr{P}_{\mathrm{BASE+q}}$ (`main.tex:407-410`),
  $\mathscr{P}_{\mathrm{MCF1}}$, and Remark `\ref{mcf1remark}` (proof `main.tex:1107-1119`).
- `main.tex:422-480`: $\mathrm{MCF2}$ (`\ref{formulationMCF2}`), $\mathscr{P}_{\mathrm{MCF2}}$,
  and Remark `\ref{mcf2remark}` (proof `main.tex:1122-1136`).
- `main.tex:486-531`: $\mathrm{CUT1}$ (`\ref{formulationCut1}`), $\mathscr{P}_{\mathrm{CUT1}}$,
  $\mathrm{CUT2}$ (`\ref{formulationCut2}`), and $\mathscr{P}_{\mathrm{CUT2}}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_04857

section DecisionSpaces

/-- Base decision-variable vector `(b, w, p, s)` supported on `vertexSet h`. -/
@[ext]
structure BasePoint (I F K : Type*) where
  /-- Branching feature indicator `b_{v, f}`. -/
  b : ℕ → F → ℝ
  /-- Class assignment indicator `w_{v, k}`. -/
  w : ℕ → K → ℝ
  /-- Prediction vertex indicator `p_v`. -/
  p : ℕ → ℝ
  /-- Correct classification indicator `s^i_v`. -/
  s : I → ℕ → ℝ

/-- Extended decision-variable vector `X = (b, w, p, s, q)` with vertex selection `q^i_v`. -/
@[ext]
structure CutPoint (I F K : Type*) where
  /-- Branching feature indicator `b_{v, f}`. -/
  b : ℕ → F → ℝ
  /-- Class assignment indicator `w_{v, k}`. -/
  w : ℕ → K → ℝ
  /-- Prediction vertex indicator `p_v`. -/
  p : ℕ → ℝ
  /-- Correct classification indicator `s^i_v`. -/
  s : I → ℕ → ℝ
  /-- Vertex entry indicator `q^i_v`. -/
  q : I → ℕ → ℝ

/-- Forget vertex-selection coordinates `q` from a `CutPoint`. -/
@[expose]
def CutPoint.toBase {I F K : Type*} (pt : CutPoint I F K) : BasePoint I F K :=
  ⟨pt.b, pt.w, pt.p, pt.s⟩

@[simp]
lemma CutPoint.toBase_b {I F K : Type*} (pt : CutPoint I F K) : pt.toBase.b = pt.b := by rfl

@[simp]
lemma CutPoint.toBase_w {I F K : Type*} (pt : CutPoint I F K) : pt.toBase.w = pt.w := by rfl

@[simp]
lemma CutPoint.toBase_p {I F K : Type*} (pt : CutPoint I F K) : pt.toBase.p = pt.p := by rfl

@[simp]
lemma CutPoint.toBase_s {I F K : Type*} (pt : CutPoint I F K) : pt.toBase.s = pt.s := by rfl

/-- Lift a base-space set `S` into `CutPoint I F K` with valid `q ∈ [0, 1]` on `vertexSet h`. -/
def liftCut {I F K : Type*} (h : ℕ) (S : Set (BasePoint I F K)) : Set (CutPoint I F K) :=
  {pt | pt.toBase ∈ S ∧ (∀ i, ∀ v ∉ vertexSet h, pt.q i v = 0) ∧
    (∀ i, ∀ v ∈ vertexSet h, pt.q i v ∈ Set.Icc (0 : ℝ) 1)}

lemma liftCut_def {I F K : Type*} (h : ℕ) (S : Set (BasePoint I F K)) :
    liftCut h S = {pt | pt.toBase ∈ S ∧ (∀ i, ∀ v ∉ vertexSet h, pt.q i v = 0) ∧
      (∀ i, ∀ v ∈ vertexSet h, pt.q i v ∈ Set.Icc (0 : ℝ) 1)} := by rfl

@[simp]
lemma mem_liftCut {I F K : Type*} {h : ℕ} {S : Set (BasePoint I F K)} {pt : CutPoint I F K} :
    pt ∈ liftCut h S ↔ pt.toBase ∈ S ∧ (∀ i, ∀ v ∉ vertexSet h, pt.q i v = 0) ∧
      (∀ i, ∀ v ∈ vertexSet h, pt.q i v ∈ Set.Icc (0 : ℝ) 1) := by
  rw [liftCut_def, Set.mem_ofPred_eq]

/-- Project an extended formulation set `(pt, extra)` onto `CutPoint I F K`. -/
def projCut {I F K E : Type*} (S : Set (CutPoint I F K × E)) : Set (CutPoint I F K) :=
  Prod.fst '' S

lemma projCut_def {I F K E : Type*} (S : Set (CutPoint I F K × E)) :
    projCut S = Prod.fst '' S := by rfl

@[simp]
lemma mem_projCut {I F K E : Type*} {S : Set (CutPoint I F K × E)} {pt : CutPoint I F K} :
    pt ∈ projCut S ↔ ∃ e : E, (pt, e) ∈ S := by
  rw [projCut_def, Set.mem_image]
  constructor
  · rintro ⟨⟨pt', e⟩, hmem, rfl⟩
    exact ⟨e, hmem⟩
  · rintro ⟨e, hmem⟩
    exact ⟨(pt, e), hmem, rfl⟩

/-- Project an extended `CutPoint` set onto `BasePoint I F K`. -/
def projBase {I F K : Type*} (S : Set (CutPoint I F K)) : Set (BasePoint I F K) :=
  CutPoint.toBase '' S

lemma projBase_def {I F K : Type*} (S : Set (CutPoint I F K)) :
    projBase S = CutPoint.toBase '' S := by rfl

@[simp]
lemma mem_projBase {I F K : Type*} {S : Set (CutPoint I F K)} {bp : BasePoint I F K} :
    bp ∈ projBase S ↔ ∃ q : I → ℕ → ℝ, CutPoint.mk bp.b bp.w bp.p bp.s q ∈ S := by
  rw [projBase_def, Set.mem_image]
  constructor
  · rintro ⟨pt, hmem, hEq⟩
    refine ⟨pt.q, ?_⟩
    have hpt : CutPoint.mk bp.b bp.w bp.p bp.s pt.q = pt := by
      ext <;> simp [← hEq]
    rwa [hpt]
  · rintro ⟨q, hmem⟩
    exact ⟨⟨bp.b, bp.w, bp.p, bp.s, q⟩, hmem, rfl⟩

/-- Project a `(BasePoint, extra)` set onto `BasePoint I F K`. -/
def projFlowBase {I F K E : Type*} (S : Set (BasePoint I F K × E)) : Set (BasePoint I F K) :=
  Prod.fst '' S

lemma projFlowBase_def {I F K E : Type*} (S : Set (BasePoint I F K × E)) :
    projFlowBase S = Prod.fst '' S := by rfl

@[simp]
lemma mem_projFlowBase {I F K E : Type*} {S : Set (BasePoint I F K × E)} {bp : BasePoint I F K} :
    bp ∈ projFlowBase S ↔ ∃ e : E, (bp, e) ∈ S := by
  rw [projFlowBase_def, Set.mem_image]
  constructor
  · rintro ⟨⟨bp', e⟩, hmem, rfl⟩
    exact ⟨e, hmem⟩
  · rintro ⟨e, hmem⟩
    exact ⟨(bp, e), hmem, rfl⟩

end DecisionSpaces

section Formulations

section BaseVariables

variable {I F K : Type*}

/-- Branching, class-assignment, and classification integrality in `(1g)`. -/
def IsBaseBinary (h : ℕ) (pt : BasePoint I F K) : Prop :=
  (∀ v ∈ vertexSet h, ∀ f, Optimization.IsBinary (pt.b v f)) ∧
  (∀ v ∈ vertexSet h, ∀ k, Optimization.IsBinary (pt.w v k)) ∧
  (∀ i, ∀ v ∈ vertexSet h, Optimization.IsBinary (pt.s i v))

/-- Full integrality including vertex-entry variables `q`. -/
def IsCutBinary (h : ℕ) (pt : CutPoint I F K) : Prop :=
  IsBaseBinary h pt.toBase ∧ ∀ i, ∀ v ∈ vertexSet h, Optimization.IsBinary (pt.q i v)

/-- Valid `q ∈ [0, 1]` support on `vertexSet h` shared by `MCF1`, `MCF2`, `CUT1`, and `CUT2`. -/
def IsValidQ (h : ℕ) (q : I → ℕ → ℝ) : Prop :=
  (∀ i, ∀ v ∉ vertexSet h, q i v = 0) ∧
  (∀ i, ∀ v ∈ vertexSet h, q i v ∈ Set.Icc (0 : ℝ) 1)

lemma isBaseBinary_def (h : ℕ) (pt : BasePoint I F K) :
    IsBaseBinary h pt =
      ((∀ v ∈ vertexSet h, ∀ f, Optimization.IsBinary (pt.b v f)) ∧
      (∀ v ∈ vertexSet h, ∀ k, Optimization.IsBinary (pt.w v k)) ∧
      (∀ i, ∀ v ∈ vertexSet h, Optimization.IsBinary (pt.s i v))) := by rfl

lemma isCutBinary_def (h : ℕ) (pt : CutPoint I F K) :
    IsCutBinary h pt =
      (IsBaseBinary h pt.toBase ∧ ∀ i, ∀ v ∈ vertexSet h, Optimization.IsBinary (pt.q i v)) := by
  rfl

lemma isValidQ_def (h : ℕ) (q : I → ℕ → ℝ) :
    IsValidQ h q =
      ((∀ i, ∀ v ∉ vertexSet h, q i v = 0) ∧
      (∀ i, ∀ v ∈ vertexSet h, q i v ∈ Set.Icc (0 : ℝ) 1)) := by rfl

end BaseVariables

section FeatureBranching

variable {I F : Type*} [Fintype F]

/-- Branching coupling on `q` (`\eqref{mcf14}`, equation `(3e)`, inherited via
$\mathscr{P}_{\mathrm{BASE+q}}$ in `(4a)`, `(7a)`, and `(8a)`). -/
def SatisfiesQBranching (h : ℕ) (x : I → F → Bool) (b : ℕ → F → ℝ) (q : I → ℕ → ℝ) : Prop :=
  ∀ i, ∀ v ∈ branchSet h,
    q i (leftChild v) ≤ (∑ f with x i f = false, b v f) ∧
    q i (rightChild v) ≤ (∑ f with x i f = true, b v f)

lemma satisfiesQBranching_def (h : ℕ) (x : I → F → Bool) (b : ℕ → F → ℝ) (q : I → ℕ → ℝ) :
    SatisfiesQBranching h x b q =
      (∀ i, ∀ v ∈ branchSet h,
        q i (leftChild v) ≤ (∑ f with x i f = false, b v f) ∧
        q i (rightChild v) ≤ (∑ f with x i f = true, b v f)) := by rfl

end FeatureBranching

section PolytopeSystems

variable {I F K : Type*} [Fintype F] [Fintype K]

/-- Constraints `(1c)-(1f)` and `[0, 1]` bounds `(1g)` defining $\mathscr{P}_{\mathrm{BASE}}$. -/
def IsBasePoint (h : ℕ) (y : I → K) (pt : BasePoint I F K) : Prop :=
  (∀ v ∉ vertexSet h, ∀ f, pt.b v f = 0) ∧
  (∀ v ∉ vertexSet h, ∀ k, pt.w v k = 0) ∧
  (∀ v ∉ vertexSet h, pt.p v = 0) ∧
  (∀ i, ∀ v ∉ vertexSet h, pt.s i v = 0) ∧
  (∀ v ∈ vertexSet h, ∀ f, pt.b v f ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ v ∈ vertexSet h, ∀ k, pt.w v k ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ v ∈ vertexSet h, pt.p v ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i, ∀ v ∈ vertexSet h, pt.s i v ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ v ∈ vertexSet h, pt.p v = ∑ k : K, pt.w v k) ∧
  (∀ v ∈ vertexSet h, (∑ f : F, pt.b v f) + ∑ u ∈ pathToRoot v, pt.p u = 1) ∧
  (∀ v ∈ leafSet h, ∀ f, pt.b v f = 0) ∧
  (∀ i, ∀ v ∈ vertexSet h, pt.s i v ≤ pt.w v (y i))

/-- The LP relaxation polytope $\mathscr{P}_{\mathrm{BASE}}$. -/
def basePolytope (h : ℕ) (y : I → K) : Set (BasePoint I F K) :=
  {pt | IsBasePoint h y pt}

/-- Constraints `\eqref{base1}`--`\eqref{base4}` and `\eqref{mcf14}` defining
$\mathscr{P}_{\mathrm{BASE+q}}$ (`main.tex:407-410`). -/
def IsBaseQ (h : ℕ) (x : I → F → Bool) (y : I → K) (pt : CutPoint I F K) : Prop :=
  IsBasePoint h y pt.toBase ∧
  IsValidQ h pt.q ∧
  SatisfiesQBranching h x pt.b pt.q

/-- The extended base LP relaxation polytope $\mathscr{P}_{\mathrm{BASE+q}}$
(`main.tex:407-410`). -/
def baseQPolytope (h : ℕ) (x : I → F → Bool) (y : I → K) : Set (CutPoint I F K) :=
  {pt | IsBaseQ h x y pt}

/-- Constraints `(2a)-(2d)` defining $\mathscr{P}_{\mathrm{FlowOCT}}$. -/
def IsFlowOCT (h : ℕ) (x : I → F → Bool) (y : I → K)
    (pt : BasePoint I F K) (z : I → ℕ → ℕ → ℝ) : Prop :=
  IsBasePoint h y pt ∧
  (∀ i u w, 0 ≤ z i u w) ∧
  (∀ i u w, ¬ isTreeArc h u w → z i u w = 0) ∧
  (∀ i, z i 1 (leftChild 1) + z i 1 (rightChild 1) + pt.s i 1 ≤ 1) ∧
  (∀ i, ∀ v ∈ nonRootSet h,
    z i (parent v) v = z i v (leftChild v) + z i v (rightChild v) + pt.s i v) ∧
  (∀ i, ∀ v ∈ branchSet h,
    z i v (leftChild v) ≤ (∑ f with x i f = false, pt.b v f) ∧
    z i v (rightChild v) ≤ (∑ f with x i f = true, pt.b v f))

/-- The $\mathrm{FlowOCT}$ polytope $\mathscr{P}_{\mathrm{FlowOCT}}$. -/
def flowOCTPolytope (h : ℕ) (x : I → F → Bool) (y : I → K) :
    Set (BasePoint I F K × (I → ℕ → ℕ → ℝ)) :=
  {p | IsFlowOCT h x y p.1 p.2}

/-- Constraints `(3a)-(3f)` defining $\mathscr{P}_{\mathrm{MCF1}}$. -/
def IsMCF1 (h : ℕ) (x : I → F → Bool) (y : I → K)
    (pt : CutPoint I F K) (qt : I → ℝ) (z : I → ℕ → ℕ → ℝ) : Prop :=
  IsBasePoint h y pt.toBase ∧
  IsValidQ h pt.q ∧
  (∀ i, qt i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i u w, 0 ≤ z i u w) ∧
  (∀ i u w, ¬ isTreeArc h u w → z i u w = 0) ∧
  (∀ i, ∀ v ∈ nonRootSet h, z i (parent v) v ≤ pt.q i v) ∧
  (∀ i, ∀ v ∈ nonRootSet h,
    z i (parent v) v = z i v (leftChild v) + z i v (rightChild v) + pt.s i v) ∧
  (∀ i, z i 1 (leftChild 1) + z i 1 (rightChild 1) + pt.s i 1 = qt i) ∧
  SatisfiesQBranching h x pt.b pt.q

/-- The $\mathrm{MCF1}$ polytope $\mathscr{P}_{\mathrm{MCF1}}$. -/
def mcfOnePolytope (h : ℕ) (x : I → F → Bool) (y : I → K) :
    Set (CutPoint I F K × (I → ℝ) × (I → ℕ → ℕ → ℝ)) :=
  {p | IsMCF1 h x y p.1 p.2.1 p.2.2}

/-- Constraints `(4a)-(4g)` defining $\mathscr{P}_{\mathrm{MCF2}}$. -/
def IsMCF2 (h : ℕ) (x : I → F → Bool) (y : I → K)
    (pt : CutPoint I F K) (z : I → ℕ → ℕ → ℕ → ℝ) : Prop :=
  IsBasePoint h y pt.toBase ∧
  IsValidQ h pt.q ∧
  (∀ i d u w, 0 ≤ z i d u w) ∧
  (∀ i d u w, (d ∉ nonRootSet h ∨ ¬ isTreeArc h u w) → z i d u w = 0) ∧
  (∀ i, ∀ v ∈ nonRootSet h, z i v 1 (leftChild 1) + z i v 1 (rightChild 1) = pt.s i v) ∧
  (∀ i, ∀ v ∈ nonRootSet h, ∀ u ∈ nonRootSet h, u ≠ v →
    z i v u (leftChild u) + z i v u (rightChild u) - z i v (parent u) u = 0) ∧
  (∀ i, ∀ v ∈ nonRootSet h, ∑ u ∈ nonRootSet h, z i u (parent v) v ≤ pt.q i v) ∧
  (∀ i, ∀ v ∈ nonRootSet h, z i v (parent v) v = pt.s i v) ∧
  SatisfiesQBranching h x pt.b pt.q ∧
  (∀ i, ∑ v ∈ vertexSet h, pt.s i v ≤ 1)

/-- The $\mathrm{MCF2}$ polytope $\mathscr{P}_{\mathrm{MCF2}}$. -/
def mcfTwoPolytope (h : ℕ) (x : I → F → Bool) (y : I → K) :
    Set (CutPoint I F K × (I → ℕ → ℕ → ℕ → ℝ)) :=
  {p | IsMCF2 h x y p.1 p.2}

/-- Constraints `(7a)-(7d)` defining $\mathscr{P}_{\mathrm{CUT1}}$. -/
def IsCut1 (h : ℕ) (x : I → F → Bool) (y : I → K) (pt : CutPoint I F K) : Prop :=
  IsBasePoint h y pt.toBase ∧
  IsValidQ h pt.q ∧
  (∀ i, ∀ v ∈ nonRootSet h, ∀ c ∈ nonRootPath v, pt.s i v ≤ pt.q i c) ∧
  SatisfiesQBranching h x pt.b pt.q ∧
  (∀ i, ∑ v ∈ vertexSet h, pt.s i v ≤ 1)

/-- The $\mathrm{CUT1}$ polytope $\mathscr{P}_{\mathrm{CUT1}}$. -/
def cutOnePolytope (h : ℕ) (x : I → F → Bool) (y : I → K) : Set (CutPoint I F K) :=
  {pt | IsCut1 h x y pt}

/-- Constraints `(8a)-(8d)` defining $\mathscr{P}_{\mathrm{CUT2}}$. -/
def IsCut2 (h : ℕ) (x : I → F → Bool) (y : I → K) (pt : CutPoint I F K) : Prop :=
  IsBasePoint h y pt.toBase ∧
  IsValidQ h pt.q ∧
  (∀ i, ∀ v ∈ nonRootSet h, ∀ c ∈ nonRootPath v,
    pt.s i v + ∑ u ∈ descendants h v, pt.s i u ≤ pt.q i c) ∧
  SatisfiesQBranching h x pt.b pt.q ∧
  (∀ i, ∑ v ∈ vertexSet h, pt.s i v ≤ 1)

/-- The $\mathrm{CUT2}$ polytope $\mathscr{P}_{\mathrm{CUT2}}$. -/
def cutTwoPolytope (h : ℕ) (x : I → F → Bool) (y : I → K) : Set (CutPoint I F K) :=
  {pt | IsCut2 h x y pt}

lemma isBasePoint_def (h : ℕ) (y : I → K) (pt : BasePoint I F K) :
    IsBasePoint h y pt =
      ((∀ v ∉ vertexSet h, ∀ f, pt.b v f = 0) ∧
      (∀ v ∉ vertexSet h, ∀ k, pt.w v k = 0) ∧
      (∀ v ∉ vertexSet h, pt.p v = 0) ∧
      (∀ i, ∀ v ∉ vertexSet h, pt.s i v = 0) ∧
      (∀ v ∈ vertexSet h, ∀ f, pt.b v f ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v ∈ vertexSet h, ∀ k, pt.w v k ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v ∈ vertexSet h, pt.p v ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, ∀ v ∈ vertexSet h, pt.s i v ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v ∈ vertexSet h, pt.p v = ∑ k : K, pt.w v k) ∧
      (∀ v ∈ vertexSet h, (∑ f : F, pt.b v f) + ∑ u ∈ pathToRoot v, pt.p u = 1) ∧
      (∀ v ∈ leafSet h, ∀ f, pt.b v f = 0) ∧
      (∀ i, ∀ v ∈ vertexSet h, pt.s i v ≤ pt.w v (y i))) := by rfl

lemma isFlowOCT_def (h : ℕ) (x : I → F → Bool) (y : I → K)
    (pt : BasePoint I F K) (z : I → ℕ → ℕ → ℝ) :
    IsFlowOCT h x y pt z =
      (IsBasePoint h y pt ∧
      (∀ i u w, 0 ≤ z i u w) ∧
      (∀ i u w, ¬ isTreeArc h u w → z i u w = 0) ∧
      (∀ i, z i 1 (leftChild 1) + z i 1 (rightChild 1) + pt.s i 1 ≤ 1) ∧
      (∀ i, ∀ v ∈ nonRootSet h,
        z i (parent v) v = z i v (leftChild v) + z i v (rightChild v) + pt.s i v) ∧
      (∀ i, ∀ v ∈ branchSet h,
        z i v (leftChild v) ≤ (∑ f with x i f = false, pt.b v f) ∧
        z i v (rightChild v) ≤ (∑ f with x i f = true, pt.b v f))) := by rfl

lemma isMCF1_def (h : ℕ) (x : I → F → Bool) (y : I → K)
    (pt : CutPoint I F K) (qt : I → ℝ) (z : I → ℕ → ℕ → ℝ) :
    IsMCF1 h x y pt qt z =
      (IsBasePoint h y pt.toBase ∧
      IsValidQ h pt.q ∧
      (∀ i, qt i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i u w, 0 ≤ z i u w) ∧
      (∀ i u w, ¬ isTreeArc h u w → z i u w = 0) ∧
      (∀ i, ∀ v ∈ nonRootSet h, z i (parent v) v ≤ pt.q i v) ∧
      (∀ i, ∀ v ∈ nonRootSet h,
        z i (parent v) v = z i v (leftChild v) + z i v (rightChild v) + pt.s i v) ∧
      (∀ i, z i 1 (leftChild 1) + z i 1 (rightChild 1) + pt.s i 1 = qt i) ∧
      SatisfiesQBranching h x pt.b pt.q) := by rfl

lemma isMCF2_def (h : ℕ) (x : I → F → Bool) (y : I → K)
    (pt : CutPoint I F K) (z : I → ℕ → ℕ → ℕ → ℝ) :
    IsMCF2 h x y pt z =
      (IsBasePoint h y pt.toBase ∧
      IsValidQ h pt.q ∧
      (∀ i d u w, 0 ≤ z i d u w) ∧
      (∀ i d u w, (d ∉ nonRootSet h ∨ ¬ isTreeArc h u w) → z i d u w = 0) ∧
      (∀ i, ∀ v ∈ nonRootSet h, z i v 1 (leftChild 1) + z i v 1 (rightChild 1) = pt.s i v) ∧
      (∀ i, ∀ v ∈ nonRootSet h, ∀ u ∈ nonRootSet h, u ≠ v →
        z i v u (leftChild u) + z i v u (rightChild u) - z i v (parent u) u = 0) ∧
      (∀ i, ∀ v ∈ nonRootSet h, ∑ u ∈ nonRootSet h, z i u (parent v) v ≤ pt.q i v) ∧
      (∀ i, ∀ v ∈ nonRootSet h, z i v (parent v) v = pt.s i v) ∧
      SatisfiesQBranching h x pt.b pt.q ∧
      (∀ i, ∑ v ∈ vertexSet h, pt.s i v ≤ 1)) := by rfl

lemma isCut1_def (h : ℕ) (x : I → F → Bool) (y : I → K) (pt : CutPoint I F K) :
    IsCut1 h x y pt =
      (IsBasePoint h y pt.toBase ∧
      IsValidQ h pt.q ∧
      (∀ i, ∀ v ∈ nonRootSet h, ∀ c ∈ nonRootPath v, pt.s i v ≤ pt.q i c) ∧
      SatisfiesQBranching h x pt.b pt.q ∧
      (∀ i, ∑ v ∈ vertexSet h, pt.s i v ≤ 1)) := by rfl

lemma isCut2_def (h : ℕ) (x : I → F → Bool) (y : I → K) (pt : CutPoint I F K) :
    IsCut2 h x y pt =
      (IsBasePoint h y pt.toBase ∧
      IsValidQ h pt.q ∧
      (∀ i, ∀ v ∈ nonRootSet h, ∀ c ∈ nonRootPath v,
        pt.s i v + ∑ u ∈ descendants h v, pt.s i u ≤ pt.q i c) ∧
      SatisfiesQBranching h x pt.b pt.q ∧
      (∀ i, ∑ v ∈ vertexSet h, pt.s i v ≤ 1)) := by rfl

lemma isBaseQ_def (h : ℕ) (x : I → F → Bool) (y : I → K) (pt : CutPoint I F K) :
    IsBaseQ h x y pt =
      (IsBasePoint h y pt.toBase ∧
      IsValidQ h pt.q ∧
      SatisfiesQBranching h x pt.b pt.q) := by rfl

@[simp]
lemma mem_basePolytope {h : ℕ} {y : I → K} {pt : BasePoint I F K} :
    pt ∈ basePolytope h y ↔ IsBasePoint h y pt := by rfl

@[simp]
lemma mem_baseQPolytope {h : ℕ} {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K} :
    pt ∈ baseQPolytope h x y ↔ IsBaseQ h x y pt := by rfl

@[simp]
lemma mem_flowOCTPolytope {h : ℕ} {x : I → F → Bool} {y : I → K}
    {p : BasePoint I F K × (I → ℕ → ℕ → ℝ)} :
    p ∈ flowOCTPolytope h x y ↔ IsFlowOCT h x y p.1 p.2 := by rfl

@[simp]
lemma mem_mcfOnePolytope {h : ℕ} {x : I → F → Bool} {y : I → K}
    {p : CutPoint I F K × (I → ℝ) × (I → ℕ → ℕ → ℝ)} :
    p ∈ mcfOnePolytope h x y ↔ IsMCF1 h x y p.1 p.2.1 p.2.2 := by rfl

@[simp]
lemma mem_mcfTwoPolytope {h : ℕ} {x : I → F → Bool} {y : I → K}
    {p : CutPoint I F K × (I → ℕ → ℕ → ℕ → ℝ)} :
    p ∈ mcfTwoPolytope h x y ↔ IsMCF2 h x y p.1 p.2 := by rfl

@[simp]
lemma mem_cutOnePolytope {h : ℕ} {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K} :
    pt ∈ cutOnePolytope h x y ↔ IsCut1 h x y pt := by rfl

@[simp]
lemma mem_cutTwoPolytope {h : ℕ} {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K} :
    pt ∈ cutTwoPolytope h x y ↔ IsCut2 h x y pt := by rfl

/-- Every feasible point of `mcfOnePolytope` projects into `baseQPolytope` (`main.tex:413`). -/
lemma projCut_mcfOne_subset_baseQ {h : ℕ} {x : I → F → Bool} {y : I → K} :
    projCut (mcfOnePolytope h x y) ⊆ baseQPolytope h x y := by
  rintro pt hpt
  rw [mem_projCut] at hpt
  obtain ⟨⟨qt, z⟩, hz⟩ := hpt
  rw [mem_mcfOnePolytope, isMCF1_def] at hz
  rw [mem_baseQPolytope, isBaseQ_def]
  exact ⟨hz.1, hz.2.1, hz.2.2.2.2.2.2.2.2⟩

/-- Every feasible point of `mcfTwoPolytope` projects into `baseQPolytope` (`main.tex:471`). -/
lemma projCut_mcfTwo_subset_baseQ {h : ℕ} {x : I → F → Bool} {y : I → K} :
    projCut (mcfTwoPolytope h x y) ⊆ baseQPolytope h x y := by
  rintro pt hpt
  rw [mem_projCut] at hpt
  obtain ⟨z, hz⟩ := hpt
  rw [mem_mcfTwoPolytope, isMCF2_def] at hz
  rw [mem_baseQPolytope, isBaseQ_def]
  exact ⟨hz.1, hz.2.1, hz.2.2.2.2.2.2.2.2.1⟩

/-- Every feasible point of `cutOnePolytope` belongs to `baseQPolytope` (`main.tex:504`). -/
lemma cutOne_subset_baseQ {h : ℕ} {x : I → F → Bool} {y : I → K} :
    cutOnePolytope h x y ⊆ baseQPolytope h x y := by
  intro pt hpt
  rw [mem_cutOnePolytope, isCut1_def] at hpt
  rw [mem_baseQPolytope, isBaseQ_def]
  exact ⟨hpt.1, hpt.2.1, hpt.2.2.2.1⟩

/-- Every feasible point of `cutTwoPolytope` belongs to `baseQPolytope` (`main.tex:530`). -/
lemma cutTwo_subset_baseQ {h : ℕ} {x : I → F → Bool} {y : I → K} :
    cutTwoPolytope h x y ⊆ baseQPolytope h x y := by
  intro pt hpt
  rw [mem_cutTwoPolytope, isCut2_def] at hpt
  rw [mem_baseQPolytope, isBaseQ_def]
  exact ⟨hpt.1, hpt.2.1, hpt.2.2.2.1⟩

lemma isBasePoint_s_le_w_of_eq {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hpt : IsBasePoint h y pt) {i : I} {k : K} (hy : y i = k) {v : ℕ} (hv : v ∈ vertexSet h) :
    pt.s i v ≤ pt.w v k := by
  subst hy
  exact hpt.2.2.2.2.2.2.2.2.2.2.2 i v hv

end PolytopeSystems

end Formulations

section Section3Remarks

variable {I F K : Type*} [Fintype F] [Fintype K]

/-- Remark at `main.tex:283-285`: if `(p, b, w, s) ∈ basePolytope` and `w` is binary, then `p`
is binary on `vertexSet h`. -/
theorem base_p_binary_of_w_binary {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hpt : pt ∈ basePolytope h y) (hw : ∀ v ∈ vertexSet h, ∀ k, Optimization.IsBinary (pt.w v k))
    {v : ℕ} (hv : v ∈ vertexSet h) :
    Optimization.IsBinary (pt.p v) := by
  rw [mem_basePolytope, isBasePoint_def] at hpt
  have hpIcc : pt.p v ∈ Set.Icc (0 : ℝ) 1 := hpt.2.2.2.2.2.2.1 v hv
  have hpSum : pt.p v = ∑ k : K, pt.w v k := hpt.2.2.2.2.2.2.2.2.1 v hv
  have hInt : ∃ n : ℤ, (n : ℝ) = pt.p v := by
    have hsumInt : ∀ S : Finset K, ∃ n : ℤ, (n : ℝ) = ∑ k ∈ S, pt.w v k := by
      intro S
      classical
      induction S using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | @insert k S hk ih =>
        obtain ⟨n, hn⟩ := ih
        rcases hw v hv k with h0 | h1
        · exact ⟨n, by simp [Finset.sum_insert hk, h0, hn]⟩
        · exact ⟨n + 1, by push_cast; simp [Finset.sum_insert hk, h1, hn]; ring⟩
    obtain ⟨n, hn⟩ := hsumInt Finset.univ
    exact ⟨n, hn.trans hpSum.symm⟩
  obtain ⟨n, hn⟩ := hInt
  have hle0 : (0 : ℤ) ≤ n := by exact_mod_cast hn.symm ▸ hpIcc.1
  have hle1 : n ≤ 1 := by exact_mod_cast hn.symm ▸ hpIcc.2
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl
  · left; simpa using hn.symm
  · right; simpa using hn.symm

/-- Remark `\ref{flowremark}` (`main.tex:351-356`, proof `main.tex:1086-1104`): in
$\mathscr{P}_{\mathrm{FlowOCT}}$, `∑ v ∈ vertexSet h, s^i_v ≤ 1` for every datapoint `i`. -/
theorem flowOCT_sum_s_le_one {h : ℕ} (hh : 1 ≤ h) {x : I → F → Bool} {y : I → K}
    {pt : BasePoint I F K} {z : I → ℕ → ℕ → ℝ} (hp : (pt, z) ∈ flowOCTPolytope h x y) (i : I) :
    ∑ v ∈ vertexSet h, pt.s i v ≤ 1 := by
  rw [mem_flowOCTPolytope, isFlowOCT_def] at hp
  dsimp only at hp
  obtain ⟨_, _, hz0, hzRoot, hzCons, _⟩ := hp
  have hSum : ∑ v ∈ nonRootSet h, pt.s i v = z i 1 (leftChild 1) + z i 1 (rightChild 1) := by
    have hEq : ∑ v ∈ nonRootSet h, pt.s i v = ∑ v ∈ nonRootSet h,
        (z i (parent v) v -
          if v ∈ branchSet h then z i v (leftChild v) + z i v (rightChild v) else 0) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvCons := hzCons i v hv
      split_ifs with hvB
      · linarith
      · have hnotB : ¬ isTreeArc h v (leftChild v) ∧ ¬ isTreeArc h v (rightChild v) := by
          simp [isTreeArc_iff, hvB]
        rw [hz0 i v (leftChild v) hnotB.1, hz0 i v (rightChild v) hnotB.2] at hvCons
        linarith
    rw [hEq]
    exact sum_nonRoot_net_flow hh (z i)
  rw [← insert_one_nonRootSet h, Finset.sum_insert (one_notMem_nonRootSet h), hSum]
  linarith [hzRoot i]

/-- Remark `\ref{mcf1remark}` (`main.tex:415-420`, proof `main.tex:1107-1119`): in
$\mathscr{P}_{\mathrm{MCF1}}$, `∑ v ∈ vertexSet h, s^i_v = q^i_t` for every datapoint `i`. -/
theorem mcfOne_sum_s_eq_qt {h : ℕ} (hh : 1 ≤ h) {x : I → F → Bool} {y : I → K}
    {pt : CutPoint I F K} {qt : I → ℝ} {z : I → ℕ → ℕ → ℝ}
    (hp : (pt, qt, z) ∈ mcfOnePolytope h x y) (i : I) :
    ∑ v ∈ vertexSet h, pt.s i v = qt i := by
  rw [mem_mcfOnePolytope, isMCF1_def] at hp
  dsimp only at hp
  obtain ⟨_, _, _, _, hz0, _, hzCons, hqt, _⟩ := hp
  have hSum : ∑ v ∈ nonRootSet h, pt.s i v = z i 1 (leftChild 1) + z i 1 (rightChild 1) := by
    have hEq : ∑ v ∈ nonRootSet h, pt.s i v = ∑ v ∈ nonRootSet h,
        (z i (parent v) v -
          if v ∈ branchSet h then z i v (leftChild v) + z i v (rightChild v) else 0) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvCons := hzCons i v hv
      split_ifs with hvB
      · linarith
      · have hnotB : ¬ isTreeArc h v (leftChild v) ∧ ¬ isTreeArc h v (rightChild v) := by
          simp [isTreeArc_iff, hvB]
        rw [hz0 i v (leftChild v) hnotB.1, hz0 i v (rightChild v) hnotB.2] at hvCons
        linarith
    rw [hEq]
    exact sum_nonRoot_net_flow hh (z i)
  rw [← insert_one_nonRootSet h, Finset.sum_insert (one_notMem_nonRootSet h), hSum]
  linarith [hqt i]

/-- Remark `\ref{mcf2remark}` (`main.tex:474-480`, proof `main.tex:1122-1136`, eq. `(5)`
`\eqref{remark31}`): in $\mathscr{P}_{\mathrm{MCF2}}$, for every `v ∈ nonRootSet h` and datapoint
`i`, net inflow to `v` equals `s^i_v`. -/
theorem mcfTwo_netFlow_dest_eq_s {h : ℕ} (hh : 1 ≤ h) {x : I → F → Bool} {y : I → K}
    {pt : CutPoint I F K} {z : I → ℕ → ℕ → ℕ → ℝ}
    (hp : (pt, z) ∈ mcfTwoPolytope h x y) (i : I) {v : ℕ} (hv : v ∈ nonRootSet h) :
    z i v (parent v) v - z i v v (leftChild v) - z i v v (rightChild v) = pt.s i v := by
  rw [mem_mcfTwoPolytope, isMCF2_def] at hp
  dsimp only at hp
  obtain ⟨_, _, _, hz0, hRoot, hCons, _, _, _, _⟩ := hp
  have hAll := sum_nonRoot_net_flow hh (z i v)
  have hvOutZero : ∀ u ∈ nonRootSet h, u ≠ v →
      z i v (parent u) u -
        (if u ∈ branchSet h then z i v u (leftChild u) + z i v u (rightChild u) else 0) = 0 := by
    intro u hu huv
    have hc := hCons i v hv u hu huv
    split_ifs with huB
    · linarith
    · have hnotB : ¬ isTreeArc h u (leftChild u) ∧ ¬ isTreeArc h u (rightChild u) := by
        simp [isTreeArc_iff, huB]
      rw [hz0 i v u (leftChild u) (Or.inr hnotB.1),
        hz0 i v u (rightChild u) (Or.inr hnotB.2)] at hc
      linarith
  have hSum : ∑ u ∈ nonRootSet h,
      (z i v (parent u) u -
        if u ∈ branchSet h then z i v u (leftChild u) + z i v u (rightChild u) else 0) =
      z i v (parent v) v -
        (if v ∈ branchSet h then z i v v (leftChild v) + z i v v (rightChild v) else 0) := by
    rw [← Finset.add_sum_erase _ _ hv]
    have hRest : ∑ u ∈ (nonRootSet h).erase v,
        (z i v (parent u) u -
          if u ∈ branchSet h then z i v u (leftChild u) + z i v u (rightChild u) else 0) = 0 :=
      Finset.sum_eq_zero fun u hu ↦
        hvOutZero u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
    rw [hRest, add_zero]
  rw [hSum] at hAll
  have hEq : z i v (parent v) v -
      (if v ∈ branchSet h then z i v v (leftChild v) + z i v v (rightChild v) else 0) =
      z i v (parent v) v - z i v v (leftChild v) - z i v v (rightChild v) := by
    split_ifs with hvB
    · ring
    · have hnotB : ¬ isTreeArc h v (leftChild v) ∧ ¬ isTreeArc h v (rightChild v) := by
        simp [isTreeArc_iff, hvB]
      rw [hz0 i v v (leftChild v) (Or.inr hnotB.1),
        hz0 i v v (rightChild v) (Or.inr hnotB.2)]
      ring
  linarith [hRoot i v hv]

/-- Remark `\ref{mcf2remark}` (`main.tex:474-480`, proof `main.tex:1122-1136`, eq. `(6)`
`\eqref{remark32}`): in $\mathscr{P}_{\mathrm{MCF2}}$, for every `v ∈ nonRootSet h` and datapoint
`i`, `z^{iv}_{v,\ell(v)} + z^{iv}_{v,r(v)} = 0`. -/
theorem mcfTwo_outFlow_dest_eq_zero {h : ℕ} (hh : 1 ≤ h) {x : I → F → Bool} {y : I → K}
    {pt : CutPoint I F K} {z : I → ℕ → ℕ → ℕ → ℝ}
    (hp : (pt, z) ∈ mcfTwoPolytope h x y) (i : I) {v : ℕ} (hv : v ∈ nonRootSet h) :
    z i v v (leftChild v) + z i v v (rightChild v) = 0 := by
  have hNet := mcfTwo_netFlow_dest_eq_s hh hp i hv
  rw [mem_mcfTwoPolytope, isMCF2_def] at hp
  dsimp only at hp
  have hArr := hp.2.2.2.2.2.2.2.1 i v hv
  linarith

end Section3Remarks

section NonVacuity

private def sampleX : Fin 2 → Fin 2 → Bool
  | 0, 0 => false
  | 0, 1 => false
  | 1, 0 => true
  | 1, 1 => false

private def sampleY : Fin 2 → Fin 2
  | 0 => 0
  | 1 => 1

private def sampleCutPoint : CutPoint (Fin 2) (Fin 2) (Fin 2) where
  b v f := if v = 1 ∧ f = 0 then 1 else 0
  w v k := if (v = 2 ∧ k = 0) ∨ (v = 3 ∧ k = 1) then 1 else 0
  p v := if v = 2 ∨ v = 3 then 1 else 0
  s i v := if (i = 0 ∧ v = 2) ∨ (i = 1 ∧ v = 3) then 1 else 0
  q i v := if v = 1 ∨ (i = 0 ∧ v = 2) ∨ (i = 1 ∧ v = 3) then 1 else 0

private def sampleFlow (i u w : ℕ) : ℝ :=
  if (i = 0 ∧ u = 1 ∧ w = 2) ∨ (i = 1 ∧ u = 1 ∧ w = 3) then 1 else 0

private def sampleMCF2Flow (i d u w : ℕ) : ℝ :=
  if (i = 0 ∧ d = 2 ∧ u = 1 ∧ w = 2) ∨ (i = 1 ∧ d = 3 ∧ u = 1 ∧ w = 3) then 1 else 0

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases Nat.eq_zero_or_pos i.1 with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by omega))

private lemma pathToRoot_2 : pathToRoot 2 = {2, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (2 : ℕ) / 2 = 1 from rfl, pathToRoot_one]

private lemma pathToRoot_3 : pathToRoot 3 = {3, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (3 : ℕ) / 2 = 1 from rfl, pathToRoot_one]

private lemma pathToRoot_4 : pathToRoot 4 = {4, 2, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (4 : ℕ) / 2 = 2 from rfl, pathToRoot_2]

private lemma pathToRoot_5 : pathToRoot 5 = {5, 2, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (5 : ℕ) / 2 = 2 from rfl, pathToRoot_2]

private lemma pathToRoot_6 : pathToRoot 6 = {6, 3, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (6 : ℕ) / 2 = 3 from rfl, pathToRoot_3]

private lemma pathToRoot_7 : pathToRoot 7 = {7, 3, 1} := by
  rw [pathToRoot_of_one_lt (by omega), show (7 : ℕ) / 2 = 3 from rfl, pathToRoot_3]

private lemma nonRootPath_2 : nonRootPath 2 = {2} := by
  rw [nonRootPath_def, pathToRoot_2]; decide

private lemma nonRootPath_3 : nonRootPath 3 = {3} := by
  rw [nonRootPath_def, pathToRoot_3]; decide

private lemma nonRootPath_4 : nonRootPath 4 = {4, 2} := by
  rw [nonRootPath_def, pathToRoot_4]; decide

private lemma nonRootPath_5 : nonRootPath 5 = {5, 2} := by
  rw [nonRootPath_def, pathToRoot_5]; decide

private lemma nonRootPath_6 : nonRootPath 6 = {6, 3} := by
  rw [nonRootPath_def, pathToRoot_6]; decide

private lemma nonRootPath_7 : nonRootPath 7 = {7, 3} := by
  rw [nonRootPath_def, pathToRoot_7]; decide

private lemma vertexSet_2 : vertexSet 2 = {1, 2, 3, 4, 5, 6, 7} := by
  ext v
  simp only [mem_vertexSet, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma nonRootSet_2 : nonRootSet 2 = {2, 3, 4, 5, 6, 7} := by
  ext v
  simp only [mem_nonRootSet, Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma sum_vertexSet_2 (g : ℕ → ℝ) :
    ∑ v ∈ vertexSet 2, g v =
      g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + g 7))))) := by
  rw [vertexSet_2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]

private lemma sum_nonRootSet_2 (g : ℕ → ℝ) :
    ∑ v ∈ nonRootSet 2, g v = g 2 + (g 3 + (g 4 + (g 5 + (g 6 + g 7)))) := by
  rw [nonRootSet_2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]

private lemma sampleMCF2Flow_nonRoot {i d u w : ℕ} (hu : u ∈ nonRootSet 2) :
    sampleMCF2Flow i d u w = 0 := by
  rw [mem_nonRootSet] at hu
  simp only [sampleMCF2Flow]
  split_ifs with h
  · omega
  · rfl

private lemma sampleMCF2Flow_parent_ne {i v u : ℕ} (huv : u ≠ v) :
    sampleMCF2Flow i v (parent u) u = 0 := by
  simp only [sampleMCF2Flow]
  split_ifs with h
  · rcases h with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ <;> exact (huv rfl).elim
  · rfl

private lemma sampleCutPoint_s_descendant_zero (i : Fin 2) {v u : ℕ}
    (hv : v ∈ nonRootSet 2) (hu : u ∈ descendants 2 v) :
    sampleCutPoint.s i u = 0 := by
  rw [mem_nonRootSet] at hv
  rw [mem_descendants, mem_vertexSet] at hu
  simp only [sampleCutPoint]
  have hge : 4 ≤ u := by
    by_contra hlt
    have huCases : u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases huCases with rfl | rfl | rfl
    · omega
    · omega
    · have hp3 : v ∈ ({3, 1} : Finset ℕ) := pathToRoot_3 ▸ hu.2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp3
      omega
  split_ifs with h
  · omega
  · rfl

private lemma sampleCutPoint_base_2 : IsBasePoint 2 sampleY sampleCutPoint.toBase := by
  rw [isBasePoint_def]
  simp only [CutPoint.toBase_b, CutPoint.toBase_w, CutPoint.toBase_p, CutPoint.toBase_s]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv f
    rw [mem_vertexSet] at hv
    simp only [sampleCutPoint]
    split_ifs with h <;> first | rfl | omega
  · intro v hv k
    rw [mem_vertexSet] at hv
    simp only [sampleCutPoint]
    split_ifs with h <;> first | rfl | omega
  · intro v hv
    rw [mem_vertexSet] at hv
    simp only [sampleCutPoint]
    split_ifs with h <;> first | rfl | omega
  · intro i v hv
    rw [mem_vertexSet] at hv
    simp only [sampleCutPoint]
    split_ifs with h <;> first | rfl | omega
  · intro v _ f; simp only [sampleCutPoint]; split_ifs <;> norm_num
  · intro v _ k; simp only [sampleCutPoint]; split_ifs <;> norm_num
  · intro v _; simp only [sampleCutPoint]; split_ifs <;> norm_num
  · intro i v _; simp only [sampleCutPoint]; split_ifs <;> norm_num
  · intro v _
    simp only [sampleCutPoint, Fin.sum_univ_two, Fin.isValue]
    split_ifs <;> simp_all
  · intro v hv
    rw [mem_vertexSet] at hv
    have hvCases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
    rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [pathToRoot_one, sampleCutPoint]
    · rw [pathToRoot_2, Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [sampleCutPoint]
    · rw [pathToRoot_3, Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [sampleCutPoint]
    · rw [pathToRoot_4, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      simp [sampleCutPoint]
    · rw [pathToRoot_5, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      simp [sampleCutPoint]
    · rw [pathToRoot_6, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      simp [sampleCutPoint]
    · rw [pathToRoot_7, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      simp [sampleCutPoint]
  · intro v hv f
    rw [mem_leafSet] at hv
    simp only [sampleCutPoint]
    split_ifs with h <;> first | rfl | omega
  · intro i v _
    rcases fin2_cases i with rfl | rfl <;>
      · rcases eq_or_ne v 2 with rfl | h2
        · simp [sampleCutPoint, sampleY]
        · rcases eq_or_ne v 3 with rfl | h3
          · simp [sampleCutPoint, sampleY]
          · simp [sampleCutPoint, sampleY, h2, h3]

private lemma sampleCutPoint_sum_s (i : Fin 2) :
    ∑ v ∈ vertexSet 2, sampleCutPoint.s i v ≤ 1 := by
  rw [sum_vertexSet_2]
  rcases fin2_cases i with rfl | rfl <;> norm_num [sampleCutPoint]

/-- Joint non-vacuity witness on a non-degenerate intended-domain instance (`h = 2`, `Fin 2`
datapoints, binary features, and classes) where a branching root tree correctly classifies both
datapoints and is simultaneously binary-feasible for all five formulations. -/
theorem standingHypotheses_nonempty :
    ∃ (h : ℕ) (_ : 1 ≤ h) (x : Fin 2 → Fin 2 → Bool) (y : Fin 2 → Fin 2)
      (pt : CutPoint (Fin 2) (Fin 2) (Fin 2)) (qt : Fin 2 → ℝ)
      (z1 : Fin 2 → ℕ → ℕ → ℝ) (z2 : Fin 2 → ℕ → ℕ → ℕ → ℝ),
      IsCutBinary h pt ∧
      pt ∈ cutTwoPolytope h x y ∧
      pt ∈ cutOnePolytope h x y ∧
      (pt, z2) ∈ mcfTwoPolytope h x y ∧
      (pt, qt, z1) ∈ mcfOnePolytope h x y ∧
      (pt.toBase, z1) ∈ flowOCTPolytope h x y := by
  refine ⟨2, by decide, sampleX, sampleY, sampleCutPoint, fun _ ↦ 1,
    fun i ↦ sampleFlow i.1, fun i ↦ sampleMCF2Flow i.1, ?_⟩
  have hBase : IsBasePoint 2 sampleY sampleCutPoint.toBase := sampleCutPoint_base_2
  have hQ : IsValidQ 2 sampleCutPoint.q := by
    rw [isValidQ_def]
    constructor
    · intro i v hv
      rw [mem_vertexSet] at hv
      simp only [sampleCutPoint]
      split_ifs with h <;> first | rfl | omega
    · intro i v _; simp only [sampleCutPoint]; split_ifs <;> norm_num
  have hQB : SatisfiesQBranching 2 sampleX sampleCutPoint.b sampleCutPoint.q := by
    rw [satisfiesQBranching_def]
    intro i v hv
    rw [mem_branchSet] at hv
    have hvCases : v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases fin2_cases i with rfl | rfl <;> rcases hvCases with rfl | rfl | rfl <;>
      · rw [Finset.sum_filter, Fin.sum_univ_two, Finset.sum_filter, Fin.sum_univ_two]
        simp [sampleX, sampleCutPoint]
  have hBin : IsCutBinary 2 sampleCutPoint := by
    rw [isCutBinary_def, isBaseBinary_def]
    simp only [CutPoint.toBase_b, CutPoint.toBase_w, CutPoint.toBase_s, sampleCutPoint]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro v _ f; split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · intro v _ k; split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · intro i v _; split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · intro i v _; split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
  have hCut2 : sampleCutPoint ∈ cutTwoPolytope 2 sampleX sampleY := by
    rw [mem_cutTwoPolytope, isCut2_def]
    refine ⟨hBase, hQ, ?_, hQB, sampleCutPoint_sum_s⟩
    intro i v hv c hc
    have hDesc0 : ∑ u ∈ descendants 2 v, sampleCutPoint.s i u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ sampleCutPoint_s_descendant_zero i hv hu
    rw [hDesc0, add_zero]
    rw [mem_nonRootSet] at hv
    have hvCases : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
    rcases fin2_cases i with rfl | rfl <;>
      rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | rw [nonRootPath_2, Finset.mem_singleton] at hc
      | rw [nonRootPath_3, Finset.mem_singleton] at hc
      | rw [nonRootPath_4, Finset.mem_insert, Finset.mem_singleton] at hc
      | rw [nonRootPath_5, Finset.mem_insert, Finset.mem_singleton] at hc
      | rw [nonRootPath_6, Finset.mem_insert, Finset.mem_singleton] at hc
      | rw [nonRootPath_7, Finset.mem_insert, Finset.mem_singleton] at hc
    all_goals
      first | subst hc | rcases hc with rfl | rfl
      all_goals norm_num [sampleCutPoint]
  refine ⟨hBin, hCut2, ?_, ?_, ?_, ?_⟩
  · rw [mem_cutOnePolytope, isCut1_def]
    refine ⟨hBase, hQ, ?_, hQB, sampleCutPoint_sum_s⟩
    intro i v hv c hc
    have h2 := (mem_cutTwoPolytope.mp hCut2).2.2.1 i v hv c hc
    have hDesc0 : ∑ u ∈ descendants 2 v, sampleCutPoint.s i u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ sampleCutPoint_s_descendant_zero i hv hu
    linarith
  · rw [mem_mcfTwoPolytope, isMCF2_def]
    dsimp only
    refine ⟨hBase, hQ, ?_, ?_, ?_, ?_, ?_, ?_, hQB, sampleCutPoint_sum_s⟩
    · intro i d u w; simp only [sampleMCF2Flow]; split_ifs <;> norm_num
    · intro i d u w hNot
      simp only [sampleMCF2Flow]
      split_ifs with hCond
      · exfalso
        rcases hCond with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ <;>
          rcases hNot with hd | harc <;> simp_all [mem_nonRootSet, isTreeArc_iff, mem_branchSet]
      · rfl
    · intro i v hv
      rw [mem_nonRootSet] at hv
      have hvCases : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases fin2_cases i with rfl | rfl <;>
        rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [sampleMCF2Flow, sampleCutPoint]
    · intro i v _ u hu huv
      rw [sampleMCF2Flow_nonRoot hu, sampleMCF2Flow_nonRoot hu, sampleMCF2Flow_parent_ne huv]
      ring
    · intro i v hv
      rw [sum_nonRootSet_2]
      rw [mem_nonRootSet] at hv
      have hvCases : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases fin2_cases i with rfl | rfl <;>
        rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [sampleMCF2Flow, sampleCutPoint, parent_apply]
    · intro i v hv
      rw [mem_nonRootSet] at hv
      have hvCases : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases fin2_cases i with rfl | rfl <;>
        rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [sampleMCF2Flow, sampleCutPoint]
  · rw [mem_mcfOnePolytope, isMCF1_def]
    dsimp only
    refine ⟨hBase, hQ, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, hQB⟩
    · intro i u w; simp only [sampleFlow]; split_ifs <;> norm_num
    · intro i u w harc
      simp only [sampleFlow]
      split_ifs with hCond
      · exfalso
        rcases hCond with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ <;>
          simp_all [isTreeArc_iff, mem_branchSet]
      · rfl
    · intro i v hv
      rw [mem_nonRootSet] at hv
      have hvCases : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases fin2_cases i with rfl | rfl <;>
        rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [sampleFlow, sampleCutPoint]
    · intro i v hv
      rw [mem_nonRootSet] at hv
      have hvCases : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases fin2_cases i with rfl | rfl <;>
        rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [sampleFlow, sampleCutPoint]
    · intro i; rcases fin2_cases i with rfl | rfl <;> norm_num [sampleFlow, sampleCutPoint]
  · rw [mem_flowOCTPolytope, isFlowOCT_def]
    dsimp only
    refine ⟨hBase, ?_, ?_, ?_, ?_, ?_⟩
    · intro i u w; simp only [sampleFlow]; split_ifs <;> norm_num
    · intro i u w harc
      simp only [sampleFlow]
      split_ifs with hCond
      · exfalso
        rcases hCond with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ <;>
          simp_all [isTreeArc_iff, mem_branchSet]
      · rfl
    · intro i; rcases fin2_cases i with rfl | rfl <;> norm_num [sampleFlow, sampleCutPoint]
    · intro i v hv
      rw [mem_nonRootSet] at hv
      have hvCases : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
      rcases fin2_cases i with rfl | rfl <;>
        rcases hvCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [sampleFlow, sampleCutPoint]
    · intro i v hv
      rw [mem_branchSet] at hv
      have hvCases : v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases fin2_cases i with rfl | rfl <;> rcases hvCases with rfl | rfl | rfl <;>
        · rw [Finset.sum_filter, Fin.sum_univ_two, Finset.sum_filter, Fin.sum_univ_two]
          simp [sampleX, sampleFlow, sampleCutPoint]

end NonVacuity

end Papers.arxiv_2206_04857
