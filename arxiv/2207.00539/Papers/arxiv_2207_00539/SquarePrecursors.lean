module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Everett Sullivan,
   "Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs",
   arXiv:2207.00539, https://arxiv.org/abs/2207.00539v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00539.Defs
public import Papers.arxiv_2207_00539.GeneratingFunctions
import Papers.arxiv_2207_00539.Transfer

/-!
# Square-Ladder Trapping Distributions, Precursor Walks, and Precursor OGFs

Trapping distributions, explicit hook and twist precursor `SimpleGraph.Walk`s, `walkProb`-sum
precursor probability sequences, closed-form `_eq` lemmas, and bivariate generating functions for
Sections 2.2 and 2.4 of Klotz and Sullivan (`arXiv:2207.00539v1`). In Section 2.4.2's proof of
`\underline{T}^*(x, y)`, the final display omits `C x^2 y / (C + 1)` in `biasedUnderTwist_ogf`.
-/

public section
namespace Papers.arxiv_2207_00539
open SimpleGraph
open scoped BigOperators
private abbrev L1S := oneSidedSquareLadder
private abbrev L2S := twoSidedSquareLadder
private abbrev X1S := oneSidedSquareXCoord
private abbrev X2S := twoSidedSquareXCoord

/-! ### 1. Trapping Distributions on Square Ladders -/

/-- Joint length-width trapping probability `p*_{ℓ, w}` on `L*_∞` with bias `C`. -/
noncomputable def biasedOneSidedProbLW (C : ℝ) (ℓ w : ℕ) : ℝ := trappedProbLW L1S C ∅ (0, 0) X1S ℓ w
theorem biasedOneSidedProbLW_def (C : ℝ) (ℓ w : ℕ) : biasedOneSidedProbLW C ℓ w =
    trappedProbLW oneSidedSquareLadder C ∅ (0, 0) oneSidedSquareXCoord ℓ w := by rfl
/-- Trapping length probability `p*_ℓ` on `L*_∞` with bias `C`. -/
noncomputable def biasedOneSidedProbL (C : ℝ) (ℓ : ℕ) : ℝ := trappedProb L1S C ∅ (0, 0) ℓ
theorem biasedOneSidedProbL_def (C : ℝ) (ℓ : ℕ) :
    biasedOneSidedProbL C ℓ = trappedProb oneSidedSquareLadder C ∅ (0, 0) ℓ := by rfl
/-- Trapping width probability `∑' ℓ, p*_{ℓ, w}` on `L*_∞` with bias `C`. -/
noncomputable def biasedOneSidedProbW (C : ℝ) (w : ℕ) : ℝ := ∑' ℓ, biasedOneSidedProbLW C ℓ w
theorem biasedOneSidedProbW_def (C : ℝ) (w : ℕ) :
    biasedOneSidedProbW C w = ∑' ℓ, biasedOneSidedProbLW C ℓ w := by rfl
/-- Joint length-width trapping probability `\underline{p}*_{ℓ, w}` on `\underline{L}*_∞`. -/
noncomputable def biasedUnderProbLW (C : ℝ) (ℓ w : ℕ) : ℝ :=
  trappedProbLW L1S C biasedWall (0, 1) X1S ℓ w
theorem biasedUnderProbLW_def (C : ℝ) (ℓ w : ℕ) : biasedUnderProbLW C ℓ w =
    trappedProbLW oneSidedSquareLadder C biasedWall (0, 1) oneSidedSquareXCoord ℓ w := by rfl
/-- Trapping length probability `\underline{p}*_ℓ` on `\underline{L}*_∞` with bias `C`. -/
noncomputable def biasedUnderProbL (C : ℝ) (ℓ : ℕ) : ℝ := trappedProb L1S C biasedWall (0, 1) ℓ
theorem biasedUnderProbL_def (C : ℝ) (ℓ : ℕ) :
    biasedUnderProbL C ℓ = trappedProb oneSidedSquareLadder C biasedWall (0, 1) ℓ := by rfl
/-- Trapping width probability `∑' ℓ, \underline{p}*_{ℓ, w}` on `\underline{L}*_∞`. -/
noncomputable def biasedUnderProbW (C : ℝ) (w : ℕ) : ℝ := ∑' ℓ, biasedUnderProbLW C ℓ w
theorem biasedUnderProbW_def (C : ℝ) (w : ℕ) :
    biasedUnderProbW C w = ∑' ℓ, biasedUnderProbLW C ℓ w := by rfl
/-- Joint length-width trapping probability `p_{ℓ, w}` on `L_∞` with bias `C`. -/
noncomputable def biasedDoubleProbLW (C : ℝ) (ℓ w : ℕ) : ℝ := trappedProbLW L2S C ∅ (0, 0) X2S ℓ w
theorem biasedDoubleProbLW_def (C : ℝ) (ℓ w : ℕ) :
    biasedDoubleProbLW C ℓ w =
      trappedProbLW twoSidedSquareLadder C ∅ (0, 0) twoSidedSquareXCoord ℓ w := by rfl
/-- Trapping length probability `p_ℓ` on `L_∞` with bias `C`. -/
noncomputable def biasedDoubleProbL (C : ℝ) (ℓ : ℕ) : ℝ := trappedProb L2S C ∅ (0, 0) ℓ
theorem biasedDoubleProbL_def (C : ℝ) (ℓ : ℕ) :
    biasedDoubleProbL C ℓ = trappedProb twoSidedSquareLadder C ∅ (0, 0) ℓ := by rfl
/-- Trapping width probability `∑' ℓ, p_{ℓ, w}` on `L_∞` with bias `C`. -/
noncomputable def biasedDoubleProbW (C : ℝ) (w : ℕ) : ℝ := ∑' ℓ, biasedDoubleProbLW C ℓ w
theorem biasedDoubleProbW_def (C : ℝ) (w : ℕ) :
    biasedDoubleProbW C w = ∑' ℓ, biasedDoubleProbLW C ℓ w := by rfl
/-- Unbiased (`C = 1`) joint length-width trapping probability on `L*_∞`. -/
noncomputable def oneSidedSquareProbLW (ℓ w : ℕ) : ℝ := biasedOneSidedProbLW 1 ℓ w
theorem oneSidedSquareProbLW_def (ℓ w : ℕ) :
    oneSidedSquareProbLW ℓ w = biasedOneSidedProbLW 1 ℓ w := by rfl
/-- Unbiased (`C = 1`) trapping length probability on `L*_∞`. -/
noncomputable def oneSidedSquareProbL (ℓ : ℕ) : ℝ := biasedOneSidedProbL 1 ℓ
theorem oneSidedSquareProbL_def (ℓ : ℕ) :
    oneSidedSquareProbL ℓ = biasedOneSidedProbL 1 ℓ := by rfl
/-- Unbiased (`C = 1`) trapping width probability on `L*_∞`. -/
noncomputable def oneSidedSquareProbW (w : ℕ) : ℝ := biasedOneSidedProbW 1 w
theorem oneSidedSquareProbW_def (w : ℕ) :
    oneSidedSquareProbW w = biasedOneSidedProbW 1 w := by rfl
/-- Unbiased (`C = 1`) joint length-width trapping probability on `L_∞`. -/
noncomputable def twoSidedSquareProbLW (ℓ w : ℕ) : ℝ := biasedDoubleProbLW 1 ℓ w
theorem twoSidedSquareProbLW_def (ℓ w : ℕ) :
    twoSidedSquareProbLW ℓ w = biasedDoubleProbLW 1 ℓ w := by rfl
/-- Unbiased (`C = 1`) trapping length probability on `L_∞`. -/
noncomputable def twoSidedSquareProbL (ℓ : ℕ) : ℝ := biasedDoubleProbL 1 ℓ
theorem twoSidedSquareProbL_def (ℓ : ℕ) :
    twoSidedSquareProbL ℓ = biasedDoubleProbL 1 ℓ := by rfl
/-- Unbiased (`C = 1`) trapping width probability on `L_∞`. -/
noncomputable def twoSidedSquareProbW (w : ℕ) : ℝ := biasedDoubleProbW 1 w
theorem twoSidedSquareProbW_def (w : ℕ) :
    twoSidedSquareProbW w = biasedDoubleProbW 1 w := by rfl

/-! ### 2. Explicit Precursor Graph Walks -/

lemma fin2_cases (r : Fin 2) : r = 0 ∨ r = 1 := by fin_cases r <;> simp
lemma oneSidedAdj_01 (k : ℕ) : oneSidedSquareLadder.Adj (0, k) (1, k) := by simp
lemma oneSidedAdj_step (r : Fin 2) {a b : ℕ} (h : a + 1 = b ∨ b + 1 = a) :
    oneSidedSquareLadder.Adj (r, a) (r, b) := oneSidedSquareLadder_adj.mpr (Or.inr ⟨h, rfl⟩)
lemma twoSidedAdj_01 (z : ℤ) : twoSidedSquareLadder.Adj (0, z) (1, z) := by simp
lemma twoSidedAdj_0_neg1 (r : Fin 2) : twoSidedSquareLadder.Adj (r, 0) (r, -1) :=
  twoSidedSquareLadder_adj.mpr (Or.inr ⟨by omega, rfl⟩)
lemma twoSidedAdj_0_pos1 (r : Fin 2) : twoSidedSquareLadder.Adj (r, 0) (r, 1) :=
  twoSidedSquareLadder_adj.mpr (Or.inr ⟨by omega, rfl⟩)
/-- Eastward horizontal walk `(0, 0 + d) → ⋯ → (0, n + d)` on `oneSidedSquareLadder`. -/
def eastWalkD (d : ℕ) : (n : ℕ) → oneSidedSquareLadder.Walk (0, 0 + d) (0, n + d)
  | 0 => .nil
  | n + 1 => (eastWalkD d n).append (.cons (oneSidedAdj_step 0 (Or.inl (by omega))) .nil)
@[simp] lemma eastWalkD_zero (d : ℕ) : eastWalkD d 0 = .nil := by rfl
@[simp] lemma eastWalkD_succ (d n : ℕ) : eastWalkD d (n + 1) =
    (eastWalkD d n).append (.cons (oneSidedAdj_step 0 (Or.inl (by omega))) .nil) := by rfl
/-- Westward horizontal walk `(1, n + d) → ⋯ → (1, 0 + d)` on `oneSidedSquareLadder`. -/
def westWalkD (d : ℕ) : (n : ℕ) → oneSidedSquareLadder.Walk (1, n + d) (1, 0 + d)
  | 0 => .nil | n + 1 => .cons (oneSidedAdj_step 1 (Or.inr (by omega))) (westWalkD d n)
@[simp] lemma westWalkD_zero (d : ℕ) : westWalkD d 0 = .nil := by rfl
@[simp] lemma westWalkD_succ (d n : ℕ) : westWalkD d (n + 1) =
    .cons (oneSidedAdj_step 1 (Or.inr (by omega))) (westWalkD d n) := by rfl
/-- Parametric hook walk `E^n N W^n` on `oneSidedSquareLadder` from `(0, 0 + d)` to `(1, 0 + d)`. -/
def hookWalkD (d n : ℕ) : oneSidedSquareLadder.Walk (0, 0 + d) (1, 0 + d) :=
  (eastWalkD d n).append (.cons (oneSidedAdj_01 (n + d)) (westWalkD d n))
lemma hookWalkD_def (d n : ℕ) : hookWalkD d n =
    (eastWalkD d n).append (.cons (oneSidedAdj_01 (n + d)) (westWalkD d n)) := by rfl
/-- Parametric twist walk `E^n N E` from `(0, 0 + d)` to `(1, n + 1 + d)`. -/
def twistWalkD (d n : ℕ) : oneSidedSquareLadder.Walk (0, 0 + d) (1, n + 1 + d) :=
  (eastWalkD d n).append
    (.cons (oneSidedAdj_01 (n + d)) (.cons (oneSidedAdj_step 1 (Or.inl (by omega))) .nil))
lemma twistWalkD_def (d n : ℕ) : twistWalkD d n = (eastWalkD d n).append
    (.cons (oneSidedAdj_01 (n + d)) (.cons (oneSidedAdj_step 1 (Or.inl (by omega))) .nil)) := by rfl
/-- Canonical inclusion `(r, k) ↦ (r, k)` of `oneSidedSquareLadder` into `twoSidedSquareLadder`. -/
def oneSidedEmbedHom : oneSidedSquareLadder →g twoSidedSquareLadder where
  toFun v := (v.1, (v.2 : ℤ))
  map_rel' {a b} h := by rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩; simp at h ⊢; omega
@[simp] lemma oneSidedEmbedHom_apply (v) : oneSidedEmbedHom v = (v.1, (v.2 : ℤ)) := by rfl
lemma oneSidedEmbedHom_injective : Function.Injective oneSidedEmbedHom :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h
/-- Vertex embedding `(r, k) ↦ (r, (k : ℤ))` corresponding to `oneSidedEmbedHom`. -/
def oneSidedEmbedEmb : (Fin 2 × ℕ) ↪ (Fin 2 × ℤ) := ⟨oneSidedEmbedHom, oneSidedEmbedHom_injective⟩
@[simp] lemma oneSidedEmbedEmb_apply (v) : oneSidedEmbedEmb v = oneSidedEmbedHom v := by rfl
/-- Horizontal reflection `(r, z) ↦ (r, -z)` on `twoSidedSquareLadder`. -/
def twoSidedFlipXIso : twoSidedSquareLadder ≃g twoSidedSquareLadder where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  map_rel_iff' {a b} := by rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩; simp; omega
@[simp] lemma twoSidedFlipXIso_apply (v : Fin 2 × ℤ) : twoSidedFlipXIso v = (v.1, -v.2) := by rfl
@[simp] lemma twoSidedFlipXIso_toHom_apply (v) : twoSidedFlipXIso.toHom v = (v.1, -v.2) := by rfl
/-- One-sided hook walk `H*_n = E^n N W^n` on `oneSidedSquareLadder` from `(0, 0)` to `(1, 0)`. -/
def oneSidedHookWalk (n : ℕ) : oneSidedSquareLadder.Walk (0, 0) (1, 0) := hookWalkD 0 n
theorem oneSidedHookWalk_def (n : ℕ) : oneSidedHookWalk n = hookWalkD 0 n := by rfl
/-- One-sided twist walk `T*_n = E^n N E` from `(0, 0)` to `(1, n + 1)`. -/
def oneSidedTwistWalk (n : ℕ) : oneSidedSquareLadder.Walk (0, 0) (1, n + 1) := twistWalkD 0 n
theorem oneSidedTwistWalk_def (n : ℕ) : oneSidedTwistWalk n = twistWalkD 0 n := by rfl
/-- Left-walled hook walk `\underline{H}*_n = E^n N W^n` from `(0, 1)` to `(1, 1)`. -/
def underHookWalk (n : ℕ) : oneSidedSquareLadder.Walk (0, 1) (1, 1) := hookWalkD 1 n
theorem underHookWalk_def (n : ℕ) : underHookWalk n = hookWalkD 1 n := by rfl
/-- Left-walled twist walk `\underline{T}*_n = E^n N E` from `(0, 1)` to `(1, n + 2)`. -/
def underTwistWalk (n : ℕ) : oneSidedSquareLadder.Walk (0, 1) (1, n + 2) := twistWalkD 1 n
theorem underTwistWalk_def (n : ℕ) : underTwistWalk n = twistWalkD 1 n := by rfl
/-- Eastward double-sided hook walk `H_n = E^n N W^(n+1)` from `(0, 0)` to `(1, -1)`. -/
def twoSidedHookWalk (n : ℕ) : twoSidedSquareLadder.Walk (0, 0) (1, -1) :=
  (((oneSidedHookWalk n).map oneSidedEmbedHom).copy (by simp) (by simp)).append
    (.cons (twoSidedAdj_0_neg1 1) .nil)
theorem twoSidedHookWalk_def (n : ℕ) : twoSidedHookWalk n =
    (((oneSidedHookWalk n).map oneSidedEmbedHom).copy (by simp) (by simp)).append
      (.cons (twoSidedAdj_0_neg1 1) .nil) := by rfl
/-- Westward double-sided hook walk `W^n N E^(n+1)` from `(0, 0)` to `(1, 1)`. -/
def twoSidedHookWalkWest (n : ℕ) : twoSidedSquareLadder.Walk (0, 0) (1, 1) :=
  ((twoSidedHookWalk n).map twoSidedFlipXIso.toHom).copy (by simp) (by simp)
theorem twoSidedHookWalkWest_def (n : ℕ) : twoSidedHookWalkWest n =
    ((twoSidedHookWalk n).map twoSidedFlipXIso.toHom).copy (by simp) (by simp) := by rfl
/-- Eastward double-sided twist walk `T_n = E^(n+1) N E` from `(0, 0)` to `(1, n + 2)`. -/
def twoSidedTwistWalk (n : ℕ) : twoSidedSquareLadder.Walk (0, 0) (1, (n : ℤ) + 2) :=
  ((oneSidedTwistWalk (n + 1)).map oneSidedEmbedHom).copy (by simp) (by simp; omega)
theorem twoSidedTwistWalk_def (n : ℕ) : twoSidedTwistWalk n =
    ((oneSidedTwistWalk (n + 1)).map oneSidedEmbedHom).copy (by simp) (by simp; omega) := by rfl
/-- Westward double-sided twist walk `W^(n+1) N W` from `(0, 0)` to `(1, -(n + 2))`. -/
def twoSidedTwistWalkWest (n : ℕ) : twoSidedSquareLadder.Walk (0, 0) (1, -((n : ℤ) + 2)) :=
  ((twoSidedTwistWalk n).map twoSidedFlipXIso.toHom).copy (by simp) (by simp)
theorem twoSidedTwistWalkWest_def (n : ℕ) : twoSidedTwistWalkWest n =
    ((twoSidedTwistWalk n).map twoSidedFlipXIso.toHom).copy (by simp) (by simp) := by rfl
private lemma walkWidth_map_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (xV : V → ℤ) (xW : W → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hIso : ∀ v, xW (f v) = s * xV v + 0) {u v : V} {u' v' : W} (p : G.Walk u v)
    (hu : f u = u') (hv : f v = v') :
    walkWidth H xW ((p.map f).copy hu hv) = walkWidth G xV p := by
  subst hu hv; exact walkWidth_map_isometry G f xV xW s 0 hs hIso p
private lemma walkMinMax_copy {V : Type*} (G : SimpleGraph V) (xC : V → ℤ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') : walkMinX G xC (p.copy hu hv) = walkMinX G xC p
    ∧ walkMaxX G xC (p.copy hu hv) = walkMaxX G xC p := by subst hu hv; exact ⟨rfl, rfl⟩
private lemma walkMinMax_embed {u v : Fin 2 × ℕ} (p : L1S.Walk u v) :
    walkMinX L2S X2S (p.map oneSidedEmbedHom) = walkMinX L1S X1S p ∧
      walkMaxX L2S X2S (p.map oneSidedEmbedHom) = walkMaxX L1S X1S p := by
  induction p with | nil => simp | cons _ _ ih => simp [ih.1, ih.2]
private lemma walkProb_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (C : ℝ) (B : Finset V) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : walkProb G C B (p.copy hu hv) = walkProb G C B p := by
  subst hu hv; rfl
lemma eastWalkD_props (d n : ℕ) : (eastWalkD d n).length = n ∧
    (eastWalkD d n).support = (List.range (n + 1)).map (0, · + d) ∧
    walkMinX oneSidedSquareLadder oneSidedSquareXCoord (eastWalkD d n) = (d : ℤ) ∧
    walkMaxX oneSidedSquareLadder oneSidedSquareXCoord (eastWalkD d n) = (n + d : ℕ) := by
  induction n with | zero => simp | succ n ih =>
    rcases ih with ⟨hL, hS, hMin, hMax⟩; refine ⟨by simp [hL], ?_, ?_, ?_⟩
    · rw [eastWalkD_succ, Walk.support_append, hS, List.range_succ (n := n + 1)]; simp
    all_goals simp only [eastWalkD_succ, walkMinX_append, walkMaxX_append, hMin, hMax,
      walkMinX_cons, walkMaxX_cons, walkMinX_nil, walkMaxX_nil, oneSidedSquareXCoord_apply]; omega
lemma westWalkD_props (d n : ℕ) : (westWalkD d n).length = n ∧ (westWalkD d n).IsPath ∧
    (∀ v, v ∈ (westWalkD d n).support ↔ v.1 = 1 ∧ d ≤ v.2 ∧ v.2 ≤ n + d) ∧
    walkMinX oneSidedSquareLadder oneSidedSquareXCoord (westWalkD d n) = (d : ℤ) ∧
    walkMaxX oneSidedSquareLadder oneSidedSquareXCoord (westWalkD d n) = (n + d : ℕ) := by
  induction n with
  | zero => refine ⟨rfl, Walk.IsPath.nil, fun ⟨_, _⟩ ↦ by simp; omega, by simp, by simp⟩
  | succ n ih =>
    rcases ih with ⟨hL, hP, hM, hMin, hMax⟩
    refine ⟨by simp [hL], (Walk.cons_isPath_iff _ _).mpr ⟨hP, fun h ↦ by
      have := (hM _).mp h; omega⟩, fun ⟨_, _⟩ ↦ ?_, ?_, ?_⟩
    · simp only [westWalkD_succ, Walk.support_cons, List.mem_cons, hM, Prod.mk.injEq]; omega
    all_goals simp only [westWalkD_succ, walkMinX_cons, walkMaxX_cons, hMin, hMax,
      oneSidedSquareXCoord_apply]; omega
lemma hookWalkD_length (d n : ℕ) : (hookWalkD d n).length = 2 * n + 1 := by
  simp [hookWalkD, (eastWalkD_props d n).1, (westWalkD_props d n).1]; omega
private lemma hookWalkD_width (d n : ℕ) : walkWidth L1S X1S (hookWalkD d n) = n := by
  simp only [walkWidth_eq, hookWalkD, walkMinX_append, walkMaxX_append, (eastWalkD_props d n).2.2.1,
    (eastWalkD_props d n).2.2.2, walkMinX_cons, walkMaxX_cons, (westWalkD_props d n).2.2.2.1,
    (westWalkD_props d n).2.2.2.2, oneSidedSquareXCoord_apply]; omega
lemma twistWalkD_length (d n : ℕ) : (twistWalkD d n).length = n + 2 := by
  simp [twistWalkD, (eastWalkD_props d n).1]
lemma twistWalkD_maxX (d n : ℕ) :
    walkMaxX oneSidedSquareLadder oneSidedSquareXCoord (twistWalkD d n) = (n + 1 + d : ℕ) := by
  simp only [twistWalkD, walkMaxX_append, (eastWalkD_props d n).2.2.2, walkMaxX_cons,
    walkMaxX_nil, oneSidedSquareXCoord_apply]; omega
private lemma twistWalkD_width (d n : ℕ) : walkWidth L1S X1S (twistWalkD d n) = n + 1 := by
  rw [walkWidth_eq, twistWalkD_maxX]; simp only [twistWalkD, walkMinX_append,
    (eastWalkD_props d n).2.2.1, walkMinX_cons, walkMinX_nil, oneSidedSquareXCoord_apply]; omega
@[simp] theorem oneSidedHookWalk_length (n : ℕ) : (oneSidedHookWalk n).length = 2 * n + 1 :=
  hookWalkD_length 0 n
@[simp] theorem oneSidedHookWalk_width (n : ℕ) :
    walkWidth oneSidedSquareLadder oneSidedSquareXCoord (oneSidedHookWalk n) = n :=
  hookWalkD_width 0 n
@[simp] theorem oneSidedTwistWalk_length (n : ℕ) : (oneSidedTwistWalk n).length = n + 2 :=
  twistWalkD_length 0 n
@[simp] theorem oneSidedTwistWalk_width (n : ℕ) :
    walkWidth oneSidedSquareLadder oneSidedSquareXCoord (oneSidedTwistWalk n) = n + 1 :=
  twistWalkD_width 0 n
@[simp] theorem underHookWalk_length (n : ℕ) : (underHookWalk n).length = 2 * n + 1 :=
  hookWalkD_length 1 n
@[simp] theorem underHookWalk_width (n : ℕ) :
    walkWidth oneSidedSquareLadder oneSidedSquareXCoord (underHookWalk n) = n :=
  hookWalkD_width 1 n
@[simp] theorem underTwistWalk_length (n : ℕ) : (underTwistWalk n).length = n + 2 :=
  twistWalkD_length 1 n
@[simp] theorem underTwistWalk_width (n : ℕ) :
    walkWidth oneSidedSquareLadder oneSidedSquareXCoord (underTwistWalk n) = n + 1 :=
  twistWalkD_width 1 n
@[simp] theorem twoSidedHookWalk_length (n : ℕ) : (twoSidedHookWalk n).length = 2 * n + 2 := by
  simp [twoSidedHookWalk]
lemma twoSidedHookWalk_minX (n : ℕ) :
    walkMinX twoSidedSquareLadder twoSidedSquareXCoord (twoSidedHookWalk n) = -1 := by
  rw [twoSidedHookWalk, walkMinX_append, (walkMinMax_copy L2S X2S _ _ _).1, (walkMinMax_embed _).1,
    oneSidedHookWalk_def, hookWalkD, walkMinX_append, (eastWalkD_props 0 n).2.2.1, walkMinX_cons,
    (westWalkD_props 0 n).2.2.2.1]; simp
@[simp] theorem twoSidedHookWalk_width (n : ℕ) :
    walkWidth twoSidedSquareLadder twoSidedSquareXCoord (twoSidedHookWalk n) = n + 1 := by
  rw [walkWidth_eq, twoSidedHookWalk_minX, twoSidedHookWalk, walkMaxX_append,
    (walkMinMax_copy L2S X2S _ _ _).2, (walkMinMax_embed _).2, oneSidedHookWalk_def, hookWalkD,
    walkMaxX_append, (eastWalkD_props 0 n).2.2.2, walkMaxX_cons, (westWalkD_props 0 n).2.2.2.2,
    walkMaxX_cons, walkMaxX_nil]; simp
@[simp] theorem twoSidedHookWalkWest_length (n : ℕ) : (twoSidedHookWalkWest n).length = 2 * n + 2 :=
  by simp [twoSidedHookWalkWest]
@[simp] theorem twoSidedHookWalkWest_width (n : ℕ) :
    walkWidth twoSidedSquareLadder twoSidedSquareXCoord (twoSidedHookWalkWest n) = n + 1 := by
  simpa [twoSidedHookWalkWest] using walkWidth_map_copy twoSidedFlipXIso.toHom X2S X2S (-1)
    (Or.inr rfl) (fun _ ↦ by simp) (twoSidedHookWalk n) (by simp) (by simp)
@[simp] theorem twoSidedTwistWalk_length (n : ℕ) : (twoSidedTwistWalk n).length = n + 3 := by
  simp [twoSidedTwistWalk]
lemma twoSidedTwistWalk_maxX (n : ℕ) :
    walkMaxX twoSidedSquareLadder twoSidedSquareXCoord (twoSidedTwistWalk n) = (n : ℤ) + 2 := by
  rw [twoSidedTwistWalk, (walkMinMax_copy L2S X2S _ _ _).2, (walkMinMax_embed _).2,
    oneSidedTwistWalk_def, twistWalkD_maxX]; push_cast; omega
@[simp] theorem twoSidedTwistWalk_width (n : ℕ) :
    walkWidth twoSidedSquareLadder twoSidedSquareXCoord (twoSidedTwistWalk n) = n + 2 := by
  simpa [twoSidedTwistWalk] using walkWidth_map_copy oneSidedEmbedHom X1S X2S 1 (Or.inl rfl)
    (fun _ ↦ by simp) (oneSidedTwistWalk (n + 1)) (by simp) (by simp; omega)
@[simp] theorem twoSidedTwistWalkWest_length (n : ℕ) : (twoSidedTwistWalkWest n).length = n + 3 :=
  by simp [twoSidedTwistWalkWest]
@[simp] theorem twoSidedTwistWalkWest_width (n : ℕ) :
    walkWidth twoSidedSquareLadder twoSidedSquareXCoord (twoSidedTwistWalkWest n) = n + 2 := by
  simpa [twoSidedTwistWalkWest] using walkWidth_map_copy twoSidedFlipXIso.toHom X2S X2S (-1)
    (Or.inr rfl) (fun _ ↦ by simp) (twoSidedTwistWalk n) (by simp) (by simp)
private lemma mem_hookWalkD_support {d n : ℕ} {v : Fin 2 × ℕ} :
    v ∈ (hookWalkD d n).support ↔ d ≤ v.2 ∧ v.2 ≤ n + d := by
  rcases v with ⟨r, k⟩; rw [hookWalkD, Walk.support_append, (eastWalkD_props d n).2.1,
    Walk.support_cons, List.tail_cons, List.mem_append, (westWalkD_props d n).2.2.1]
  rcases fin2_cases r with rfl | rfl
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq, true_and, zero_ne_one, false_and,
      or_false]; exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨k - d, by omega, by omega⟩⟩
  · simp
private lemma hookWalkD_isPath (d n : ℕ) : (hookWalkD d n).IsPath := by
  rw [Walk.isPath_def, hookWalkD, Walk.support_append, (eastWalkD_props d n).2.1, Walk.support_cons,
    List.tail_cons, List.nodup_append]
  refine ⟨List.nodup_range.map fun _ _ h ↦ by have := (Prod.mk.inj h).2; omega,
    (Walk.isPath_def _).mp (westWalkD_props d n).2.1, fun x hx y hy hxy ↦ ?_⟩
  rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
  have hy1 := (((westWalkD_props d n).2.2.1 y).mp hy).1; subst hxy; simp at hy1
private lemma twistWalkD_isPath (d n : ℕ) : (twistWalkD d n).IsPath := by
  rw [Walk.isPath_def, twistWalkD, Walk.support_append, (eastWalkD_props d n).2.1,
    Walk.support_cons, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_append]
  refine ⟨List.nodup_range.map fun _ _ h ↦ by have := (Prod.mk.inj h).2; omega, by simp,
    fun x hx y hy hxy ↦ ?_⟩
  rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rcases List.mem_cons.mp hy with rfl | _ <;> simp_all
theorem oneSidedHookWalk_isPath (n : ℕ) : (oneSidedHookWalk n).IsPath := hookWalkD_isPath 0 n
theorem oneSidedTwistWalk_isPath (n : ℕ) : (oneSidedTwistWalk n).IsPath := twistWalkD_isPath 0 n
theorem underHookWalk_isPath (n : ℕ) : (underHookWalk n).IsPath := hookWalkD_isPath 1 n
theorem underTwistWalk_isPath (n : ℕ) : (underTwistWalk n).IsPath := twistWalkD_isPath 1 n
/-- Every one-sided hook walk `H*_n` (`n ≥ 1`) is trapped at `(1, 0)` on `L*_∞`. -/
theorem oneSidedHookWalk_isTrapped {n : ℕ} (hn : 1 ≤ n) :
    IsTrapped oneSidedSquareLadder ∅ (oneSidedHookWalk n) := by
  rw [isTrapped_iff, oneSidedHookWalk_def]; refine ⟨hookWalkD_isPath 0 n,
    fun _ _ ↦ Finset.notMem_empty _, fun ⟨r, m⟩ hw ↦ Or.inr ?_⟩
  rw [oneSidedSquareLadder_adj] at hw; rw [mem_hookWalkD_support]
  rcases fin2_cases r with rfl | rfl <;> (simp at hw; omega)
/-- Every left-walled hook walk `\underline{H}*_n` (`n ≥ 1`) is trapped at `(1, 1)`. -/
theorem underHookWalk_isTrapped {n : ℕ} (hn : 1 ≤ n) :
    IsTrapped oneSidedSquareLadder biasedWall (underHookWalk n) := by
  rw [isTrapped_iff, underHookWalk_def]; refine ⟨hookWalkD_isPath 1 n,
    fun z hz ↦ by have := (mem_hookWalkD_support.mp hz).1; simp; omega, fun ⟨r, m⟩ hw ↦ ?_⟩
  rw [oneSidedSquareLadder_adj] at hw; by_cases hm0 : m = 0; · exact Or.inl (by simp [hm0])
  · refine Or.inr (mem_hookWalkD_support.mpr ?_); rcases fin2_cases r with rfl | rfl <;>
      (simp at hw; omega)
theorem twoSidedHookWalk_isPath (n : ℕ) : (twoSidedHookWalk n).IsPath := by
  rw [Walk.isPath_def, twoSidedHookWalk, Walk.support_append, Walk.support_copy, Walk.support_cons,
    Walk.support_nil, List.tail_cons, List.nodup_append]
  refine ⟨(Walk.isPath_def _).mp ((Walk.isPath_map_iff_of_injective oneSidedEmbedHom_injective).mpr
    (oneSidedHookWalk_isPath n)), by simp, fun x hx y hy hxy ↦ ?_⟩
  rw [Walk.support_map] at hx; rcases List.mem_map.mp hx with ⟨⟨_, _⟩, _, rfl⟩
  simp only [List.mem_singleton] at hy; subst hy; simp [Prod.mk.injEq] at hxy
theorem twoSidedHookWalkWest_isPath (n : ℕ) : (twoSidedHookWalkWest n).IsPath := by
  rw [twoSidedHookWalkWest, Walk.isPath_copy,
    Walk.isPath_map_iff_of_injective twoSidedFlipXIso.injective]; exact twoSidedHookWalk_isPath n
theorem twoSidedTwistWalk_isPath (n : ℕ) : (twoSidedTwistWalk n).IsPath := by
  rw [twoSidedTwistWalk, Walk.isPath_copy,
    Walk.isPath_map_iff_of_injective oneSidedEmbedHom_injective]; exact oneSidedTwistWalk_isPath _
theorem twoSidedTwistWalkWest_isPath (n : ℕ) : (twoSidedTwistWalkWest n).IsPath := by
  rw [twoSidedTwistWalkWest, Walk.isPath_copy,
    Walk.isPath_map_iff_of_injective twoSidedFlipXIso.injective]; exact twoSidedTwistWalk_isPath n

/-! ### 3. Precursor `walkProb` Evaluations and Probability Sequences -/

/-- Barrier `{(r, k) | k < d} ∪ {(0, k) | k < n + d}` on `oneSidedSquareLadder` (`d = 0` or `1`). -/
def squareBottomPrefix (d n : ℕ) : Finset (Fin 2 × ℕ) :=
  (Finset.range d).biUnion (fun k ↦ {(0, k), (1, k)}) ∪ (Finset.range (n + d)).image (0, ·)
@[simp] lemma mem_squareBottomPrefix {d n : ℕ} {v : Fin 2 × ℕ} :
    v ∈ squareBottomPrefix d n ↔ v.2 < d ∨ (v.1 = 0 ∧ v.2 < n + d) := by
  rcases v with ⟨r, m⟩; rcases fin2_cases r with rfl | rfl <;> simp [squareBottomPrefix]
@[simp] lemma squareBottomPrefix_zero_zero : squareBottomPrefix 0 0 = ∅ := by ext v; simp
@[simp] lemma squareBottomPrefix_one_zero : squareBottomPrefix 1 0 = biasedWall := by
  ext ⟨_, _⟩; simp [mem_squareBottomPrefix, mem_biasedWall_iff]
lemma squareBottomPrefix_succ (d n : ℕ) :
    squareBottomPrefix d (n + 1) = insert (0, n + d) (squareBottomPrefix d n) := by
  ext ⟨r, m⟩; rcases fin2_cases r with rfl | rfl <;> simp; omega
lemma eastWalkD_dropLast_toFinset (d n : ℕ) : squareBottomPrefix d 0 ∪
    (eastWalkD d n).support.dropLast.toFinset = squareBottomPrefix d n := by
  ext ⟨r, m⟩; rw [Finset.mem_union, mem_squareBottomPrefix, mem_squareBottomPrefix,
    List.mem_toFinset, (eastWalkD_props d n).2.1, List.range_succ, List.map_append,
    List.map_singleton, List.dropLast_concat, List.mem_map]; simp only [zero_add, List.mem_range,
    Prod.mk.injEq]; exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (h'.elim id And.right))
      (fun ⟨_, _, h1, h2⟩ ↦ Or.inr ⟨h1.symm, by omega⟩), fun h ↦ h.elim (Or.inl ∘ Or.inl)
      fun ⟨h1, hm⟩ ↦ if hmd : m < d then Or.inl (Or.inl hmd) else Or.inr ⟨m - d, by omega,
        h1.symm, by omega⟩⟩
lemma avail_square_bottom (d n : ℕ) : availableNeighbors oneSidedSquareLadder
    (squareBottomPrefix d n) (0, n + d) = {(1, n + d), (0, n + 1 + d)} := by
  ext ⟨r, j⟩; rcases fin2_cases r with rfl | rfl <;> (simp [mem_availableNeighbors]; omega)
lemma avail_square_top_zero (d : ℕ) : availableNeighbors oneSidedSquareLadder
    (squareBottomPrefix d 1) (1, 0 + d) = {(1, 0 + 1 + d)} := by
  ext ⟨r, j⟩; rcases fin2_cases r with rfl | rfl <;> (simp [mem_availableNeighbors]; omega)
lemma avail_square_top_succ (d k : ℕ) : availableNeighbors oneSidedSquareLadder
    (squareBottomPrefix d (k + 2)) (1, k + 1 + d) = {(1, k + d), (1, k + 2 + d)} := by
  ext ⟨r, j⟩; rcases fin2_cases r with rfl | rfl <;> (simp [mem_availableNeighbors]; omega)
private lemma energy_prefix (C : ℝ) (u : Fin 2 × ℕ) (d m : ℕ) (s : Finset (Fin 2 × ℕ))
    (h : ∀ r : Fin 2, ∀ j, (L1S.Adj u (r, j) ∧ (j < d ∨ r = 0 ∧ j < m + d)) ↔ (r, j) ∈ s := by
      intro r j; rcases fin2_cases r with rfl | rfl <;> (simp; omega)) :
    neighborEnergy L1S C (squareBottomPrefix d m) u = C ^ s.card := by
  rw [neighborEnergy_def]; congr 1
  rw [show L1S.neighborFinset u ∩ squareBottomPrefix d m = s by
    ext ⟨r, j⟩; simpa only [Finset.mem_inter, mem_neighborFinset, mem_squareBottomPrefix] using
      h r j]
private lemma stepProb_square_bottom (C : ℝ) (d n : ℕ) :
    stepProb L1S C (squareBottomPrefix d n) (0, n + d) (1, n + d) =
      (if n = 0 ∧ 1 ≤ d then C / (1 + C) else 1 / 2) ∧
    stepProb L1S C (squareBottomPrefix d n) (0, n + d) (0, n + 1 + d) =
      (if n = 0 ∧ 1 ≤ d then 1 / (1 + C) else 1 / 2) := by
  have hp := stepProb_pair L1S C (squareBottomPrefix d n) (0, n + d) (1, n + d) (0, n + 1 + d)
    (by simp) (avail_square_bottom d n)
  rw [energy_prefix C (0, n + 1 + d) d n ∅] at hp; by_cases hnd : n = 0 ∧ 1 ≤ d
  · rw [energy_prefix C (1, n + d) d n {(1, d - 1)}] at hp; simpa [hnd, add_comm C 1] using hp
  · rw [energy_prefix C (1, n + d) d n ∅] at hp
    simp only [Finset.card_empty, pow_zero, ite_eq_right_iff.mpr fun h ↦ (hnd h).elim] at hp ⊢
    exact ⟨by linarith, by linarith⟩
private lemma stepProb_square_top_pair (C : ℝ) (d k : ℕ) :
    stepProb L1S C (squareBottomPrefix d (k + 2)) (1, k + 1 + d) (1, k + d) =
      (if k = 0 ∧ 1 ≤ d then C ^ 2 / (1 + C ^ 2) else C / (1 + C)) ∧
    stepProb L1S C (squareBottomPrefix d (k + 2)) (1, k + 1 + d) (1, k + 2 + d) =
      (if k = 0 ∧ 1 ≤ d then 1 / (1 + C ^ 2) else 1 / (1 + C)) := by
  have hp := stepProb_pair L1S C (squareBottomPrefix d (k + 2)) (1, k + 1 + d) (1, k + d)
    (1, k + 2 + d) (by simp) (avail_square_top_succ d k)
  rw [energy_prefix C (1, k + 2 + d) d (k + 2) ∅] at hp; by_cases hkd : k = 0 ∧ 1 ≤ d
  · rw [energy_prefix C (1, k + d) d (k + 2) {(0, d), (1, d - 1)}, Finset.card_pair (by simp),
      Finset.card_empty, pow_zero] at hp; simpa [hkd, add_comm (C ^ 2) 1] using hp
  · rw [energy_prefix C (1, k + d) d (k + 2) {(0, k + d)}] at hp
    simpa [hkd, add_comm C 1] using hp
private lemma westWalkD_walkProb {C : ℝ} (hC : 0 < C) {d n k : ℕ} (hk : k < n)
    (B : Finset (Fin 2 × ℕ)) (hB : ∀ v, v ∈ B ↔ v.2 < d ∨ (v.1 = 0 ∧ v.2 ≤ n + d) ∨
      (v.1 = 1 ∧ k + d < v.2 ∧ v.2 ≤ n + d)) : walkProb L1S C B (westWalkD d k) = 1 := by
  induction k generalizing B with | zero => simp | succ m ih =>
    have hAv : availableNeighbors L1S B (1, m + 1 + d) = {(1, m + d)} := by
      ext ⟨r, j⟩; rcases fin2_cases r with rfl | rfl <;> (simp [mem_availableNeighbors, hB]; omega)
    rw [westWalkD_succ, walkProb_cons, stepProb_singleton _ hC _ _ _ hAv, one_mul]
    refine ih (by omega) _ fun ⟨r, j⟩ ↦ ?_; rcases fin2_cases r with rfl | rfl <;>
      simp [Finset.mem_insert, hB]; omega
private lemma eastWalkD_walkProb (C : ℝ) (d n : ℕ) :
    walkProb L1S C (squareBottomPrefix d 0) (eastWalkD d n) =
      if n = 0 then 1 else (if 1 ≤ d then 1 / (1 + C) else 1 / 2) * (1 / 2 : ℝ) ^ (n - 1) := by
  induction n with | zero => simp | succ m ih =>
    rw [eastWalkD_succ, walkProb_append, eastWalkD_dropLast_toFinset, walkProb_cons, walkProb_nil,
      mul_one, ih, (stepProb_square_bottom C d m).2]
    cases m with | zero => by_cases hd : 1 ≤ d <;> simp [hd] | succ _ =>
      by_cases hd : 1 ≤ d <;> (simp [hd]; ring)
private lemma hookWalkD_walkProb {C : ℝ} (hC : 0 < C) (d k : ℕ) :
    walkProb L1S C (squareBottomPrefix d 0) (hookWalkD d (k + 1)) =
      (if 1 ≤ d then 1 / (1 + C) else 1 / 2) * (1 / 2 : ℝ) ^ k * (1 / 2) *
        (if k = 0 ∧ 1 ≤ d then C ^ 2 / (1 + C ^ 2) else C / (1 + C)) := by
  have hw := westWalkD_walkProb hC (d := d) (Nat.lt_succ_self k)
    (insert (1, k + 1 + d) (squareBottomPrefix d (k + 2))) fun ⟨r, j⟩ ↦ by
      rcases fin2_cases r with rfl | rfl <;> (simp [mem_squareBottomPrefix]; omega)
  rw [hookWalkD, walkProb_append, eastWalkD_walkProb C d (k + 1), eastWalkD_dropLast_toFinset,
    walkProb_cons, ← squareBottomPrefix_succ d (k + 1), (stepProb_square_bottom C d (k + 1)).1,
    westWalkD_succ, walkProb_cons, (stepProb_square_top_pair C d k).1, hw, mul_one]
  simp only [Nat.succ_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel]; ring
private lemma twistWalkD_walkProb {C : ℝ} (hC : 0 < C) (d n : ℕ) :
    walkProb L1S C (squareBottomPrefix d 0) (twistWalkD d n) =
      if n = 0 then (if 1 ≤ d then C / (1 + C) else 1 / 2)
      else (if 1 ≤ d then 1 / (1 + C) else 1 / 2) * (1 / 2 : ℝ) ^ (n - 1) * (1 / 2) *
        (if n - 1 = 0 ∧ 1 ≤ d then 1 / (1 + C ^ 2) else 1 / (1 + C)) := by
  rw [twistWalkD, walkProb_append, eastWalkD_walkProb C d n, eastWalkD_dropLast_toFinset,
    walkProb_cons, walkProb_cons, walkProb_nil, mul_one, ← squareBottomPrefix_succ d n,
    (stepProb_square_bottom C d n).1]; cases n with
  | zero => rw [stepProb_singleton _ hC _ _ _ (avail_square_top_zero d)]; simp
  | succ k => rw [(stepProb_square_top_pair C d k).2]
              simp only [Nat.succ_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel]; ring
theorem oneSidedHookWalk_walkProb {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) :
    walkProb oneSidedSquareLadder C ∅ (oneSidedHookWalk n) =
      (C / (1 + C)) * (1 / 2 : ℝ) ^ (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [oneSidedHookWalk_def, ← squareBottomPrefix_zero_zero, hookWalkD_walkProb hC 0 k]
  simp only [show ¬(1 ≤ 0) by omega, and_false, ↓reduceIte]; ring
theorem oneSidedTwistWalk_walkProb {C : ℝ} (hC : 0 < C) (n : ℕ) :
    walkProb oneSidedSquareLadder C ∅ (oneSidedTwistWalk n) =
      if n = 0 then 1 / 2 else (1 / (1 + C)) * (1 / 2 : ℝ) ^ (n + 1) := by
  rw [oneSidedTwistWalk_def, ← squareBottomPrefix_zero_zero, twistWalkD_walkProb hC 0 n]
  cases n with | zero => simp | succ _ =>
    simp only [Nat.succ_ne_zero, show ¬(1 ≤ 0) by omega, and_false, ↓reduceIte,
      Nat.add_sub_cancel]; ring
theorem underHookWalk_walkProb {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 ≤ n) :
    walkProb oneSidedSquareLadder C biasedWall (underHookWalk n) =
      if n = 1 then C ^ 2 / (2 * (1 + C) * (1 + C ^ 2))
      else (C / (1 + C) ^ 2) * (1 / 2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [underHookWalk_def, ← squareBottomPrefix_one_zero, hookWalkD_walkProb hC 1 k]; cases k with
  | zero => simp; field_simp [show 1 + C ≠ 0 by linarith, show 1 + C ^ 2 ≠ 0 by positivity]
  | succ _ => simp only [Nat.succ_ne_zero, false_and, ↓reduceIte, le_rfl, Nat.add_eq_right]
              field_simp [show 1 + C ≠ 0 by linarith]; ring
theorem underTwistWalk_walkProb {C : ℝ} (hC : 0 < C) (n : ℕ) :
    walkProb oneSidedSquareLadder C biasedWall (underTwistWalk n) = if n = 0 then C / (1 + C)
      else if n = 1 then 1 / (2 * (1 + C) * (1 + C ^ 2))
      else (1 / (1 + C) ^ 2) * (1 / 2 : ℝ) ^ n := by
  rw [underTwistWalk_def, ← squareBottomPrefix_one_zero, twistWalkD_walkProb hC 1 n]; cases n with
  | zero => simp | succ k => cases k with
    | zero => simp; field_simp [show 1 + C ≠ 0 by linarith, show 1 + C ^ 2 ≠ 0 by positivity]
    | succ _ => simp only [Nat.succ_ne_zero, false_and, ↓reduceIte, le_rfl, Nat.add_eq_right,
        Nat.add_sub_cancel]; field_simp [show 1 + C ≠ 0 by linarith]; ring
lemma avail_twoSided_origin :
    availableNeighbors twoSidedSquareLadder ∅ (0, 0) = {(1, 0), (0, -1), (0, 1)} := by
  rw [availableNeighbors_def, Finset.sdiff_empty, twoSidedSquareLadder_neighborFinset]; simp
private lemma stepProb_twoSided_origin (C : ℝ) {w : Fin 2 × ℤ} (hw : w ∈ ({(1, 0), (0, -1),
    (0, 1)} : Finset (Fin 2 × ℤ))) : stepProb L2S C ∅ (0, 0) w = 1 / 3 := by
  have hs : ∑ x ∈ availableNeighbors L2S ∅ (0, 0), neighborEnergy L2S C ∅ x = 3 := by
    rw [avail_twoSided_origin, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [neighborEnergy_empty]; norm_num
  rw [stepProb_def, hs, avail_twoSided_origin]; simp [hw]
private lemma oneSidedEmbed_adj_iff (a b : Fin 2 × ℕ) :
    L2S.Adj (oneSidedEmbedHom a) (oneSidedEmbedHom b) ↔ L1S.Adj a b := by
  rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩; simp; omega
lemma avail_map_embed_of_pos (B : Finset (Fin 2 × ℕ)) {u : Fin 2 × ℕ} (hu : 1 ≤ u.2) :
    availableNeighbors twoSidedSquareLadder (B.map oneSidedEmbedEmb) (oneSidedEmbedHom u) =
      (availableNeighbors oneSidedSquareLadder B u).map oneSidedEmbedEmb := by
  ext ⟨s, z⟩; simp only [mem_availableNeighbors, Finset.mem_map, oneSidedEmbedEmb_apply]
  refine ⟨fun ⟨hAdj, hNot⟩ ↦ ?_, fun ⟨x, ⟨hAdj, hNot⟩, hEq⟩ ↦ ⟨hEq ▸ oneSidedEmbedHom.map_rel hAdj,
    fun ⟨y, hyB, hy⟩ ↦ hNot (oneSidedEmbedHom_injective (hy.trans hEq.symm) ▸ hyB)⟩⟩
  rcases u with ⟨_, _⟩; dsimp at hu
  simp only [oneSidedEmbedHom_apply, twoSidedSquareLadder_adj] at hAdj
  have hEq : (s, z) = oneSidedEmbedHom (s, z.toNat) :=
    Prod.ext rfl (Int.toNat_of_nonneg (by omega)).symm
  exact ⟨(s, z.toNat), ⟨(oneSidedEmbed_adj_iff _ _).mp (hEq ▸ twoSidedSquareLadder_adj.mpr hAdj),
    fun hB ↦ hNot ⟨(s, z.toNat), hB, hEq.symm⟩⟩, hEq.symm⟩
private lemma walkProb_map_embed_of_dropLast (C : ℝ) (B : Finset (Fin 2 × ℕ)) {u v : Fin 2 × ℕ}
    (q : L1S.Walk u v) (hq : ∀ x ∈ q.support.dropLast, 1 ≤ x.2) :
    walkProb L2S C (B.map oneSidedEmbedEmb) (q.map oneSidedEmbedHom) = walkProb L1S C B q := by
  induction q generalizing B with | nil => simp | @cons a b _ _ r ih =>
    rw [support_cons_dropLast] at hq
    have hE : ∀ w, neighborEnergy L2S C (B.map oneSidedEmbedEmb) (oneSidedEmbedHom w) =
        neighborEnergy L1S C B w := fun w ↦ by
      rw [neighborEnergy_def, neighborEnergy_def, ← Finset.card_map oneSidedEmbedEmb]; congr 2
      ext y; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_map,
        oneSidedEmbedEmb_apply]
      exact ⟨fun ⟨h, x, hx, e⟩ ↦ ⟨x, ⟨(oneSidedEmbed_adj_iff w x).mp (e ▸ h), hx⟩, e⟩,
        fun ⟨x, ⟨h, hx⟩, e⟩ ↦ ⟨e ▸ (oneSidedEmbed_adj_iff w x).mpr h, x, hx, e⟩⟩
    have hstep : stepProb L2S C (B.map oneSidedEmbedEmb) (oneSidedEmbedHom a)
        (oneSidedEmbedHom b) = stepProb L1S C B a b := by
      rw [stepProb_def, stepProb_def, avail_map_embed_of_pos B (hq a List.mem_cons_self),
        ← oneSidedEmbedEmb_apply b]; simp only [Finset.mem_map' oneSidedEmbedEmb, Finset.sum_map]
      simp only [oneSidedEmbedEmb_apply, hE]
    rw [Walk.map_cons, walkProb_cons, walkProb_cons, hstep,
      show insert (oneSidedEmbedHom a) (B.map oneSidedEmbedEmb) =
        (insert a B).map oneSidedEmbedEmb by ext y; simp [oneSidedEmbedEmb],
      ih (insert a B) fun x hx ↦ hq x (List.mem_cons_of_mem a hx)]
lemma map_embed_eastWalk_dropLast (n : ℕ) :
    ((eastWalkD 0 n).map oneSidedEmbedHom).support.dropLast.toFinset =
      (squareBottomPrefix 0 n).map oneSidedEmbedEmb := by
  have h0 : (eastWalkD 0 n).support.dropLast.toFinset = squareBottomPrefix 0 n := by
    simpa using eastWalkD_dropLast_toFinset 0 n
  ext y; rw [Walk.support_map, ← List.map_dropLast, List.mem_toFinset, List.mem_map,
    Finset.mem_map]; simp only [← List.mem_toFinset, h0, oneSidedEmbedEmb_apply]
private lemma walkProb_twoSided_append_east (C : ℝ) (k : ℕ) {v : Fin 2 × ℕ}
    (tail : L1S.Walk (0, k + 1 + 0) v) (hPos : ∀ x ∈ tail.support.dropLast, 1 ≤ x.2) :
    walkProb L2S C ∅ (((eastWalkD 0 (k + 1)).append tail).map oneSidedEmbedHom) =
      (2 / 3 : ℝ) * walkProb L1S C ∅ ((eastWalkD 0 (k + 1)).append tail) := by
  have hE : ∀ m, walkProb L2S C ∅ ((eastWalkD 0 (m + 1)).map oneSidedEmbedHom) =
      (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp [stepProb_twoSided_origin C (w := (0, 1)) (by simp)]
    | succ r ih =>
      have hb := (stepProb_square_bottom C 0 (r + 1)).2; simp only [Nat.add_zero] at hb
      rw [eastWalkD_succ 0 (r + 1), Walk.map_append, walkProb_append, ih, Finset.empty_union,
        map_embed_eastWalk_dropLast (r + 1), walkProb_map_embed_of_dropLast C _ _ (by simp),
        walkProb_cons, walkProb_nil, mul_one, hb]; simp [pow_succ]; ring
  have he := eastWalkD_walkProb C 0 (k + 1); rw [squareBottomPrefix_zero_zero] at he
  rw [Walk.map_append, walkProb_append, walkProb_append, hE k, he, Finset.empty_union,
    Finset.empty_union, map_embed_eastWalk_dropLast (k + 1),
    walkProb_map_embed_of_dropLast C _ tail hPos,
    show (eastWalkD 0 (k + 1)).support.dropLast.toFinset = squareBottomPrefix 0 (k + 1) by
      simpa using eastWalkD_dropLast_toFinset 0 (k + 1)]
  simp only [Nat.succ_ne_zero, show ¬(1 ≤ 0) by omega, ↓reduceIte, Nat.add_sub_cancel]; ring
lemma mem_dropLast_of_isPath {V : Type*} {G : SimpleGraph V} {u v x : V}
    {p : G.Walk u v} (hp : p.IsPath) : x ∈ p.support.dropLast ↔ x ∈ p.support ∧ x ≠ v := by
  have hl := (List.dropLast_append_getLast (Walk.support_ne_nil p)).symm
  rw [Walk.getLast_support] at hl; have hnd := List.nodup_append.mp (hl ▸ (Walk.isPath_def _).mp hp)
  exact ⟨fun h ↦ ⟨List.mem_of_mem_dropLast h, fun he ↦ hnd.2.2 x h v (List.mem_singleton_self v)
    he⟩, fun ⟨h, hne⟩ ↦ (List.mem_append.mp (hl ▸ h)).resolve_right (mt List.mem_singleton.mp hne)⟩
lemma avail_twoSided_origin_top :
    availableNeighbors twoSidedSquareLadder {(0, 0)} (1, 0) = {(1, -1), (1, 1)} := by
  ext ⟨r, _⟩; rcases fin2_cases r with rfl | rfl <;>
    simp [mem_availableNeighbors, ← mem_neighborFinset, twoSidedSquareLadder_neighborFinset]
lemma avail_twoSided_hook_end (k : ℕ) : availableNeighbors twoSidedSquareLadder
    (((oneSidedHookWalk (k + 1)).map oneSidedEmbedHom).support.dropLast.toFinset) (1, 0) =
      {(1, -1)} := by
  ext ⟨r, z⟩; rw [oneSidedHookWalk_def, mem_availableNeighbors, ← mem_neighborFinset,
    twoSidedSquareLadder_neighborFinset, List.mem_toFinset, Walk.support_map, ← List.map_dropLast,
    List.mem_map]; simp only [mem_dropLast_of_isPath (hookWalkD_isPath 0 (k + 1)),
    mem_hookWalkD_support, oneSidedEmbedHom_apply, flipRow_one, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]; rcases fin2_cases r with rfl | rfl
  · simp only [zero_ne_one, false_and, or_false, true_and]
    exact ⟨fun ⟨hz, hn⟩ ↦ (hn ⟨(0, 0), ⟨⟨by omega, by omega⟩, by simp⟩, rfl, hz.symm⟩).elim,
      fun h ↦ nomatch h⟩
  · simp only [one_ne_zero, false_and, false_or, true_and]
    exact ⟨fun ⟨h, hn⟩ ↦ h.elim (by omega) fun h1 ↦
        (hn ⟨(1, 1), ⟨⟨by omega, by omega⟩, by simp⟩, rfl, h1.symm⟩).elim,
      fun _ ↦ ⟨Or.inl (by omega), fun ⟨⟨_, _⟩, _, _, h2⟩ ↦ by dsimp at h2; omega⟩⟩
theorem twoSidedHookWalk_walkProb {C : ℝ} (hC : 0 < C) (n : ℕ) :
    walkProb twoSidedSquareLadder C ∅ (twoSidedHookWalk n) =
      if n = 0 then 1 / 6 else (C / (3 * (1 + C))) * (1 / 2 : ℝ) ^ n := by
  cases n with
  | zero =>
    have hp := stepProb_pair L2S C {(0, 0)} (1, 0) (1, -1) (1, 1) (by simp)
      avail_twoSided_origin_top
    have hE : ∀ z : ℤ, z ≠ 0 → L2S.neighborFinset (1, z) ∩ {(0, 0)} = ∅ := fun z hz ↦ by
      ext ⟨r, _⟩; rcases fin2_cases r with rfl | rfl <;>
        simp [mem_neighborFinset, twoSidedSquareLadder_adj, hz]
    simp only [neighborEnergy_def, hE (-1) (by omega), hE 1 (by omega), Finset.card_empty,
      pow_zero] at hp
    rw [show twoSidedHookWalk 0 = .cons (twoSidedAdj_01 0) (.cons (twoSidedAdj_0_neg1 1) .nil) from
      rfl, walkProb_cons, walkProb_cons, walkProb_nil, mul_one, stepProb_twoSided_origin C (w :=
      (1, 0)) (by simp), show insert ((0 : Fin 2), (0 : ℤ)) ∅ = {((0 : Fin 2), (0 : ℤ))} from rfl]
    simp only [↓reduceIte]; linarith [hp.1]
  | succ k =>
    have hPos : ∀ x ∈ (Walk.cons (oneSidedAdj_01 (k + 1 + 0))
        (westWalkD 0 (k + 1))).support.dropLast, 1 ≤ x.2 := fun x hx ↦ by
      rw [support_cons_dropLast] at hx
      exact (List.mem_cons.mp hx).elim (fun h ↦ by subst h; simp) fun h ↦ by
        obtain ⟨hx1, _⟩ := ((westWalkD_props 0 (k + 1)).2.2.1 x).mp (List.mem_of_mem_dropLast h)
        by_contra! h0; exact ((mem_dropLast_of_isPath (westWalkD_props 0
          (k + 1)).2.1).mp h).2 (Prod.ext hx1 (by omega))
    have h1 := oneSidedHookWalk_walkProb hC (by omega : 1 ≤ k + 1)
    rw [twoSidedHookWalk, walkProb_append, walkProb_copy, Finset.empty_union, Walk.support_copy,
      walkProb_cons, walkProb_nil, mul_one, stepProb_singleton _ hC _ _ _ (avail_twoSided_hook_end
      k), mul_one, oneSidedHookWalk_def, hookWalkD, walkProb_twoSided_append_east C k _ hPos]
    rw [oneSidedHookWalk_def, hookWalkD] at h1; rw [h1]
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ]; field_simp [show 1 + C ≠ 0 by linarith]
lemma twoSidedHookWalkWest_walkProb (C : ℝ) (n : ℕ) :
    walkProb twoSidedSquareLadder C ∅ (twoSidedHookWalkWest n) =
      walkProb twoSidedSquareLadder C ∅ (twoSidedHookWalk n) := by
  rw [twoSidedHookWalkWest, walkProb_copy]
  simpa using walkProb_map_iso L2S twoSidedFlipXIso C ∅ (twoSidedHookWalk n)
theorem twoSidedTwistWalk_walkProb {C : ℝ} (hC : 0 < C) (n : ℕ) :
    walkProb twoSidedSquareLadder C ∅ (twoSidedTwistWalk n) =
      (1 / (3 * (1 + C))) * (1 / 2 : ℝ) ^ (n + 1) := by
  have h1 := oneSidedTwistWalk_walkProb hC (n + 1)
  rw [twoSidedTwistWalk, walkProb_copy, oneSidedTwistWalk_def, twistWalkD,
    walkProb_twoSided_append_east C n _ (fun x hx ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.dropLast, List.mem_cons,
        List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega)]
  rw [oneSidedTwistWalk_def, twistWalkD] at h1; rw [h1]
  simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ]; field_simp [show 1 + C ≠ 0 by linarith]
lemma twoSidedTwistWalkWest_walkProb (C : ℝ) (n : ℕ) :
    walkProb twoSidedSquareLadder C ∅ (twoSidedTwistWalkWest n) =
      walkProb twoSidedSquareLadder C ∅ (twoSidedTwistWalk n) := by
  rw [twoSidedTwistWalkWest, walkProb_copy]
  simpa using walkProb_map_iso L2S twoSidedFlipXIso C ∅ (twoSidedTwistWalk n)
/-- Hook-path precursor probability `h*_{ℓ, w}` on `L*_∞` with bias `C`. -/
noncomputable def biasedOneSidedHookProb (C : ℝ) (ℓ w : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 ℓ,
  if (oneSidedHookWalk n).length = ℓ ∧ walkWidth L1S X1S (oneSidedHookWalk n) = w then
    walkProb L1S C ∅ (oneSidedHookWalk n) else 0
theorem biasedOneSidedHookProb_def (C : ℝ) (ℓ w : ℕ) : biasedOneSidedHookProb C ℓ w =
    ∑ n ∈ Finset.Icc 1 ℓ, if (oneSidedHookWalk n).length = ℓ ∧
      walkWidth oneSidedSquareLadder oneSidedSquareXCoord (oneSidedHookWalk n) = w then
      walkProb oneSidedSquareLadder C ∅ (oneSidedHookWalk n) else 0 := by rfl
/-- Twist-path precursor probability `t*_{ℓ, w}` on `L*_∞` with bias `C`. -/
noncomputable def biasedOneSidedTwistProb (C : ℝ) (ℓ w : ℕ) : ℝ := ∑ n ∈ Finset.range (ℓ + 1),
  if (oneSidedTwistWalk n).length = ℓ ∧ walkWidth L1S X1S (oneSidedTwistWalk n) = w then
    walkProb L1S C ∅ (oneSidedTwistWalk n) else 0
theorem biasedOneSidedTwistProb_def (C : ℝ) (ℓ w : ℕ) : biasedOneSidedTwistProb C ℓ w =
    ∑ n ∈ Finset.range (ℓ + 1), if (oneSidedTwistWalk n).length = ℓ ∧
      walkWidth oneSidedSquareLadder oneSidedSquareXCoord (oneSidedTwistWalk n) = w then
      walkProb oneSidedSquareLadder C ∅ (oneSidedTwistWalk n) else 0 := by rfl
/-- Hook-path precursor probability `\underline{h}*_{ℓ, w}` on `\underline{L}*_∞` with bias `C`. -/
noncomputable def biasedUnderHookProb (C : ℝ) (ℓ w : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 ℓ,
  if (underHookWalk n).length = ℓ ∧ walkWidth L1S X1S (underHookWalk n) = w then
    walkProb L1S C biasedWall (underHookWalk n) else 0
theorem biasedUnderHookProb_def (C : ℝ) (ℓ w : ℕ) : biasedUnderHookProb C ℓ w =
    ∑ n ∈ Finset.Icc 1 ℓ, if (underHookWalk n).length = ℓ ∧
      walkWidth oneSidedSquareLadder oneSidedSquareXCoord (underHookWalk n) = w then
      walkProb oneSidedSquareLadder C biasedWall (underHookWalk n) else 0 := by rfl
/-- Twist-path precursor probability `\underline{t}*_{ℓ, w}` on `\underline{L}*_∞` with bias `C`. -/
noncomputable def biasedUnderTwistProb (C : ℝ) (ℓ w : ℕ) : ℝ := ∑ n ∈ Finset.range (ℓ + 1),
  if (underTwistWalk n).length = ℓ ∧ walkWidth L1S X1S (underTwistWalk n) = w then
    walkProb L1S C biasedWall (underTwistWalk n) else 0
theorem biasedUnderTwistProb_def (C : ℝ) (ℓ w : ℕ) : biasedUnderTwistProb C ℓ w =
    ∑ n ∈ Finset.range (ℓ + 1), if (underTwistWalk n).length = ℓ ∧
      walkWidth oneSidedSquareLadder oneSidedSquareXCoord (underTwistWalk n) = w then
      walkProb oneSidedSquareLadder C biasedWall (underTwistWalk n) else 0 := by rfl
/-- Hook-path precursor probability `h_{ℓ, w}` on `L_∞` with bias `C`. -/
noncomputable def biasedDoubleHookProb (C : ℝ) (ℓ w : ℕ) : ℝ := ∑ n ∈ Finset.range (ℓ + 1),
  ((if (twoSidedHookWalk n).length = ℓ ∧ walkWidth L2S X2S (twoSidedHookWalk n) = w then
      walkProb L2S C ∅ (twoSidedHookWalk n) else 0) +
    if (twoSidedHookWalkWest n).length = ℓ ∧ walkWidth L2S X2S (twoSidedHookWalkWest n) = w then
      walkProb L2S C ∅ (twoSidedHookWalkWest n) else 0)
theorem biasedDoubleHookProb_def (C : ℝ) (ℓ w : ℕ) : biasedDoubleHookProb C ℓ w =
    ∑ n ∈ Finset.range (ℓ + 1),
      ((if (twoSidedHookWalk n).length = ℓ ∧
          walkWidth twoSidedSquareLadder twoSidedSquareXCoord (twoSidedHookWalk n) = w then
          walkProb twoSidedSquareLadder C ∅ (twoSidedHookWalk n) else 0) +
        if (twoSidedHookWalkWest n).length = ℓ ∧
          walkWidth twoSidedSquareLadder twoSidedSquareXCoord (twoSidedHookWalkWest n) = w
        then walkProb twoSidedSquareLadder C ∅ (twoSidedHookWalkWest n) else 0) := by rfl
/-- Twist-path precursor probability `t_{ℓ, w}` on `L_∞` with bias `C`. -/
noncomputable def biasedDoubleTwistProb (C : ℝ) (ℓ w : ℕ) : ℝ := ∑ n ∈ Finset.range (ℓ + 1),
  ((if (twoSidedTwistWalk n).length = ℓ ∧ walkWidth L2S X2S (twoSidedTwistWalk n) = w then
      walkProb L2S C ∅ (twoSidedTwistWalk n) else 0) +
    if (twoSidedTwistWalkWest n).length = ℓ ∧ walkWidth L2S X2S (twoSidedTwistWalkWest n) = w then
      walkProb L2S C ∅ (twoSidedTwistWalkWest n) else 0)
theorem biasedDoubleTwistProb_def (C : ℝ) (ℓ w : ℕ) : biasedDoubleTwistProb C ℓ w =
    ∑ n ∈ Finset.range (ℓ + 1),
      ((if (twoSidedTwistWalk n).length = ℓ ∧
          walkWidth twoSidedSquareLadder twoSidedSquareXCoord (twoSidedTwistWalk n) = w then
          walkProb twoSidedSquareLadder C ∅ (twoSidedTwistWalk n) else 0) +
        if (twoSidedTwistWalkWest n).length = ℓ ∧
          walkWidth twoSidedSquareLadder twoSidedSquareXCoord (twoSidedTwistWalkWest n) = w
        then walkProb twoSidedSquareLadder C ∅ (twoSidedTwistWalkWest n) else 0) := by rfl
/-- Unbiased (`C = 1`) one-sided hook precursor probability on `L*_∞`. -/
noncomputable def oneSidedHookProb (ℓ w : ℕ) : ℝ := biasedOneSidedHookProb 1 ℓ w
theorem oneSidedHookProb_def (ℓ w : ℕ) :
    oneSidedHookProb ℓ w = biasedOneSidedHookProb 1 ℓ w := by rfl
/-- Unbiased (`C = 1`) one-sided twist precursor probability on `L*_∞`. -/
noncomputable def oneSidedTwistProb (ℓ w : ℕ) : ℝ := biasedOneSidedTwistProb 1 ℓ w
theorem oneSidedTwistProb_def (ℓ w : ℕ) :
    oneSidedTwistProb ℓ w = biasedOneSidedTwistProb 1 ℓ w := by rfl
/-- Unbiased (`C = 1`) double-sided hook precursor probability on `L_∞`. -/
noncomputable def twoSidedHookProb (ℓ w : ℕ) : ℝ := biasedDoubleHookProb 1 ℓ w
theorem twoSidedHookProb_def (ℓ w : ℕ) :
    twoSidedHookProb ℓ w = biasedDoubleHookProb 1 ℓ w := by rfl
/-- Unbiased (`C = 1`) double-sided twist precursor probability on `L_∞`. -/
noncomputable def twoSidedTwistProb (ℓ w : ℕ) : ℝ := biasedDoubleTwistProb 1 ℓ w
theorem twoSidedTwistProb_def (ℓ w : ℕ) :
    twoSidedTwistProb ℓ w = biasedDoubleTwistProb 1 ℓ w := by rfl
private lemma ite_add_ite_self (P : Prop) [Decidable P] (a : ℝ) :
    (if P then a else 0) + (if P then a else 0) = if P then 2 * a else 0 := by split_ifs <;> ring
private lemma sum_unique_nat (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (k : ℕ)
    (Q : Prop) [Decidable Q] (hQ : Q → k ∈ s ∧ P k) (hU : ∀ n ∈ s, P n → Q ∧ n = k) :
    (∑ n ∈ s, if P n then f n else 0) = if Q then f k else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single k (fun n hn hne ↦ ite_eq_right_iff.mpr fun hp ↦
      (hne (hU n hn hp).2).elim) (fun hn ↦ absurd (hQ h).1 hn),
      ite_eq_left_iff.mpr fun hp ↦ (hp (hQ h).2).elim]
  · exact Finset.sum_eq_zero fun n hn ↦ ite_eq_right_iff.mpr fun hp ↦ (h (hU n hn hp).1).elim
/-- Closed-form evaluation of `biasedOneSidedHookProb C ℓ w` for `C > 0`. -/
theorem biasedOneSidedHookProb_eq {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) : biasedOneSidedHookProb C ℓ w =
    if ℓ = 2 * w + 1 ∧ 1 ≤ w then (C / (1 + C)) * (1 / 2 : ℝ) ^ (w + 1) else 0 := by
  simp_rw [biasedOneSidedHookProb_def, oneSidedHookWalk_length, oneSidedHookWalk_width]
  rw [sum_unique_nat _ _ _ w (ℓ = 2 * w + 1 ∧ 1 ≤ w) (fun h ↦ ⟨Finset.mem_Icc.mpr ⟨h.2, by omega⟩,
    h.1.symm, rfl⟩) (fun n hn ⟨_, h2⟩ ↦ ⟨⟨by omega, h2 ▸ (Finset.mem_Icc.mp hn).1⟩, h2⟩)]
  exact ite_congr rfl (fun h ↦ oneSidedHookWalk_walkProb hC h.2) fun _ ↦ rfl
/-- Closed-form evaluation of `biasedOneSidedTwistProb C ℓ w` for `C > 0`. -/
theorem biasedOneSidedTwistProb_eq {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    biasedOneSidedTwistProb C ℓ w = if ℓ = 2 ∧ w = 1 then 1 / 2
      else if ℓ = w + 1 ∧ 2 ≤ w then (1 / (1 + C)) * (1 / 2 : ℝ) ^ w else 0 := by
  simp_rw [biasedOneSidedTwistProb_def, oneSidedTwistWalk_length, oneSidedTwistWalk_width]
  rw [sum_unique_nat _ _ _ (w - 1) (ℓ = w + 1 ∧ 1 ≤ w) (fun _ ↦ ⟨Finset.mem_range.mpr (by omega),
    by omega, by omega⟩) (fun _ _ _ ↦ ⟨⟨by omega, by omega⟩, by omega⟩)]; split_ifs with h0 h1 h2
  · rcases h1 with ⟨rfl, rfl⟩; simp [oneSidedTwistWalk_walkProb hC 0]
  · rw [oneSidedTwistWalk_walkProb hC (w - 1)]; simp only [show w - 1 ≠ 0 by omega, ↓reduceIte,
      show w - 1 + 1 = w by omega]
  all_goals first | omega | rfl
/-- Closed-form evaluation of `biasedUnderHookProb C ℓ w` for `C > 0`. -/
theorem biasedUnderHookProb_eq {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) : biasedUnderHookProb C ℓ w =
    if ℓ = 3 ∧ w = 1 then C ^ 2 / (2 * (1 + C) * (1 + C ^ 2))
    else if ℓ = 2 * w + 1 ∧ 2 ≤ w then (C / (1 + C) ^ 2) * (1 / 2 : ℝ) ^ w else 0 := by
  simp_rw [biasedUnderHookProb_def, underHookWalk_length, underHookWalk_width]
  rw [sum_unique_nat _ _ _ w (ℓ = 2 * w + 1 ∧ 1 ≤ w) (fun h ↦ ⟨Finset.mem_Icc.mpr ⟨h.2, by omega⟩,
    h.1.symm, rfl⟩) (fun n hn ⟨_, h2⟩ ↦ ⟨⟨by omega, h2 ▸ (Finset.mem_Icc.mp hn).1⟩, h2⟩)]
  split_ifs with h0 h1 h2
  · rcases h1 with ⟨rfl, rfl⟩; simp [underHookWalk_walkProb hC (le_rfl : 1 ≤ 1)]
  · rw [underHookWalk_walkProb hC h0.2]; simp only [show w ≠ 1 by omega, ↓reduceIte]
  all_goals first | omega | rfl
/-- Closed-form evaluation of `biasedUnderTwistProb C ℓ w` for `C > 0`. -/
theorem biasedUnderTwistProb_eq {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    biasedUnderTwistProb C ℓ w = if ℓ = 2 ∧ w = 1 then C / (1 + C)
      else if ℓ = 3 ∧ w = 2 then 1 / (2 * (1 + C) * (1 + C ^ 2))
      else if ℓ = w + 1 ∧ 3 ≤ w then (1 / (1 + C) ^ 2) * (1 / 2 : ℝ) ^ (w - 1) else 0 := by
  simp_rw [biasedUnderTwistProb_def, underTwistWalk_length, underTwistWalk_width]
  rw [sum_unique_nat _ _ _ (w - 1) (ℓ = w + 1 ∧ 1 ≤ w) (fun _ ↦ ⟨Finset.mem_range.mpr (by omega),
    by omega, by omega⟩) (fun _ _ _ ↦ ⟨⟨by omega, by omega⟩, by omega⟩)]; split_ifs with h0 h1 h2 h3
  · rcases h1 with ⟨rfl, rfl⟩; simp [underTwistWalk_walkProb hC 0]
  · rcases h2 with ⟨rfl, rfl⟩; simp [underTwistWalk_walkProb hC 1]
  · rw [underTwistWalk_walkProb hC (w - 1)]
    simp only [show w - 1 ≠ 0 by omega, show w - 1 ≠ 1 by omega, ↓reduceIte]
  all_goals first | omega | rfl
/-- Closed-form evaluation of `biasedDoubleHookProb C ℓ w` for `C > 0`. -/
theorem biasedDoubleHookProb_eq {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    biasedDoubleHookProb C ℓ w = if ℓ = 2 ∧ w = 1 then 1 / 3
      else if ℓ = 2 * w ∧ 2 ≤ w then (C / (3 * (1 + C))) * (1 / 2 : ℝ) ^ (w - 2) else 0 := by
  simp_rw [biasedDoubleHookProb_def, twoSidedHookWalk_length, twoSidedHookWalk_width,
    twoSidedHookWalkWest_length, twoSidedHookWalkWest_width, twoSidedHookWalkWest_walkProb,
    ite_add_ite_self]; rw [sum_unique_nat _ _ _ (w - 1) (ℓ = 2 * w ∧ 1 ≤ w)
    (fun _ ↦ ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩)
    (fun _ _ _ ↦ ⟨⟨by omega, by omega⟩, by omega⟩)]; split_ifs with h0 h1 h2
  · rcases h1 with ⟨rfl, rfl⟩; simp [twoSidedHookWalk_walkProb hC 0]; norm_num
  · rw [twoSidedHookWalk_walkProb hC (w - 1), ite_eq_right_iff.mpr (fun _ ↦ by omega),
      show w - 1 = (w - 2) + 1 by omega, pow_succ]; ring
  all_goals first | omega | rfl
/-- Closed-form evaluation of `biasedDoubleTwistProb C ℓ w` for `C > 0`. -/
theorem biasedDoubleTwistProb_eq {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) : biasedDoubleTwistProb C ℓ w =
    if ℓ = w + 1 ∧ 2 ≤ w then (1 / (3 * (1 + C))) * (1 / 2 : ℝ) ^ (w - 2) else 0 := by
  simp_rw [biasedDoubleTwistProb_def, twoSidedTwistWalk_length, twoSidedTwistWalk_width,
    twoSidedTwistWalkWest_length, twoSidedTwistWalkWest_width, twoSidedTwistWalkWest_walkProb,
    ite_add_ite_self]; rw [sum_unique_nat _ _ _ (w - 2) (ℓ = w + 1 ∧ 2 ≤ w)
    (fun _ ↦ ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩)
    (fun _ _ _ ↦ ⟨⟨by omega, by omega⟩, by omega⟩)]; split_ifs with h
  · rw [twoSidedTwistWalk_walkProb hC (w - 2), pow_succ]; ring
  · rfl
/-- Closed-form evaluation of unbiased `oneSidedHookProb ℓ w`. -/
theorem oneSidedHookProb_eq (ℓ w : ℕ) :
    oneSidedHookProb ℓ w = if ℓ = 2 * w + 1 ∧ 1 ≤ w then (1 / 2 : ℝ) ^ (w + 2) else 0 := by
  rw [oneSidedHookProb_def, biasedOneSidedHookProb_eq one_pos]; split_ifs <;> ring
/-- Closed-form evaluation of unbiased `oneSidedTwistProb ℓ w`. -/
theorem oneSidedTwistProb_eq (ℓ w : ℕ) : oneSidedTwistProb ℓ w =
    if ℓ = 2 ∧ w = 1 then 1 / 2 else if ℓ = w + 1 ∧ 2 ≤ w then (1 / 2 : ℝ) ^ (w + 1) else 0 := by
  rw [oneSidedTwistProb_def, biasedOneSidedTwistProb_eq one_pos]; split_ifs <;> ring
/-- Closed-form evaluation of unbiased `twoSidedHookProb ℓ w`. -/
theorem twoSidedHookProb_eq (ℓ w : ℕ) : twoSidedHookProb ℓ w =
    if ℓ = 2 * w ∧ 1 ≤ w then (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (w - 1) else 0 := by
  rw [twoSidedHookProb_def, biasedDoubleHookProb_eq one_pos]; split_ifs with h1 _ _ _
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · omega
  · rw [show w - 1 = (w - 2) + 1 by omega, pow_succ]; ring
  all_goals first | omega | rfl
/-- Closed-form evaluation of unbiased `twoSidedTwistProb ℓ w`. -/
theorem twoSidedTwistProb_eq (ℓ w : ℕ) : twoSidedTwistProb ℓ w =
    if ℓ = w + 1 ∧ 2 ≤ w then (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (w - 1) else 0 := by
  rw [twoSidedTwistProb_def, biasedDoubleTwistProb_eq one_pos]; split_ifs with h
  · rw [show w - 1 = (w - 2) + 1 by omega, pow_succ]; ring
  · rfl

/-! ### 4. Precursor Bivariate Generating Functions -/

private lemma hasSum_bivar_line {p : ℕ → ℕ → ℝ} (d m : ℕ) (hd : 0 < d) (a x y S : ℝ)
    (hx : |x ^ d * y| < 2) (hLine : ∀ ℓ w, ℓ ≠ d * w + m → p ℓ w = 0)
    (hTail : ∀ k, p (d * (k + 3) + m) (k + 3) = a * (1 / 2 : ℝ) ^ k)
    (hS : 2 - x ^ d * y ≠ 0 → p m 0 * x ^ m + p (d + m) 1 * x ^ (d + m) * y + p (2 * d + m) 2 *
      x ^ (2 * d + m) * y ^ 2 + 2 * a * x ^ (3 * d + m) * y ^ 3 / (2 - x ^ d * y) = S) :
    HasSum (fun ℓ : ℕ ↦ (∑' w : ℕ, p ℓ w * y ^ w) * x ^ ℓ) S := by
  have hlt := (abs_lt.mp hx).2; rw [← hS (by linarith)]
  refine hasSum_step_seq m d hd (fun ℓ hℓ ↦ by simp [fun w ↦ hLine ℓ w (hℓ w)]) ?_
  simp_rw [show ∀ k, (∑' w : ℕ, p (d * k + m) w * y ^ w) * x ^ (d * k + m) = p (d * k + m) k *
    y ^ k * x ^ (d * k + m) from fun k ↦ by rw [tsum_eq_single k fun w hw ↦ by
      rw [hLine _ w fun he ↦ hw (Nat.eq_of_mul_eq_mul_left hd (by omega)).symm, zero_mul]]]
  have hq : |(1 / 2 : ℝ) * (x ^ d * y)| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hs3 : HasSum (fun k : ℕ ↦ p (d * (k + 3) + m) (k + 3) * y ^ (k + 3) *
      x ^ (d * (k + 3) + m)) (2 * a * x ^ (3 * d + m) * y ^ 3 / (2 - x ^ d * y)) := by
    refine (show a * x ^ (3 * d + m) * y ^ 3 * (1 - 1 / 2 * (x ^ d * y))⁻¹ = 2 * a * x ^ (3 * d + m)
      * y ^ 3 / (2 - x ^ d * y) by rw [← div_eq_mul_inv, div_eq_div_iff (by linarith) (by linarith)]
                                   ring) ▸ ((hasSum_geometric_of_abs_lt_one hq).mul_left
      (a * x ^ (3 * d + m) * y ^ 3)).congr_fun fun k ↦ ?_
    rw [hTail k, show d * (k + 3) + m = d * k + (3 * d + m) by ring]
    simp only [pow_add, mul_pow, pow_mul]; ring
  have hFull := (hasSum_nat_add_iff 3 (f := fun k ↦ p (d * k + m) k * y ^ k *
    x ^ (d * k + m))).mp hs3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, pow_zero, mul_one,
    pow_one, mul_comm d 2] at hFull; exact hFull.trans_eq (by ring)
/-- Summability and value of `H*(x, y; C)` for `biasedOneSidedHookProb`. -/
theorem hasSum_biasedOneSidedHook {C x y : ℝ} (hC : 0 < C) (hxy : |x ^ 2 * y| < 2) :
    HasSum (fun ℓ : ℕ ↦ (∑' w : ℕ, biasedOneSidedHookProb C ℓ w * y ^ w) * x ^ ℓ)
      (C / (1 + C) * (x ^ 3 * y / (4 - 2 * x ^ 2 * y))) := by
  refine hasSum_bivar_line 2 1 (by omega) ((C / (1 + C)) * (1 / 2 : ℝ) ^ 4) x y _ hxy
    (fun ℓ w h ↦ by rw [biasedOneSidedHookProb_eq hC]; simp [h])
    (fun k ↦ by rw [biasedOneSidedHookProb_eq hC]; simp [show 1 ≤ k + 3 by omega]; ring)
    fun h2 ↦ ?_
  simp only [biasedOneSidedHookProb_eq hC, show (4 - 2 * x ^ 2 * y : ℝ) = 2 * (2 - x ^ 2 * y) by
    ring]; norm_num; field_simp [show 1 + C ≠ 0 by linarith, h2]; ring
/-- Bivariate OGF `H*(x, y; C)` of one-sided hook paths on `L*_∞`. -/
theorem biasedOneSidedHook_ogf {C x y : ℝ} (hC : 0 < C) (hxy : |x ^ 2 * y| < 2) :
    ∑' ℓ : ℕ, (∑' w : ℕ, biasedOneSidedHookProb C ℓ w * y ^ w) * x ^ ℓ =
      C / (1 + C) * (x ^ 3 * y / (4 - 2 * x ^ 2 * y)) := (hasSum_biasedOneSidedHook hC hxy).tsum_eq
/-- Summability and value of `T*(x, y; C)` for `biasedOneSidedTwistProb`. -/
theorem hasSum_biasedOneSidedTwist {C x y : ℝ} (hC : 0 < C) (hxy : |x * y| < 2) :
    HasSum (fun ℓ : ℕ ↦ (∑' w : ℕ, biasedOneSidedTwistProb C ℓ w * y ^ w) * x ^ ℓ)
      (x ^ 2 * y / 2 + 1 / (1 + C) * (x ^ 3 * y ^ 2 / (4 - 2 * x * y))) := by
  refine hasSum_bivar_line 1 1 (by omega) ((1 / (1 + C)) * (1 / 2 : ℝ) ^ 3) x y _
    (by simpa [pow_one] using hxy)
    (fun ℓ w h ↦ by rw [biasedOneSidedTwistProb_eq hC]; split_ifs <;> first | rfl | omega)
    (fun k ↦ by rw [biasedOneSidedTwistProb_eq hC]; simp [show ¬k + 3 = 1 by omega]; ring)
    fun h2 ↦ ?_
  simp only [pow_one, biasedOneSidedTwistProb_eq hC, show (4 - 2 * x * y : ℝ) = 2 * (2 - x * y) by
    ring] at h2 ⊢; norm_num; field_simp [show 1 + C ≠ 0 by linarith, h2]; ring
/-- Bivariate OGF `T*(x, y; C)` of one-sided twist paths on `L*_∞`. -/
theorem biasedOneSidedTwist_ogf {C x y : ℝ} (hC : 0 < C) (hxy : |x * y| < 2) :
    ∑' ℓ : ℕ, (∑' w : ℕ, biasedOneSidedTwistProb C ℓ w * y ^ w) * x ^ ℓ =
      x ^ 2 * y / 2 + 1 / (1 + C) * (x ^ 3 * y ^ 2 / (4 - 2 * x * y)) :=
  (hasSum_biasedOneSidedTwist hC hxy).tsum_eq
/-- Summability and value of `\underline{H}*(x, y; C)` for `biasedUnderHookProb`. -/
theorem hasSum_biasedUnderHook {C x y : ℝ} (hC : 0 < C) (hxy : |x ^ 2 * y| < 2) :
    HasSum (fun ℓ : ℕ ↦ (∑' w : ℕ, biasedUnderHookProb C ℓ w * y ^ w) * x ^ ℓ)
      (C ^ 2 * x ^ 3 * y / (2 * (1 + C) * (1 + C ^ 2)) +
        C * x ^ 5 * y ^ 2 / (2 * (1 + C) ^ 2 * (2 - x ^ 2 * y))) := by
  refine hasSum_bivar_line 2 1 (by omega) ((C / (1 + C) ^ 2) * (1 / 2 : ℝ) ^ 3) x y _ hxy
    (fun ℓ w h ↦ by rw [biasedUnderHookProb_eq hC]; split_ifs <;> first | rfl | omega)
    (fun k ↦ by rw [biasedUnderHookProb_eq hC]; simp [show ¬k + 3 = 1 by omega]; ring) fun h2 ↦ ?_
  simp only [biasedUnderHookProb_eq hC]; norm_num
  field_simp [show 1 + C ≠ 0 by linarith, show 1 + C ^ 2 ≠ 0 by positivity, h2]; ring
/-- Bivariate OGF `\underline{H}*(x, y; C)` of left-walled hook paths on `\underline{L}*_∞`. -/
theorem biasedUnderHook_ogf {C x y : ℝ} (hC : 0 < C) (hxy : |x ^ 2 * y| < 2) :
    ∑' ℓ : ℕ, (∑' w : ℕ, biasedUnderHookProb C ℓ w * y ^ w) * x ^ ℓ =
      C ^ 2 * x ^ 3 * y / (2 * (1 + C) * (1 + C ^ 2)) +
        C * x ^ 5 * y ^ 2 / (2 * (1 + C) ^ 2 * (2 - x ^ 2 * y)) :=
  (hasSum_biasedUnderHook hC hxy).tsum_eq
/-- Summability and value of `\underline{T}*(x, y; C)` for `biasedUnderTwistProb`. -/
theorem hasSum_biasedUnderTwist {C x y : ℝ} (hC : 0 < C) (hxy : |x * y| < 2) :
    HasSum (fun ℓ : ℕ ↦ (∑' w : ℕ, biasedUnderTwistProb C ℓ w * y ^ w) * x ^ ℓ)
      (C * x ^ 2 * y / (C + 1) + x ^ 3 * y ^ 2 / (2 * (1 + C) * (1 + C ^ 2)) +
        x ^ 4 * y ^ 3 / (2 * (1 + C) ^ 2 * (2 - x * y))) := by
  refine hasSum_bivar_line 1 1 (by omega) ((1 / (1 + C) ^ 2) * (1 / 2 : ℝ) ^ 2) x y _
    (by simpa [pow_one] using hxy)
    (fun ℓ w h ↦ by rw [biasedUnderTwistProb_eq hC]; split_ifs <;> first | rfl | omega)
    (fun k ↦ by rw [biasedUnderTwistProb_eq hC]
                simp [show ¬k + 3 = 1 by omega, show ¬k + 3 = 2 by omega]; ring) fun h2 ↦ ?_
  simp only [pow_one, show C + 1 = 1 + C by ring, biasedUnderTwistProb_eq hC] at h2 ⊢; norm_num
  field_simp [show 1 + C ≠ 0 by linarith, show 1 + C ^ 2 ≠ 0 by positivity, h2]; ring
/-- Bivariate OGF `\underline{T}*(x, y; C)` of left-walled twist paths on `\underline{L}*_∞`. -/
theorem biasedUnderTwist_ogf {C x y : ℝ} (hC : 0 < C) (hxy : |x * y| < 2) :
    ∑' ℓ : ℕ, (∑' w : ℕ, biasedUnderTwistProb C ℓ w * y ^ w) * x ^ ℓ =
      C * x ^ 2 * y / (C + 1) + x ^ 3 * y ^ 2 / (2 * (1 + C) * (1 + C ^ 2)) +
        x ^ 4 * y ^ 3 / (2 * (1 + C) ^ 2 * (2 - x * y)) := (hasSum_biasedUnderTwist hC hxy).tsum_eq
/-- Summability and value of `H(x, y; C)` for `biasedDoubleHookProb`. -/
theorem hasSum_biasedDoubleHook {C x y : ℝ} (hC : 0 < C) (hxy : |x ^ 2 * y| < 2) :
    HasSum (fun ℓ : ℕ ↦ (∑' w : ℕ, biasedDoubleHookProb C ℓ w * y ^ w) * x ^ ℓ)
      (x ^ 2 * y / 3 + 2 * C * x ^ 4 * y ^ 2 / (3 * (1 + C) * (2 - x ^ 2 * y))) := by
  refine hasSum_bivar_line 2 0 (by omega) ((C / (3 * (1 + C))) * (1 / 2 : ℝ)) x y _ hxy
    (fun ℓ w h ↦ by rw [biasedDoubleHookProb_eq hC]; split_ifs <;> first | rfl | omega)
    (fun k ↦ by rw [biasedDoubleHookProb_eq hC]; simp [show ¬k + 3 = 1 by omega]; ring) fun h2 ↦ ?_
  simp only [biasedDoubleHookProb_eq hC]; norm_num
  field_simp [show 1 + C ≠ 0 by linarith, h2]; ring
/-- Bivariate OGF `H(x, y; C)` of double-sided hook paths on `L_∞`. -/
theorem biasedDoubleHook_ogf {C x y : ℝ} (hC : 0 < C) (hxy : |x ^ 2 * y| < 2) :
    ∑' ℓ : ℕ, (∑' w : ℕ, biasedDoubleHookProb C ℓ w * y ^ w) * x ^ ℓ =
      x ^ 2 * y / 3 + 2 * C * x ^ 4 * y ^ 2 / (3 * (1 + C) * (2 - x ^ 2 * y)) :=
  (hasSum_biasedDoubleHook hC hxy).tsum_eq
/-- Summability and value of `T(x, y; C)` for `biasedDoubleTwistProb`. -/
theorem hasSum_biasedDoubleTwist {C x y : ℝ} (hC : 0 < C) (hxy : |x * y| < 2) :
    HasSum (fun ℓ : ℕ ↦ (∑' w : ℕ, biasedDoubleTwistProb C ℓ w * y ^ w) * x ^ ℓ)
      (2 * x ^ 3 * y ^ 2 / (3 * (1 + C) * (2 - x * y))) := by
  refine hasSum_bivar_line 1 1 (by omega) ((1 / (3 * (1 + C))) * (1 / 2 : ℝ)) x y _
    (by simpa [pow_one] using hxy)
    (fun ℓ w h ↦ by rw [biasedDoubleTwistProb_eq hC]; split_ifs <;> first | rfl | omega)
    (fun k ↦ by rw [biasedDoubleTwistProb_eq hC]; simp; ring) fun h2 ↦ ?_
  simp only [pow_one, biasedDoubleTwistProb_eq hC] at h2 ⊢; norm_num
  field_simp [show 1 + C ≠ 0 by linarith, h2]; ring
/-- Bivariate OGF `T(x, y; C)` of double-sided twist paths on `L_∞`. -/
theorem biasedDoubleTwist_ogf {C x y : ℝ} (hC : 0 < C) (hxy : |x * y| < 2) :
    ∑' ℓ : ℕ, (∑' w : ℕ, biasedDoubleTwistProb C ℓ w * y ^ w) * x ^ ℓ =
      2 * x ^ 3 * y ^ 2 / (3 * (1 + C) * (2 - x * y)) := (hasSum_biasedDoubleTwist hC hxy).tsum_eq
/-- Unbiased (`C = 1`) bivariate OGF `H*(x, y)` of one-sided hook paths on `L*_∞`. -/
theorem oneSidedHook_ogf {x y : ℝ} (hxy : |x ^ 2 * y| < 2) : ∑' ℓ : ℕ,
    (∑' w : ℕ, oneSidedHookProb ℓ w * y ^ w) * x ^ ℓ = x ^ 3 * y / (8 - 4 * x ^ 2 * y) := by
  simp_rw [oneSidedHookProb_def]; rw [biasedOneSidedHook_ogf one_pos hxy]
  have := (abs_lt.mp hxy).2; rw [div_mul_div_comm, div_eq_div_iff (by linarith) (by linarith)]; ring
/-- Unbiased (`C = 1`) bivariate OGF `T*(x, y)` of one-sided twist paths on `L*_∞`. -/
theorem oneSidedTwist_ogf {x y : ℝ} (hxy : |x * y| < 2) : ∑' ℓ : ℕ,
    (∑' w : ℕ, oneSidedTwistProb ℓ w * y ^ w) * x ^ ℓ =
      x ^ 2 * y / 2 + x ^ 3 * y ^ 2 / (8 - 4 * x * y) := by
  simp_rw [oneSidedTwistProb_def]; rw [biasedOneSidedTwist_ogf one_pos hxy]
  have := (abs_lt.mp hxy).2; congr 1
  rw [div_mul_div_comm, div_eq_div_iff (by linarith) (by linarith)]; ring
/-- Unbiased (`C = 1`) bivariate OGF `H(x, y)` of double-sided hook paths on `L_∞`. -/
theorem twoSidedHook_ogf {x y : ℝ} (hxy : |x ^ 2 * y| < 2) : ∑' ℓ : ℕ,
    (∑' w : ℕ, twoSidedHookProb ℓ w * y ^ w) * x ^ ℓ = 2 * x ^ 2 * y / (6 - 3 * x ^ 2 * y) := by
  simp_rw [twoSidedHookProb_def]; rw [biasedDoubleHook_ogf one_pos hxy]; have := (abs_lt.mp hxy).2
  rw [div_add_div _ _ (by norm_num) (by linarith), div_eq_div_iff (by linarith) (by linarith)]; ring
/-- Unbiased (`C = 1`) bivariate OGF `T(x, y)` of double-sided twist paths on `L_∞`. -/
theorem twoSidedTwist_ogf {x y : ℝ} (hxy : |x * y| < 2) : ∑' ℓ : ℕ,
    (∑' w : ℕ, twoSidedTwistProb ℓ w * y ^ w) * x ^ ℓ = x ^ 3 * y ^ 2 / (6 - 3 * x * y) := by
  simp_rw [twoSidedTwistProb_def]; rw [biasedDoubleTwist_ogf one_pos hxy]; have := (abs_lt.mp hxy).2
  rw [div_eq_div_iff (by linarith) (by linarith)]; ring

end Papers.arxiv_2207_00539
