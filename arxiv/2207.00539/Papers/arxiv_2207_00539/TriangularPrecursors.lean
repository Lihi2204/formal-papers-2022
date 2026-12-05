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
import Papers.arxiv_2207_00539.Transfer
import Papers.arxiv_2207_00539.GeneratingFunctions

/-!
# Triangular Ladder Geometry, Symmetry, and Precursor Generating Functions

Unbiased trapping-length distributions, `x`-coordinate parameterizations, starting-vertex
transitivity on `Δ_∞`, induced-ray separation cuts, and explicit `oneSidedTriangularLadder.Walk`
constructions, transition probabilities, and ordinary generating functions for the five triangular
precursor families (`T^u_n`, `C_n`, `H^u_n`, `T^d_n`, `H^d_n`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_00539.triNarrowProb`, `Papers.arxiv_2207_00539.triWideProb`,
  `Papers.arxiv_2207_00539.triDoubleProb`,
  `Papers.arxiv_2207_00539.trappedProb_triangular_vertex_symm`:
  unbiased trapping-length distributions on `Δ*_∞` and `Δ_∞` and vertex-transitivity of `Δ_∞`.
* `Papers.arxiv_2207_00539.triUpTwistWalk`, `Papers.arxiv_2207_00539.triCrookedWalk`,
  `Papers.arxiv_2207_00539.triUpHookWalk`, `Papers.arxiv_2207_00539.triDownTwistWalk`,
  `Papers.arxiv_2207_00539.triDownHookWalk`, `Papers.arxiv_2207_00539.triUpTwistProb`,
  `Papers.arxiv_2207_00539.triCrookedProb`, `Papers.arxiv_2207_00539.triUpHookProb`,
  `Papers.arxiv_2207_00539.triDownTwistProb`, `Papers.arxiv_2207_00539.triDownHookProb`:
  explicit precursor walks, `walkProb` sequences, closed-form `_eq` formulas, and OGFs.

## Source correspondence

Corresponds to Sections 2.3.1, 2.3.2, and 2.3.4 (symmetry observation) of Klotz and Sullivan
(`arXiv:2207.00539v1`, `main.tex`, lines 873–1185 and 1277–1284).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00539

open Finset
open scoped BigOperators

/-! ### 1. Unbiased Trapping-Length Distributions on `Δ*_∞` and `Δ_∞` -/

/-- Probability that an unbiased GSAW on `Δ*_∞` starting at `narrowCorner` traps at length `ℓ`. -/
noncomputable def triNarrowProb (ℓ : ℕ) : ℝ :=
  trappedProb oneSidedTriangularLadder 1 ∅ narrowCorner ℓ

theorem triNarrowProb_def (ℓ : ℕ) :
    triNarrowProb ℓ = trappedProb oneSidedTriangularLadder 1 ∅ narrowCorner ℓ := by rfl
lemma triNarrowProb_nonneg (ℓ : ℕ) : 0 ≤ triNarrowProb ℓ :=
  trappedProb_nonneg oneSidedTriangularLadder zero_lt_one ∅ narrowCorner ℓ

/-- Probability that an unbiased GSAW on `Δ*_∞` starting at `wideCorner` traps at length `ℓ`. -/
noncomputable def triWideProb (ℓ : ℕ) : ℝ :=
  trappedProb oneSidedTriangularLadder 1 ∅ wideCorner ℓ

theorem triWideProb_def (ℓ : ℕ) :
    triWideProb ℓ = trappedProb oneSidedTriangularLadder 1 ∅ wideCorner ℓ := by rfl
lemma triWideProb_nonneg (ℓ : ℕ) : 0 ≤ triWideProb ℓ :=
  trappedProb_nonneg oneSidedTriangularLadder zero_lt_one ∅ wideCorner ℓ

/-- Probability that an unbiased GSAW on `Δ_∞` starting at `triOrigin` traps at length `ℓ`. -/
noncomputable def triDoubleProb (ℓ : ℕ) : ℝ :=
  trappedProb triangularLadder 1 ∅ triOrigin ℓ

theorem triDoubleProb_def (ℓ : ℕ) :
    triDoubleProb ℓ = trappedProb triangularLadder 1 ∅ triOrigin ℓ := by rfl
lemma triDoubleProb_nonneg (ℓ : ℕ) : 0 ≤ triDoubleProb ℓ :=
  trappedProb_nonneg triangularLadder zero_lt_one ∅ triOrigin ℓ

/-! ### 2. Coordinate Parameterization, Vertex Symmetry, and Ray-Cut Transfer -/

lemma triVertex_ext_x {u v : TriVertex} (h : u.1.1 = v.1.1) : u = v := by
  rcases u with ⟨⟨ux, ur⟩, ⟨ku, hku⟩⟩; rcases v with ⟨⟨vx, vr⟩, ⟨kv, hkv⟩⟩
  dsimp at h hku hkv; subst h
  have hr : ur = vr := by
    fin_cases ur <;> fin_cases vr <;> dsimp at hku hkv <;> first | rfl | omega
  subst hr; rfl

lemma oneSidedTriVertex_ext_x {u v : OneSidedTriVertex} (h : u.1.1.1 = v.1.1.1) : u = v :=
  Subtype.ext (triVertex_ext_x h)

/-- Unique vertex of the two-sided triangular ladder `Δ_∞` with `x`-coordinate `k : ℤ`. -/
def mkTri (k : ℤ) : TriVertex :=
  ⟨(k, if k % 2 = 0 then 0 else 1), by
    split_ifs with h
    · exact ⟨k / 2, by dsimp; omega⟩
    · exact ⟨(k + 1) / 2, by dsimp; omega⟩⟩

@[simp] lemma mkTri_x (k : ℤ) : (mkTri k).1.1 = k := by rfl
lemma mkTri_inj {a b : ℤ} (h : mkTri a = mkTri b) : a = b := by
  simpa only [mkTri_x] using congrArg (fun v : TriVertex ↦ v.1.1) h
lemma mkTri_ne {a b : ℤ} (h : a ≠ b) : mkTri a ≠ mkTri b := fun he ↦ h (mkTri_inj he)
@[simp] lemma mkTri_zero : mkTri 0 = triOrigin := triVertex_ext_x (by simp [mkTri_x])

/-- Unique vertex of the one-sided triangular ladder `Δ*_∞` with `x`-coordinate `k : ℕ`, agreeing
definitionally with `narrowCorner` at `0` and `wideCorner` at `1`. -/
def mkOneTri : ℕ → OneSidedTriVertex
  | 0 => narrowCorner
  | 1 => wideCorner
  | k + 2 => ⟨mkTri ((k + 2 : ℕ) : ℤ), Int.natCast_nonneg _⟩

@[simp] lemma mkOneTri_zero : mkOneTri 0 = narrowCorner := by rfl
@[simp] lemma mkOneTri_one : mkOneTri 1 = wideCorner := by rfl
lemma mkOneTri_x (k : ℕ) : (mkOneTri k).1.1.1 = (k : ℤ) := by
  rcases k with _ | _ | k <;> [simp [mkOneTri]; simp [mkOneTri]; simp only [mkOneTri, mkTri_x]]
@[simp] lemma mkOneTri_coe (k : ℕ) : (mkOneTri k).1 = mkTri (k : ℤ) :=
  triVertex_ext_x (by simp [mkOneTri_x])

lemma mkOneTri_inj {a b : ℕ} (h : mkOneTri a = mkOneTri b) : a = b := by
  have hx := congrArg (fun v : OneSidedTriVertex ↦ v.1.1.1) h
  simp only [mkOneTri_x] at hx; omega

lemma mkOneTri_ne {a b : ℕ} (h : a ≠ b) : mkOneTri a ≠ mkOneTri b := fun he ↦ h (mkOneTri_inj he)

lemma triangularLadder_adj_iff_x {u v : TriVertex} :
    triangularLadder.Adj u v ↔
      Int.natAbs (u.1.1 - v.1.1) = 1 ∨ Int.natAbs (u.1.1 - v.1.1) = 2 := by
  rw [triangularLadder_adj]
  rcases u with ⟨⟨ux, ur⟩, ⟨ku, hku⟩⟩; rcases v with ⟨⟨vx, vr⟩, ⟨kv, hkv⟩⟩
  dsimp at hku hkv ⊢
  refine ⟨fun h ↦ h.imp And.left And.right, fun h ↦ h.imp
    (fun h1 ↦ ⟨h1, fun hr ↦ by subst hr; omega⟩)
    fun h2 ↦ ⟨by fin_cases ur <;> fin_cases vr <;> dsimp at hku hkv <;> first | rfl | omega, h2⟩⟩

lemma oneSidedTriangularLadder_adj_iff_x {u v : OneSidedTriVertex} :
    oneSidedTriangularLadder.Adj u v ↔
      Int.natAbs (u.1.1.1 - v.1.1.1) = 1 ∨ Int.natAbs (u.1.1.1 - v.1.1.1) = 2 := by
  rw [oneSidedTriangularLadder_adj, triangularLadder_adj_iff_x]

lemma mem_avail_tri {B : Finset TriVertex} {k : ℤ} {v : TriVertex} :
    v ∈ availableNeighbors triangularLadder B (mkTri k) ↔
      (v = mkTri (k - 2) ∨ v = mkTri (k - 1) ∨ v = mkTri (k + 1) ∨ v = mkTri (k + 2)) ∧ v ∉ B := by
  rw [mem_availableNeighbors, triangularLadder_adj_iff_x, mkTri_x]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv : v = mkTri v.1.1 := triVertex_ext_x (mkTri_x _).symm
    rcases show v.1.1 = k - 2 ∨ v.1.1 = k - 1 ∨ v.1.1 = k + 1 ∨ v.1.1 = k + 2 by omega with
      he | he | he | he <;> simp [hv.trans (congrArg mkTri he)]
  · rcases h with rfl | rfl | rfl | rfl <;> simp only [mkTri_x] <;> omega

lemma avail_tri_eq {B S : Finset TriVertex} {k : ℤ}
    (h1 : mkTri (k - 2) ∈ S ↔ mkTri (k - 2) ∉ B) (h2 : mkTri (k - 1) ∈ S ↔ mkTri (k - 1) ∉ B)
    (h3 : mkTri (k + 1) ∈ S ↔ mkTri (k + 1) ∉ B) (h4 : mkTri (k + 2) ∈ S ↔ mkTri (k + 2) ∉ B)
    (hsub : ∀ v ∈ S,
      v = mkTri (k - 2) ∨ v = mkTri (k - 1) ∨ v = mkTri (k + 1) ∨ v = mkTri (k + 2)) :
    availableNeighbors triangularLadder B (mkTri k) = S := by
  ext v; rw [mem_avail_tri]
  exact ⟨fun ⟨h, _⟩ ↦ by rcases h with rfl | rfl | rfl | rfl <;> tauto,
    fun hvS ↦ ⟨hsub v hvS, by rcases hsub v hvS with rfl | rfl | rfl | rfl <;> tauto⟩⟩

/-- Horizontal translation automorphism `x ↦ x + c` of `triangularLadder`. -/
def triShiftIso (c : ℤ) : triangularLadder ≃g triangularLadder where
  toFun u := mkTri (u.1.1 + c)
  invFun u := mkTri (u.1.1 - c)
  left_inv u := triVertex_ext_x (by simp [mkTri_x])
  right_inv u := triVertex_ext_x (by simp [mkTri_x])
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, triangularLadder_adj_iff_x, mkTri_x]
    rw [show u.1.1 + c - (v.1.1 + c) = u.1.1 - v.1.1 by ring]

@[simp] lemma triShiftIso_apply (c : ℤ) (u : TriVertex) :
    triShiftIso c u = mkTri (u.1.1 + c) := by rfl

/-- Horizontal reflection automorphism `x ↦ -x` of `triangularLadder`. -/
def triReflectIso : triangularLadder ≃g triangularLadder where
  toFun u := mkTri (-u.1.1)
  invFun u := mkTri (-u.1.1)
  left_inv u := triVertex_ext_x (by simp [mkTri_x])
  right_inv u := triVertex_ext_x (by simp [mkTri_x])
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, triangularLadder_adj_iff_x, mkTri_x]
    rw [show -u.1.1 - -v.1.1 = -(u.1.1 - v.1.1) by ring, Int.natAbs_neg]

@[simp] lemma triReflectIso_apply (u : TriVertex) : triReflectIso u = mkTri (-u.1.1) := by rfl

/-- Vertex-transitivity of `Δ_∞`: starting at any vertex `v : TriVertex` yields the exact same
unbiased trapping-length distribution `triDoubleProb` as starting at `triOrigin`. -/
theorem trappedProb_triangular_vertex_symm (v : TriVertex) (ℓ : ℕ) :
    trappedProb triangularLadder 1 ∅ v ℓ = triDoubleProb ℓ := by
  have hIso := trappedProb_map_iso triangularLadder triangularLadder (triShiftIso v.1.1)
    1 ∅ triOrigin ℓ
  have hv : triShiftIso v.1.1 triOrigin = v := triVertex_ext_x (by simp)
  rw [Finset.map_empty, hv] at hIso; exact hIso.trans (triDoubleProb_def ℓ).symm

/-- Local finiteness of an induced subgraph of `triangularLadder`. -/
local instance instFintypeTriInduceNeighborSet (S : Set TriVertex) [DecidablePred (· ∈ S)]
    (u : S) : Fintype ((triangularLadder.induce S).neighborSet u) :=
  Fintype.ofFinset ((triangularLadder.neighborFinset u.1).subtype (· ∈ S))
    fun v ↦ by simp [SimpleGraph.mem_neighborSet]

private def triRightRayIso (c : ℤ) :
    triangularLadder.induce {v : TriVertex | c ≤ v.1.1} ≃g oneSidedTriangularLadder where
  toFun v := mkOneTri (v.1.1.1 - c).toNat
  invFun u := ⟨mkTri (u.1.1.1 + c), by dsimp; simp only [mkTri_x]; linarith [u.2]⟩
  left_inv v := Subtype.ext (triVertex_ext_x (by
    have hv : c ≤ v.1.1.1 := v.2; dsimp; simp only [mkOneTri_coe, mkTri_x]; omega))
  right_inv u := oneSidedTriVertex_ext_x (by
    have hu : 0 ≤ u.1.1.1 := u.2; dsimp; simp only [mkOneTri_x, mkTri_x]; omega)
  map_rel_iff' {u v} := by
    have hu : c ≤ u.1.1.1 := u.2; have hv : c ≤ v.1.1.1 := v.2
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, oneSidedTriangularLadder_adj_iff_x,
      triangularLadder_adj_iff_x, mkOneTri_x]
    rw [show ((u.1.1.1 - c).toNat : ℤ) - ((v.1.1.1 - c).toNat : ℤ) = u.1.1.1 - v.1.1.1 by omega]

lemma trappedProb_tri_right_cut (c : ℤ) (d : ℕ) (B : Finset TriVertex)
    (hB : ∀ b ∈ B, b.1.1 < c) (hWall1 : mkTri (c - 1) ∈ B) (hWall2 : mkTri (c - 2) ∈ B) (ℓ : ℕ) :
    trappedProb triangularLadder 1 B (mkTri (c + d)) ℓ =
      trappedProb oneSidedTriangularLadder 1 ∅ (mkOneTri d) ℓ := by
  let S : Set TriVertex := {v | c ≤ v.1.1}
  let v₀ : S := ⟨mkTri (c + d), by dsimp [S]; simp only [mkTri_x]; omega⟩
  have hind := trappedProb_induce_of_sep triangularLadder (S := S) (C := 1)
    (B_G := B) (B_S := ∅) (v₀ := v₀)
    (fun x _ w hw ↦ by
      rw [triangularLadder_adj_iff_x] at hw; have hx : c ≤ x.1.1.1 := x.2
      by_cases hwc : c ≤ w.1.1
      · exact Or.inl hwc
      · rcases show w.1.1 = c - 1 ∨ w.1.1 = c - 2 by omega with h1 | h2
        · exact Or.inr (triVertex_ext_x (h1.trans (mkTri_x (c - 1)).symm) ▸ hWall1)
        · exact Or.inr (triVertex_ext_x (h2.trans (mkTri_x (c - 2)).symm) ▸ hWall2))
    (fun x ↦ by
      have hx : c ≤ x.1.1.1 := x.2
      simp only [Finset.notMem_empty, iff_false]; intro hxB; linarith [hB x.1 hxB])
    (fun _ _ ↦ by simp) ℓ
  have hiso := trappedProb_map_iso _ _ (triRightRayIso c) 1 ∅ v₀ ℓ
  have hv₀_img : triRightRayIso c v₀ = mkOneTri d := oneSidedTriVertex_ext_x (by
    dsimp [triRightRayIso, v₀]; simp only [mkOneTri_x, mkTri_x]; omega)
  rw [Finset.map_empty, hv₀_img] at hiso; exact hind.trans hiso.symm

lemma trappedProb_tri_left_cut (c : ℤ) (d : ℕ) (B : Finset TriVertex)
    (hB : ∀ b ∈ B, c < b.1.1) (hWall1 : mkTri (c + 1) ∈ B) (hWall2 : mkTri (c + 2) ∈ B) (ℓ : ℕ) :
    trappedProb triangularLadder 1 B (mkTri (c - d)) ℓ =
      trappedProb oneSidedTriangularLadder 1 ∅ (mkOneTri d) ℓ := by
  have href := trappedProb_map_iso _ _ triReflectIso 1 B (mkTri (c - d)) ℓ
  have himg : triReflectIso (mkTri (c - d)) = mkTri (-c + d) :=
    triVertex_ext_x (by simp [mkTri_x]; ring)
  rw [himg] at href; rw [← href]
  refine trappedProb_tri_right_cut (-c) d (B.map triReflectIso.toEquiv.toEmbedding)
    (fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      change (triReflectIso a).1.1 < -c; rw [triReflectIso_apply, mkTri_x]; linarith [hB a ha])
    (Finset.mem_map.mpr ⟨mkTri (c + 1), hWall1, triVertex_ext_x (by simp [mkTri_x]; ring)⟩)
    (Finset.mem_map.mpr ⟨mkTri (c + 2), hWall2, triVertex_ext_x (by simp [mkTri_x]; ring)⟩) ℓ

/-! ### 3. Explicit Precursor Walks on `Δ*_∞` and Their Transition Probabilities -/

private lemma adj_mkOneTri {a b : ℕ}
    (h : Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 ∨ Int.natAbs ((a : ℤ) - (b : ℤ)) = 2) :
    oneSidedTriangularLadder.Adj (mkOneTri a) (mkOneTri b) := by
  rw [oneSidedTriangularLadder_adj_iff_x, mkOneTri_x, mkOneTri_x]; exact h

private lemma adj_oneTri_east (a : ℕ) :
    oneSidedTriangularLadder.Adj (mkOneTri a) (mkOneTri (a + 2)) := adj_mkOneTri (by omega)
private lemma adj_oneTri_west (a : ℕ) :
    oneSidedTriangularLadder.Adj (mkOneTri (a + 2)) (mkOneTri a) := adj_mkOneTri (by omega)
private lemma adj_oneTri_step_right (a : ℕ) :
    oneSidedTriangularLadder.Adj (mkOneTri a) (mkOneTri (a + 1)) := adj_mkOneTri (by omega)
private lemma adj_oneTri_step_left (a : ℕ) :
    oneSidedTriangularLadder.Adj (mkOneTri (a + 1)) (mkOneTri a) := adj_mkOneTri (by omega)

private lemma mem_avail_oneTri {B : Finset OneSidedTriVertex} {a : ℕ} {v : OneSidedTriVertex} :
    v ∈ availableNeighbors oneSidedTriangularLadder B (mkOneTri a) ↔
      ∃ b, (b + 2 = a ∨ b + 1 = a ∨ a + 1 = b ∨ a + 2 = b) ∧ v = mkOneTri b ∧ mkOneTri b ∉ B := by
  rw [mem_availableNeighbors, oneSidedTriangularLadder_adj_iff_x, mkOneTri_x]
  refine ⟨fun ⟨_, hvB⟩ ↦ ?_, fun ⟨b, hb, hEq, hbB⟩ ↦ hEq ▸ ⟨by simp only [mkOneTri_x]; omega, hbB⟩⟩
  have hv0 : 0 ≤ v.1.1.1 := v.2
  have hvEq : v = mkOneTri v.1.1.1.toNat :=
    oneSidedTriVertex_ext_x (by simp only [mkOneTri_x]; omega)
  exact ⟨v.1.1.1.toNat, by omega, hvEq, hvEq ▸ hvB⟩

private lemma avail_oneTri_eq {B : Finset OneSidedTriVertex} {a : ℕ} {S : Finset ℕ}
    (hiff : ∀ b, b ∈ S ↔
      (b + 2 = a ∨ b + 1 = a ∨ a + 1 = b ∨ a + 2 = b) ∧ mkOneTri b ∉ B) :
    availableNeighbors oneSidedTriangularLadder B (mkOneTri a) = S.image mkOneTri := by
  ext v; rw [mem_avail_oneTri, Finset.mem_image]
  exact ⟨fun ⟨b, hb, hEq, hbB⟩ ↦ ⟨b, (hiff b).mpr ⟨hb, hbB⟩, hEq.symm⟩,
    fun ⟨b, hbS, hEq⟩ ↦ ⟨b, ((hiff b).mp hbS).1, hEq.symm, ((hiff b).mp hbS).2⟩⟩

private lemma stepProb_oneTri_two {B : Finset OneSidedTriVertex} {u : OneSidedTriVertex}
    {a b w : ℕ} (hab : a ≠ b)
    (hAvail : availableNeighbors oneSidedTriangularLadder B u = {mkOneTri a, mkOneTri b})
    (hw : w = a ∨ w = b) : stepProb oneSidedTriangularLadder 1 B u (mkOneTri w) = 1 / 2 := by
  have hm : mkOneTri w ∈ ({mkOneTri a, mkOneTri b} : Finset OneSidedTriVertex) := by
    rcases hw with rfl | rfl <;> simp
  rw [stepProb_unbiased, hAvail, ite_eq_left_iff.mpr (fun h ↦ (h hm).elim),
    Finset.card_pair (mkOneTri_ne hab)]; norm_num

private lemma stepProb_oneTri_three {B : Finset OneSidedTriVertex} {u : OneSidedTriVertex}
    {a b c w : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAvail : availableNeighbors oneSidedTriangularLadder B u =
      {mkOneTri a, mkOneTri b, mkOneTri c}) (hw : w = a ∨ w = b ∨ w = c) :
    stepProb oneSidedTriangularLadder 1 B u (mkOneTri w) = 1 / 3 := by
  have hm : mkOneTri w ∈ ({mkOneTri a, mkOneTri b, mkOneTri c} : Finset OneSidedTriVertex) := by
    rcases hw with rfl | rfl | rfl <;> simp
  rw [stepProb_unbiased, hAvail, ite_eq_left_iff.mpr (fun h ↦ (h hm).elim),
    Finset.card_insert_of_notMem (by simp [mkOneTri_ne hab, mkOneTri_ne hac]),
    Finset.card_pair (mkOneTri_ne hbc)]; norm_num

private def topRunBarrier (n : ℕ) : Finset OneSidedTriVertex :=
  (Finset.range n).image (fun k ↦ mkOneTri (2 * k + 1))

private lemma mem_topRunBarrier_iff {n : ℕ} {v : OneSidedTriVertex} :
    v ∈ topRunBarrier n ↔ ∃ k < n, v = mkOneTri (2 * k + 1) := by
  simp only [topRunBarrier, Finset.mem_image, Finset.mem_range, eq_comm]

private lemma insert_topRunBarrier (n : ℕ) :
    insert (mkOneTri (2 * n + 1)) (topRunBarrier n) = topRunBarrier (n + 1) := by
  ext v; simp only [Finset.mem_insert, mem_topRunBarrier_iff]
  exact ⟨fun h ↦ h.elim (fun r ↦ ⟨n, by omega, r⟩) fun ⟨k, hk, r⟩ ↦ ⟨k, by omega, r⟩,
    fun ⟨k, hk, r⟩ ↦ if hkn : k = n then Or.inl (hkn ▸ r) else Or.inr ⟨k, by omega, r⟩⟩

private lemma mkOneTri_mem_topRunBarrier_iff {n b : ℕ} :
    mkOneTri b ∈ topRunBarrier n ↔ b % 2 = 1 ∧ b < 2 * n := by
  rw [mem_topRunBarrier_iff]
  refine ⟨fun ⟨k, hk, hEq⟩ ↦ by have := mkOneTri_inj hEq; omega, fun ⟨hodd, hlt⟩ ↦ ?_⟩
  exact ⟨b / 2, by omega, congrArg mkOneTri (by omega)⟩

private lemma avail_topRunBarrier_odd (n : ℕ) :
    availableNeighbors oneSidedTriangularLadder (topRunBarrier n) (mkOneTri (2 * n + 1)) =
      {mkOneTri (2 * n), mkOneTri (2 * n + 2), mkOneTri (2 * n + 3)} := by
  simpa using avail_oneTri_eq (S := {2 * n, 2 * n + 2, 2 * n + 3}) fun b ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, mkOneTri_mem_topRunBarrier_iff]; omega

private lemma avail_topRunBarrier_su (n : ℕ) :
    availableNeighbors oneSidedTriangularLadder (topRunBarrier (n + 1)) (mkOneTri (2 * n + 2)) =
      {mkOneTri (2 * n), mkOneTri (2 * n + 3), mkOneTri (2 * n + 4)} := by
  simpa using avail_oneTri_eq (S := {2 * n, 2 * n + 3, 2 * n + 4}) fun b ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, mkOneTri_mem_topRunBarrier_iff]; omega

private lemma avail_topRunBarrier_sd (n : ℕ) :
    availableNeighbors oneSidedTriangularLadder (topRunBarrier (n + 2)) (mkOneTri (2 * n + 2)) =
      {mkOneTri (2 * n), mkOneTri (2 * n + 4)} := by
  simpa using avail_oneTri_eq (S := {2 * n, 2 * n + 4}) fun b ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, mkOneTri_mem_topRunBarrier_iff]; omega

/-- Walk of `n` consecutive `E` steps along the top row of `Δ*_∞` starting at `wideCorner`
(`(1, 1)`) and ending at `mkOneTri (2 * n + 1)`. -/
def triEastRun : ∀ n : ℕ, oneSidedTriangularLadder.Walk wideCorner (mkOneTri (2 * n + 1))
  | 0 => .nil
  | n + 1 => (triEastRun n).append (.cons (adj_oneTri_east (2 * n + 1)) .nil)

@[simp] lemma triEastRun_length (n : ℕ) : (triEastRun n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [triEastRun, ih]

private lemma support_triEastRun_succ (n : ℕ) :
    (triEastRun (n + 1)).support = (triEastRun n).support ++ [mkOneTri (2 * n + 3)] := by
  simp [triEastRun, SimpleGraph.Walk.support_append]

private lemma mem_support_triEastRun {n : ℕ} {v : OneSidedTriVertex} :
    v ∈ (triEastRun n).support ↔ ∃ k ≤ n, v = mkOneTri (2 * k + 1) := by
  induction n with
  | zero =>
    change v ∈ (.nil : oneSidedTriangularLadder.Walk wideCorner wideCorner).support ↔ _; simp
  | succ n ih =>
    rw [support_triEastRun_succ, List.mem_append, List.mem_singleton, ih]
    exact ⟨fun h ↦ h.elim (fun ⟨k, hk, r⟩ ↦ ⟨k, by omega, r⟩) fun r ↦ ⟨n + 1, le_rfl, r⟩,
      fun ⟨k, hk, r⟩ ↦
        if hkn : k = n + 1 then Or.inr (r.trans (congrArg mkOneTri (by omega)))
        else Or.inl ⟨k, by omega, r⟩⟩

private lemma dropLast_toFinset_triEastRun (n : ℕ) :
    (triEastRun n).support.dropLast.toFinset = topRunBarrier n := by
  induction n with
  | zero =>
    change (.nil : oneSidedTriangularLadder.Walk wideCorner wideCorner).support.dropLast.toFinset =
      topRunBarrier 0; simp [topRunBarrier]
  | succ n _ =>
    ext v; rw [support_triEastRun_succ, List.dropLast_concat, List.mem_toFinset,
      mem_support_triEastRun, mem_topRunBarrier_iff]
    exact ⟨fun ⟨k, hk, r⟩ ↦ ⟨k, by omega, r⟩, fun ⟨k, hk, r⟩ ↦ ⟨k, by omega, r⟩⟩

lemma triEastRun_isPath (n : ℕ) : (triEastRun n).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  induction n with
  | zero =>
    change (.nil : oneSidedTriangularLadder.Walk wideCorner wideCorner).support.Nodup; simp
  | succ n ih =>
    rw [support_triEastRun_succ, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst hxy
    obtain ⟨k, hk, hEq⟩ := mem_support_triEastRun.mp hx
    have := mkOneTri_inj hEq; omega

lemma walkProb_triEastRun (n : ℕ) :
    walkProb oneSidedTriangularLadder 1 ∅ (triEastRun n) = 1 / 3 ^ n := by
  induction n with
  | zero =>
    change walkProb oneSidedTriangularLadder 1 ∅
      (.nil : oneSidedTriangularLadder.Walk wideCorner wideCorner) = 1 / 3 ^ 0; simp
  | succ n ih =>
    rw [triEastRun, walkProb_append, ih, Finset.empty_union, dropLast_toFinset_triEastRun,
      walkProb_cons, walkProb_nil, mul_one,
      stepProb_oneTri_three (by omega) (by omega) (by omega) (avail_topRunBarrier_odd n)
        (Or.inr (Or.inr rfl)), pow_succ]; ring

/-- Walk of `k` consecutive `W` steps along the bottom row of `Δ*_∞` from `mkOneTri (2 * k)` to
`narrowCorner` (`(0, 0)`). -/
def triWestRun : ∀ k : ℕ, oneSidedTriangularLadder.Walk (mkOneTri (2 * k)) narrowCorner
  | 0 => .nil
  | k + 1 => .cons (adj_oneTri_west (2 * k)) (triWestRun k)

@[simp] lemma triWestRun_length (k : ℕ) : (triWestRun k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [triWestRun, ih]

private lemma avail_forced_west {B : Finset OneSidedTriVertex} {j : ℕ}
    (h1 : mkOneTri (2 * j + 1) ∈ B) (h3 : mkOneTri (2 * j + 3) ∈ B)
    (h4 : mkOneTri (2 * j + 4) ∈ B) (h0 : mkOneTri (2 * j) ∉ B) :
    availableNeighbors oneSidedTriangularLadder B (mkOneTri (2 * (j + 1))) =
      {mkOneTri (2 * j)} := by
  change availableNeighbors oneSidedTriangularLadder B (mkOneTri (2 * j + 2)) = _
  simpa using avail_oneTri_eq (a := 2 * j + 2) (S := {2 * j}) fun b ↦ by
    simp only [Finset.mem_singleton]
    refine ⟨by rintro rfl; exact ⟨by omega, h0⟩, fun ⟨_, hbB⟩ ↦ ?_⟩
    rcases show b = 2 * j ∨ b = 2 * j + 1 ∨ b = 2 * j + 3 ∨ b = 2 * j + 4 by omega with
      rfl | rfl | rfl | rfl <;>
        first | rfl | exact (hbB h1).elim | exact (hbB h3).elim | exact (hbB h4).elim

private lemma walkProb_triWestRun (k : ℕ) : ∀ B : Finset OneSidedTriVertex,
    (∀ j < k, mkOneTri (2 * j + 1) ∈ B ∧ mkOneTri (2 * j + 3) ∈ B) → mkOneTri (2 * k + 2) ∈ B →
    (∀ j ≤ k, mkOneTri (2 * j) ∉ B) → walkProb oneSidedTriangularLadder 1 B (triWestRun k) = 1 := by
  induction k with
  | zero =>
    intro B _ _ _; change walkProb oneSidedTriangularLadder 1 B
      (.nil : oneSidedTriangularLadder.Walk narrowCorner narrowCorner) = 1; simp
  | succ j ih =>
    intro B hOdd hRight hEven
    have hAvail := avail_forced_west (hOdd j (by omega)).1 (hOdd j (by omega)).2
      (by simpa [show 2 * j + 4 = 2 * (j + 1) + 2 by omega] using hRight) (hEven j (by omega))
    rw [triWestRun, walkProb_cons,
      stepProb_singleton oneSidedTriangularLadder zero_lt_one B _ _ hAvail, one_mul]
    exact ih _ (fun i hi ↦ ⟨Finset.mem_insert_of_mem (hOdd i (by omega)).1,
        Finset.mem_insert_of_mem (hOdd i (by omega)).2⟩) (Finset.mem_insert_self _ _)
      fun i hi hmem ↦ (Finset.mem_insert.mp hmem).elim
        (fun hEq ↦ by have := mkOneTri_inj hEq; omega) (hEven i (by omega))

private lemma isTrapped_triWestRun (k : ℕ) : ∀ B : Finset OneSidedTriVertex,
    mkOneTri 1 ∈ B → mkOneTri (2 * k + 2) ∈ B → (∀ j ≤ k, mkOneTri (2 * j) ∉ B) →
    IsTrapped oneSidedTriangularLadder B (triWestRun k) := by
  induction k with
  | zero =>
    intro B h1 h2 hEven
    change IsTrapped oneSidedTriangularLadder B
      (.nil : oneSidedTriangularLadder.Walk narrowCorner narrowCorner)
    rw [isTrapped_nil_iff]
    refine ⟨hEven 0 le_rfl, Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_⟩
    rw [← mkOneTri_zero, mem_avail_oneTri] at hv; obtain ⟨b, hb, _, hbB⟩ := hv
    rcases show b = 1 ∨ b = 2 by omega with rfl | rfl <;> [exact hbB h1; exact hbB h2]
  | succ j ih =>
    intro B h1 hRight hEven; rw [triWestRun, isTrapped_cons_iff]
    refine ⟨hEven (j + 1) le_rfl, ih _ (Finset.mem_insert_of_mem h1) (Finset.mem_insert_self _ _)
      fun i hi hmem ↦ (Finset.mem_insert.mp hmem).elim
        (fun hEq ↦ by have := mkOneTri_inj hEq; omega) (hEven i (by omega))⟩

private lemma isPath_append_two {m b c : ℕ} (hb : Even b) (hbc : b ≠ c)
    (hc : ∀ k ≤ m, c ≠ 2 * k + 1)
    (h1 : oneSidedTriangularLadder.Adj (mkOneTri (2 * m + 1)) (mkOneTri b))
    (h2 : oneSidedTriangularLadder.Adj (mkOneTri b) (mkOneTri c)) :
    ((triEastRun m).append (.cons h1 (.cons h2 .nil))).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
  rw [List.nodup_append]
  refine ⟨(SimpleGraph.Walk.isPath_def _).mp (triEastRun_isPath m),
    by simp [mkOneTri_ne hbc], fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := mem_support_triEastRun.mp hx; obtain ⟨r, rfl⟩ := hb
  rcases List.mem_cons.mp hy with rfl | hy'
  · have := mkOneTri_inj hxy; omega
  · rcases List.mem_cons.mp hy' with rfl | hfalse
    · exact hc k hk (mkOneTri_inj hxy).symm
    · exact List.not_mem_nil hfalse

private lemma isTrapped_eastRun_hook {m n : ℕ}
    (h1 : oneSidedTriangularLadder.Adj (mkOneTri (2 * m + 1)) (mkOneTri (2 * n + 2))) :
    IsTrapped oneSidedTriangularLadder ∅
      ((triEastRun m).append (.cons h1 (.cons (adj_oneTri_west (2 * n)) (triWestRun n)))) := by
  rw [isTrapped_append_iff]
  refine ⟨triEastRun_isPath m, fun _ _ ↦ Finset.notMem_empty _, ?_⟩
  rw [Finset.empty_union, dropLast_toFinset_triEastRun, isTrapped_cons_iff, insert_topRunBarrier m]
  refine ⟨by rw [mkOneTri_mem_topRunBarrier_iff]; omega, ?_⟩
  rw [isTrapped_cons_iff]
  refine ⟨by rw [mkOneTri_mem_topRunBarrier_iff]; omega,
    isTrapped_triWestRun n _
      (Finset.mem_insert_of_mem (by rw [mkOneTri_mem_topRunBarrier_iff]; omega))
      (Finset.mem_insert_self _ _) fun j _ hmem ↦ (Finset.mem_insert.mp hmem).elim
        (fun hEq ↦ by have := mkOneTri_inj hEq; omega)
        (by rw [mkOneTri_mem_topRunBarrier_iff]; omega)⟩

private lemma walkProb_eastRun_su (n : ℕ) {v : OneSidedTriVertex}
    (q : oneSidedTriangularLadder.Walk (mkOneTri (2 * n + 2)) v) :
    walkProb oneSidedTriangularLadder 1 ∅
      ((triEastRun n).append (.cons (adj_oneTri_step_right (2 * n + 1)) q)) =
      (1 / 3 ^ (n + 1)) * walkProb oneSidedTriangularLadder 1 (topRunBarrier (n + 1)) q := by
  rw [walkProb_append, walkProb_triEastRun, Finset.empty_union, dropLast_toFinset_triEastRun,
    walkProb_cons, insert_topRunBarrier,
    stepProb_oneTri_three (by omega) (by omega) (by omega) (avail_topRunBarrier_odd n)
      (Or.inr (Or.inl rfl)), pow_succ]; ring

private lemma walkProb_eastRun_sd (n : ℕ) {v : OneSidedTriVertex}
    (q : oneSidedTriangularLadder.Walk (mkOneTri (2 * n + 2)) v) :
    walkProb oneSidedTriangularLadder 1 ∅
      ((triEastRun (n + 1)).append (.cons (adj_oneTri_step_left (2 * n + 2)) q)) =
      (1 / 3 ^ (n + 2)) * walkProb oneSidedTriangularLadder 1 (topRunBarrier (n + 2)) q := by
  have hs1 : stepProb oneSidedTriangularLadder 1 (topRunBarrier (n + 1))
      (mkOneTri (2 * (n + 1) + 1)) (mkOneTri (2 * n + 2)) = 1 / 3 :=
    stepProb_oneTri_three (by omega) (by omega) (by omega) (avail_topRunBarrier_odd (n + 1))
      (Or.inl rfl)
  rw [walkProb_append, walkProb_triEastRun, Finset.empty_union, dropLast_toFinset_triEastRun,
    walkProb_cons, insert_topRunBarrier (n + 1), hs1, pow_succ]; ring

private lemma walkProb_westStep_run {m n : ℕ} (hmn : n ≤ m) :
    walkProb oneSidedTriangularLadder 1 (insert (mkOneTri (2 * n + 2)) (topRunBarrier (m + 1)))
      (triWestRun n) = 1 :=
  walkProb_triWestRun n _
    (fun j hj ↦ ⟨Finset.mem_insert_of_mem (by rw [mkOneTri_mem_topRunBarrier_iff]; omega),
      Finset.mem_insert_of_mem (by rw [mkOneTri_mem_topRunBarrier_iff]; omega)⟩)
    (Finset.mem_insert_self _ _) fun j _ hmem ↦ (Finset.mem_insert.mp hmem).elim
      (fun hEq ↦ by have := mkOneTri_inj hEq; omega)
      (by rw [mkOneTri_mem_topRunBarrier_iff]; omega)

/-- The upward twist walk `T^u_n = E^n S_u E` on `Δ*_∞` starting at `wideCorner` (`n : ℕ`). -/
def triUpTwistWalk (n : ℕ) : oneSidedTriangularLadder.Walk wideCorner (mkOneTri (2 * n + 4)) :=
  (triEastRun n).append
    (.cons (adj_oneTri_step_right (2 * n + 1)) (.cons (adj_oneTri_east (2 * n + 2)) .nil))

@[simp] theorem triUpTwistWalk_length (n : ℕ) : (triUpTwistWalk n).length = n + 2 := by
  simp [triUpTwistWalk]
theorem triUpTwistWalk_isPath (n : ℕ) : (triUpTwistWalk n).IsPath :=
  isPath_append_two ⟨n + 1, by omega⟩ (by omega) (fun _ _ ↦ by omega) _ _
theorem walkProb_triUpTwistWalk (n : ℕ) :
    walkProb oneSidedTriangularLadder 1 ∅ (triUpTwistWalk n) = 1 / 3 ^ (n + 2) := by
  rw [triUpTwistWalk, walkProb_eastRun_su, walkProb_cons, walkProb_nil, mul_one,
    stepProb_oneTri_three (by omega) (by omega) (by omega) (avail_topRunBarrier_su n)
      (Or.inr (Or.inr rfl)), pow_succ]; ring

/-- The crooked walk `C_n = E^n S_u N_u` on `Δ*_∞` starting at `wideCorner` (`n : ℕ`). -/
def triCrookedWalk (n : ℕ) : oneSidedTriangularLadder.Walk wideCorner (mkOneTri (2 * n + 3)) :=
  (triEastRun n).append
    (.cons (adj_oneTri_step_right (2 * n + 1)) (.cons (adj_oneTri_step_right (2 * n + 2)) .nil))

@[simp] theorem triCrookedWalk_length (n : ℕ) : (triCrookedWalk n).length = n + 2 := by
  simp [triCrookedWalk]
theorem triCrookedWalk_isPath (n : ℕ) : (triCrookedWalk n).IsPath :=
  isPath_append_two ⟨n + 1, by omega⟩ (by omega) (fun _ _ ↦ by omega) _ _
theorem walkProb_triCrookedWalk (n : ℕ) :
    walkProb oneSidedTriangularLadder 1 ∅ (triCrookedWalk n) = 1 / 3 ^ (n + 2) := by
  rw [triCrookedWalk, walkProb_eastRun_su, walkProb_cons, walkProb_nil, mul_one,
    stepProb_oneTri_three (by omega) (by omega) (by omega) (avail_topRunBarrier_su n)
      (Or.inr (Or.inl rfl)), pow_succ]; ring

/-- The upward hook walk `H^u_n = E^n S_u W^(n+1)` on `Δ*_∞` starting at `wideCorner` (`n : ℕ`). -/
def triUpHookWalk (n : ℕ) : oneSidedTriangularLadder.Walk wideCorner narrowCorner :=
  (triEastRun n).append
    (.cons (adj_oneTri_step_right (2 * n + 1)) (.cons (adj_oneTri_west (2 * n)) (triWestRun n)))

@[simp] theorem triUpHookWalk_length (n : ℕ) : (triUpHookWalk n).length = 2 * n + 2 := by
  simp [triUpHookWalk]; omega
theorem triUpHookWalk_isTrapped (n : ℕ) :
    IsTrapped oneSidedTriangularLadder ∅ (triUpHookWalk n) := isTrapped_eastRun_hook _
theorem triUpHookWalk_isPath (n : ℕ) : (triUpHookWalk n).IsPath :=
  ((isTrapped_iff oneSidedTriangularLadder).mp (triUpHookWalk_isTrapped n)).1
theorem walkProb_triUpHookWalk (n : ℕ) :
    walkProb oneSidedTriangularLadder 1 ∅ (triUpHookWalk n) = 1 / 3 ^ (n + 2) := by
  rw [triUpHookWalk, walkProb_eastRun_su, walkProb_cons,
    stepProb_oneTri_three (by omega) (by omega) (by omega) (avail_topRunBarrier_su n) (Or.inl rfl),
    walkProb_westStep_run le_rfl, mul_one, pow_succ]; ring

/-- The downward twist walk `T^d_n = E^(n+1) S_d E` on `Δ*_∞` starting at `wideCorner` (`n : ℕ`). -/
def triDownTwistWalk (n : ℕ) : oneSidedTriangularLadder.Walk wideCorner (mkOneTri (2 * n + 4)) :=
  (triEastRun (n + 1)).append
    (.cons (adj_oneTri_step_left (2 * n + 2)) (.cons (adj_oneTri_east (2 * n + 2)) .nil))

@[simp] theorem triDownTwistWalk_length (n : ℕ) : (triDownTwistWalk n).length = n + 3 := by
  simp [triDownTwistWalk]
theorem triDownTwistWalk_isPath (n : ℕ) : (triDownTwistWalk n).IsPath :=
  isPath_append_two ⟨n + 1, by omega⟩ (by omega) (fun _ _ ↦ by omega) _ _
theorem walkProb_triDownTwistWalk (n : ℕ) :
    walkProb oneSidedTriangularLadder 1 ∅ (triDownTwistWalk n) = 1 / (2 * 3 ^ (n + 2)) := by
  rw [triDownTwistWalk, walkProb_eastRun_sd, walkProb_cons, walkProb_nil, mul_one,
    stepProb_oneTri_two (by omega) (avail_topRunBarrier_sd n) (Or.inr rfl)]; ring

/-- The downward hook walk `H^d_n = E^(n+1) S_d W^(n+1)` on `Δ*_∞` starting at `wideCorner`
(`n : ℕ`). -/
def triDownHookWalk (n : ℕ) : oneSidedTriangularLadder.Walk wideCorner narrowCorner :=
  (triEastRun (n + 1)).append
    (.cons (adj_oneTri_step_left (2 * n + 2)) (.cons (adj_oneTri_west (2 * n)) (triWestRun n)))

@[simp] theorem triDownHookWalk_length (n : ℕ) : (triDownHookWalk n).length = 2 * n + 3 := by
  simp [triDownHookWalk]; omega
theorem triDownHookWalk_isTrapped (n : ℕ) :
    IsTrapped oneSidedTriangularLadder ∅ (triDownHookWalk n) := isTrapped_eastRun_hook _
theorem triDownHookWalk_isPath (n : ℕ) : (triDownHookWalk n).IsPath :=
  ((isTrapped_iff oneSidedTriangularLadder).mp (triDownHookWalk_isTrapped n)).1
theorem walkProb_triDownHookWalk (n : ℕ) :
    walkProb oneSidedTriangularLadder 1 ∅ (triDownHookWalk n) = 1 / (2 * 3 ^ (n + 2)) := by
  rw [triDownHookWalk, walkProb_eastRun_sd, walkProb_cons,
    stepProb_oneTri_two (by omega) (avail_topRunBarrier_sd n) (Or.inl rfl),
    walkProb_westStep_run (Nat.le_succ n), mul_one]; ring

/-! ### 4. Precursor Probability Sequences and Ordinary Generating Functions -/

/-- Probability `t^u_ℓ` of initial segment `T^u_n` of length `ℓ` from `wideCorner` on `Δ*_∞`. -/
noncomputable def triUpTwistProb (ℓ : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (ℓ + 1), if (triUpTwistWalk n).length = ℓ then
    walkProb oneSidedTriangularLadder 1 ∅ (triUpTwistWalk n) else 0
theorem triUpTwistProb_def (ℓ : ℕ) :
    triUpTwistProb ℓ = ∑ n ∈ Finset.range (ℓ + 1), if (triUpTwistWalk n).length = ℓ then
      walkProb oneSidedTriangularLadder 1 ∅ (triUpTwistWalk n) else 0 := by rfl

/-- Probability `c_ℓ` of initial segment `C_n` of length `ℓ` from `wideCorner` on `Δ*_∞`. -/
noncomputable def triCrookedProb (ℓ : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (ℓ + 1), if (triCrookedWalk n).length = ℓ then
    walkProb oneSidedTriangularLadder 1 ∅ (triCrookedWalk n) else 0
theorem triCrookedProb_def (ℓ : ℕ) :
    triCrookedProb ℓ = ∑ n ∈ Finset.range (ℓ + 1), if (triCrookedWalk n).length = ℓ then
      walkProb oneSidedTriangularLadder 1 ∅ (triCrookedWalk n) else 0 := by rfl

/-- Probability `h^u_ℓ` of upward hook `H^u_n` of length `ℓ` from `wideCorner` on `Δ*_∞`. -/
noncomputable def triUpHookProb (ℓ : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (ℓ + 1), if (triUpHookWalk n).length = ℓ then
    walkProb oneSidedTriangularLadder 1 ∅ (triUpHookWalk n) else 0
theorem triUpHookProb_def (ℓ : ℕ) :
    triUpHookProb ℓ = ∑ n ∈ Finset.range (ℓ + 1), if (triUpHookWalk n).length = ℓ then
      walkProb oneSidedTriangularLadder 1 ∅ (triUpHookWalk n) else 0 := by rfl

/-- Probability `t^d_ℓ` of initial segment `T^d_n` of length `ℓ` from `wideCorner` on `Δ*_∞`. -/
noncomputable def triDownTwistProb (ℓ : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (ℓ + 1), if (triDownTwistWalk n).length = ℓ then
    walkProb oneSidedTriangularLadder 1 ∅ (triDownTwistWalk n) else 0
theorem triDownTwistProb_def (ℓ : ℕ) :
    triDownTwistProb ℓ = ∑ n ∈ Finset.range (ℓ + 1), if (triDownTwistWalk n).length = ℓ then
      walkProb oneSidedTriangularLadder 1 ∅ (triDownTwistWalk n) else 0 := by rfl

/-- Probability `h^d_ℓ` of downward hook `H^d_n` of length `ℓ` from `wideCorner` on `Δ*_∞`. -/
noncomputable def triDownHookProb (ℓ : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (ℓ + 1), if (triDownHookWalk n).length = ℓ then
    walkProb oneSidedTriangularLadder 1 ∅ (triDownHookWalk n) else 0
theorem triDownHookProb_def (ℓ : ℕ) :
    triDownHookProb ℓ = ∑ n ∈ Finset.range (ℓ + 1), if (triDownHookWalk n).length = ℓ then
      walkProb oneSidedTriangularLadder 1 ∅ (triDownHookWalk n) else 0 := by rfl

private lemma sum_range_len_eq {ℓ m d : ℕ} {P : Prop} [Decidable P] (w : ℕ → ℝ) (v : ℝ)
    (hd : 0 < d) (hiff : P ↔ ∃ k, d * k + m = ℓ) (hval : ∀ k, d * k + m = ℓ → w k = v) :
    (∑ n ∈ Finset.range (ℓ + 1), if d * n + m = ℓ then w n else 0) = if P then v else 0 := by
  split_ifs with hP
  · obtain ⟨k, hk⟩ := hiff.mp hP
    rw [Finset.sum_eq_single k]
    · simp [hk, hval k hk]
    · intro n _ hn
      simp [show d * n + m ≠ ℓ from fun he ↦
        hn (Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel (he.trans hk.symm)))]
    · intro hnot
      have hdk : k ≤ d * k := Nat.le_mul_of_pos_left k hd
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · exact Finset.sum_eq_zero fun n _ ↦ by
      simp [show d * n + m ≠ ℓ from fun he ↦ hP (hiff.mpr ⟨n, he⟩)]

theorem triUpTwistProb_eq (ℓ : ℕ) :
    triUpTwistProb ℓ = if 2 ≤ ℓ then (1 : ℝ) / 3 ^ ℓ else 0 := by
  rw [triUpTwistProb_def]; simp_rw [triUpTwistWalk_length, walkProb_triUpTwistWalk]
  simpa using sum_range_len_eq (m := 2) (d := 1) (P := 2 ≤ ℓ) (fun n ↦ (1 : ℝ) / 3 ^ (n + 2))
    ((1 : ℝ) / 3 ^ ℓ) one_pos ⟨fun _ ↦ ⟨ℓ - 2, by omega⟩, fun ⟨_, _⟩ ↦ by omega⟩
    fun k _ ↦ by rw [show k + 2 = ℓ by omega]

theorem triCrookedProb_eq (ℓ : ℕ) :
    triCrookedProb ℓ = if 2 ≤ ℓ then (1 : ℝ) / 3 ^ ℓ else 0 := by
  rw [triCrookedProb_def]; simp_rw [triCrookedWalk_length, walkProb_triCrookedWalk]
  simpa using sum_range_len_eq (m := 2) (d := 1) (P := 2 ≤ ℓ) (fun n ↦ (1 : ℝ) / 3 ^ (n + 2))
    ((1 : ℝ) / 3 ^ ℓ) one_pos ⟨fun _ ↦ ⟨ℓ - 2, by omega⟩, fun ⟨_, _⟩ ↦ by omega⟩
    fun k _ ↦ by rw [show k + 2 = ℓ by omega]

theorem triUpHookProb_eq (ℓ : ℕ) :
    triUpHookProb ℓ = if 2 ≤ ℓ ∧ Even ℓ then (1 : ℝ) / 3 ^ (ℓ / 2 + 1) else 0 := by
  rw [triUpHookProb_def]; simp_rw [triUpHookWalk_length, walkProb_triUpHookWalk]
  exact sum_range_len_eq (m := 2) (d := 2) (P := 2 ≤ ℓ ∧ Even ℓ) (fun n ↦ (1 : ℝ) / 3 ^ (n + 2))
    ((1 : ℝ) / 3 ^ (ℓ / 2 + 1)) two_pos
    ⟨fun ⟨_, ⟨r, _⟩⟩ ↦ ⟨r - 1, by omega⟩, fun ⟨k, _⟩ ↦ ⟨by omega, ⟨k + 1, by omega⟩⟩⟩
    fun k _ ↦ by rw [show k + 2 = ℓ / 2 + 1 by omega]

theorem triDownTwistProb_eq (ℓ : ℕ) :
    triDownTwistProb ℓ = if 3 ≤ ℓ then (1 : ℝ) / (2 * 3 ^ (ℓ - 1)) else 0 := by
  rw [triDownTwistProb_def]; simp_rw [triDownTwistWalk_length, walkProb_triDownTwistWalk]
  simpa using sum_range_len_eq (m := 3) (d := 1) (P := 3 ≤ ℓ)
    (fun n ↦ (1 : ℝ) / (2 * 3 ^ (n + 2))) ((1 : ℝ) / (2 * 3 ^ (ℓ - 1))) one_pos
    ⟨fun _ ↦ ⟨ℓ - 3, by omega⟩, fun ⟨_, _⟩ ↦ by omega⟩ fun k _ ↦ by rw [show k + 2 = ℓ - 1 by omega]

theorem triDownHookProb_eq (ℓ : ℕ) :
    triDownHookProb ℓ = if 3 ≤ ℓ ∧ Odd ℓ then (1 : ℝ) / (2 * 3 ^ ((ℓ + 1) / 2)) else 0 := by
  rw [triDownHookProb_def]; simp_rw [triDownHookWalk_length, walkProb_triDownHookWalk]
  exact sum_range_len_eq (m := 3) (d := 2) (P := 3 ≤ ℓ ∧ Odd ℓ)
    (fun n ↦ (1 : ℝ) / (2 * 3 ^ (n + 2))) ((1 : ℝ) / (2 * 3 ^ ((ℓ + 1) / 2))) two_pos
    ⟨fun ⟨_, ⟨r, _⟩⟩ ↦ ⟨r - 1, by omega⟩, fun ⟨k, _⟩ ↦ ⟨by omega, ⟨k + 1, by omega⟩⟩⟩
    fun k _ ↦ by rw [show k + 2 = (ℓ + 1) / 2 by omega]

lemma triUpTwistProb_nonneg (ℓ : ℕ) : 0 ≤ triUpTwistProb ℓ := by
  rw [triUpTwistProb_eq]; split_ifs <;> positivity
lemma triCrookedProb_nonneg (ℓ : ℕ) : 0 ≤ triCrookedProb ℓ := by
  rw [triCrookedProb_eq]; split_ifs <;> positivity
lemma triUpHookProb_nonneg (ℓ : ℕ) : 0 ≤ triUpHookProb ℓ := by
  rw [triUpHookProb_eq]; split_ifs <;> positivity
lemma triDownTwistProb_nonneg (ℓ : ℕ) : 0 ≤ triDownTwistProb ℓ := by
  rw [triDownTwistProb_eq]; split_ifs <;> positivity
lemma triDownHookProb_nonneg (ℓ : ℕ) : 0 ≤ triDownHookProb ℓ := by
  rw [triDownHookProb_eq]; split_ifs <;> positivity

private lemma hasSum_precursor_geom {f : ℕ → ℝ} {c x : ℝ} {m d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hx : |x ^ d| < 3) (hzero : ∀ n, (∀ k, n ≠ d * k + m) → f n = 0)
    (heq : ∀ k, f (d * k + m) = 1 / (c * 3 ^ (k + 2))) :
    HasSum (fun ℓ ↦ f ℓ * x ^ ℓ) (x ^ m / (9 * c - 3 * c * x ^ d)) := by
  have hq : |(1 / 3 : ℝ) * x ^ d| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]; linarith
  have hden' : (1 : ℝ) - (1 / 3 : ℝ) * x ^ d ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hden : 9 * c - 3 * c * x ^ d ≠ 0 := by nlinarith [(abs_lt.mp hx).2]
  have hval : (1 / (9 * c)) * x ^ m / (1 - (1 / 3 : ℝ) * x ^ d) =
      x ^ m / (9 * c - 3 * c * x ^ d) := by
    rw [div_eq_div_iff hden' hden,
      show (1 / (9 * c)) * x ^ m * (9 * c - 3 * c * x ^ d) =
        ((9 * c)⁻¹ * (9 * c)) * (x ^ m * (1 - (1 / 3 : ℝ) * x ^ d)) by ring,
      inv_mul_cancel₀ (by positivity), one_mul]
  refine hasSum_step_seq m d hd (fun n hn ↦ by simp [hzero n hn]) ?_; rw [← hval]
  refine (hasSum_geom_shift (a := 1 / (9 * c)) (q := 1 / 3) (x := x) m d hq).congr_fun fun k ↦ ?_
  rw [heq k]; simp only [pow_add, one_div, mul_inv, inv_pow]; ring

/-- Series convergence `HasSum` for the upward twist generating function `T^u(x)`. -/
theorem hasSum_triUpTwist {x : ℝ} (hx : |x| < 3) :
    HasSum (fun ℓ ↦ triUpTwistProb ℓ * x ^ ℓ) (x ^ 2 / (9 - 3 * x)) := by
  simpa using hasSum_precursor_geom (f := triUpTwistProb) (c := 1) (m := 2) (d := 1)
    one_pos one_pos (by simpa using hx)
    (fun n hn ↦ by simp [triUpTwistProb_eq, show ¬ 2 ≤ n from fun h ↦ hn (n - 2) (by omega)])
    (fun k ↦ by simp [triUpTwistProb_eq])

/-- Ordinary generating function `T^u(x) = x ^ 2 / (9 - 3 * x)` for upward twist segments. -/
theorem triUpTwist_ogf {x : ℝ} (hx : |x| < 3) :
    ∑' ℓ, triUpTwistProb ℓ * x ^ ℓ = x ^ 2 / (9 - 3 * x) := (hasSum_triUpTwist hx).tsum_eq

/-- Series convergence `HasSum` for the crooked generating function `C(x)`. -/
theorem hasSum_triCrooked {x : ℝ} (hx : |x| < 3) :
    HasSum (fun ℓ ↦ triCrookedProb ℓ * x ^ ℓ) (x ^ 2 / (9 - 3 * x)) :=
  (hasSum_triUpTwist hx).congr_fun fun ℓ ↦ by rw [triCrookedProb_eq, triUpTwistProb_eq]

/-- Ordinary generating function `C(x) = x ^ 2 / (9 - 3 * x)` for crooked segments. -/
theorem triCrooked_ogf {x : ℝ} (hx : |x| < 3) :
    ∑' ℓ, triCrookedProb ℓ * x ^ ℓ = x ^ 2 / (9 - 3 * x) := (hasSum_triCrooked hx).tsum_eq

/-- Series convergence `HasSum` for the upward hook generating function `H^u(x)`. -/
theorem hasSum_triUpHook {x : ℝ} (hx : |x ^ 2| < 3) :
    HasSum (fun ℓ ↦ triUpHookProb ℓ * x ^ ℓ) (x ^ 2 / (9 - 3 * x ^ 2)) := by
  simpa using hasSum_precursor_geom (f := triUpHookProb) (c := 1) (m := 2) (d := 2) one_pos two_pos
    hx (fun n hn ↦ by
      have hnot : ¬ (2 ≤ n ∧ Even n) := by rintro ⟨_, ⟨r, _⟩⟩; exact hn (r - 1) (by omega)
      simp [triUpHookProb_eq, hnot])
    (fun k ↦ by
      have hc : 2 ≤ 2 * k + 2 ∧ Even (2 * k + 2) := ⟨by omega, ⟨k + 1, by omega⟩⟩
      simp [triUpHookProb_eq, hc])

/-- Ordinary generating function `H^u(x) = x ^ 2 / (9 - 3 * x ^ 2)` for upward hook segments. -/
theorem triUpHook_ogf {x : ℝ} (hx : |x ^ 2| < 3) :
    ∑' ℓ, triUpHookProb ℓ * x ^ ℓ = x ^ 2 / (9 - 3 * x ^ 2) := (hasSum_triUpHook hx).tsum_eq

/-- Series convergence `HasSum` for the downward twist generating function `T^d(x)`. -/
theorem hasSum_triDownTwist {x : ℝ} (hx : |x| < 3) :
    HasSum (fun ℓ ↦ triDownTwistProb ℓ * x ^ ℓ) (x ^ 3 / (18 - 6 * x)) := by
  convert hasSum_precursor_geom (f := triDownTwistProb) (c := 2) (m := 3) (d := 1) two_pos one_pos
    (by simpa using hx)
    (fun n hn ↦ by simp [triDownTwistProb_eq, show ¬ 3 ≤ n from fun h ↦ hn (n - 3) (by omega)])
    (fun k ↦ by simp [triDownTwistProb_eq]) using 1; ring

/-- Ordinary generating function `T^d(x) = x ^ 3 / (18 - 6 * x)` for downward twist segments. -/
theorem triDownTwist_ogf {x : ℝ} (hx : |x| < 3) :
    ∑' ℓ, triDownTwistProb ℓ * x ^ ℓ = x ^ 3 / (18 - 6 * x) := (hasSum_triDownTwist hx).tsum_eq

/-- Series convergence `HasSum` for the downward hook generating function `H^d(x)`. -/
theorem hasSum_triDownHook {x : ℝ} (hx : |x ^ 2| < 3) :
    HasSum (fun ℓ ↦ triDownHookProb ℓ * x ^ ℓ) (x ^ 3 / (18 - 6 * x ^ 2)) := by
  convert hasSum_precursor_geom (f := triDownHookProb) (c := 2) (m := 3) (d := 2) two_pos two_pos hx
    (fun n hn ↦ by
      have hnot : ¬ (3 ≤ n ∧ Odd n) := by rintro ⟨_, ⟨r, _⟩⟩; exact hn (r - 1) (by omega)
      simp [triDownHookProb_eq, hnot])
    (fun k ↦ by
      have hc : 3 ≤ 2 * k + 3 ∧ Odd (2 * k + 3) := ⟨by omega, ⟨k + 1, by omega⟩⟩
      simp [triDownHookProb_eq, hc, show (2 * k + 3 + 1) / 2 = k + 2 by omega]) using 1; ring

/-- Ordinary generating function `H^d(x) = x ^ 3 / (18 - 6 * x ^ 2)` for downward hook segments. -/
theorem triDownHook_ogf {x : ℝ} (hx : |x ^ 2| < 3) :
    ∑' ℓ, triDownHookProb ℓ * x ^ ℓ = x ^ 3 / (18 - 6 * x ^ 2) := (hasSum_triDownHook hx).tsum_eq

end Papers.arxiv_2207_00539
