module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Combinatorial
   Polyhedron Can Unfold with Overlap", arXiv:2212.14721 (v2), https://arxiv.org/abs/2212.14721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2212_14721.PolyhedralScaling

/-!
# Dual Uncut Trees, Global Corner Orientation, and Existence of Isometric Planar Edge-Unfoldings

Formalizes the dual uncut spanning tree theorem, global 3D corner orientation consistency across
all darts of a metric convex polyhedron, and the existence of an isometric planar edge-unfolding
`IsPlanarUnfolding R T ι` for any spanning cut-tree `T ≤ M.graph` (`arXiv:2212.14721v2`,
Sections 1–2, Step (9)) in Lean with standard Lean axioms:

## Main declarations

* `Papers.arxiv_2212_14721.dualCutCompl_isTree`: for any combinatorial polyhedral map
  `M : SimpleGraph.PolyhedralMap D` and any spanning tree `T ≤ M.graph`, the complementary dual
  uncut graph `dualCutCompl M T` on `M.Face` is a tree.
* `Papers.arxiv_2212_14721.cross3D`, `Papers.arxiv_2212_14721.det3D`:
  the 3D vector cross product and scalar triple product on `EuclideanSpace ℝ (Fin 3)`, together
  with the four-vector orthogonal triple-product identity `det3D_cross3D_inner_identity`.
* `Papers.arxiv_2212_14721.PolyhedralRealization.cornerOrient`,
  `Papers.arxiv_2212_14721.PolyhedralRealization.exists_orientSign`:
  the 3D corner orientation `det3D (R.prevCornerVec d) (R.nextCornerVec d) (R.f (M.faceOf d))`
  and proof that a single global sign `s ∈ {1, -1}` makes `0 < s * R.cornerOrient d` at every
  dart `d : D`.
* `Papers.arxiv_2212_14721.exists_isPlanarUnfolding`: every metric convex polyhedral realization
  `R : PolyhedralRealization M` and every spanning cut-tree `T ≤ M.graph` admit an isometric
  planar edge-unfolding `ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)`
  satisfying `IsPlanarUnfolding R T ι`.

## Source correspondence

Corresponds to `AlwaysOverlap.tex`, Section 1 (lines 135–139) and
Section 2 Algorithm 1 Step (9) (lines 178–179, 279).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open scoped RealInnerProductSpace
open SimpleGraph Equiv Equiv.Perm TauCeti

section UnfoldingExistence

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Dual Uncut Spanning Tree (`dualCutCompl_isTree`) -/

private theorem inv_sameCycle_iff {D : Type} [Fintype D] (M : PolyhedralMap D) {d e : D} :
    M.inv.SameCycle d e ↔ e = d ∨ e = M.inv d := by
  constructor
  · rintro ⟨k, rfl⟩
    have hz : ∀ n : ℕ, (M.inv ^ n) d = d ∨ (M.inv ^ n) d = M.inv d := fun n ↦ by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (congrArg M.inv h)
        · exact Or.inl (by rw [h, M.inv_inv])
    have hk : M.inv ^ k = M.inv ^ Int.natAbs k := by
      rcases Int.natAbs_eq k with h | h
      · conv_lhs => rw [h, zpow_natCast]
      · conv_lhs => rw [h, zpow_neg, zpow_natCast]
        have hinv_eq : M.inv⁻¹ = M.inv := Equiv.ext fun x ↦ M.inv.injective (by simp [M.inv_inv])
        rw [← inv_pow, hinv_eq]
    rw [hk]
    exact hz k.natAbs
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.rfl
    · exact ⟨1, by simp⟩

/-- If `T ≤ M.graph` is a spanning tree of a combinatorial polyhedral map `M`, then the dual
uncut graph `dualCutCompl M T` on `M.Face` is a tree. -/
theorem dualCutCompl_isTree {D : Type} [Fintype D] (M : PolyhedralMap D)
    {T : SimpleGraph M.Vert} (hT_le : T ≤ M.graph) (hT : T.IsTree) :
    (dualCutCompl M T).IsTree := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype (dartVert M.inv) := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let : Fintype (dualCutCompl M T).edgeSet := Fintype.ofFinite (dualCutCompl M T).edgeSet
  let φRaw : D → T.edgeSet ⊕ (dualCutCompl M T).edgeSet := fun d ↦
    if hcut : isCutDart M T d then
      Sum.inl ⟨s(M.vertOf d, M.vertOf (M.inv d)), by simpa [mem_edgeSet, isCutDart_iff] using hcut⟩
    else
      Sum.inr ⟨s(M.faceOf d, M.faceOf (M.inv d)), by
        rw [mem_edgeSet, dualCutCompl_adj]
        exact ⟨fun hEq ↦ M.dual_no_loops d (M.faceOf_eq_iff.mp hEq), d, hcut, rfl, rfl⟩⟩
  have hφ_wd : ∀ d e : D, M.inv.SameCycle d e → φRaw d = φRaw e := by
    intro d e hsc
    rcases (inv_sameCycle_iff M).mp hsc with rfl | rfl
    · rfl
    · dsimp only [φRaw]
      by_cases hcut : isCutDart M T d
      · have hcut' : isCutDart M T (M.inv d) := (isCutDart_inv M T d).mpr hcut
        simp only [hcut, hcut', ↓reduceDIte]
        congr 1; apply Subtype.ext; dsimp only
        rw [M.inv_inv, Sym2.eq_swap]
      · have hcut' : ¬ isCutDart M T (M.inv d) := mt (isCutDart_inv M T d).mp hcut
        simp only [hcut, hcut', ↓reduceDIte]
        congr 1; apply Subtype.ext; dsimp only
        rw [M.inv_inv, Sym2.eq_swap]
  let φ : dartVert M.inv → T.edgeSet ⊕ (dualCutCompl M T).edgeSet :=
    Quotient.lift φRaw hφ_wd
  have hinj : Function.Injective φ := by
    intro q₁ q₂ hEq
    obtain ⟨d₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨d₂, rfl⟩ := Quotient.exists_rep q₂
    change φRaw d₁ = φRaw d₂ at hEq
    dsimp only [φRaw] at hEq
    by_cases h1 : isCutDart M T d₁ <;> by_cases h2 : isCutDart M T d₂
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hsym := congrArg Subtype.val (Sum.inl.inj hEq)
      dsimp only at hsym
      rcases Sym2.eq_iff.mp hsym with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
      · have hd := M.no_parallel d₁ d₂ (M.vertOf_eq_iff.mp hv1) (M.vertOf_eq_iff.mp hv2)
        rw [hd]
      · have hd := M.no_parallel d₁ (M.inv d₂) (M.vertOf_eq_iff.mp hv1)
          (M.vertOf_eq_iff.mp (by rw [M.inv_inv]; exact hv2))
        have hd2 : d₂ = M.inv d₁ := by rw [hd, M.inv_inv]
        exact Quotient.sound ((inv_sameCycle_iff M).mpr (Or.inr hd2))
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact nomatch hEq
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact nomatch hEq
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hsym := congrArg Subtype.val (Sum.inr.inj hEq)
      dsimp only at hsym
      rcases Sym2.eq_iff.mp hsym with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
      · have hd := M.dual_no_parallel d₁ d₂ (M.faceOf_eq_iff.mp hf1) (M.faceOf_eq_iff.mp hf2)
        rw [hd]
      · have hd := M.dual_no_parallel d₁ (M.inv d₂) (M.faceOf_eq_iff.mp hf1)
          (M.faceOf_eq_iff.mp (by rw [M.inv_inv]; exact hf2))
        have hd2 : d₂ = M.inv d₁ := by rw [hd, M.inv_inv]
        exact Quotient.sound ((inv_sameCycle_iff M).mpr (Or.inr hd2))
  have hsurj : Function.Surjective φ := by
    rintro (⟨e, he⟩ | ⟨e, he⟩)
    · induction e using Sym2.ind with | _ u v =>
      have hadj : T.Adj u v := T.mem_edgeSet.mp he
      obtain ⟨_, d, hdu, hdv⟩ := M.graph_adj_iff.mp (hT_le hadj)
      refine ⟨dartVertMk M.inv d, ?_⟩
      change φRaw d = Sum.inl ⟨s(u, v), he⟩
      have hcut : isCutDart M T d := by rw [isCutDart_iff, hdu, hdv]; exact hadj
      dsimp only [φRaw]
      simp only [hcut, ↓reduceDIte]
      congr 1; apply Subtype.ext; dsimp only; rw [hdu, hdv]
    · induction e using Sym2.ind with | _ f₁ f₂ =>
      have hadj : (dualCutCompl M T).Adj f₁ f₂ := (dualCutCompl M T).mem_edgeSet.mp he
      obtain ⟨_, d, hnc, h1, h2⟩ := dualCutCompl_adj.mp hadj
      refine ⟨dartVertMk M.inv d, ?_⟩
      change φRaw d = Sum.inr ⟨s(f₁, f₂), he⟩
      dsimp only [φRaw]
      simp only [hnc, ↓reduceDIte]
      congr 1; apply Subtype.ext; dsimp only; rw [h1, h2]
  have hsum_card :
      Nat.card (dartVert M.inv) = Nat.card T.edgeSet + Nat.card (dualCutCompl M T).edgeSet := by
    rw [Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_sum]
  have hinv_pm : IsPerfectMatching M.inv :=
    isPerfectMatching_iff.mpr ⟨M.inv_involutive, M.inv_ne_self⟩
  have htwo_inv : 2 * involutionEdgeCount M.inv = Fintype.card D :=
    two_mul_involutionEdgeCount_of_isPerfectMatching hinv_pm
  have hadd_inv : involutionEdgeCount M.inv + orbitCount M.inv = Fintype.card D :=
    involutionEdgeCount_add_orbitCount M.inv
  have hcard_inv : Nat.card (dartVert M.inv) = involutionEdgeCount M.inv := by
    have horb : Nat.card (dartVert M.inv) = orbitCount M.inv := by
      rw [orbitCount_def]; rfl
    omega
  have hT_card : Nat.card T.edgeSet + 1 = Nat.card M.Vert := by
    simpa only [Nat.card_eq_fintype_card, edgeFinset_card] using hT.card_edgeFinset
  have hcardV : Nat.card M.Vert = orbitCount M.rot := by rw [orbitCount_def]; rfl
  have hcardF : Nat.card M.Face = orbitCount (M.inv * M.rot) := by
    rw [orbitCount_def, ← M.faceRot_def]; rfl
  have heuler := M.eulerChar_eq_two
  rw [dartEulerChar_def] at heuler
  have hdual_card : Nat.card (dualCutCompl M T).edgeSet + 1 = Nat.card M.Face := by omega
  exact isTree_iff_connected_and_card.mpr ⟨dualCutCompl_connected_of_isTree M hT, hdual_card⟩

/-! ### 2. 3D Cross Product, Triple Determinant, and Global Corner Orientation Consistency -/

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3D (u v : E3) : E3 :=
  mkE3
    (u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1)
    (u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2)
    (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0)

/-- Definitional expansion of `cross3D`. -/
theorem cross3D_def (u v : E3) :
    cross3D u v =
      mkE3
        (u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1)
        (u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2)
        (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) := rfl

@[simp]
theorem cross3D_mkE3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    cross3D (mkE3 x₁ y₁ z₁) (mkE3 x₂ y₂ z₂) =
      mkE3 (y₁ * z₂ - z₁ * y₂) (z₁ * x₂ - x₁ * z₂) (x₁ * y₂ - y₁ * x₂) := rfl

@[simp]
theorem cross3D_self (u : E3) : cross3D u u = 0 := by
  rw [eq_mkE3 u]; simp [sub_self, mul_comm]

@[simp]
theorem cross3D_zero_left (v : E3) : cross3D 0 v = 0 := by
  rw [eq_mkE3 v, ← mkE3_zero_zero_zero, cross3D_mkE3]; simp

@[simp]
theorem cross3D_zero_right (u : E3) : cross3D u 0 = 0 := by
  rw [eq_mkE3 u, ← mkE3_zero_zero_zero, cross3D_mkE3]; simp

/-- Anticommutativity of `cross3D`: `cross3D v u = -cross3D u v`. -/
theorem cross3D_swap (u v : E3) : cross3D v u = -cross3D u v := by
  rw [eq_mkE3 u, eq_mkE3 v]; simp only [cross3D_mkE3, mkE3_neg]
  congr 1 <;> ring

@[simp]
theorem cross3D_neg_left (u v : E3) : cross3D (-u) v = -cross3D u v := by
  rw [eq_mkE3 u, eq_mkE3 v]; simp only [mkE3_neg, cross3D_mkE3]
  congr 1 <;> ring

@[simp]
theorem cross3D_neg_right (u v : E3) : cross3D u (-v) = -cross3D u v := by
  rw [eq_mkE3 u, eq_mkE3 v]; simp only [mkE3_neg, cross3D_mkE3]
  congr 1 <;> ring

@[simp]
theorem cross3D_smul_left (c : ℝ) (u v : E3) : cross3D (c • u) v = c • cross3D u v := by
  rw [eq_mkE3 u, eq_mkE3 v]; simp only [mkE3_smul, cross3D_mkE3]
  congr 1 <;> ring

@[simp]
theorem cross3D_smul_right (c : ℝ) (u v : E3) : cross3D u (c • v) = c • cross3D u v := by
  rw [eq_mkE3 u, eq_mkE3 v]; simp only [mkE3_smul, cross3D_mkE3]
  congr 1 <;> ring

/-- Left additivity of `cross3D`. -/
theorem cross3D_add_left (u₁ u₂ v : E3) :
    cross3D (u₁ + u₂) v = cross3D u₁ v + cross3D u₂ v := by
  rw [eq_mkE3 u₁, eq_mkE3 u₂, eq_mkE3 v]; simp only [mkE3_add, cross3D_mkE3]
  congr 1 <;> ring

/-- Right additivity of `cross3D`. -/
theorem cross3D_add_right (u v₁ v₂ : E3) :
    cross3D u (v₁ + v₂) = cross3D u v₁ + cross3D u v₂ := by
  rw [eq_mkE3 u, eq_mkE3 v₁, eq_mkE3 v₂]; simp only [mkE3_add, cross3D_mkE3]
  congr 1 <;> ring

/-- Orthogonality of `cross3D u v` to its left factor `u`. -/
theorem inner_cross3D_self_left (u v : E3) : ⟪cross3D u v, u⟫ = 0 := by
  rw [eq_mkE3 u, eq_mkE3 v]; simp only [cross3D_mkE3, inner_mkE3]; ring

/-- Orthogonality of `cross3D u v` to its right factor `v`. -/
theorem inner_cross3D_self_right (u v : E3) : ⟪cross3D u v, v⟫ = 0 := by
  rw [eq_mkE3 u, eq_mkE3 v]; simp only [cross3D_mkE3, inner_mkE3]; ring

/-- Squared norm of `cross3D u v` (Lagrange identity in $\mathbb{R}^3$). -/
theorem norm_sq_cross3D (u v : E3) :
    ‖cross3D u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [eq_mkE3 u, eq_mkE3 v]; simp only [cross3D_mkE3, norm_sq_mkE3, inner_mkE3]; ring

/-- Vector triple product identity (BAC–CAB):
`cross3D u (cross3D v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem cross3D_cross3D (u v w : E3) :
    cross3D u (cross3D v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  rw [eq_mkE3 u, eq_mkE3 v, eq_mkE3 w]
  simp only [cross3D_mkE3, inner_mkE3, mkE3_smul, mkE3_sub]
  congr 1 <;> ring

/-- Three-dimensional scalar triple product / $3 \times 3$ determinant on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def det3D (u v w : E3) : ℝ :=
  ⟪cross3D u v, w⟫

/-- Definitional expansion of `det3D`. -/
theorem det3D_def (u v w : E3) : det3D u v w = ⟪cross3D u v, w⟫ := rfl

@[simp]
theorem det3D_mkE3 (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ) :
    det3D (mkE3 x₁ y₁ z₁) (mkE3 x₂ y₂ z₂) (mkE3 x₃ y₃ z₃) =
      (y₁ * z₂ - z₁ * y₂) * x₃ + (z₁ * x₂ - x₁ * z₂) * y₃ + (x₁ * y₂ - y₁ * x₂) * z₃ := by
  rw [det3D_def, cross3D_mkE3, inner_mkE3]

@[simp]
theorem det3D_zero_left (v w : E3) : det3D 0 v w = 0 := by
  simp [det3D_def]

@[simp]
theorem det3D_zero_mid (u w : E3) : det3D u 0 w = 0 := by
  simp [det3D_def]

@[simp]
theorem det3D_zero_right (u v : E3) : det3D u v 0 = 0 := by
  simp [det3D_def]

@[simp]
theorem det3D_self_left_mid (u w : E3) : det3D u u w = 0 := by
  simp [det3D_def]

@[simp]
theorem det3D_neg_left (u v w : E3) : det3D (-u) v w = -det3D u v w := by
  rw [det3D_def, cross3D_neg_left, inner_neg_left, ← det3D_def]

@[simp]
theorem det3D_neg_mid (u v w : E3) : det3D u (-v) w = -det3D u v w := by
  rw [det3D_def, cross3D_neg_right, inner_neg_left, ← det3D_def]

@[simp]
theorem det3D_neg_right (u v w : E3) : det3D u v (-w) = -det3D u v w := by
  rw [det3D_def, inner_neg_right, ← det3D_def]

@[simp]
theorem det3D_smul_left (c : ℝ) (u v w : E3) : det3D (c • u) v w = c * det3D u v w := by
  simp [det3D_def, real_inner_smul_left]

@[simp]
theorem det3D_smul_mid (c : ℝ) (u v w : E3) : det3D u (c • v) w = c * det3D u v w := by
  simp [det3D_def, real_inner_smul_left]

@[simp]
theorem det3D_smul_right (c : ℝ) (u v w : E3) : det3D u v (c • w) = c * det3D u v w := by
  simp [det3D_def, real_inner_smul_right]

/-- Swapping the first two arguments of `det3D` negates it. -/
theorem det3D_swap_left (u v w : E3) : det3D v u w = -det3D u v w := by
  rw [det3D_def, cross3D_swap, inner_neg_left, ← det3D_def]

/-- Cyclic invariance of `det3D`: `det3D u v w = det3D v w u`. -/
theorem det3D_cycle (u v w : E3) : det3D u v w = det3D v w u := by
  rw [eq_mkE3 u, eq_mkE3 v, eq_mkE3 w]; simp only [det3D_mkE3]; ring

/-- Swapping the last two arguments of `det3D` negates it. -/
theorem det3D_swap_right (u v w : E3) : det3D u w v = -det3D u v w := by
  rw [det3D_cycle u w v, det3D_swap_left v w u, ← det3D_cycle u v w]

/-- Left additivity of `det3D`. -/
theorem det3D_add_left (u₁ u₂ v w : E3) :
    det3D (u₁ + u₂) v w = det3D u₁ v w + det3D u₂ v w := by
  simp [det3D_def, cross3D_add_left, inner_add_left]

/-- Middle additivity of `det3D`. -/
theorem det3D_add_mid (u v₁ v₂ w : E3) :
    det3D u (v₁ + v₂) w = det3D u v₁ w + det3D u v₂ w := by
  simp [det3D_def, cross3D_add_right, inner_add_left]

private theorem inner_cross3D_cross3D (a w z : E3) :
    ⟪cross3D a w, cross3D a z⟫ + ⟪a, w⟫ * ⟪a, z⟫ = ‖a‖ ^ 2 * ⟪w, z⟫ := by
  rw [eq_mkE3 a, eq_mkE3 w, eq_mkE3 z]
  simp only [cross3D_mkE3, inner_mkE3, norm_sq_mkE3]
  ring

/-- Four-vector orthogonal triple-product identity in $\mathbb{R}^3$:
when `⟪u, f₁⟫ = 0`, `⟪w₁, f₁⟫ = 0`, and `⟪u, f₂⟫ = 0`,
`‖cross3D u f₁‖ ^ 2 * ⟪w₁, f₂⟫ = -(det3D u w₁ f₁ * det3D u f₁ f₂)`. -/
theorem det3D_cross3D_inner_identity (u w₁ f₁ f₂ : E3)
    (huf₁ : ⟪u, f₁⟫ = 0) (hwf₁ : ⟪w₁, f₁⟫ = 0) (huf₂ : ⟪u, f₂⟫ = 0) :
    ‖cross3D u f₁‖ ^ 2 * ⟪w₁, f₂⟫ = -(det3D u w₁ f₁ * det3D u f₁ f₂) := by
  have hf₁u : ⟪f₁, u⟫ = 0 := by rw [real_inner_comm, huf₁]
  have hf₂u : ⟪f₂, u⟫ = 0 := by rw [real_inner_comm, huf₂]
  have hlag := inner_cross3D_cross3D (cross3D u f₁) w₁ f₂
  have h1 : cross3D (cross3D u f₁) w₁ = ⟪w₁, u⟫ • f₁ := by
    rw [cross3D_swap w₁ _, cross3D_cross3D, hwf₁, zero_smul, zero_sub, neg_neg]
  have h2 : cross3D (cross3D u f₁) f₂ = -(⟪f₂, f₁⟫ • u) := by
    rw [cross3D_swap f₂ _, cross3D_cross3D, hf₂u, zero_smul, sub_zero]
  have horth : ⟪cross3D (cross3D u f₁) w₁, cross3D (cross3D u f₁) f₂⟫ = 0 := by
    rw [h1, h2, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      hf₁u, mul_zero, mul_zero, neg_zero]
  rw [horth, zero_add] at hlag
  have hd1 : ⟪cross3D u f₁, w₁⟫ = -det3D u w₁ f₁ := by
    rw [← det3D_def, det3D_swap_right]
  have hd2 : ⟪cross3D u f₁, f₂⟫ = det3D u f₁ f₂ := rfl
  rw [← hlag, hd1, hd2]
  ring

namespace PolyhedralRealization

variable {D : Type} [Fintype D] {M : PolyhedralMap D} (R : PolyhedralRealization M)

/-- The 3D signed corner orientation
`det3D (R.prevCornerVec d) (R.nextCornerVec d) (R.f (M.faceOf d))` at dart `d`. -/
noncomputable def cornerOrient (d : D) : ℝ :=
  det3D (R.prevCornerVec d) (R.nextCornerVec d) (R.f (M.faceOf d))

/-- Definitional expansion of `PolyhedralRealization.cornerOrient`. -/
theorem cornerOrient_def (d : D) :
    R.cornerOrient d = det3D (R.prevCornerVec d) (R.nextCornerVec d) (R.f (M.faceOf d)) := rfl

private theorem inner_prevCornerVec_f (d : D) :
    ⟪R.prevCornerVec d, R.f (M.faceOf d)⟫ = 0 := by
  rw [prevCornerVec_def, inner_sub_left,
    R.incident_inner _ _ (incident_prevCornerVert_faceOf M d),
    R.incident_inner _ _ (M.incident_vertOf_faceOf d), sub_self]

private theorem inner_nextCornerVec_f (d : D) :
    ⟪R.nextCornerVec d, R.f (M.faceOf d)⟫ = 0 := by
  rw [nextCornerVec_def, inner_sub_left,
    R.incident_inner _ _ (incident_nextCornerVert_faceOf M d),
    R.incident_inner _ _ (M.incident_vertOf_faceOf d), sub_self]

private theorem prevCornerVert_ne_nextCornerVert (d : D) :
    prevCornerVert M d ≠ nextCornerVert M d := by
  intro hEq
  have h1 : M.rot.SameCycle d (M.rot d) := M.vertOf_eq_iff.mp (M.vertOf_rot d).symm
  have h2 : M.rot.SameCycle (M.inv d) (M.inv (M.rot d)) := M.vertOf_eq_iff.mp hEq
  exact M.rot_ne_self d (M.no_parallel d (M.rot d) h1 h2).symm

private theorem not_incident_nextCornerVert_faceOf_inv (d : D) :
    ¬ M.Incident (nextCornerVert M d) (M.faceOf (M.inv d)) := by
  intro hinc
  have hy : M.faceOf d ≠ M.faceOf (M.inv d) := fun h ↦ M.dual_no_loops d (M.faceOf_eq_iff.mp h)
  rcases M.common_verts_subsingleton_or_pair hy
    (M.incident_vertOf_faceOf d) (M.incident_vertOf_faceOf_inv d)
    (incident_prevCornerVert_faceOf M d) (M.incident_vertOf_faceOf (M.inv d))
    (incident_nextCornerVert_faceOf M d) hinc with h | h | h
  · exact (M.vertOf_inv_ne d).symm h
  · exact (nextCornerVert_ne_vertOf M d).symm h
  · exact prevCornerVert_ne_nextCornerVert d h

private theorem inner_nextCornerVec_f_inv_neg (d : D) :
    ⟪R.nextCornerVec d, R.f (M.faceOf (M.inv d))⟫ < 0 := by
  rw [nextCornerVec_def, inner_sub_left,
    R.incident_inner _ _ (M.incident_vertOf_faceOf_inv d), sub_neg]
  exact R.not_incident_inner _ _ (not_incident_nextCornerVert_faceOf_inv d)

private theorem norm_sq_cross3D_pos_of_orth {u f : E3}
    (hu : u ≠ 0) (hf : f ≠ 0) (huf : ⟪u, f⟫ = 0) :
    0 < ‖cross3D u f‖ ^ 2 := by
  rw [norm_sq_cross3D, huf, zero_pow two_ne_zero, sub_zero]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf))

private theorem cornerOrient_mul_det3D_inv_pos (d : D) :
    0 < R.cornerOrient d * det3D (R.prevCornerVec d) (R.f (M.faceOf d))
      (R.f (M.faceOf (M.inv d))) := by
  have huf1 : ⟪R.prevCornerVec d, R.f (M.faceOf d)⟫ = 0 := R.inner_prevCornerVec_f d
  have hwf1 : ⟪R.nextCornerVec d, R.f (M.faceOf d)⟫ = 0 := R.inner_nextCornerVec_f d
  have huf2 : ⟪R.prevCornerVec d, R.f (M.faceOf (M.inv d))⟫ = 0 := by
    rw [prevCornerVec_def, prevCornerVert_def, inner_sub_left,
      R.incident_inner _ _ (M.incident_vertOf_faceOf (M.inv d)),
      R.incident_inner _ _ (M.incident_vertOf_faceOf_inv d), sub_self]
  have hid := det3D_cross3D_inner_identity (R.prevCornerVec d) (R.nextCornerVec d)
    (R.f (M.faceOf d)) (R.f (M.faceOf (M.inv d))) huf1 hwf1 huf2
  have hnorm : 0 < ‖cross3D (R.prevCornerVec d) (R.f (M.faceOf d))‖ ^ 2 :=
    norm_sq_cross3D_pos_of_orth (R.prevCornerVec_ne_zero d) (R.f_ne_zero _) huf1
  have hneg := mul_neg_of_pos_of_neg hnorm (R.inner_nextCornerVec_f_inv_neg d)
  rw [hid, ← cornerOrient_def] at hneg
  linarith

/-- Adjacent darts `d` and `M.inv d` across an edge have the same strict sign of
`R.cornerOrient`. -/
theorem cornerOrient_mul_inv_pos (d : D) :
    0 < R.cornerOrient d * R.cornerOrient (M.inv d) := by
  have h1 := R.cornerOrient_mul_det3D_inv_pos d
  have h2 := R.cornerOrient_mul_det3D_inv_pos (M.inv d)
  have hprev : R.prevCornerVec (M.inv d) = -R.prevCornerVec d := by
    simp [prevCornerVec_def, prevCornerVert_def]
  have hdet_eq :
      det3D (R.prevCornerVec (M.inv d)) (R.f (M.faceOf (M.inv d)))
          (R.f (M.faceOf (M.inv (M.inv d)))) =
        det3D (R.prevCornerVec d) (R.f (M.faceOf d)) (R.f (M.faceOf (M.inv d))) := by
    rw [hprev, M.inv_inv, det3D_neg_left, det3D_swap_right, neg_neg]
  rw [hdet_eq] at h2
  have hne : det3D (R.prevCornerVec d) (R.f (M.faceOf d)) (R.f (M.faceOf (M.inv d))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
  nlinarith [mul_pos h1 h2, sq_pos_of_ne_zero hne]

/-- Consecutive darts `d` and `M.faceRot d` around a face have the same strict sign of
`R.cornerOrient`. -/
theorem cornerOrient_mul_faceRot_pos (d : D) :
    0 < R.cornerOrient d * R.cornerOrient (M.faceRot d) := by
  have hinc_rot : M.Incident (M.vertOf d) (M.faceOf (M.rot d)) := by
    rw [← M.vertOf_rot d]; exact M.incident_vertOf_faceOf (M.rot d)
  have huf : ⟪R.nextCornerVec d, R.f (M.faceOf d)⟫ = 0 := R.inner_nextCornerVec_f d
  have huf' : ⟪R.nextCornerVec d, R.f (M.faceOf (M.rot d))⟫ = 0 := by
    rw [nextCornerVec_def, nextCornerVert_def, inner_sub_left,
      R.incident_inner _ _ (M.incident_vertOf_inv_faceOf (M.rot d)),
      R.incident_inner _ _ hinc_rot, sub_self]
  have hnorm : 0 < ‖cross3D (R.nextCornerVec d) (R.f (M.faceOf d))‖ ^ 2 :=
    norm_sq_cross3D_pos_of_orth (R.nextCornerVec_ne_zero d) (R.f_ne_zero _) huf
  have hw1_f' : ⟪R.prevCornerVec d, R.f (M.faceOf (M.rot d))⟫ < 0 := by
    rw [prevCornerVec_def, inner_sub_left, R.incident_inner _ _ hinc_rot, sub_neg]
    exact R.not_incident_inner _ _ (not_incident_prevCornerVert_faceOf_rot d)
  have hid1 := det3D_cross3D_inner_identity (R.nextCornerVec d) (R.prevCornerVec d)
    (R.f (M.faceOf d)) (R.f (M.faceOf (M.rot d))) huf (R.inner_prevCornerVec_f d) huf'
  have hneg1 : R.cornerOrient d *
      det3D (R.nextCornerVec d) (R.f (M.faceOf d)) (R.f (M.faceOf (M.rot d))) < 0 := by
    have hlt := mul_neg_of_pos_of_neg hnorm hw1_f'
    rw [hid1, det3D_swap_left (R.prevCornerVec d) (R.nextCornerVec d) (R.f (M.faceOf d)),
      ← cornerOrient_def] at hlt
    linarith
  have hinv_fr : M.inv (M.faceRot d) = M.rot d := by
    rw [M.faceRot_def, ← Perm.mul_apply, ← mul_assoc, M.inv_mul_inv, one_mul]
  have hw2_f : ⟪R.nextCornerVec (M.faceRot d), R.f (M.faceOf d)⟫ = 0 := by
    rw [← M.faceOf_faceRot d]; exact R.inner_nextCornerVec_f (M.faceRot d)
  have hw2_f' : ⟪R.nextCornerVec (M.faceRot d), R.f (M.faceOf (M.rot d))⟫ < 0 := by
    rw [← hinv_fr]; exact R.inner_nextCornerVec_f_inv_neg (M.faceRot d)
  have hid2 := det3D_cross3D_inner_identity (R.nextCornerVec d) (R.nextCornerVec (M.faceRot d))
    (R.f (M.faceOf d)) (R.f (M.faceOf (M.rot d))) huf hw2_f huf'
  have hprev_fr : R.prevCornerVec (M.faceRot d) = -R.nextCornerVec d := by
    rw [prevCornerVec_def, prevCornerVert_def, hinv_fr, M.vertOf_rot, nextCornerVec_def,
      nextCornerVert_eq_vertOf_faceRot]
    abel
  have hneg2 : R.cornerOrient (M.faceRot d) *
      det3D (R.nextCornerVec d) (R.f (M.faceOf d)) (R.f (M.faceOf (M.rot d))) < 0 := by
    have hlt := mul_neg_of_pos_of_neg hnorm hw2_f'
    have hco : det3D (R.nextCornerVec d) (R.nextCornerVec (M.faceRot d)) (R.f (M.faceOf d)) =
        -R.cornerOrient (M.faceRot d) := by
      rw [cornerOrient_def, M.faceOf_faceRot, hprev_fr, det3D_neg_left, neg_neg]
    rw [hid2, hco] at hlt
    linarith
  have hne : det3D (R.nextCornerVec d) (R.f (M.faceOf d)) (R.f (M.faceOf (M.rot d))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hneg1; exact lt_irrefl 0 hneg1
  nlinarith [mul_pos_of_neg_of_neg hneg1 hneg2, sq_pos_of_ne_zero hne]

/-- Consecutive darts `d` and `M.rot d` around a vertex have the same strict sign of
`R.cornerOrient`. -/
theorem cornerOrient_mul_rot_pos (d : D) :
    0 < R.cornerOrient d * R.cornerOrient (M.rot d) := by
  have h1 := R.cornerOrient_mul_faceRot_pos d
  have h2 := R.cornerOrient_mul_inv_pos (M.faceRot d)
  have hinv_fr : M.inv (M.faceRot d) = M.rot d := by
    rw [M.faceRot_def, ← Perm.mul_apply, ← mul_assoc, M.inv_mul_inv, one_mul]
  rw [hinv_fr] at h2
  have hne : R.cornerOrient (M.faceRot d) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
  nlinarith [mul_pos h1 h2, sq_pos_of_ne_zero hne]

private theorem cornerOrient_ne_zero (d : D) : R.cornerOrient d ≠ 0 := by
  intro h0
  have h := R.cornerOrient_mul_inv_pos d
  rw [h0, zero_mul] at h
  exact lt_irrefl 0 h

private theorem cornerOrient_mul_closure_pos {g : Perm D}
    (hg : g ∈ Subgroup.closure ({M.rot, M.inv} : Set (Perm D))) (d : D) :
    0 < R.cornerOrient d * R.cornerOrient (g d) := by
  induction hg using Subgroup.closure_induction generalizing d with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact R.cornerOrient_mul_rot_pos d
    · exact R.cornerOrient_mul_inv_pos d
  | one => exact mul_self_pos.mpr (R.cornerOrient_ne_zero d)
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    rw [Perm.mul_apply]
    have hsq : 0 < R.cornerOrient (g₂ d) ^ 2 := sq_pos_of_ne_zero (R.cornerOrient_ne_zero _)
    nlinarith [mul_pos (ih₂ d) (ih₁ (g₂ d))]
  | inv g _ ih =>
    have h := ih (g⁻¹ d)
    rwa [Perm.inv_def, Equiv.apply_symm_apply, mul_comm] at h

/-- **Global 3D Corner Orientation Consistency**: for every metric convex polyhedral realization
`R : PolyhedralRealization M`, there exists a global sign `s ∈ {1, -1}` such that
`0 < s * R.cornerOrient d` for every dart `d : D`. -/
theorem exists_orientSign :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ d : D, 0 < s * R.cornerOrient d := by
  obtain ⟨d₀⟩ := M.nonempty_dart
  have hsame : ∀ d : D, 0 < R.cornerOrient d₀ * R.cornerOrient d := fun d ↦ by
    obtain ⟨⟨g, hg⟩, rfl⟩ := M.pretransitive.exists_smul_eq d₀ d
    exact R.cornerOrient_mul_closure_pos hg d₀
  refine ⟨if 0 < R.cornerOrient d₀ then 1 else -1, ?_, fun d ↦ ?_⟩
  · split_ifs <;> simp
  · by_cases hpos : 0 < R.cornerOrient d₀
    · simp only [hpos, ↓reduceIte, one_mul]
      exact pos_of_mul_pos_right (hsame d) hpos.le
    · have hneg : R.cornerOrient d₀ < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) (R.cornerOrient_ne_zero d₀)
      simp only [hpos, ↓reduceIte]
      have hprod := hsame d
      nlinarith

end PolyhedralRealization

/-! ### 3. Orthonormal Frame Transport and Existence of Planar Edge-Unfoldings -/

private def IsFaceFrame (ν : E3) (L : E3 →ₗ[ℝ] E2) : Prop :=
  (∀ p q : E3, ⟪p, ν⟫ = 0 → ⟪q, ν⟫ = 0 → ⟪L p, L q⟫ = ⟪p, q⟫) ∧
    (∀ p q : E3, ⟪p, ν⟫ = 0 → ⟪q, ν⟫ = 0 → det2D (L p) (L q) = det3D p q ν)

private theorem e3_orthonormal_expansion {ν e₁ : E3}
    (hν : ‖ν‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₁, ν⟫ = 0) (r : E3) :
    r = ⟪r, e₁⟫ • e₁ + ⟪r, cross3D ν e₁⟫ • cross3D ν e₁ + ⟪r, ν⟫ • ν := by
  let e₂ := cross3D ν e₁
  have hν1 : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have he₁1 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have hνe₁ : ⟪ν, e₁⟫ = 0 := by rw [real_inner_comm, horth]
  have he₂_sq : ‖e₂‖ ^ 2 = 1 := by
    dsimp only [e₂]; rw [norm_sq_cross3D, hν, he₁, hνe₁]; norm_num
  have he₂1 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_sq]
  have he₂e₁ : ⟪e₂, e₁⟫ = 0 := inner_cross3D_self_right ν e₁
  have he₁e₂ : ⟪e₁, e₂⟫ = 0 := by rw [real_inner_comm, he₂e₁]
  have he₂ν : ⟪e₂, ν⟫ = 0 := inner_cross3D_self_left ν e₁
  have hνe₂ : ⟪ν, e₂⟫ = 0 := by rw [real_inner_comm, he₂ν]
  let d := r - (⟪r, e₁⟫ • e₁ + ⟪r, e₂⟫ • e₂ + ⟪r, ν⟫ • ν)
  have hd1 : ⟪d, e₁⟫ = 0 := by
    dsimp only [d]
    rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, he₁1, he₂e₁, hνe₁]
    ring
  have hd2 : ⟪d, e₂⟫ = 0 := by
    dsimp only [d]
    rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, he₁e₂, he₂1, hνe₂]
    ring
  have hdν : ⟪d, ν⟫ = 0 := by
    dsimp only [d]
    rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, horth, he₂ν, hν1]
    ring
  have hcross : cross3D d e₂ = 0 := by
    dsimp only [e₂]; simp only [cross3D_cross3D, hd1, hdν, zero_smul, sub_zero]
  have hnorm_d : ‖d‖ ^ 2 = 0 := by
    have h := norm_sq_cross3D d e₂
    rw [hcross, norm_zero, zero_pow two_ne_zero, he₂_sq, mul_one, hd2, zero_pow two_ne_zero,
      sub_zero] at h
    exact h.symm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_d))

private theorem det3D_frame_eq_one {ν e₁ : E3}
    (hν : ‖ν‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₁, ν⟫ = 0) :
    det3D e₁ (cross3D ν e₁) ν = 1 := by
  rw [det3D_def, cross3D_cross3D, real_inner_self_eq_norm_sq, he₁, one_pow, one_smul, horth,
    zero_smul, sub_zero, real_inner_self_eq_norm_sq, hν, one_pow]

private noncomputable def frameLinearMap (e₁ e₂ : E3) (b₁ b₂ : E2) : E3 →ₗ[ℝ] E2 where
  toFun p := ⟪p, e₁⟫ • b₁ + ⟪p, e₂⟫ • b₂
  map_add' p q := by simp only [inner_add_left, add_smul]; abel
  map_smul' c p := by simp only [real_inner_smul_left, smul_add, smul_smul, RingHom.id_apply]

private theorem frameLinearMap_apply_e1 {e₁ e₂ : E3} {b₁ b₂ : E2}
    (he₁ : ‖e₁‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    frameLinearMap e₁ e₂ b₁ b₂ e₁ = b₁ := by
  change ⟪e₁, e₁⟫ • b₁ + ⟪e₁, e₂⟫ • b₂ = b₁
  rw [real_inner_self_eq_norm_sq, he₁, one_pow, one_smul, h12, zero_smul, add_zero]

private theorem isFaceFrame_frameLinearMap {ν e₁ : E3} {b₁ b₂ : E2}
    (hν : ‖ν‖ = 1) (he₁ : ‖e₁‖ = 1) (horth : ⟪e₁, ν⟫ = 0)
    (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb12 : ⟪b₁, b₂⟫ = 0) (hdetb : det2D b₁ b₂ = 1) :
    IsFaceFrame ν (frameLinearMap e₁ (cross3D ν e₁) b₁ b₂) := by
  let e₂ := cross3D ν e₁
  let L := frameLinearMap e₁ e₂ b₁ b₂
  have he₁1 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he₂_sq : ‖e₂‖ ^ 2 = 1 := by
    dsimp only [e₂]; rw [norm_sq_cross3D, hν, he₁, real_inner_comm, horth]; norm_num
  have he₂1 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_sq]
  have he₂e₁ : ⟪e₂, e₁⟫ = 0 := inner_cross3D_self_right ν e₁
  have he₁e₂ : ⟪e₁, e₂⟫ = 0 := by rw [real_inner_comm, he₂e₁]
  have hb₁1 : ⟪b₁, b₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb₁, one_pow]
  have hb₂1 : ⟪b₂, b₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb₂, one_pow]
  have hb21 : ⟪b₂, b₁⟫ = 0 := by rw [real_inner_comm, hb12]
  have hdetb' : det2D b₂ b₁ = -1 := by rw [det2D_swap, hdetb]
  have hdet_e : det3D e₁ e₂ ν = 1 := det3D_frame_eq_one hν he₁ horth
  have hdet_e' : det3D e₂ e₁ ν = -1 := by rw [det3D_swap_left, hdet_e]
  have hexp : ∀ {p : E3}, ⟪p, ν⟫ = 0 → p = ⟪p, e₁⟫ • e₁ + ⟪p, e₂⟫ • e₂ := fun {p} hp ↦ by
    have h := e3_orthonormal_expansion hν he₁ horth p
    rwa [hp, zero_smul, add_zero] at h
  refine ⟨fun p q hp hq ↦ ?_, fun p q hp hq ↦ ?_⟩
  · have hL : ⟪L p, L q⟫ = ⟪p, e₁⟫ * ⟪q, e₁⟫ + ⟪p, e₂⟫ * ⟪q, e₂⟫ := by
      dsimp only [L, frameLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hb₁1, hb₂1, hb12, hb21]
      ring
    have hR : ⟪p, q⟫ = ⟪p, e₁⟫ * ⟪q, e₁⟫ + ⟪p, e₂⟫ * ⟪q, e₂⟫ := by
      conv_lhs => rw [hexp hp, hexp hq]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, he₁1, he₂1, he₁e₂,
        he₂e₁]
      ring
    exact hL.trans hR.symm
  · have hL : det2D (L p) (L q) = ⟪p, e₁⟫ * ⟪q, e₂⟫ - ⟪p, e₂⟫ * ⟪q, e₁⟫ := by
      dsimp only [L, frameLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [det2D_add_left, det2D_add_right, det2D_add_right, det2D_smul_left, det2D_smul_left,
        det2D_smul_left, det2D_smul_left, det2D_smul_right, det2D_smul_right, det2D_smul_right,
        det2D_smul_right, det2D_self, det2D_self, hdetb, hdetb']
      ring
    have hR : det3D p q ν = ⟪p, e₁⟫ * ⟪q, e₂⟫ - ⟪p, e₂⟫ * ⟪q, e₁⟫ := by
      conv_lhs => rw [hexp hp, hexp hq]
      rw [det3D_add_left, det3D_add_mid, det3D_add_mid, det3D_smul_left, det3D_smul_left,
        det3D_smul_left, det3D_smul_left, det3D_smul_mid, det3D_smul_mid, det3D_smul_mid,
        det3D_smul_mid, det3D_self_left_mid, det3D_self_left_mid, hdet_e, hdet_e']
      ring
    exact hL.trans hR.symm

private noncomputable def perpUnitVec (ν : E3) : E3 :=
  let c := if cross3D ν (mkE3 1 0 0) ≠ 0 then cross3D ν (mkE3 1 0 0)
    else cross3D ν (mkE3 0 1 0)
  ‖c‖⁻¹ • c

private theorem perpUnitVec_ne_zero_raw {ν : E3} (hν : ‖ν‖ = 1) :
    (if cross3D ν (mkE3 1 0 0) ≠ 0 then cross3D ν (mkE3 1 0 0)
      else cross3D ν (mkE3 0 1 0)) ≠ 0 := by
  by_cases h1 : cross3D ν (mkE3 1 0 0) ≠ 0
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    intro h2
    have h1' : cross3D ν (mkE3 1 0 0) = 0 := not_not.mp h1
    rw [eq_mkE3 ν] at h1' h2 hν
    rw [cross3D_mkE3] at h1' h2
    have hz : ν.ofLp 2 = 0 := by simpa using congrArg (fun v : E3 ↦ v.ofLp 1) h1'
    have hy : ν.ofLp 1 = 0 := by simpa using congrArg (fun v : E3 ↦ v.ofLp 2) h1'
    have hx : ν.ofLp 0 = 0 := by simpa using congrArg (fun v : E3 ↦ v.ofLp 2) h2
    rw [hx, hy, hz, mkE3_zero_zero_zero, norm_zero] at hν
    exact zero_ne_one hν

private theorem norm_perpUnitVec {ν : E3} (hν : ‖ν‖ = 1) : ‖perpUnitVec ν‖ = 1 := by
  dsimp only [perpUnitVec]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (perpUnitVec_ne_zero_raw hν))]

private theorem inner_perpUnitVec (ν : E3) : ⟪perpUnitVec ν, ν⟫ = 0 := by
  dsimp only [perpUnitVec]
  rw [real_inner_smul_left]
  split_ifs <;> simp [inner_cross3D_self_left]

private noncomputable def initFrameMap (ν : E3) : E3 →ₗ[ℝ] E2 :=
  frameLinearMap (perpUnitVec ν) (cross3D ν (perpUnitVec ν)) (mkE2 1 0) (mkE2 0 1)

private theorem isFaceFrame_initFrameMap {ν : E3} (hν : ‖ν‖ = 1) :
    IsFaceFrame ν (initFrameMap ν) := by
  have hb1 : ‖mkE2 1 0‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mkE2]; norm_num
  have hb2 : ‖mkE2 0 1‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mkE2]; norm_num
  have hb12 : ⟪mkE2 1 0, mkE2 0 1⟫ = 0 := by rw [inner_mkE2]; norm_num
  have hdet : det2D (mkE2 1 0) (mkE2 0 1) = 1 := by rw [det2D_mkE2]; norm_num
  exact isFaceFrame_frameLinearMap hν (norm_perpUnitVec hν) (inner_perpUnitVec ν) hb1 hb2 hb12 hdet

private noncomputable def edgeDart {D : Type} [Fintype D] {M : PolyhedralMap D}
    {T : SimpleGraph M.Vert} {u v : M.Face} (hadj : (dualCutCompl M T).Adj u v) : D :=
  (dualCutCompl_adj.mp hadj).2.choose

private theorem faceOf_edgeDart {D : Type} [Fintype D] {M : PolyhedralMap D}
    {T : SimpleGraph M.Vert} {u v : M.Face} (hadj : (dualCutCompl M T).Adj u v) :
    M.faceOf (edgeDart hadj) = u :=
  (dualCutCompl_adj.mp hadj).2.choose_spec.2.1

private theorem faceOf_inv_edgeDart {D : Type} [Fintype D] {M : PolyhedralMap D}
    {T : SimpleGraph M.Vert} {u v : M.Face} (hadj : (dualCutCompl M T).Adj u v) :
    M.faceOf (M.inv (edgeDart hadj)) = v :=
  (dualCutCompl_adj.mp hadj).2.choose_spec.2.2

private theorem edgeDart_eq_of_faceOf {D : Type} [Fintype D] {M : PolyhedralMap D}
    {T : SimpleGraph M.Vert} {u v : M.Face} (hadj : (dualCutCompl M T).Adj u v) {d : D}
    (hd1 : M.faceOf d = u) (hd2 : M.faceOf (M.inv d) = v) :
    d = edgeDart hadj :=
  M.dual_no_parallel d (edgeDart hadj)
    (M.faceOf_eq_iff.mp (hd1.trans (faceOf_edgeDart hadj).symm))
    (M.faceOf_eq_iff.mp (hd2.trans (faceOf_inv_edgeDart hadj).symm))

private noncomputable def transportStep {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) {T : SimpleGraph M.Vert} (n : M.Face → E3)
    {u v : M.Face} (hadj : (dualCutCompl M T).Adj u v) (st : (E3 →ₗ[ℝ] E2) × E2) :
    (E3 →ₗ[ℝ] E2) × E2 :=
  let d := edgeDart hadj
  let x₁ := M.vertOf d
  let x₂ := M.vertOf (M.inv d)
  let w := R.v x₂ - R.v x₁
  let e₁ := ‖w‖⁻¹ • w
  let e₂ := cross3D (n v) e₁
  let b₁ := st.1 e₁
  let b₂ := rot2D (Real.pi / 2) b₁
  let L' := frameLinearMap e₁ e₂ b₁ b₂
  let t' := st.2 + st.1 (R.v x₁) - L' (R.v x₁)
  (L', t')

private theorem isFaceFrame_transportStep {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) {T : SimpleGraph M.Vert} (n : M.Face → E3)
    (hn_norm : ∀ y, ‖n y‖ = 1)
    (hn_orth : ∀ y x₁ x₂, M.Incident x₁ y → M.Incident x₂ y → ⟪R.v x₂ - R.v x₁, n y⟫ = 0)
    {u v : M.Face} (hadj : (dualCutCompl M T).Adj u v) {st : (E3 →ₗ[ℝ] E2) × E2}
    (hst : IsFaceFrame (n u) st.1) :
    IsFaceFrame (n v) (transportStep R n hadj st).1 := by
  dsimp only [transportStep]
  set d := edgeDart hadj
  set x₁ := M.vertOf d
  set x₂ := M.vertOf (M.inv d)
  set w := R.v x₂ - R.v x₁
  set e₁ := ‖w‖⁻¹ • w
  set b₁ := st.1 e₁
  set b₂ := rot2D (Real.pi / 2) b₁
  have hw_ne : w ≠ 0 := R.prevCornerVec_ne_zero d
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hx1u : M.Incident x₁ u := (faceOf_edgeDart hadj) ▸ M.incident_vertOf_faceOf d
  have hx2u : M.Incident x₂ u := (faceOf_edgeDart hadj) ▸ M.incident_vertOf_inv_faceOf d
  have hx1v : M.Incident x₁ v := (faceOf_inv_edgeDart hadj) ▸ M.incident_vertOf_faceOf_inv d
  have hx2v : M.Incident x₂ v := (faceOf_inv_edgeDart hadj) ▸ M.incident_vertOf_faceOf (M.inv d)
  have he₁_u : ⟪e₁, n u⟫ = 0 := by
    dsimp only [e₁]; rw [real_inner_smul_left, hn_orth u x₁ x₂ hx1u hx2u, mul_zero]
  have he₁_v : ⟪e₁, n v⟫ = 0 := by
    dsimp only [e₁]; rw [real_inner_smul_left, hn_orth v x₁ x₂ hx1v hx2v, mul_zero]
  have hb₁_norm : ‖b₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg b₁), ← real_inner_self_eq_norm_sq, hst.1 e₁ e₁ he₁_u he₁_u,
      real_inner_self_eq_norm_sq, he₁_norm, one_pow, Real.sqrt_one]
  have hb₂_norm : ‖b₂‖ = 1 := by dsimp only [b₂]; rw [norm_rot2D, hb₁_norm]
  have hb₁_sq : b₁.ofLp 0 ^ 2 + b₁.ofLp 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hb₁_norm
    rw [one_pow, eq_mkE2 b₁, norm_sq_mkE2] at h
    exact h
  have hb₂_eq : b₂ = mkE2 (-b₁.ofLp 1) (b₁.ofLp 0) := by
    dsimp only [b₂]
    rw [rot2D_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    congr 1 <;> ring
  have hb12 : ⟪b₁, b₂⟫ = 0 := by
    rw [eq_mkE2 b₁, hb₂_eq, inner_mkE2]; ring
  have hdetb : det2D b₁ b₂ = 1 := by
    rw [eq_mkE2 b₁, hb₂_eq, det2D_mkE2]; linarith
  exact isFaceFrame_frameLinearMap (hn_norm v) he₁_norm he₁_v hb₁_norm hb₂_norm hb12 hdetb

private theorem transportStep_hinge_agree {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) {T : SimpleGraph M.Vert} (n : M.Face → E3)
    {u v : M.Face} (hadj : (dualCutCompl M T).Adj u v) (st : (E3 →ₗ[ℝ] E2) × E2) :
    let d := edgeDart hadj
    let st' := transportStep R n hadj st
    st'.2 + st'.1 (R.v (M.vertOf d)) = st.2 + st.1 (R.v (M.vertOf d)) ∧
      st'.2 + st'.1 (R.v (M.vertOf (M.inv d))) = st.2 + st.1 (R.v (M.vertOf (M.inv d))) := by
  dsimp only [transportStep]
  let d := edgeDart hadj
  let x₁ := M.vertOf d
  let x₂ := M.vertOf (M.inv d)
  let w := R.v x₂ - R.v x₁
  let e₁ := ‖w‖⁻¹ • w
  let e₂ := cross3D (n v) e₁
  let b₁ := st.1 e₁
  let b₂ := rot2D (Real.pi / 2) b₁
  let L' := frameLinearMap e₁ e₂ b₁ b₂
  have hw_ne : w ≠ 0 := R.prevCornerVec_ne_zero d
  have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hw_norm_ne]
  have he₁e₂ : ⟪e₁, e₂⟫ = 0 := by rw [real_inner_comm]; exact inner_cross3D_self_right (n v) e₁
  have hL'_e1 : L' e₁ = st.1 e₁ := frameLinearMap_apply_e1 he₁_norm he₁e₂
  have hw_eq : ‖w‖ • e₁ = w := by
    dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hw_norm_ne, one_smul]
  have hL'_w : L' w = st.1 w := by
    calc L' w = L' (‖w‖ • e₁) := congrArg L' hw_eq.symm
      _ = ‖w‖ • L' e₁ := map_smul L' ‖w‖ e₁
      _ = ‖w‖ • st.1 e₁ := by rw [hL'_e1]
      _ = st.1 (‖w‖ • e₁) := (map_smul st.1 ‖w‖ e₁).symm
      _ = st.1 w := congrArg st.1 hw_eq
  refine ⟨sub_add_cancel _ _, ?_⟩
  have hsub : L' (R.v x₂) - L' (R.v x₁) = st.1 (R.v x₂) - st.1 (R.v x₁) := by
    rw [← map_sub, ← map_sub]; exact hL'_w
  calc st.2 + st.1 (R.v x₁) - L' (R.v x₁) + L' (R.v x₂)
      = st.2 + st.1 (R.v x₁) + (L' (R.v x₂) - L' (R.v x₁)) := by abel
    _ = st.2 + st.1 (R.v x₁) + (st.1 (R.v x₂) - st.1 (R.v x₁)) := by rw [hsub]
    _ = st.2 + st.1 (R.v x₂) := by abel

private noncomputable def transportWalk {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) (T : SimpleGraph M.Vert) (n : M.Face → E3) :
    ∀ {u v : M.Face}, (E3 →ₗ[ℝ] E2) × E2 → (dualCutCompl M T).Walk u v → (E3 →ₗ[ℝ] E2) × E2
  | _, _, st, .nil => st
  | _, _, st, .cons hadj q => transportWalk R T n (transportStep R n hadj st) q

private theorem transportWalk_concat {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) (T : SimpleGraph M.Vert) (n : M.Face → E3)
    {u v w : M.Face} (st : (E3 →ₗ[ℝ] E2) × E2) (p : (dualCutCompl M T).Walk u v)
    (hadj : (dualCutCompl M T).Adj v w) :
    transportWalk R T n st (p.concat hadj) =
      transportStep R n hadj (transportWalk R T n st p) := by
  induction p generalizing st with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.concat_cons]
    exact ih (transportStep R n h st) hadj

private theorem isFaceFrame_transportWalk {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) {T : SimpleGraph M.Vert} (n : M.Face → E3)
    (hn_norm : ∀ y, ‖n y‖ = 1)
    (hn_orth : ∀ y x₁ x₂, M.Incident x₁ y → M.Incident x₂ y → ⟪R.v x₂ - R.v x₁, n y⟫ = 0)
    {u v : M.Face} (st : (E3 →ₗ[ℝ] E2) × E2) (p : (dualCutCompl M T).Walk u v)
    (hst : IsFaceFrame (n u) st.1) :
    IsFaceFrame (n v) (transportWalk R T n st p).1 := by
  induction p generalizing st with
  | nil => exact hst
  | cons hadj _ ih =>
    exact ih (transportStep R n hadj st) (isFaceFrame_transportStep R n hn_norm hn_orth hadj hst)

/-- **Existence of Isometric Planar Edge-Unfoldings**: for every metric convex polyhedral
realization `R : PolyhedralRealization M` and every spanning cut-tree `T ≤ M.graph`, there
exists an isometric planar edge-unfolding
`ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)` satisfying
`IsPlanarUnfolding R T ι`. -/
theorem exists_isPlanarUnfolding {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) {T : SimpleGraph M.Vert}
    (hT_le : T ≤ M.graph) (hT : T.IsTree) :
    ∃ ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
      IsPlanarUnfolding R T ι := by
  classical
  obtain ⟨s, hs, hcorr⟩ := R.exists_orientSign
  let n : M.Face → E3 := fun y ↦ s • (‖R.f y‖⁻¹ • R.f y)
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hn_norm : ∀ y : M.Face, ‖n y‖ = 1 := fun y ↦ by
    dsimp only [n]
    rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (R.f_ne_zero y))]
  have hn_orth_faceSet : ∀ (y : M.Face) {p q : E3},
      p ∈ R.faceSet y → q ∈ R.faceSet y → ⟪p - q, n y⟫ = 0 := fun y p q hp hq ↦ by
    dsimp only [n]
    rw [real_inner_smul_right, real_inner_smul_right, inner_sub_left,
      R.inner_eq_one_of_mem_faceSet hp, R.inner_eq_one_of_mem_faceSet hq, sub_self, mul_zero,
      mul_zero]
  have hn_orth : ∀ y x₁ x₂, M.Incident x₁ y → M.Incident x₂ y → ⟪R.v x₂ - R.v x₁, n y⟫ = 0 :=
    fun y x₁ x₂ h1 h2 ↦ hn_orth_faceSet y (R.v_mem_faceSet h2) (R.v_mem_faceSet h1)
  let y₀ : M.Face := M.faceOf M.nonempty_dart.some
  have htree : (dualCutCompl M T).IsTree := dualCutCompl_isTree M hT_le hT
  let path : ∀ y : M.Face, (dualCutCompl M T).Walk y₀ y :=
    fun y ↦ (htree.existsUnique_path y₀ y).choose
  have hpath : ∀ y : M.Face, (path y).IsPath :=
    fun y ↦ (htree.existsUnique_path y₀ y).choose_spec.1
  let st₀ : (E3 →ₗ[ℝ] E2) × E2 := (initFrameMap (n y₀), 0)
  let st : M.Face → (E3 →ₗ[ℝ] E2) × E2 := fun y ↦ transportWalk R T n st₀ (path y)
  have hframe : ∀ y : M.Face, IsFaceFrame (n y) (st y).1 := fun y ↦
    isFaceFrame_transportWalk R n hn_norm hn_orth st₀ (path y)
      (isFaceFrame_initFrameMap (hn_norm y₀))
  let ι : M.Face → E3 → E2 := fun y p ↦ (st y).2 + (st y).1 p
  refine ⟨ι, isPlanarUnfolding_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro y p q hp hq
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ι y p - ι y q = (st y).1 (p - q) := by
      dsimp only [ι]; rw [map_sub]; abel
    have hsq : ‖(st y).1 (p - q)‖ ^ 2 = ‖p - q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact (hframe y).1 (p - q) (p - q) (hn_orth_faceSet y hp hq) (hn_orth_faceSet y hp hq)
    rw [hsub, ← Real.sqrt_sq (norm_nonneg ((st y).1 (p - q))),
      ← Real.sqrt_sq (norm_nonneg (p - q)), hsq]
  · intro y
    let A : E3 →ᵃ[ℝ] E2 := AffineMap.const ℝ E3 (st y).2 + (st y).1.toAffineMap
    have hA : ∀ p : E3, A p = ι y p := fun _ ↦ rfl
    have h1 : ι y '' R.faceSet y = A '' R.faceSet y := by
      ext q; simp only [Set.mem_image, hA]
    have h2 : ι y '' (R.v '' {x : M.Vert | M.Incident x y}) =
        A '' (R.v '' {x : M.Vert | M.Incident x y}) := by
      ext q; simp only [Set.mem_image, hA]
    rw [h1, h2, R.faceSet_def, ← A.image_convexHull]
  · intro d
    let y := M.faceOf d
    have hprev_eq : ι y (R.v (prevCornerVert M d)) - ι y (R.v (M.vertOf d)) =
        (st y).1 (R.prevCornerVec d) := by
      dsimp only [ι]; rw [R.prevCornerVec_def, map_sub]; abel
    have hnext_eq : ι y (R.v (nextCornerVert M d)) - ι y (R.v (M.vertOf d)) =
        (st y).1 (R.nextCornerVec d) := by
      dsimp only [ι]; rw [R.nextCornerVec_def, map_sub]; abel
    rw [hprev_eq, hnext_eq]
    have hprev_orth : ⟪R.prevCornerVec d, n y⟫ = 0 :=
      hn_orth y (M.vertOf d) (prevCornerVert M d) (M.incident_vertOf_faceOf d)
        (incident_prevCornerVert_faceOf M d)
    have hnext_orth : ⟪R.nextCornerVec d, n y⟫ = 0 :=
      hn_orth y (M.vertOf d) (nextCornerVert M d) (M.incident_vertOf_faceOf d)
        (incident_nextCornerVert_faceOf M d)
    rw [(hframe y).2 _ _ hprev_orth hnext_orth]
    have hdet : det3D (R.prevCornerVec d) (R.nextCornerVec d) (n y) =
        ‖R.f y‖⁻¹ * (s * R.cornerOrient d) := by
      dsimp only [n]
      rw [det3D_smul_right, det3D_smul_right, ← R.cornerOrient_def]
      ring
    rw [hdet]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (R.f_ne_zero y))) (hcorr d)
  · intro d hnc
    let u := M.faceOf d
    let v := M.faceOf (M.inv d)
    have hne : u ≠ v := fun h ↦ M.dual_no_loops d (M.faceOf_eq_iff.mp h)
    have hadj : (dualCutCompl M T).Adj u v := dualCutCompl_adj.mpr ⟨hne, d, hnc, rfl, rfl⟩
    by_cases hu : u ∈ (path v).support
    · have hpv : path v = (path u).concat hadj :=
        htree.isAcyclic.path_concat (hpath u) (hpath v) hadj hu
      have hst_v : st v = transportStep R n hadj (st u) := by
        dsimp only [st]; rw [hpv, transportWalk_concat]
      have hd_eq : d = edgeDart hadj := edgeDart_eq_of_faceOf hadj rfl rfl
      have hagree := transportStep_hinge_agree R n hadj (st u)
      dsimp only at hagree
      rw [← hst_v, ← hd_eq] at hagree
      exact ⟨hagree.1.symm, hagree.2.symm⟩
    · have hv : v ∈ (path u).support :=
        htree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          (hpath u) (hpath v) hadj hu
      have hpu : path u = (path v).concat hadj.symm :=
        htree.isAcyclic.path_concat (hpath v) (hpath u) hadj.symm hv
      have hst_u : st u = transportStep R n hadj.symm (st v) := by
        dsimp only [st]; rw [hpu, transportWalk_concat]
      have hd_eq : M.inv d = edgeDart hadj.symm :=
        edgeDart_eq_of_faceOf hadj.symm rfl (by rw [M.inv_inv])
      have hagree := transportStep_hinge_agree R n hadj.symm (st v)
      dsimp only at hagree
      rw [← hst_u, ← hd_eq, M.inv_inv] at hagree
      exact ⟨hagree.2, hagree.1⟩

end UnfoldingExistence

end Papers.arxiv_2212_14721
