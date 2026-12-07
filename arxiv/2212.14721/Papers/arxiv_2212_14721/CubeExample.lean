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

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralGraph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2212_14721.PolyhedralFlattening
public import Papers.arxiv_2212_14721.UnfoldingExistence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 5: Malkevitch's Combinatorial Cube Unfolding with Overlap

Formalizes Joseph Malkevitch's combinatorial cube overlapping-unfolding example from Section 5
(`arXiv:2212.14721v2`, lines 496–513, Figure 12 `\figlab{CubeUnf}`) under standard Lean axioms:

1. **Combinatorial Cube Map (`cubeMap`)**: constructs the explicit $24$-dart combinatorial cube
   `cubeMap : SimpleGraph.PolyhedralMap CubeDart` on `CubeDart := (Fin 3 → Bool) × Fin 3`, together
   with the canonical vertex bijection `cubeVertEquiv : cubeMap.Vert ≃ (Fin 3 → Bool)`, the $6$-face
   coordinate bijection `cubeFaceEquiv : cubeMap.Face ≃ Fin 3 × Bool`, and the $1$-skeleton graph
   isomorphism `cubeGraphIso : cubeMap.graph ≃g SimpleGraph.unitThreeCubeGraph`.
2. **Figure 12 Malkevitch Cube Realization (`malkevitchCubeCoords`, `malkevitchCubeRealization`)**:
   realizes the exact eight Figure 12 vertices (top $1 \times 2$ diamond at $z = 1 / 2$ and bottom
   $2 \times 4$ diamond at $z = 0$, recentered by `(0, 0, 1 / 4)`) with congruent planar trapezoid
   side faces via projective lifting (`translateDual`), horizontal diamond scaling (`mapLinear`),
   and primal recentering (`recenter`) of the standard cube realization `stdCubeRealization`,
   without requiring vertical scaling (`scaleZ`).
3. **Quantitative Angle & Curvature Verification and Overlapping Unfolding
   (`malkevitch_cube_unfolds_with_overlap`)**: proves at the top-diamond $\texttt{Z}$-path dart
   `malkevitchDart` that the corner angle at $a_2 = (0, 2, 1/2)$ equals
   $2 \arctan(1/2) \le \pi / 3$, the adjacent diamond edges have equal length $\sqrt{5}$, and the
   vertex curvatures at $a_1 = (-1, 0, 1/2)$ and $a_2 = (0, 2, 1/2)$ both lie strictly below
   $\pi / 9 = 20^\circ$, yielding an isometric planar edge-unfolding along a $\texttt{Z}$-cut
   spanning tree whose planar faces strictly overlap (`HasFaceOverlap malkevitchCubeRealization ι`).

## Main declarations

* `Papers.arxiv_2212_14721.CubeDart`, `Papers.arxiv_2212_14721.cubeInv`,
  `Papers.arxiv_2212_14721.cubeRot`, `Papers.arxiv_2212_14721.cubeMap`
* `Papers.arxiv_2212_14721.cubeVertEquiv`, `Papers.arxiv_2212_14721.cubeFaceEquiv`,
  `Papers.arxiv_2212_14721.cubeGraphIso`
* `Papers.arxiv_2212_14721.stdCubeRealization`, `Papers.arxiv_2212_14721.malkevitchCubeCoords`,
  `Papers.arxiv_2212_14721.malkevitchCubeNormal`,
  `Papers.arxiv_2212_14721.malkevitchCubeRealization`
* `Papers.arxiv_2212_14721.malkevitchDart`,
  `Papers.arxiv_2212_14721.malkevitchCubeRealization_cornerAngle_eq`,
  `Papers.arxiv_2212_14721.malkevitchCubeRealization_cornerAngle_le`,
  `Papers.arxiv_2212_14721.malkevitchCubeRealization_edge_dist_eq`,
  `Papers.arxiv_2212_14721.malkevitchCubeRealization_edge_dist_le`,
  `Papers.arxiv_2212_14721.malkevitchCubeRealization_vertexCurvature_zVert1_lt`,
  `Papers.arxiv_2212_14721.malkevitchCubeRealization_vertexCurvature_zVert2_lt`
* `Papers.arxiv_2212_14721.malkevitchCubeRealization_hasFaceOverlap`,
  `Papers.arxiv_2212_14721.malkevitch_cube_unfolds_with_overlap`

## Source correspondence

Corresponds to `AlwaysOverlap.tex`, Section 5 (lines 496–513) and
Figure 12 (`\figlab{CubeUnf}`, `Figures/CubeUnf`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open scoped RealInnerProductSpace
open SimpleGraph Equiv Equiv.Perm TauCeti

section CubeExample

local notation "E3" => EuclideanSpace ℝ (Fin 3)

@[elab_as_elim]
private theorem fin3_cases {motive : Fin 3 → Prop} (zero : motive 0) (one : motive 1)
    (two : motive 2) (i : Fin 3) : motive i := by
  rcases i with ⟨_ | _ | _ | n, hi⟩
  · exact zero
  · exact one
  · exact two
  · omega

/-! ### 1. Explicit 24-Dart Combinatorial Cube Map (`cubeMap`) -/

/-- Dart type of the $3$-dimensional cube: a vertex bitstring `b : Fin 3 → Bool` paired with an
outgoing coordinate axis `i : Fin 3` (`24` darts in total). -/
abbrev CubeDart : Type := (Fin 3 → Bool) × Fin 3

/-- Coordinate XOR parity `(b 0 != b 1) != b 2` of a cube vertex bitstring `b : Fin 3 → Bool`,
used to orient vertex rotations consistently across adjacent cube vertices. -/
def cubeParity (b : Fin 3 → Bool) : Bool :=
  (b 0 != b 1) != b 2

private theorem cubeParity_update_not (b : Fin 3 → Bool) (i : Fin 3) :
    cubeParity (Function.update b i (!b i)) = !cubeParity b := by
  induction i using fin3_cases
  · have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [cubeParity, Function.update_self, Function.update_of_ne h10,
      Function.update_of_ne h20]
    cases b 0 <;> cases b 1 <;> cases b 2 <;> rfl
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [cubeParity, Function.update_self, Function.update_of_ne h01,
      Function.update_of_ne h21]
    cases b 0 <;> cases b 1 <;> cases b 2 <;> rfl
  · have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [cubeParity, Function.update_self, Function.update_of_ne h02,
      Function.update_of_ne h12]
    cases b 0 <;> cases b 1 <;> cases b 2 <;> rfl

private theorem update_not_involutive (b : Fin 3 → Bool) (i : Fin 3) :
    Function.update (Function.update b i (!b i)) i (!(Function.update b i (!b i) i)) = b := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Fixed-point-free edge involution on `CubeDart` flipping bit `i` of vertex `b`. -/
def cubeInv : Perm CubeDart where
  toFun d := (Function.update d.1 d.2 (!d.1 d.2), d.2)
  invFun d := (Function.update d.1 d.2 (!d.1 d.2), d.2)
  left_inv d := by exact Prod.ext (update_not_involutive d.1 d.2) rfl
  right_inv d := by exact Prod.ext (update_not_involutive d.1 d.2) rfl

@[simp]
theorem cubeInv_apply (b : Fin 3 → Bool) (i : Fin 3) :
    cubeInv (b, i) = (Function.update b i (!b i), i) := rfl

/-- `cubeInv` is an involution on `CubeDart`. -/
theorem cubeInv_involutive : Function.Involutive cubeInv :=
  fun d ↦ Prod.ext (update_not_involutive d.1 d.2) rfl

/-- `cubeInv` has no fixed points. -/
theorem cubeInv_ne_self (d : CubeDart) : cubeInv d ≠ d := by
  rcases d with ⟨b, i⟩
  intro h
  have hi := congrFun (congrArg Prod.fst h) i
  rw [cubeInv_apply] at hi
  dsimp only at hi
  rw [Function.update_self] at hi
  exact Bool.not_ne_self (b i) hi

/-- Orientation-consistent cyclic vertex rotation on `CubeDart`: rotates the coordinate axis `i` by
`- 1` at odd-parity vertices and `+ 1` at even-parity vertices so that `cubeInv * cubeRot` traces
the six $4$-cycles of coordinate faces. -/
def cubeRot : Perm CubeDart where
  toFun d := (d.1, if cubeParity d.1 then d.2 - 1 else d.2 + 1)
  invFun d := (d.1, if cubeParity d.1 then d.2 + 1 else d.2 - 1)
  left_inv d := by
    rcases d with ⟨b, i⟩
    dsimp only
    cases cubeParity b <;> simp
  right_inv d := by
    rcases d with ⟨b, i⟩
    dsimp only
    cases cubeParity b <;> simp

@[simp]
theorem cubeRot_apply (b : Fin 3 → Bool) (i : Fin 3) :
    cubeRot (b, i) = (b, if cubeParity b then i - 1 else i + 1) := rfl

@[simp]
theorem cubeRot_symm_apply (b : Fin 3 → Bool) (i : Fin 3) :
    cubeRot.symm (b, i) = (b, if cubeParity b then i + 1 else i - 1) := rfl

@[simp]
theorem cubeRot_fst (d : CubeDart) : (cubeRot d).1 = d.1 := rfl

private theorem cubeRot_sameCycle_iff (a b : CubeDart) :
    cubeRot.SameCycle a b ↔ a.1 = b.1 := by
  constructor
  · intro hsc
    obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    clear hsc
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, cubeRot_fst]; exact ih
  · intro h
    rcases a with ⟨u, i⟩
    rcases b with ⟨v, j⟩
    dsimp only at h
    subst h
    induction i using fin3_cases <;> induction j using fin3_cases <;> cases hp : cubeParity u
    all_goals
      first
      | exact ⟨0, rfl⟩
      | exact ⟨1, by rw [zpow_one, cubeRot_apply, hp]; exact Prod.ext rfl (by dsimp only; decide)⟩
      | exact ⟨2, by
          rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Perm.mul_apply,
            cubeRot_apply, cubeRot_apply, hp]
          exact Prod.ext rfl (by dsimp only; decide)⟩

/-- Coordinate axis fixed by the face boundary $4$-cycle of `cubeInv * cubeRot` through `d`. -/
def cubeFaceAxis (d : CubeDart) : Fin 3 :=
  if cubeParity d.1 then d.2 + 1 else d.2 - 1

/-- Maps each dart `d : CubeDart` to the `(axis, value)` pair `(k, d.1 k) : Fin 3 × Bool` of the
unique coordinate face whose boundary cycle contains `d`. -/
def cubeFaceIdx (d : CubeDart) : Fin 3 × Bool :=
  (cubeFaceAxis d, d.1 (cubeFaceAxis d))

private theorem eq_of_fst_eq_of_cubeFaceAxis_eq {a b : CubeDart}
    (hfst : a.1 = b.1) (hax : cubeFaceAxis a = cubeFaceAxis b) : a = b := by
  rcases a with ⟨u, i⟩
  rcases b with ⟨v, j⟩
  dsimp only at hfst
  subst hfst
  refine Prod.ext rfl ?_
  dsimp only [cubeFaceAxis] at hax
  cases hp : cubeParity u <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hax
  · have h := congrArg (· + 1) hax
    simpa using h
  · have h := congrArg (· - 1) hax
    simpa using h

private theorem cubeFaceIdx_faceRot (d : CubeDart) :
    cubeFaceIdx ((cubeInv * cubeRot) d) = cubeFaceIdx d := by
  rcases d with ⟨b, i⟩
  rw [Perm.mul_apply, cubeRot_apply, cubeInv_apply]
  dsimp only [cubeFaceIdx, cubeFaceAxis]
  rw [cubeParity_update_not]
  have hsub : ∀ a : Fin 3, a - 1 - 1 = a + 1 := by decide
  have hadd : ∀ a : Fin 3, a + 1 + 1 = a - 1 := by decide
  have hne : ∀ a : Fin 3, a + 1 ≠ a - 1 := by decide
  cases cubeParity b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [hadd i, Function.update_of_ne (hne i).symm]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [hsub i, Function.update_of_ne (hne i)]

private def cubeFaceRep (fc : Fin 3 × Bool) : CubeDart :=
  let b : Fin 3 → Bool := Function.update (fun _ ↦ false) fc.1 fc.2
  (b, if cubeParity b then fc.1 - 1 else fc.1 + 1)

private theorem cubeFaceIdx_cubeFaceRep (fc : Fin 3 × Bool) :
    cubeFaceIdx (cubeFaceRep fc) = fc := by
  rcases fc with ⟨k, c⟩
  dsimp only [cubeFaceIdx, cubeFaceAxis, cubeFaceRep]
  set b : Fin 3 → Bool := Function.update (fun _ ↦ false) k c
  have hax : (if cubeParity b then (if cubeParity b then k - 1 else k + 1) + 1
      else (if cubeParity b then k - 1 else k + 1) - 1) = k := by
    cases cubeParity b <;> simp
  rw [hax]
  simp [b]

private theorem cubeFace_sameCycle_iff (a b : CubeDart) :
    (cubeInv * cubeRot).SameCycle a b ↔ cubeFaceIdx a = cubeFaceIdx b := by
  constructor
  · intro hsc
    obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    clear hsc
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, cubeFaceIdx_faceRot]
      exact ih
  · intro hEq
    set σ : Perm CubeDart := cubeInv * cubeRot
    have hax_eq : ∀ n : ℕ, cubeFaceIdx ((σ ^ n) a) = cubeFaceIdx a := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, cubeFaceIdx_faceRot, ih]
    rcases a with ⟨u, i⟩
    rcases b with ⟨v, j⟩
    have hk : cubeFaceAxis (u, i) = cubeFaceAxis (v, j) := by
      simpa only [cubeFaceIdx] using congrArg Prod.fst hEq
    have hvk : v (cubeFaceAxis (u, i)) = u (cubeFaceAxis (u, i)) := by
      have h2 : v (cubeFaceAxis (v, j)) = u (cubeFaceAxis (u, i)) := by
        simpa only [cubeFaceIdx] using (congrArg Prod.snd hEq).symm
      rwa [← hk] at h2
    set m : Fin 3 := if cubeParity u then i - 1 else i + 1
    have hmi : m ≠ i := by
      dsimp only [m]
      cases hp : cubeParity u <;> induction i using fin3_cases <;> decide
    have hstep1 : σ (u, i) = (Function.update u m (!u m), m) := by
      dsimp only [σ, m]; rw [Perm.mul_apply, cubeRot_apply, cubeInv_apply]
    have hm_back : (if cubeParity (Function.update u m (!u m)) then m - 1 else m + 1) = i := by
      rw [cubeParity_update_not]
      dsimp only [m]
      cases cubeParity u <;> simp
    have hstep2 : (σ ^ 2) (u, i) =
        (Function.update (Function.update u m (!u m)) i (!u i), i) := by
      rw [pow_two, Perm.mul_apply, hstep1]
      dsimp only [σ]
      rw [Perm.mul_apply, cubeRot_apply, hm_back, cubeInv_apply, Function.update_of_ne hmi.symm]
    have hm_fwd :
        (if cubeParity (Function.update (Function.update u m (!u m)) i (!u i))
          then i - 1 else i + 1) = m := by
      have hp2 : cubeParity (Function.update (Function.update u m (!u m)) i (!u i)) =
          cubeParity u := by
        have h1 := cubeParity_update_not (Function.update u m (!u m)) i
        rw [Function.update_of_ne hmi.symm] at h1
        rw [h1, cubeParity_update_not, Bool.not_not]
      rw [hp2]
    have hstep3 : (σ ^ 3) (u, i) = (Function.update u i (!u i), m) := by
      change (σ ^ (2 + 1)) (u, i) = (Function.update u i (!u i), m)
      rw [pow_succ', Perm.mul_apply, hstep2]
      dsimp only [σ]
      rw [Perm.mul_apply, cubeRot_apply, hm_fwd, cubeInv_apply]
      refine Prod.ext ?_ rfl
      ext t
      by_cases htm : t = m
      · subst htm; simp [hmi]
      · by_cases hti : t = i
        · subst hti; simp [htm]
        · simp [htm, hti]
    have htri : ∀ t : Fin 3, t = cubeFaceAxis (u, i) ∨ t = i ∨ t = m := by
      have h0 : ∀ a t : Fin 3, t = a - 1 ∨ t = a ∨ t = a + 1 := by decide
      have h1 : ∀ a t : Fin 3, t = a + 1 ∨ t = a ∨ t = a - 1 := by decide
      intro t
      dsimp only [cubeFaceAxis, m]
      cases cubeParity u
      · exact h0 i t
      · exact h1 i t
    have hki : cubeFaceAxis (u, i) ≠ i := by
      dsimp only [cubeFaceAxis]
      cases hp : cubeParity u <;> induction i using fin3_cases <;> decide
    have hkm : cubeFaceAxis (u, i) ≠ m := by
      dsimp only [cubeFaceAxis, m]
      cases hp : cubeParity u <;> induction i using fin3_cases <;> decide
    have hex : ∃ n : ℕ, ((σ ^ n) (u, i)).1 = v := by
      by_cases hvi : v i = u i <;> by_cases hvm : v m = u m
      · refine ⟨0, ?_⟩
        ext t
        rcases htri t with ht | ht | ht <;> rw [ht]
        · exact hvk.symm
        · exact hvi.symm
        · exact hvm.symm
      · refine ⟨1, ?_⟩
        rw [pow_one, hstep1]
        ext t
        rcases htri t with ht | ht | ht <;> rw [ht]
        · simp [hkm, hvk]
        · simp [hmi.symm, hvi]
        · simp only [Function.update_self]
          cases hu_m : u m <;> cases hv_m : v m <;> simp_all
      · refine ⟨3, ?_⟩
        rw [hstep3]
        ext t
        rcases htri t with ht | ht | ht <;> rw [ht]
        · simp [hki, hvk]
        · simp only [Function.update_self]
          cases hu_i : u i <;> cases hv_i : v i <;> simp_all
        · simp [hmi, hvm]
      · refine ⟨2, ?_⟩
        rw [hstep2]
        ext t
        rcases htri t with ht | ht | ht <;> rw [ht]
        · simp [hki, hkm, hvk]
        · simp only [Function.update_self]
          cases hu_i : u i <;> cases hv_i : v i <;> simp_all
        · simp only [Function.update_of_ne hmi, Function.update_self]
          cases hu_m : u m <;> cases hv_m : v m <;> simp_all
    obtain ⟨n, hn⟩ := hex
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    refine eq_of_fst_eq_of_cubeFaceAxis_eq hn ?_
    have h1 : cubeFaceAxis ((σ ^ n) (u, i)) = cubeFaceAxis (u, i) := by
      simpa only [cubeFaceIdx] using congrArg Prod.fst (hax_eq n)
    exact h1.trans hk

private def cubeVertEquivRaw : dartVert cubeRot ≃ (Fin 3 → Bool) where
  toFun := Quotient.lift Prod.fst fun a b h ↦ (cubeRot_sameCycle_iff a b).mp h
  invFun b := dartVertMk cubeRot (b, 0)
  left_inv q := Quotient.inductionOn q fun _ ↦
    dartVertMk_eq_iff.mpr ((cubeRot_sameCycle_iff _ _).mpr rfl)
  right_inv _ := rfl

private def cubeFaceEquivRaw : dartVert (cubeInv * cubeRot) ≃ Fin 3 × Bool where
  toFun := Quotient.lift cubeFaceIdx fun a b h ↦ (cubeFace_sameCycle_iff a b).mp h
  invFun fc := dartVertMk (cubeInv * cubeRot) (cubeFaceRep fc)
  left_inv q := Quotient.inductionOn q fun d ↦
    dartVertMk_eq_iff.mpr ((cubeFace_sameCycle_iff (cubeFaceRep (cubeFaceIdx d)) d).mpr
      (cubeFaceIdx_cubeFaceRep (cubeFaceIdx d)))
  right_inv fc := cubeFaceIdx_cubeFaceRep fc

private def cubeGraphIsoRaw : dartGraph cubeRot cubeInv ≃g unitThreeCubeGraph where
  toEquiv := cubeVertEquivRaw
  map_rel_iff' {q₁ q₂} := by
    obtain ⟨d₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨d₂, rfl⟩ := Quotient.exists_rep q₂
    change unitThreeCubeGraph.Adj d₁.1 d₂.1 ↔
      (dartGraph cubeRot cubeInv).Adj (dartVertMk cubeRot d₁) (dartVertMk cubeRot d₂)
    rw [cubeThreeGraph_adj, dartGraph_adj_iff cubeInv_involutive]
    constructor
    · rintro ⟨i, hi, hrest⟩
      have hne : dartVertMk cubeRot d₁ ≠ dartVertMk cubeRot d₂ := fun hEq ↦
        hi (congrFun ((cubeRot_sameCycle_iff d₁ d₂).mp (dartVertMk_eq_iff.mp hEq)) i)
      refine ⟨hne, (d₁.1, i),
        dartVertMk_eq_iff.mpr ((cubeRot_sameCycle_iff _ _).mpr rfl), ?_⟩
      apply dartVertMk_eq_iff.mpr
      rw [cubeRot_sameCycle_iff, cubeInv_apply]
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        cases h1 : d₁.1 j <;> cases h2 : d₂.1 j <;> simp_all
      · simp [hj, hrest j hj]
    · rintro ⟨_, ⟨b, i⟩, hb1, hb2⟩
      have hu : b = d₁.1 := (cubeRot_sameCycle_iff _ _).mp (dartVertMk_eq_iff.mp hb1)
      have hv : Function.update b i (!b i) = d₂.1 :=
        (cubeRot_sameCycle_iff _ _).mp (dartVertMk_eq_iff.mp hb2)
      subst hu
      rw [← hv]
      exact ⟨i, by simp, fun j hj ↦ by simp [hj]⟩

/-- Explicit $24$-dart combinatorial polyhedral map of the $3$-dimensional cube ($8$ vertices,
$12$ edges, $6$ quadrilateral faces, Euler characteristic $8 - 12 + 6 = 2$). -/
def cubeMap : PolyhedralMap CubeDart where
  rot := cubeRot
  inv := cubeInv
  inv_involutive := cubeInv_involutive
  inv_ne_self := cubeInv_ne_self
  pretransitive := by
    have hconn3 : (dartGraph cubeRot cubeInv).IsVertexConnected 3 :=
      cubeGraphIsoRaw.isVertexConnected_iff.mp isVertexConnected_three_cubeThreeGraph
    have hpre : ((dartGraph cubeRot cubeInv).deleteEdges ∅).Preconnected := by
      rw [SimpleGraph.deleteEdges_empty]
      exact (hconn3.connected (by decide)).preconnected
    exact isPretransitive_of_deleteEdges_preconnected cubeInv_involutive cubeInv_involutive
      hpre (fun _ _ ↦ rfl)
  eulerChar_eq_two := by
    rw [dartEulerChar_def]
    have hV : orbitCount cubeRot = 8 := by
      rw [orbitCount_def]
      change Nat.card (dartVert cubeRot) = 8
      rw [Nat.card_congr cubeVertEquivRaw, Nat.card_eq_fintype_card]
      decide
    have hF : orbitCount (cubeInv * cubeRot) = 6 := by
      rw [orbitCount_def]
      change Nat.card (dartVert (cubeInv * cubeRot)) = 6
      rw [Nat.card_congr cubeFaceEquivRaw, Nat.card_eq_fintype_card]
      decide
    have hpm : IsPerfectMatching cubeInv :=
      isPerfectMatching_iff.mpr ⟨cubeInv_involutive, cubeInv_ne_self⟩
    have h2E : 2 * involutionEdgeCount cubeInv = Fintype.card CubeDart :=
      two_mul_involutionEdgeCount_of_isPerfectMatching hpm
    have hD : Fintype.card CubeDart = 24 := by decide
    omega
  no_loops := fun d hsc ↦ by
    rcases d with ⟨b, i⟩
    have hi := congrFun ((cubeRot_sameCycle_iff (b, i) (cubeInv (b, i))).mp hsc) i
    rw [cubeInv_apply] at hi
    dsimp only at hi
    rw [Function.update_self] at hi
    exact Bool.not_ne_self (b i) hi.symm
  no_parallel := fun d₁ d₂ h1 h2 ↦ by
    have hu : d₁.1 = d₂.1 := (cubeRot_sameCycle_iff d₁ d₂).mp h1
    have hv : (cubeInv d₁).1 = (cubeInv d₂).1 :=
      (cubeRot_sameCycle_iff (cubeInv d₁) (cubeInv d₂)).mp h2
    rcases d₁ with ⟨b₁, i₁⟩
    rcases d₂ with ⟨b₂, i₂⟩
    dsimp only at hu
    subst hu
    refine Prod.ext rfl ?_
    by_contra hne
    have hi := congrFun hv i₁
    rw [cubeInv_apply, cubeInv_apply] at hi
    dsimp only at hi
    rw [Function.update_self, Function.update_of_ne hne] at hi
    exact Bool.not_ne_self (b₁ i₁) hi
  vertexConnected_three := by
    exact cubeGraphIsoRaw.isVertexConnected_iff.mp isVertexConnected_three_cubeThreeGraph

@[simp] theorem cubeMap_rot : cubeMap.rot = cubeRot := by rfl
@[simp] theorem cubeMap_inv : cubeMap.inv = cubeInv := by rfl

/-- Canonical bijection between the vertices of `cubeMap` and bitstrings `Fin 3 → Bool`. -/
@[no_expose]
def cubeVertEquiv : cubeMap.Vert ≃ (Fin 3 → Bool) := cubeVertEquivRaw

/-- Canonical bijection between the six faces of `cubeMap` and coordinate pairs `Fin 3 × Bool`. -/
@[no_expose]
def cubeFaceEquiv : cubeMap.Face ≃ Fin 3 × Bool := cubeFaceEquivRaw

/-- Graph isomorphism between the $1$-skeleton `cubeMap.graph` and the canonical $3$-cube graph
`SimpleGraph.unitThreeCubeGraph`. -/
@[no_expose]
def cubeGraphIso : cubeMap.graph ≃g unitThreeCubeGraph := cubeGraphIsoRaw

@[simp]
theorem cubeVertEquiv_vertOf (d : CubeDart) :
    cubeVertEquiv (cubeMap.vertOf d) = d.1 := by rfl

@[simp]
theorem cubeVertEquiv_symm_eq (b : Fin 3 → Bool) :
    cubeVertEquiv.symm b = cubeMap.vertOf (b, 0) := by rfl

@[simp]
theorem cubeFaceEquiv_faceOf (d : CubeDart) :
    cubeFaceEquiv (cubeMap.faceOf d) = cubeFaceIdx d := by rfl

@[simp]
theorem cubeGraphIso_apply (x : cubeMap.Vert) :
    cubeGraphIso x = cubeVertEquiv x := by rfl

/-- Incidence characterization in `cubeMap`: vertex `x` lies on face `y` if and only if bit
`(cubeFaceEquiv y).1` of `cubeVertEquiv x` equals `(cubeFaceEquiv y).2`. -/
theorem cubeMap_incident_iff (x : cubeMap.Vert) (y : cubeMap.Face) :
    cubeMap.Incident x y ↔ (cubeVertEquiv x) (cubeFaceEquiv y).1 = (cubeFaceEquiv y).2 := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    rfl
  · intro hEq
    set b := cubeVertEquiv x
    set fc := cubeFaceEquiv y
    let d : CubeDart := (b, if cubeParity b then fc.1 - 1 else fc.1 + 1)
    refine ⟨d, cubeVertEquiv.injective (by simp [d, b]), cubeFaceEquiv.injective ?_⟩
    rw [cubeFaceEquiv_faceOf]
    dsimp only [cubeFaceIdx, cubeFaceAxis, d]
    have hax : (if cubeParity b then (if cubeParity b then fc.1 - 1 else fc.1 + 1) + 1
        else (if cubeParity b then fc.1 - 1 else fc.1 + 1) - 1) = fc.1 := by
      cases cubeParity b <;> simp
    rw [hax]
    exact Prod.ext rfl hEq

private theorem cubeMap_degree_eq_three (x : cubeMap.Vert) : cubeMap.degree x = 3 := by
  obtain ⟨b, rfl⟩ := cubeVertEquiv.symm.surjective x
  rw [cubeMap.degree_def]
  have hset : ({d : CubeDart | cubeMap.vertOf d = cubeVertEquiv.symm b} : Set CubeDart) =
      ↑({(b, (0 : Fin 3)), (b, 1), (b, 2)} : Finset CubeDart) := by
    ext ⟨u, i⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    have hv : (cubeMap.vertOf (u, i) = cubeVertEquiv.symm b) ↔ u = b :=
      ⟨fun h ↦ by simpa using congrArg cubeVertEquiv h,
       fun h ↦ cubeVertEquiv.injective (by simp [h])⟩
    rw [hv]
    induction i using fin3_cases <;> simp
  rw [hset, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

/-! ### 2. Standard `[-1, 1]^3` Realization and Figure 12 Malkevitch Cube Realization -/

private def stdCubeVert (b : Fin 3 → Bool) : E3 :=
  mkE3 (if b 0 then 1 else -1) (if b 1 then 1 else -1) (if b 2 then 1 else -1)

private def stdCubeNormal (fc : Fin 3 × Bool) : E3 :=
  let s : ℝ := if fc.2 then 1 else -1
  match fc.1 with
  | ⟨0, _⟩ => mkE3 s 0 0
  | ⟨1, _⟩ => mkE3 0 s 0
  | ⟨2, _⟩ => mkE3 0 0 s

private theorem stdCubeVert_ofLp (b : Fin 3 → Bool) (i : Fin 3) :
    (stdCubeVert b).ofLp i = if b i then 1 else -1 := by
  induction i using fin3_cases <;> rfl

private theorem inner_stdCubeNormal (p : E3) (fc : Fin 3 × Bool) :
    ⟪p, stdCubeNormal fc⟫ = (if fc.2 then 1 else -1) * p.ofLp fc.1 := by
  rcases fc with ⟨i, c⟩
  induction i using fin3_cases <;> simp [stdCubeNormal, inner_eq_three]

private theorem convexHull_stdCubeVert :
    convexHull ℝ (Set.range stdCubeVert) =
      {p : E3 | ∀ fc : Fin 3 × Bool, ⟪p, stdCubeNormal fc⟫ ≤ 1} := by
  let A : E3 →ᵃ[ℝ] E3 := (2 : ℝ) • AffineMap.id ℝ E3 - AffineMap.const ℝ E3 (mkE3 1 1 1)
  have hA_apply : ∀ x : E3, A x = (2 : ℝ) • x - mkE3 1 1 1 := fun _ ↦ rfl
  have hA_vert : ∀ b : Fin 3 → Bool, A (unitThreeCubeVertex b) = stdCubeVert b := fun b ↦ by
    ext i
    induction i using fin3_cases <;> simp [hA_apply, stdCubeVert] <;> cases b _ <;> norm_num
  have hrange : Set.range stdCubeVert = A '' Set.range unitThreeCubeVertex := by
    ext p
    simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨unitThreeCubeVertex b, ⟨b, rfl⟩, hb ▸ hA_vert b⟩,
      fun ⟨_, ⟨b, rfl⟩, hp⟩ ↦ ⟨b, (hA_vert b) ▸ hp⟩⟩
  rw [hrange, ← A.image_convexHull, ← unitThreeCube_eq_convexHull]
  ext p
  simp only [Set.mem_image, mem_unitThreeCube_iff, Set.mem_ofPred_eq, hA_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨i, c⟩
    rw [inner_stdCubeNormal]
    have hi : ((2 : ℝ) • x - mkE3 1 1 1).ofLp i = 2 * x.ofLp i - 1 := by
      induction i using fin3_cases <;> simp
    rw [hi]
    cases c <;> simp <;> linarith [(hx i).1, (hx i).2]
  · intro hp
    refine ⟨(1 / 2 : ℝ) • (p + mkE3 1 1 1), fun i ↦ ?_, ?_⟩
    · have h_hi := hp (i, true)
      have h_lo := hp (i, false)
      rw [inner_stdCubeNormal] at h_hi h_lo
      simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h_hi h_lo
      have hc : ((1 / 2 : ℝ) • (p + mkE3 1 1 1)).ofLp i = (p.ofLp i + 1) / 2 := by
        induction i using fin3_cases <;> simp <;> ring
      rw [hc]
      exact ⟨by linarith, by linarith⟩
    · ext i; induction i using fin3_cases <;> simp

private theorem convexHull_stdCubeNormal :
    convexHull ℝ (Set.range stdCubeNormal) =
      {q : E3 | ∀ b : Fin 3 → Bool, ⟪stdCubeVert b, q⟫ ≤ 1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨fc, rfl⟩ b
      rw [inner_stdCubeNormal, stdCubeVert_ofLp]
      cases fc.2 <;> cases b fc.1 <;> norm_num
    · intro q₁ hq₁ q₂ hq₂ a c ha hc hac b
      change ⟪stdCubeVert b, a • q₁ + c • q₂⟫ ≤ 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      nlinarith [hq₁ b, hq₂ b]
  · intro q hq
    let bSgn : Fin 3 → Bool := fun i ↦ decide (0 ≤ q.ofLp i)
    have hs_le : |q.ofLp 0| + |q.ofLp 1| + |q.ofLp 2| ≤ 1 := by
      have hb := hq bSgn
      rw [inner_eq_three] at hb
      have hterm : ∀ i : Fin 3, (stdCubeVert bSgn).ofLp i * q.ofLp i = |q.ofLp i| := fun i ↦ by
        rw [stdCubeVert_ofLp]
        by_cases hi : 0 ≤ q.ofLp i
        · simp [bSgn, hi, abs_of_nonneg hi]
        · have hlt : q.ofLp i ≤ 0 := le_of_not_ge hi
          simp [bSgn, hi, abs_of_nonpos hlt]
      rwa [hterm 0, hterm 1, hterm 2] at hb
    set s := |q.ofLp 0| + |q.ofLp 1| + |q.ofLp 2|
    let w : Fin 3 × Bool → ℝ := fun fc ↦
      (1 - s) / 6 + if fc.2 then max (q.ofLp fc.1) 0 else max (-q.ofLp fc.1) 0
    have hw0 : ∀ fc ∈ (Finset.univ : Finset (Fin 3 × Bool)), 0 ≤ w fc := fun fc _ ↦ by
      dsimp only [w]
      have h1 : 0 ≤ (1 - s) / 6 := by linarith
      cases fc.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        linarith [le_max_right (q.ofLp fc.1) 0, le_max_right (-q.ofLp fc.1) 0]
    have hmax_add : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx, add_zero]
      · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx, zero_add]
    have hmax_sub : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]
    have hw1 : ∑ fc : Fin 3 × Bool, w fc = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.sum_univ_three, w, ↓reduceIte, Bool.false_eq_true]
      have h0 := hmax_add (q.ofLp 0)
      have h1 := hmax_add (q.ofLp 1)
      have h2 := hmax_add (q.ofLp 2)
      dsimp only [s]
      linarith
    have hcm : (Finset.univ : Finset (Fin 3 × Bool)).centerMass w stdCubeNormal = q := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      ext k
      have hof : (∑ fc : Fin 3 × Bool, w fc • stdCubeNormal fc).ofLp k =
          ∑ fc : Fin 3 × Bool, w fc * (stdCubeNormal fc).ofLp k := by
        simp [WithLp.ofLp_sum, Finset.sum_apply]
      rw [hof, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.sum_univ_three]
      induction k using fin3_cases
      · have hsub := hmax_sub (q.ofLp 0); simp [w, stdCubeNormal]; linarith
      · have hsub := hmax_sub (q.ofLp 1); simp [w, stdCubeNormal]; linarith
      · have hsub := hmax_sub (q.ofLp 2); simp [w, stdCubeNormal]; linarith
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull _ hw0 (by rw [hw1]; exact zero_lt_one)
      (fun fc _ ↦ ⟨fc, rfl⟩)

/-- Canonical metric realization of `cubeMap` as the standard cube $[-1, 1]^3 \subset \mathbb{R}^3$
with vertices `(±1, ±1, ±1)` and unit coordinate face normals `±eᵢ`. -/
@[no_expose]
noncomputable def stdCubeRealization : PolyhedralRealization cubeMap where
  v x := stdCubeVert (cubeVertEquiv x)
  f y := stdCubeNormal (cubeFaceEquiv y)
  incident_inner x y hI := by
    have hEq := (cubeMap_incident_iff x y).mp hI
    rw [inner_stdCubeNormal, stdCubeVert_ofLp, hEq]
    cases (cubeFaceEquiv y).2 <;> norm_num
  not_incident_inner x y hnI := by
    have hne := mt (cubeMap_incident_iff x y).mpr hnI
    rw [inner_stdCubeNormal, stdCubeVert_ofLp]
    cases hb : (cubeVertEquiv x) (cubeFaceEquiv y).1 <;>
      cases hc : (cubeFaceEquiv y).2 <;> simp_all
  polytope_eq := by
    change convexHull ℝ (Set.range (stdCubeVert ∘ cubeVertEquiv)) = _
    rw [cubeVertEquiv.surjective.range_comp stdCubeVert, convexHull_stdCubeVert]
    ext p
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hp y ↦ hp (cubeFaceEquiv y),
      fun hp fc ↦ by simpa using hp (cubeFaceEquiv.symm fc)⟩
  dual_polytope_eq := by
    change convexHull ℝ (Set.range (stdCubeNormal ∘ cubeFaceEquiv)) = _
    rw [cubeFaceEquiv.surjective.range_comp stdCubeNormal, convexHull_stdCubeNormal]
    ext q
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hq x ↦ hq (cubeVertEquiv x),
      fun hq b ↦ by simpa using hq (cubeVertEquiv.symm b)⟩

/-- Explicit vertex coordinates of Malkevitch's combinatorial cube realization (`Section 5`,
Figure 12): top $1 \times 2$ diamond at $z = 1 / 2$ (`b 2 = true`) with vertices $(-1, 0, 1/2)$,
$(1, 0, 1/2)$, $(0, -2, 1/2)$, $(0, 2, 1/2)$, and bottom $2 \times 4$ diamond at $z = 0$
(`b 2 = false`) with vertices $(-2, 0, 0)$, $(2, 0, 0)$, $(0, -4, 0)$, $(0, 4, 0)$. -/
noncomputable def malkevitchCubeCoords (b : Fin 3 → Bool) : EuclideanSpace ℝ (Fin 3) :=
  let s₀ : ℝ := if b 0 then 1 else -1
  let s₁ : ℝ := if b 1 then 1 else -1
  if b 2 then
    mkE3 ((s₀ - s₁) / 2) (s₀ + s₁) (1 / 2)
  else
    mkE3 (s₀ - s₁) (2 * (s₀ + s₁)) 0

/-- Definitional expansion of `malkevitchCubeCoords`. -/
theorem malkevitchCubeCoords_def (b : Fin 3 → Bool) :
    malkevitchCubeCoords b =
      let s₀ : ℝ := if b 0 then 1 else -1
      let s₁ : ℝ := if b 1 then 1 else -1
      if b 2 then
        mkE3 ((s₀ - s₁) / 2) (s₀ + s₁) (1 / 2)
      else
        mkE3 (s₀ - s₁) (2 * (s₀ + s₁)) 0 := rfl

private theorem mkE3_eq_iff {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    mkE3 x₁ y₁ z₁ = mkE3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun p : E3 ↦ p.ofLp 0) h,
      by simpa using congrArg (fun p : E3 ↦ p.ofLp 1) h,
      by simpa using congrArg (fun p : E3 ↦ p.ofLp 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- The image of `malkevitchCubeCoords` equals the exact eight-vertex set displayed in the caption
of Figure 12 (`AlwaysOverlap.tex`, line 511). -/
theorem range_malkevitchCubeCoords :
    Set.range malkevitchCubeCoords =
      {mkE3 (-1) 0 (1 / 2), mkE3 1 0 (1 / 2), mkE3 0 (-2) (1 / 2), mkE3 0 2 (1 / 2),
       mkE3 (-2) 0 0, mkE3 2 0 0, mkE3 0 (-4) 0, mkE3 0 4 0} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b, rfl⟩
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
      simp only [malkevitchCubeCoords, h0, h1, h2, ↓reduceIte, Bool.false_eq_true,
        Set.mem_insert_iff, Set.mem_singleton_iff, mkE3_eq_iff] <;>
      norm_num
  · rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨![false, true, true], ?_⟩
      rw [malkevitchCubeCoords_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte, mkE3_eq_iff]
      norm_num
    · refine ⟨![true, false, true], ?_⟩
      rw [malkevitchCubeCoords_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte, mkE3_eq_iff]
      norm_num
    · refine ⟨![false, false, true], ?_⟩
      rw [malkevitchCubeCoords_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte, mkE3_eq_iff]
      norm_num
    · refine ⟨![true, true, true], ?_⟩
      rw [malkevitchCubeCoords_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ↓reduceIte, mkE3_eq_iff]
      norm_num
    · refine ⟨![false, true, false], ?_⟩
      rw [malkevitchCubeCoords_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte, mkE3_eq_iff]
      norm_num
    · refine ⟨![true, false, false], ?_⟩
      rw [malkevitchCubeCoords_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte, mkE3_eq_iff]
      norm_num
    · refine ⟨![false, false, false], ?_⟩
      rw [malkevitchCubeCoords_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte, mkE3_eq_iff]
      norm_num
    · refine ⟨![true, true, false], ?_⟩
      rw [malkevitchCubeCoords_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte, mkE3_eq_iff]
      norm_num

/-- Explicit outward face normals of the recentered Malkevitch cube realization: `(0, 0, 4)` on the
top diamond, `(0, 0, -4)` on the bottom diamond, and `(±2/3, ±1/3, 4/3)` on the four congruent
trapezoid side faces. -/
noncomputable def malkevitchCubeNormal (fc : Fin 3 × Bool) : EuclideanSpace ℝ (Fin 3) :=
  let s : ℝ := if fc.2 then 1 else -1
  match fc.1 with
  | ⟨0, _⟩ => mkE3 ((2 / 3) * s) ((1 / 3) * s) (4 / 3)
  | ⟨1, _⟩ => mkE3 (-(2 / 3) * s) ((1 / 3) * s) (4 / 3)
  | ⟨2, _⟩ => mkE3 0 0 (4 * s)

private noncomputable def malkevitchL : E3 →ₗ[ℝ] E3 where
  toFun p := mkE3 ((2 / 3) * (p.ofLp 0 - p.ofLp 1)) ((4 / 3) * (p.ofLp 0 + p.ofLp 1))
    ((2 / 9) * p.ofLp 2)
  map_add' p q := by ext i; induction i using fin3_cases <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by
    ext i; induction i using fin3_cases <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private noncomputable def malkevitchLInv : E3 →ₗ[ℝ] E3 where
  toFun q := mkE3 ((3 / 4) * q.ofLp 0 + (3 / 8) * q.ofLp 1)
    (-(3 / 4) * q.ofLp 0 + (3 / 8) * q.ofLp 1) ((9 / 2) * q.ofLp 2)
  map_add' p q := by ext i; induction i using fin3_cases <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by
    ext i; induction i using fin3_cases <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private noncomputable def malkevitchLDual : E3 →ₗ[ℝ] E3 where
  toFun q := mkE3 ((3 / 4) * (q.ofLp 0 - q.ofLp 1)) ((3 / 8) * (q.ofLp 0 + q.ofLp 1))
    ((9 / 2) * q.ofLp 2)
  map_add' p q := by ext i; induction i using fin3_cases <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by
    ext i; induction i using fin3_cases <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private noncomputable def malkevitchLDualInv : E3 →ₗ[ℝ] E3 where
  toFun q := mkE3 ((2 / 3) * q.ofLp 0 + (4 / 3) * q.ofLp 1)
    (-(2 / 3) * q.ofLp 0 + (4 / 3) * q.ofLp 1) ((2 / 9) * q.ofLp 2)
  map_add' p q := by ext i; induction i using fin3_cases <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by
    ext i; induction i using fin3_cases <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem malkevitchL_right_inv (p : E3) : malkevitchL (malkevitchLInv p) = p := by
  ext i; induction i using fin3_cases <;> simp [malkevitchL, malkevitchLInv] <;> ring

private theorem malkevitchLDual_right_inv (q : E3) :
    malkevitchLDual (malkevitchLDualInv q) = q := by
  ext i; induction i using fin3_cases <;> simp [malkevitchLDual, malkevitchLDualInv] <;> ring

private theorem inner_malkevitchL_malkevitchLDual (p q : E3) :
    ⟪malkevitchL p, malkevitchLDual q⟫ = ⟪p, q⟫ := by
  rw [inner_eq_three, inner_eq_three]
  simp only [malkevitchL, malkevitchLDual, LinearMap.coe_mk, AddHom.coe_mk,
    mkE3_zero, mkE3_one, mkE3_two]
  ring

private theorem stdCube_dualShift_lt_one (x : cubeMap.Vert) :
    ⟪stdCubeRealization.v x, mkE3 0 0 (-1 / 3)⟫ < 1 := by
  change ⟪stdCubeVert (cubeVertEquiv x), mkE3 0 0 (-1 / 3)⟫ < 1
  simp only [stdCubeVert, inner_mkE3]
  cases (cubeVertEquiv x) 2 <;> norm_num

private noncomputable def malkevitchPreRealization : PolyhedralRealization cubeMap :=
  (stdCubeRealization.translateDual (mkE3 0 0 (-1 / 3)) stdCube_dualShift_lt_one).mapLinear
    malkevitchL malkevitchLInv malkevitchLDual malkevitchLDualInv
    malkevitchL_right_inv malkevitchLDual_right_inv inner_malkevitchL_malkevitchLDual

private theorem malkevitchPreRealization_recenter_lt_one (y : cubeMap.Face) :
    ⟪mkE3 0 0 (-1 / 12), malkevitchPreRealization.f y⟫ < 1 := by
  dsimp only [malkevitchPreRealization]
  rw [PolyhedralRealization.mapLinear_f, PolyhedralRealization.translateDual_f]
  change ⟪mkE3 0 0 (-1 / 12),
    malkevitchLDual (stdCubeNormal (cubeFaceEquiv y) - mkE3 0 0 (-1 / 3))⟫ < 1
  rcases hfc : cubeFaceEquiv y with ⟨i, c⟩
  induction i using fin3_cases <;> cases c <;>
    simp only [stdCubeNormal, malkevitchLDual, LinearMap.coe_mk, AddHom.coe_mk,
      mkE3_sub, mkE3_zero, mkE3_one, mkE3_two, inner_mkE3, ↓reduceIte, Bool.false_eq_true] <;>
    norm_num

/-- Metric convex polyhedral realization of Malkevitch's combinatorial cube (`Section 5`,
Figure 12), obtained from `stdCubeRealization` by projective base lifting (`translateDual`),
horizontal diamond scaling (`mapLinear`), and origin recentering by `(0, 0, 1 / 4)` (`recenter`),
without vertical scaling. -/
@[no_expose]
noncomputable def malkevitchCubeRealization : PolyhedralRealization cubeMap :=
  malkevitchPreRealization.recenter (mkE3 0 0 (-1 / 12)) malkevitchPreRealization_recenter_lt_one

@[simp]
theorem malkevitchCubeRealization_v (x : cubeMap.Vert) :
    malkevitchCubeRealization.v x = malkevitchCubeCoords (cubeVertEquiv x) - mkE3 0 0 (1 / 4) := by
  dsimp only [malkevitchCubeRealization]
  rw [PolyhedralRealization.recenter_v]
  dsimp only [malkevitchPreRealization]
  rw [PolyhedralRealization.mapLinear_v, PolyhedralRealization.translateDual_v]
  change malkevitchL ((1 - ⟪stdCubeVert (cubeVertEquiv x), mkE3 0 0 (-1 / 3)⟫)⁻¹ •
      stdCubeVert (cubeVertEquiv x)) - mkE3 0 0 (-1 / 12) =
    malkevitchCubeCoords (cubeVertEquiv x) - mkE3 0 0 (1 / 4)
  set b := cubeVertEquiv x
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    simp only [stdCubeVert, malkevitchL, malkevitchCubeCoords, LinearMap.coe_mk, AddHom.coe_mk,
      h0, h1, h2, ↓reduceIte, Bool.false_eq_true, inner_mkE3, mkE3_smul, mkE3_sub,
      mkE3_zero, mkE3_one, mkE3_two, mkE3_eq_iff] <;>
    norm_num

/-- Shifting `malkevitchCubeRealization.v x` upward by `(0, 0, 1 / 4)` recovers the exact Figure 12
coordinates `malkevitchCubeCoords (cubeVertEquiv x)`. -/
theorem malkevitchCubeRealization_v_add_shift (x : cubeMap.Vert) :
    malkevitchCubeRealization.v x + mkE3 0 0 (1 / 4) = malkevitchCubeCoords (cubeVertEquiv x) := by
  rw [malkevitchCubeRealization_v, sub_add_cancel]

@[simp]
theorem malkevitchCubeRealization_f (y : cubeMap.Face) :
    malkevitchCubeRealization.f y = malkevitchCubeNormal (cubeFaceEquiv y) := by
  dsimp only [malkevitchCubeRealization]
  rw [PolyhedralRealization.recenter_f]
  dsimp only [malkevitchPreRealization]
  rw [PolyhedralRealization.mapLinear_f, PolyhedralRealization.translateDual_f]
  change (1 - ⟪mkE3 0 0 (-1 / 12),
      malkevitchLDual (stdCubeNormal (cubeFaceEquiv y) - mkE3 0 0 (-1 / 3))⟫)⁻¹ •
    malkevitchLDual (stdCubeNormal (cubeFaceEquiv y) - mkE3 0 0 (-1 / 3)) =
    malkevitchCubeNormal (cubeFaceEquiv y)
  rcases hfc : cubeFaceEquiv y with ⟨i, c⟩
  induction i using fin3_cases <;> cases c <;>
    simp only [stdCubeNormal, malkevitchLDual, malkevitchCubeNormal, LinearMap.coe_mk,
      AddHom.coe_mk, ↓reduceIte, Bool.false_eq_true, mkE3_sub, mkE3_smul, inner_mkE3,
      mkE3_zero, mkE3_one, mkE3_two, mkE3_eq_iff] <;>
    norm_num

/-! ### 3. Section 5 Quantitative Angle & Curvature Verification and Overlapping Unfolding -/

/-- Starting dart on the top $1 \times 2$ diamond face of `cubeMap` tracing the Figure 12
$\texttt{Z}$-path $a_1 = (-1, 0, 1/2) \to a_2 = (0, 2, 1/2) \to a_3 = (1, 0, 1/2) \to
b_3 = (2, 0, 0)$. -/
def malkevitchDart : CubeDart := (![false, true, true], 0)

/-- Definitional expansion of `malkevitchDart`. -/
theorem malkevitchDart_def : malkevitchDart = (![false, true, true], 0) := rfl

private theorem zVert1_malkevitchDart_v :
    malkevitchCubeRealization.v (zVert1 cubeMap malkevitchDart) = mkE3 (-1) 0 (1 / 4) := by
  rw [zVert1_def, malkevitchCubeRealization_v, cubeVertEquiv_vertOf, malkevitchDart_def]
  simp only [malkevitchCubeCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ↓reduceIte, Bool.false_eq_true, mkE3_sub, mkE3_eq_iff]
  norm_num

private theorem zVert2_malkevitchDart_v :
    malkevitchCubeRealization.v (zVert2 cubeMap malkevitchDart) = mkE3 0 2 (1 / 4) := by
  rw [zVert2_def, malkevitchCubeRealization_v, cubeVertEquiv_vertOf, cubeMap_inv,
    malkevitchDart_def, cubeInv_apply]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [malkevitchCubeCoords, Function.update_self, Function.update_of_ne h10,
    Function.update_of_ne h20, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Bool.not_false, ↓reduceIte, mkE3_sub, mkE3_eq_iff]
  norm_num

private theorem zCornerDart_malkevitchDart_eq :
    zCornerDart cubeMap malkevitchDart = (![true, true, true], 1) := by
  rw [zCornerDart_def, cubeMap_inv, cubeMap_rot, malkevitchDart_def, cubeInv_apply]
  change cubeRot.symm (Function.update ![false, true, true] 0 (! ![false, true, true] 0), 0) =
    (![true, true, true], 1)
  have hup : Function.update ![false, true, true] 0 (! ![false, true, true] 0) =
      ![true, true, true] := by
    ext i; induction i using fin3_cases <;> simp
  rw [hup, cubeRot_symm_apply]
  have hp : cubeParity ![true, true, true] = true := rfl
  rw [hp]; rfl

private theorem zVert3_malkevitchDart_v :
    malkevitchCubeRealization.v (zVert3 cubeMap malkevitchDart) = mkE3 1 0 (1 / 4) := by
  rw [zVert3_def, zCornerDart_malkevitchDart_eq, malkevitchCubeRealization_v, cubeVertEquiv_vertOf,
    cubeMap_inv, cubeInv_apply]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [malkevitchCubeCoords, Function.update_self, Function.update_of_ne h01,
    Function.update_of_ne h21, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkE3_sub, mkE3_eq_iff]
  norm_num

/-- At the corner `zCornerDart cubeMap malkevitchDart` ($a_2 = (0, 2, 1/2)$ on the top $1 \times 2$
diamond), the interior face angle of `malkevitchCubeRealization` equals $2 \arctan(1 / 2)$
(`Section 5`, line 501). -/
theorem malkevitchCubeRealization_cornerAngle_eq :
    malkevitchCubeRealization.cornerAngle (zCornerDart cubeMap malkevitchDart) =
      2 * Real.arctan (1 / 2) := by
  let e₀ := zCornerDart cubeMap malkevitchDart
  have hu : malkevitchCubeRealization.prevCornerVec e₀ = mkE3 1 (-2) 0 := by
    rw [PolyhedralRealization.prevCornerVec_def, prevCornerVert_zCornerDart, vertOf_zCornerDart,
      zVert3_malkevitchDart_v, zVert2_malkevitchDart_v, mkE3_sub, mkE3_eq_iff]
    norm_num
  have hv : malkevitchCubeRealization.nextCornerVec e₀ = mkE3 (-1) (-2) 0 := by
    rw [PolyhedralRealization.nextCornerVec_def, nextCornerVert_zCornerDart, vertOf_zCornerDart,
      zVert1_malkevitchDart_v, zVert2_malkevitchDart_v, mkE3_sub, mkE3_eq_iff]
    norm_num
  have hcos_ang :
      Real.cos (malkevitchCubeRealization.cornerAngle e₀) = 3 / 5 := by
    rw [PolyhedralRealization.cornerAngle_def, InnerProductGeometry.cos_angle, hu, hv,
      inner_mkE3, norm_mkE3, norm_mkE3]
    have h5 : (1 : ℝ) ^ 2 + (-2) ^ 2 + 0 ^ 2 = 5 := by norm_num
    have h5' : (-1 : ℝ) ^ 2 + (-2) ^ 2 + 0 ^ 2 = 5 := by norm_num
    rw [h5, h5', Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  set α := Real.arctan (1 / 2)
  have hα_pos : 0 < α := Real.arctan_pos.mpr (by norm_num)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two (1 / 2)
  have hcos_α_sq : Real.cos α ^ 2 = 4 / 5 := by
    dsimp only [α]
    rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hcos_2α : Real.cos (2 * α) = 3 / 5 := by
    rw [Real.cos_two_mul, hcos_α_sq]; norm_num
  calc malkevitchCubeRealization.cornerAngle e₀
      = Real.arccos (Real.cos (malkevitchCubeRealization.cornerAngle e₀)) :=
        (Real.arccos_cos (malkevitchCubeRealization.cornerAngle_nonneg e₀)
          (malkevitchCubeRealization.cornerAngle_le_pi e₀)).symm
    _ = Real.arccos (Real.cos (2 * α)) := by rw [hcos_ang, hcos_2α]
    _ = 2 * α := Real.arccos_cos (by linarith) (by linarith)

/-- At `zCornerDart cubeMap malkevitchDart`, the top-diamond angle $2 \arctan(1 / 2)$ is at most
$\pi / 3$ (Condition 1 of Section 3). -/
theorem malkevitchCubeRealization_cornerAngle_le :
    malkevitchCubeRealization.cornerAngle (zCornerDart cubeMap malkevitchDart) ≤ Real.pi / 3 := by
  rw [malkevitchCubeRealization_cornerAngle_eq]
  have hlt : Real.arctan (1 / 2) < 1 / 2 := Real.arctan_lt_self (by norm_num)
  linarith [Real.pi_gt_three]

/-- Both top-diamond edges $a_1 a_2$ and $a_3 a_2$ in `malkevitchCubeRealization` have Euclidean
length $\sqrt{5}$. -/
theorem malkevitchCubeRealization_edge_dist_eq :
    ‖malkevitchCubeRealization.v (zVert1 cubeMap malkevitchDart) -
        malkevitchCubeRealization.v (zVert2 cubeMap malkevitchDart)‖ = √5 ∧
      ‖malkevitchCubeRealization.v (zVert3 cubeMap malkevitchDart) -
        malkevitchCubeRealization.v (zVert2 cubeMap malkevitchDart)‖ = √5 := by
  rw [zVert1_malkevitchDart_v, zVert2_malkevitchDart_v, zVert3_malkevitchDart_v, mkE3_sub,
    mkE3_sub, norm_mkE3, norm_mkE3]
  exact ⟨by norm_num, by norm_num⟩

/-- Side-length condition `‖v(a₁) - v(a₂)‖ ≤ ‖v(a₃) - v(a₂)‖` at `malkevitchDart` (holds with
equality $\sqrt{5} = \sqrt{5}$). -/
theorem malkevitchCubeRealization_edge_dist_le :
    ‖malkevitchCubeRealization.v (zVert1 cubeMap malkevitchDart) -
        malkevitchCubeRealization.v (zVert2 cubeMap malkevitchDart)‖ ≤
      ‖malkevitchCubeRealization.v (zVert3 cubeMap malkevitchDart) -
        malkevitchCubeRealization.v (zVert2 cubeMap malkevitchDart)‖ := by
  rw [malkevitchCubeRealization_edge_dist_eq.1, malkevitchCubeRealization_edge_dist_eq.2]

private theorem cos_pi_div_nine_lt_nineteen_div_twenty :
    Real.cos (Real.pi / 9) < 19 / 20 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos_bound : Real.cos (Real.pi / 9) < 1 / √((Real.pi / 9) ^ 2 + 1) :=
    Real.cos_lt_one_div_sqrt_sq_add_one (by linarith) (by linarith) (by positivity)
  set s := √((Real.pi / 9) ^ 2 + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (Real.pi / 9) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs_lb : (10 / 9 : ℝ) < s ^ 2 := by nlinarith
  have hdiv_lt : 1 / s < 19 / 20 := by
    rw [div_lt_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 20)]
    have hsq : (20 : ℝ) ^ 2 < (19 * s) ^ 2 := by nlinarith
    nlinarith
  exact lt_trans hcos_bound hdiv_lt

private theorem sin_eq_of_cos_eq {θ c s : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi)
    (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) (hcos : Real.cos θ = c) :
    Real.sin θ = s := by
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have hsq : Real.sin θ ^ 2 = s ^ 2 := by
    rw [Real.sin_sq, hcos]
    linarith
  exact (sq_eq_sq₀ hsin_nn hs).mp hsq

private theorem two_mul_pi_sub_three_lt_pi_div_nine {θ₁ θ₂ θ₃ c s : ℝ}
    (h1_0 : 0 ≤ θ₁)
    (h2_0 : 0 ≤ θ₂) (h2_pi : θ₂ ≤ Real.pi)
    (h3_0 : 0 ≤ θ₃) (h3_pi : θ₃ ≤ Real.pi)
    (hω_pos : 0 < 2 * Real.pi - (θ₁ + θ₂ + θ₃))
    (hc_pos : 0 < c) (hs_nn : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hcos2 : Real.cos θ₂ = -c) (hcos3 : Real.cos θ₃ = -c)
    (hbound : 19 / 20 < (2 * c ^ 2 - 1) * Real.cos θ₁ + 2 * c * s * Real.sin θ₁) :
    2 * Real.pi - (θ₁ + θ₂ + θ₃) < Real.pi / 9 := by
  have h23 : θ₂ = θ₃ := by
    calc θ₂ = Real.arccos (Real.cos θ₂) := (Real.arccos_cos h2_0 h2_pi).symm
      _ = Real.arccos (Real.cos θ₃) := by rw [hcos2, hcos3]
      _ = θ₃ := Real.arccos_cos h3_0 h3_pi
  set β := Real.pi - θ₂
  have hβ_0 : 0 ≤ β := sub_nonneg.mpr h2_pi
  have hβ_pi : β ≤ Real.pi := by linarith
  have hcos_β : Real.cos β = c := by rw [Real.cos_pi_sub, hcos2, neg_neg]
  have hβ_lt : β < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hle := Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨hβ_0, hβ_pi⟩ hge
    rw [Real.cos_pi_div_two, hcos_β] at hle
    linarith
  have hsin_β : Real.sin β = s := sin_eq_of_cos_eq hβ_0 hβ_pi hs_nn hcs hcos_β
  set ω := 2 * Real.pi - (θ₁ + θ₂ + θ₃)
  have hω_eq : ω = 2 * β - θ₁ := by dsimp only [ω, β]; linarith
  have hω_pi : ω ≤ Real.pi := by linarith
  have hcos_ω : Real.cos ω = (2 * c ^ 2 - 1) * Real.cos θ₁ + 2 * c * s * Real.sin θ₁ := by
    rw [hω_eq, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, hcos_β, hsin_β]
    ring
  have hcos_lt : Real.cos (Real.pi / 9) < Real.cos ω := by
    linarith [cos_pi_div_nine_lt_nineteen_div_twenty, hcos_ω]
  by_contra hge
  push Not at hge
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle := Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, by linarith⟩ ⟨hω_pos.le, hω_pi⟩ hge
  linarith

private theorem nine_div_two_lt_sqrt_twenty_one : (9 / 2 : ℝ) < √21 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- In `malkevitchCubeRealization`, the vertex curvature at $a_1 = (-1, 0, 1/2)$ (`≈ 6.0°`,
Section 5 line 502) is strictly below `curvatureThreshold = π / 9` (`20°`). -/
theorem malkevitchCubeRealization_vertexCurvature_zVert1_lt :
    malkevitchCubeRealization.vertexCurvature (zVert1 cubeMap malkevitchDart) <
      curvatureThreshold := by
  set R := malkevitchCubeRealization
  set d₀ := malkevitchDart
  have hdeg : cubeMap.degree (zVert1 cubeMap d₀) = 3 := cubeMap_degree_eq_three _
  have hcurv := R.vertexCurvature_eq_sub_sum_range (x := zVert1 cubeMap d₀) (d₀ := d₀) rfl
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, Perm.one_apply] at hcurv
  have hpos : 0 < R.vertexCurvature (zVert1 cubeMap d₀) := R.vertexCurvature_pos _
  have hw0 : R.prevCornerVec d₀ = mkE3 1 2 0 := by
    rw [PolyhedralRealization.prevCornerVec_def, prevCornerVert_def]
    change malkevitchCubeRealization.v (zVert2 cubeMap malkevitchDart) -
      malkevitchCubeRealization.v (zVert1 cubeMap malkevitchDart) = mkE3 1 2 0
    rw [zVert2_malkevitchDart_v, zVert1_malkevitchDart_v, mkE3_sub, mkE3_eq_iff]
    norm_num
  have hd1 : cubeMap.rot d₀ = (![false, true, true], 1) := by
    rw [cubeMap_rot, show d₀ = (![false, true, true], 0) from rfl, cubeRot_apply]
    rfl
  have hd2 : (cubeMap.rot ^ 2) d₀ = (![false, true, true], 2) := by
    rw [pow_two, Perm.mul_apply, hd1, cubeMap_rot, cubeRot_apply]
    rfl
  have hw1 : R.prevCornerVec (cubeMap.rot d₀) = mkE3 1 (-2) 0 := by
    rw [PolyhedralRealization.prevCornerVec_def, cubeMap.vertOf_rot, prevCornerVert_def, hd1,
      cubeMap_inv, cubeInv_apply]
    change malkevitchCubeRealization.v _ -
      malkevitchCubeRealization.v (zVert1 cubeMap malkevitchDart) = mkE3 1 (-2) 0
    rw [malkevitchCubeRealization_v, cubeVertEquiv_vertOf, zVert1_malkevitchDart_v]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [malkevitchCubeCoords, Function.update_self, Function.update_of_ne h01,
      Function.update_of_ne h21, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkE3_sub, mkE3_eq_iff]
    norm_num
  have hw2 : R.prevCornerVec ((cubeMap.rot ^ 2) d₀) = mkE3 (-1) 0 (-1 / 2) := by
    have hv2 : cubeMap.vertOf ((cubeMap.rot ^ 2) d₀) = zVert1 cubeMap malkevitchDart := by
      rw [pow_two, Perm.mul_apply, cubeMap.vertOf_rot, cubeMap.vertOf_rot]; rfl
    rw [PolyhedralRealization.prevCornerVec_def, hv2, prevCornerVert_def, hd2,
      cubeMap_inv, cubeInv_apply]
    change malkevitchCubeRealization.v _ -
      malkevitchCubeRealization.v (zVert1 cubeMap malkevitchDart) = mkE3 (-1) 0 (-1 / 2)
    rw [malkevitchCubeRealization_v, cubeVertEquiv_vertOf, zVert1_malkevitchDart_v]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [malkevitchCubeCoords, Function.update_self, Function.update_of_ne h02,
      Function.update_of_ne h12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkE3_sub, mkE3_eq_iff]
    norm_num
  have hn0 : R.nextCornerVec d₀ = mkE3 1 (-2) 0 := by rw [← R.prevCornerVec_rot, hw1]
  have hn1 : R.nextCornerVec (cubeMap.rot d₀) = mkE3 (-1) 0 (-1 / 2) := by
    rw [← R.prevCornerVec_rot, ← Perm.mul_apply, ← pow_two, hw2]
  have hn2 : R.nextCornerVec ((cubeMap.rot ^ 2) d₀) = mkE3 1 2 0 := by
    rw [← R.prevCornerVec_rot, hd2]
    have hd3 : cubeMap.rot (![false, true, true], 2) = d₀ := by
      rw [cubeMap_rot, cubeRot_apply]; rfl
    rw [hd3, hw0]
  have hcos1 : Real.cos (R.cornerAngle d₀) = -3 / 5 := by
    rw [PolyhedralRealization.cornerAngle_def, InnerProductGeometry.cos_angle, hw0, hn0,
      inner_mkE3, norm_mkE3, norm_mkE3]
    have h5a : (1 : ℝ) ^ 2 + 2 ^ 2 + 0 ^ 2 = 5 := by norm_num
    have h5b : (1 : ℝ) ^ 2 + (-2) ^ 2 + 0 ^ 2 = 5 := by norm_num
    rw [h5a, h5b, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hsin1 : Real.sin (R.cornerAngle d₀) = 4 / 5 :=
    sin_eq_of_cos_eq (R.cornerAngle_nonneg d₀) (R.cornerAngle_le_pi d₀)
      (by norm_num) (by norm_num) hcos1
  have hcos2 : Real.cos (R.cornerAngle (cubeMap.rot d₀)) = -(2 / 5) := by
    rw [PolyhedralRealization.cornerAngle_def, InnerProductGeometry.cos_angle, hw1, hn1,
      inner_mkE3, norm_mkE3, norm_mkE3, ← Real.sqrt_mul (by positivity)]
    have hprod : ((1 : ℝ) ^ 2 + (-2) ^ 2 + 0 ^ 2) * ((-1) ^ 2 + 0 ^ 2 + (-1 / 2) ^ 2) =
        (5 / 2) ^ 2 := by norm_num
    rw [hprod, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    norm_num
  have hcos3 : Real.cos (R.cornerAngle ((cubeMap.rot ^ 2) d₀)) = -(2 / 5) := by
    rw [PolyhedralRealization.cornerAngle_def, InnerProductGeometry.cos_angle, hw2, hn2,
      inner_mkE3, norm_mkE3, norm_mkE3, ← Real.sqrt_mul (by positivity)]
    have hprod : ((-1 : ℝ) ^ 2 + 0 ^ 2 + (-1 / 2) ^ 2) * (1 ^ 2 + 2 ^ 2 + 0 ^ 2) =
        (5 / 2) ^ 2 := by norm_num
    rw [hprod, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    norm_num
  rw [hcurv, curvatureThreshold_def]
  refine two_mul_pi_sub_three_lt_pi_div_nine
    (R.cornerAngle_nonneg _)
    (R.cornerAngle_nonneg _) (R.cornerAngle_le_pi _)
    (R.cornerAngle_nonneg _) (R.cornerAngle_le_pi _)
    (hcurv ▸ hpos) (c := 2 / 5) (s := √21 / 5) (by norm_num) (by positivity)
    (by rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]; norm_num)
    hcos2 hcos3 ?_
  rw [hcos1, hsin1]
  linarith [nine_div_two_lt_sqrt_twenty_one]

/-- In `malkevitchCubeRealization`, the vertex curvature at $a_2 = (0, 2, 1/2)$ (`≈ 6.5°`,
Section 5 line 502) is strictly below `curvatureThreshold = π / 9` (`20°`). -/
theorem malkevitchCubeRealization_vertexCurvature_zVert2_lt :
    malkevitchCubeRealization.vertexCurvature (zVert2 cubeMap malkevitchDart) <
      curvatureThreshold := by
  set R := malkevitchCubeRealization
  set e₀ := zCornerDart cubeMap malkevitchDart
  have he₀_vert : cubeMap.vertOf e₀ = zVert2 cubeMap malkevitchDart :=
    vertOf_zCornerDart cubeMap malkevitchDart
  have hdeg : cubeMap.degree (zVert2 cubeMap malkevitchDart) = 3 := cubeMap_degree_eq_three _
  have hcurv := R.vertexCurvature_eq_sub_sum_range he₀_vert
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, Perm.one_apply] at hcurv
  have hpos : 0 < R.vertexCurvature (zVert2 cubeMap malkevitchDart) := R.vertexCurvature_pos _
  have hd1 : cubeMap.rot e₀ = (![true, true, true], 0) := by
    rw [show e₀ = zCornerDart cubeMap malkevitchDart from rfl, zCornerDart_malkevitchDart_eq,
      cubeMap_rot, cubeRot_apply]
    rfl
  have hd2 : (cubeMap.rot ^ 2) e₀ = (![true, true, true], 2) := by
    rw [pow_two, Perm.mul_apply, hd1, cubeMap_rot, cubeRot_apply]
    rfl
  have hw0 : R.prevCornerVec e₀ = mkE3 1 (-2) 0 := by
    rw [PolyhedralRealization.prevCornerVec_def, prevCornerVert_zCornerDart, he₀_vert]
    change malkevitchCubeRealization.v (zVert3 cubeMap malkevitchDart) -
      malkevitchCubeRealization.v (zVert2 cubeMap malkevitchDart) = mkE3 1 (-2) 0
    rw [zVert3_malkevitchDart_v, zVert2_malkevitchDart_v, mkE3_sub, mkE3_eq_iff]
    norm_num
  have hw1 : R.prevCornerVec (cubeMap.rot e₀) = mkE3 (-1) (-2) 0 := by
    rw [R.prevCornerVec_rot, PolyhedralRealization.nextCornerVec_def, nextCornerVert_zCornerDart,
      he₀_vert]
    change malkevitchCubeRealization.v (zVert1 cubeMap malkevitchDart) -
      malkevitchCubeRealization.v (zVert2 cubeMap malkevitchDart) = mkE3 (-1) (-2) 0
    rw [zVert1_malkevitchDart_v, zVert2_malkevitchDart_v, mkE3_sub, mkE3_eq_iff]
    norm_num
  have hw2 : R.prevCornerVec ((cubeMap.rot ^ 2) e₀) = mkE3 0 2 (-1 / 2) := by
    have hv2 : cubeMap.vertOf ((cubeMap.rot ^ 2) e₀) = zVert2 cubeMap malkevitchDart := by
      rw [pow_two, Perm.mul_apply, cubeMap.vertOf_rot, cubeMap.vertOf_rot]; exact he₀_vert
    rw [PolyhedralRealization.prevCornerVec_def, hv2, prevCornerVert_def, hd2,
      cubeMap_inv, cubeInv_apply]
    change malkevitchCubeRealization.v _ -
      malkevitchCubeRealization.v (zVert2 cubeMap malkevitchDart) = mkE3 0 2 (-1 / 2)
    rw [malkevitchCubeRealization_v, cubeVertEquiv_vertOf, zVert2_malkevitchDart_v]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [malkevitchCubeCoords, Function.update_self, Function.update_of_ne h02,
      Function.update_of_ne h12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, mkE3_sub, mkE3_eq_iff]
    norm_num
  have hn0 : R.nextCornerVec e₀ = mkE3 (-1) (-2) 0 := by rw [← R.prevCornerVec_rot, hw1]
  have hn1 : R.nextCornerVec (cubeMap.rot e₀) = mkE3 0 2 (-1 / 2) := by
    rw [← R.prevCornerVec_rot, ← Perm.mul_apply, ← pow_two, hw2]
  have hn2 : R.nextCornerVec ((cubeMap.rot ^ 2) e₀) = mkE3 1 (-2) 0 := by
    rw [← R.prevCornerVec_rot, hd2]
    have hd3 : cubeMap.rot (![true, true, true], 2) = e₀ := by
      rw [show e₀ = zCornerDart cubeMap malkevitchDart from rfl, zCornerDart_malkevitchDart_eq,
        cubeMap_rot, cubeRot_apply]
      rfl
    rw [hd3, hw0]
  have hcos1 : Real.cos (R.cornerAngle e₀) = 3 / 5 := by
    rw [PolyhedralRealization.cornerAngle_def, InnerProductGeometry.cos_angle, hw0, hn0,
      inner_mkE3, norm_mkE3, norm_mkE3]
    have h5a : (1 : ℝ) ^ 2 + (-2) ^ 2 + 0 ^ 2 = 5 := by norm_num
    have h5b : (-1 : ℝ) ^ 2 + (-2) ^ 2 + 0 ^ 2 = 5 := by norm_num
    rw [h5a, h5b, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hsin1 : Real.sin (R.cornerAngle e₀) = 4 / 5 :=
    sin_eq_of_cos_eq (R.cornerAngle_nonneg e₀) (R.cornerAngle_le_pi e₀)
      (by norm_num) (by norm_num) hcos1
  have hsqrt85_pos : (0 : ℝ) < √85 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt85_sq : (√85) ^ 2 = 85 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 85)
  have hcos2 : Real.cos (R.cornerAngle (cubeMap.rot e₀)) = -(8 / √85) := by
    rw [PolyhedralRealization.cornerAngle_def, InnerProductGeometry.cos_angle, hw1, hn1,
      inner_mkE3, norm_mkE3, norm_mkE3, ← Real.sqrt_mul (by positivity)]
    have hprod : ((-1 : ℝ) ^ 2 + (-2) ^ 2 + 0 ^ 2) * (0 ^ 2 + 2 ^ 2 + (-1 / 2) ^ 2) =
        85 / 4 := by norm_num
    have h85 : √(85 / 4 : ℝ) = √85 / 2 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 85),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hprod, h85]
    field_simp [hsqrt85_pos.ne']
    ring
  have hcos3 : Real.cos (R.cornerAngle ((cubeMap.rot ^ 2) e₀)) = -(8 / √85) := by
    rw [PolyhedralRealization.cornerAngle_def, InnerProductGeometry.cos_angle, hw2, hn2,
      inner_mkE3, norm_mkE3, norm_mkE3, ← Real.sqrt_mul (by positivity)]
    have hprod : ((0 : ℝ) ^ 2 + 2 ^ 2 + (-1 / 2) ^ 2) * (1 ^ 2 + (-2) ^ 2 + 0 ^ 2) =
        85 / 4 := by norm_num
    have h85 : √(85 / 4 : ℝ) = √85 / 2 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 85),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hprod, h85]
    field_simp [hsqrt85_pos.ne']
    ring
  rw [hcurv, curvatureThreshold_def]
  refine two_mul_pi_sub_three_lt_pi_div_nine
    (R.cornerAngle_nonneg _)
    (R.cornerAngle_nonneg _) (R.cornerAngle_le_pi _)
    (R.cornerAngle_nonneg _) (R.cornerAngle_le_pi _)
    (hcurv ▸ hpos) (c := 8 / √85) (s := √21 / √85) (by positivity) (by positivity)
    (by rw [div_pow, div_pow, hsqrt85_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]; norm_num)
    hcos2 hcos3 ?_
  rw [hcos1, hsin1]
  have hsimp :
      (2 * (8 / √85) ^ 2 - 1) * (3 / 5 : ℝ) + 2 * (8 / √85) * (√21 / √85) * (4 / 5) =
        (129 + 64 * √21) / 425 := by
    have hmul : (8 / √85) * (√21 / √85) = 8 * √21 / 85 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 85)]
    rw [mul_assoc 2 (8 / √85) (√21 / √85), hmul, div_pow, hsqrt85_sq]
    ring
  rw [hsimp]
  linarith [nine_div_two_lt_sqrt_twenty_one]

/-- Every isometric planar edge-unfolding `ι` of `malkevitchCubeRealization` along any
$\texttt{Z}$-cut spanning tree `T` at `malkevitchDart` (`IsZCutTree cubeMap malkevitchDart T`)
exhibits strict planar face overlap (`HasFaceOverlap malkevitchCubeRealization ι`). -/
theorem malkevitchCubeRealization_hasFaceOverlap {T : SimpleGraph cubeMap.Vert}
    {ι : cubeMap.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsZCutTree cubeMap malkevitchDart T)
    (hι : IsPlanarUnfolding malkevitchCubeRealization T ι) :
    HasFaceOverlap malkevitchCubeRealization ι :=
  hT.hasFaceOverlap_of_isPlanarUnfolding hι
    malkevitchCubeRealization_cornerAngle_le
    malkevitchCubeRealization_edge_dist_le
    (malkevitchCubeRealization.vertexCurvature_pos _)
    malkevitchCubeRealization_vertexCurvature_zVert1_lt
    (malkevitchCubeRealization.vertexCurvature_pos _)
    malkevitchCubeRealization_vertexCurvature_zVert2_lt

/-- **Section 5 Malkevitch Combinatorial Cube Unfolding Theorem** (`AlwaysOverlap.tex`,
lines 496–513, Figure 12): the explicit Figure 12 Malkevitch cube realization
`malkevitchCubeRealization : PolyhedralRealization cubeMap` admits a spanning $\texttt{Z}$-cut tree
`T ≤ cubeMap.graph` and an isometric planar edge-unfolding `ι` that overlaps in the plane
(`HasFaceOverlap malkevitchCubeRealization ι`), and every isometric planar unfolding along `T`
overlaps. -/
theorem malkevitch_cube_unfolds_with_overlap :
    ∃ (T : SimpleGraph cubeMap.Vert)
      (ι : cubeMap.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      IsZCutTree cubeMap malkevitchDart T ∧
      IsPlanarUnfolding malkevitchCubeRealization T ι ∧
      HasFaceOverlap malkevitchCubeRealization ι ∧
      ∀ ι' : cubeMap.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        IsPlanarUnfolding malkevitchCubeRealization T ι' →
          HasFaceOverlap malkevitchCubeRealization ι' := by
  obtain ⟨T, hT⟩ := exists_isZCutTree cubeMap malkevitchDart
  obtain ⟨ι, hι⟩ := exists_isPlanarUnfolding malkevitchCubeRealization hT.1 hT.2.1
  exact ⟨T, ι, hT, hι, malkevitchCubeRealization_hasFaceOverlap hT hι,
    fun _ hι' ↦ malkevitchCubeRealization_hasFaceOverlap hT hι'⟩

end CubeExample

end Papers.arxiv_2212_14721
