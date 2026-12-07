module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.ComplexSubdivision
public import Papers.arxiv_2205_00595.SolidTorusPieces
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Ball.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Homeomorph.CompactQuotient

/-!
# Solid Torus Structure of $B_{14} = B_1 \cap B_4$

This module formalizes Lemma 5.2 (`\label{lem}`: "$B_{14}$ is a solid torus") of Section 5 of
Richard Evan Schwartz's *Trisecting the $9$-vertex complex projective plane* (`arXiv:2205.00595v4`).

Following Schwartz's proof, $B_{14} = B_{14}' \cup B_{14}''$ decomposes into:
1. $B_{14}'$, the $3$-tetrahedron join of the $3$-edge path $5\text{--}2\text{--}3\text{--}6$
   with the segment $8\text{--}9$, homeomorphic to the closed $3$-ball;
2. $B_{14}''$, the $10$-tetrahedron cone with apex `[14]` over the $10$-triangle $2$-sphere
   link $L_{14}$, homeomorphic to the closed $3$-ball;
3. their intersection $B_{14}' \cap B_{14}''$, the disjoint union of the two grey triangles
   `{2, 5, 9}` (`{.orig 1, .orig 4, .orig 8}`) and `{3, 6, 8}` (`{.orig 2, .orig 5, .orig 7}`)
   lying in the boundaries of both $3$-balls.

Checking that the coherent boundary orientations of $\partial B_{14}'$ and $\partial B_{14}''$
induce compatible signs on both grey triangles (producing the orientable product $S^1 \times D^2$
rather than the non-orientable solid Klein bottle), gluing the two $3$-balls along these two
disjoint disks yields a homeomorphism `TauCeti.SolidTorus ≃ₜ B14Set` whose boundary torus maps
onto $B_{147} = \partial B_{14}$.

## Main declarations

* `SolidTorus.B14PrimeSet`, `SolidTorus.B14DoublePrimeSet`, `SolidTorus.greyTriangle1Set`,
  `SolidTorus.greyTriangle2Set`: realized subsets in $|\mathrm{subdiv}(\mathbb{CP}^2_9)|$,
  their union/intersection identities, compactness, and $2$-disk homeomorphisms.
* `SolidTorus.b14Path`, `SolidTorus.b14Segment`, `SolidTorus.B14Prime_eq_join_faces`,
  `SolidTorus.b14PrimeHomeomorphBall`: join decomposition and $3$-ball homeomorphism for
  $B_{14}'$.
* `SolidTorus.l14RealizationHomeomorphSphere`, `SolidTorus.b14DoublePrimeHomeomorphBall`:
  spherical link homeomorphism $|L_{14}| \simeq_t S^2$ and conical $3$-ball homeomorphism
  for $B_{14}''$.
* `SolidTorus.b14Prime_b14DoublePrime_orientation_compatible`,
  `SolidTorus.solidTorusHomeomorphB14`, `SolidTorus.nonempty_solidTorusHomeomorphB14`:
  orientation compatibility on `{2, 5, 9}` and `{3, 6, 8}` and Lemma 5.2
  (`TauCeti.SolidTorus ≃ₜ B14Set`). The boundary identification onto $B_{147}$ lives in
  `SolidTorusBoundary`.

## Source correspondence

* `CP2paper.tex` (`arXiv:2205.00595v4`), Section 5, Lemma 5.2
  (`\label{lem}`, lines 515–541).

## Formalization Notes

None for Section 5 Lemma 5.2.
-/

@[expose] public section

namespace Papers.arxiv_2205_00595.SolidTorus

open Finset Metric Set Topology
open Papers.arxiv_2205_00595.CP2Nine
open TauCeti

/-- Prism coordinates of the $7$ vertices of the link $L_{14}$. -/
noncomputable def cL14 : Fin 7 → R3 :=
  ![(1, 0, 0), (0, 1, 1), (0, 1, -1), (1, 0, -1), (0, 0, -1), (0, 0, 1), (1, 0, 1)]

lemma cL14_def : cL14 =
    ![(1, 0, 0), (0, 1, 1), (0, 1, -1), (1, 0, -1), (0, 0, -1), (0, 0, 1), (1, 0, 1)] := rfl

/-- Piecewise linear map from the realization $|L_{14}|$ to the boundary of `prismSet`. -/
noncomputable def l14ToPrismRaw (x : AbstractSimplicialComplex.Realization l14Complex) : R3 :=
  ∑ i : Fin 7, x.1 i • cL14 i

lemma l14ToPrismRaw_def (x : AbstractSimplicialComplex.Realization l14Complex) :
    l14ToPrismRaw x = ∑ i : Fin 7, x.1 i • cL14 i := rfl

/-- Barycentric weights on the $7$ vertices of $L_{14}$ for a boundary point of `prismSet`. -/
noncomputable def prismToL14Weights (q : R3) : Fin 7 → ℝ :=
  let u := q.1; let v := q.2.1; let w₀ := 1 - u - v; let s := (q.2.2 + 1) / 2
  if q.2.2 = 1 then ![0, v, 0, 0, 0, w₀, u]
  else if q.2.2 = -1 then ![0, 0, v, u, w₀, 0, 0]
  else if v = 0 then
    if 2 ≤ 2 * s + u then ![2 - 2 * s, 0, 0, 0, 0, 1 - u, 2 * s + u - 2]
    else if 2 * s ≤ u then ![2 * s, 0, 0, u - 2 * s, 1 - u, 0, 0]
    else ![u, 0, 0, 0, 1 - u / 2 - s, s - u / 2, 0]
  else if w₀ = 0 then
    if 1 + v ≤ 2 * s then ![2 - 2 * s, v, 0, 0, 0, 0, 2 * s - 1 - v]
    else if 2 * s ≤ 1 - v then ![2 * s, 0, v, 1 - 2 * s - v, 0, 0, 0]
    else ![1 - v, s - (1 - v) / 2, (1 + v) / 2 - s, 0, 0, 0, 0]
  else
    if w₀ ≤ s then ![0, s - w₀, 1 - s, 0, 0, w₀, 0]
    else ![0, 0, 1 - w₀, 0, w₀ - s, s, 0]

lemma prismToL14Weights_def (q : R3) :
    prismToL14Weights q =
      let u := q.1; let v := q.2.1; let w₀ := 1 - u - v; let s := (q.2.2 + 1) / 2
      if q.2.2 = 1 then ![0, v, 0, 0, 0, w₀, u]
      else if q.2.2 = -1 then ![0, 0, v, u, w₀, 0, 0]
      else if v = 0 then
        if 2 ≤ 2 * s + u then ![2 - 2 * s, 0, 0, 0, 0, 1 - u, 2 * s + u - 2]
        else if 2 * s ≤ u then ![2 * s, 0, 0, u - 2 * s, 1 - u, 0, 0]
        else ![u, 0, 0, 0, 1 - u / 2 - s, s - u / 2, 0]
      else if w₀ = 0 then
        if 1 + v ≤ 2 * s then ![2 - 2 * s, v, 0, 0, 0, 0, 2 * s - 1 - v]
        else if 2 * s ≤ 1 - v then ![2 * s, 0, v, 1 - 2 * s - v, 0, 0, 0]
        else ![1 - v, s - (1 - v) / 2, (1 + v) / 2 - s, 0, 0, 0, 0]
      else
        if w₀ ≤ s then ![0, s - w₀, 1 - s, 0, 0, w₀, 0]
        else ![0, 0, 1 - w₀, 0, w₀ - s, s, 0] := rfl

lemma l14ToPrismRaw_mem_frontier (x : AbstractSimplicialComplex.Realization l14Complex) :
    l14ToPrismRaw x ∈ frontier prismSet := by
  have hx0 := AbstractSimplicialComplex.Realization.nonneg l14Complex x
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one l14Complex x
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_seven] at hsum
  obtain ⟨_, t, ht, hsub⟩ := (mem_ofFacetsFinset_iff).mp
    (AbstractSimplicialComplex.support_mem l14Complex x)
  have hxz {i : Fin 7} (hi : i ∉ t) : x.1 i = 0 := by
    by_contra hne; exact hi (hsub (Finsupp.mem_support_iff.mpr hne))
  have h0 := hx0 0; have h1 := hx0 1; have h2 := hx0 2; have h3 := hx0 3
  have h4 := hx0 4; have h5 := hx0 5; have h6 := hx0 6
  rw [frontier_prismSet]
  simp only [Set.mem_ofPred_eq, mem_prismSet_iff, l14ToPrismRaw, Fin.sum_univ_seven, cL14,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Fin.isValue,
    Matrix.cons_val]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  simp only [l14Triangles7_def, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try have := hxz (by decide : (0 : Fin 7) ∉ _)
    try have := hxz (by decide : (1 : Fin 7) ∉ _)
    try have := hxz (by decide : (2 : Fin 7) ∉ _)
    try have := hxz (by decide : (3 : Fin 7) ∉ _)
    try have := hxz (by decide : (4 : Fin 7) ∉ _)
    try have := hxz (by decide : (5 : Fin 7) ∉ _)
    try have := hxz (by decide : (6 : Fin 7) ∉ _)
    first
    | exact Or.inl (by linarith)
    | exact Or.inr (Or.inl (by linarith))
    | exact Or.inr (Or.inr (Or.inl (by linarith)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))

private lemma fin7_vec_eq {w : Fin 7 → ℝ} {a0 a1 a2 a3 a4 a5 a6 : ℝ}
    (h0 : a0 = w 0) (h1 : a1 = w 1) (h2 : a2 = w 2) (h3 : a3 = w 3)
    (h4 : a4 = w 4) (h5 : a5 = w 5) (h6 : a6 = w 6) (i : Fin 7) :
    ![a0, a1, a2, a3, a4, a5, a6] i = w i := by
  fin_cases i <;> assumption

private lemma prismToL14Weights_left_inv_part1
    (w : Fin 7 → ℝ) (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1) (h2 : 0 ≤ w 2) (h3 : 0 ≤ w 3)
    (h4 : 0 ≤ w 4) (h5 : 0 ≤ w 5) (h6 : 0 ≤ w 6)
    (hsum : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 = 1)
    {t : Finset (Fin 7)} (ht : t = {0, 1, 2} ∨ t = {0, 2, 3} ∨ t = {0, 3, 4})
    (hxz : ∀ {j : Fin 7}, j ∉ t → w j = 0) (i : Fin 7) :
    prismToL14Weights (w 0 + w 3 + w 6, w 1 + w 2, w 1 - w 2 - w 3 - w 4 + w 5 + w 6) i = w i := by
  set u := w 0 + w 3 + w 6; set v := w 1 + w 2; set z := w 1 - w 2 - w 3 - w 4 + w 5 + w 6
  dsimp only [prismToL14Weights]
  rcases ht with rfl | rfl | rfl
  · have z3 := hxz (by decide : (3 : Fin 7) ∉ _); have z4 := hxz (by decide : (4 : Fin 7) ∉ _)
    have z5 := hxz (by decide : (5 : Fin 7) ∉ _); have z6 := hxz (by decide : (6 : Fin 7) ∉ _)
    have hu : u = w 0 := by dsimp [u]; linarith
    have hv : v = w 1 + w 2 := rfl
    have hz : z = w 1 - w 2 := by dsimp [z]; linarith
    by_cases c1 : z = 1
    · rw [ite_eq_left c1]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) i
    · rw [ite_eq_right c1]
      by_cases c2 : z = -1
      · rw [ite_eq_left c2]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) i
      · rw [ite_eq_right c2]
        by_cases cv : v = 0
        · rw [ite_eq_left cv, ite_eq_left (by linarith)]
          exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) i
        · rw [ite_eq_right cv, ite_eq_left (by linarith)]
          by_cases hd3 : 1 + v ≤ 2 * ((z + 1) / 2)
          · rw [ite_eq_left hd3]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) i
          · rw [ite_eq_right hd3]
            by_cases hd4 : 2 * ((z + 1) / 2) ≤ 1 - v
            · rw [ite_eq_left hd4]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) i
            · rw [ite_eq_right hd4]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) i
  · have z1 := hxz (by decide : (1 : Fin 7) ∉ _); have z4 := hxz (by decide : (4 : Fin 7) ∉ _)
    have z5 := hxz (by decide : (5 : Fin 7) ∉ _); have z6 := hxz (by decide : (6 : Fin 7) ∉ _)
    have hu : u = w 0 + w 3 := by dsimp [u]; linarith
    have hv : v = w 2 := by dsimp [v]; linarith
    have hz : z = -w 2 - w 3 := by dsimp [z]; linarith
    rw [ite_eq_right (fun h => by linarith)]
    by_cases c2 : z = -1
    · rw [ite_eq_left c2]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) i
    · rw [ite_eq_right c2]
      by_cases cv : v = 0
      · rw [ite_eq_left cv]
        by_cases hd1 : 2 ≤ 2 * ((z + 1) / 2) + u
        · rw [ite_eq_left hd1]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) i
        · rw [ite_eq_right hd1, ite_eq_left (by linarith)]
          exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) i
      · have hvpos : 0 < w 2 := lt_of_le_of_ne h2 (fun h => cv (by linarith))
        rw [ite_eq_right cv, ite_eq_left (by linarith), ite_eq_right (fun h => by linarith),
          ite_eq_left (by linarith)]
        exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) i
  · have z1 := hxz (by decide : (1 : Fin 7) ∉ _); have z2 := hxz (by decide : (2 : Fin 7) ∉ _)
    have z5 := hxz (by decide : (5 : Fin 7) ∉ _); have z6 := hxz (by decide : (6 : Fin 7) ∉ _)
    have hu : u = w 0 + w 3 := by dsimp [u]; linarith
    have hv : v = 0 := by dsimp [v]; linarith
    have hz : z = -w 3 - w 4 := by dsimp [z]; linarith
    rw [ite_eq_right (fun h => by linarith)]
    by_cases c2 : z = -1
    · rw [ite_eq_left c2]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) i
    · rw [ite_eq_right c2, ite_eq_left hv]
      by_cases hd1 : 2 ≤ 2 * ((z + 1) / 2) + u
      · rw [ite_eq_left hd1]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) i
      · rw [ite_eq_right hd1, ite_eq_left (by linarith)]
        exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) i

private lemma prismToL14Weights_left_inv_part2
    (w : Fin 7 → ℝ) (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1) (h2 : 0 ≤ w 2) (h3 : 0 ≤ w 3)
    (h4 : 0 ≤ w 4) (h5 : 0 ≤ w 5) (h6 : 0 ≤ w 6)
    (hsum : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 = 1)
    {t : Finset (Fin 7)} (ht : t = {0, 4, 5} ∨ t = {0, 5, 6} ∨ t = {0, 6, 1})
    (hxz : ∀ {j : Fin 7}, j ∉ t → w j = 0) (i : Fin 7) :
    prismToL14Weights (w 0 + w 3 + w 6, w 1 + w 2, w 1 - w 2 - w 3 - w 4 + w 5 + w 6) i = w i := by
  set u := w 0 + w 3 + w 6; set v := w 1 + w 2; set z := w 1 - w 2 - w 3 - w 4 + w 5 + w 6
  dsimp only [prismToL14Weights]
  rcases ht with rfl | rfl | rfl
  · have z1 := hxz (by decide : (1 : Fin 7) ∉ _); have z2 := hxz (by decide : (2 : Fin 7) ∉ _)
    have z3 := hxz (by decide : (3 : Fin 7) ∉ _); have z6 := hxz (by decide : (6 : Fin 7) ∉ _)
    have hu : u = w 0 := by dsimp [u]; linarith
    have hv : v = 0 := by dsimp [v]; linarith
    have hz : z = w 5 - w 4 := by dsimp [z]; linarith
    by_cases c1 : z = 1
    · rw [ite_eq_left c1]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) i
    · rw [ite_eq_right c1]
      by_cases c2 : z = -1
      · rw [ite_eq_left c2]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) i
      · rw [ite_eq_right c2, ite_eq_left hv]
        by_cases hd1 : 2 ≤ 2 * ((z + 1) / 2) + u
        · rw [ite_eq_left hd1]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) i
        · rw [ite_eq_right hd1]
          by_cases hd2 : 2 * ((z + 1) / 2) ≤ u
          · rw [ite_eq_left hd2]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) i
          · rw [ite_eq_right hd2]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) i
  · have z1 := hxz (by decide : (1 : Fin 7) ∉ _); have z2 := hxz (by decide : (2 : Fin 7) ∉ _)
    have z3 := hxz (by decide : (3 : Fin 7) ∉ _); have z4 := hxz (by decide : (4 : Fin 7) ∉ _)
    have hu : u = w 0 + w 6 := by dsimp [u]; linarith
    have hv : v = 0 := by dsimp [v]; linarith
    have hz : z = w 5 + w 6 := by dsimp [z]; linarith
    by_cases c1 : z = 1
    · rw [ite_eq_left c1]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) i
    · rw [ite_eq_right c1, ite_eq_right (fun h => by linarith), ite_eq_left hv,
        ite_eq_left (by linarith)]
      exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) i
  · have z2 := hxz (by decide : (2 : Fin 7) ∉ _); have z3 := hxz (by decide : (3 : Fin 7) ∉ _)
    have z4 := hxz (by decide : (4 : Fin 7) ∉ _); have z5 := hxz (by decide : (5 : Fin 7) ∉ _)
    have hu : u = w 0 + w 6 := by dsimp [u]; linarith
    have hv : v = w 1 := by dsimp [v]; linarith
    have hz : z = w 1 + w 6 := by dsimp [z]; linarith
    by_cases c1 : z = 1
    · rw [ite_eq_left c1]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) i
    · rw [ite_eq_right c1, ite_eq_right (fun h => by linarith)]
      by_cases cv : v = 0
      · rw [ite_eq_left cv, ite_eq_left (by linarith)]
        exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) i
      · rw [ite_eq_right cv, ite_eq_left (by linarith), ite_eq_left (by linarith)]
        exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) i

private lemma prismToL14Weights_left_inv_part3
    (w : Fin 7 → ℝ) (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1) (h2 : 0 ≤ w 2) (h3 : 0 ≤ w 3)
    (h4 : 0 ≤ w 4) (h5 : 0 ≤ w 5) (h6 : 0 ≤ w 6)
    (hsum : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 = 1)
    {t : Finset (Fin 7)}
    (ht : t = {1, 6, 5} ∨ t = {1, 5, 2} ∨ t = {2, 5, 4} ∨ t = {4, 3, 2})
    (hxz : ∀ {j : Fin 7}, j ∉ t → w j = 0) (i : Fin 7) :
    prismToL14Weights (w 0 + w 3 + w 6, w 1 + w 2, w 1 - w 2 - w 3 - w 4 + w 5 + w 6) i = w i := by
  set u := w 0 + w 3 + w 6; set v := w 1 + w 2; set z := w 1 - w 2 - w 3 - w 4 + w 5 + w 6
  dsimp only [prismToL14Weights]
  rcases ht with rfl | rfl | rfl | rfl
  · have z0 := hxz (by decide : (0 : Fin 7) ∉ _); have z2 := hxz (by decide : (2 : Fin 7) ∉ _)
    have z3 := hxz (by decide : (3 : Fin 7) ∉ _); have z4 := hxz (by decide : (4 : Fin 7) ∉ _)
    have hz : z = 1 := by dsimp [z]; linarith
    rw [ite_eq_left hz]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) i
  · have z0 := hxz (by decide : (0 : Fin 7) ∉ _); have z3 := hxz (by decide : (3 : Fin 7) ∉ _)
    have z4 := hxz (by decide : (4 : Fin 7) ∉ _); have z6 := hxz (by decide : (6 : Fin 7) ∉ _)
    have hu : u = 0 := by dsimp [u]; linarith
    have hv : v = w 1 + w 2 := rfl
    have hz : z = w 1 - w 2 + w 5 := by dsimp [z]; linarith
    by_cases c1 : z = 1
    · rw [ite_eq_left c1]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) i
    · rw [ite_eq_right c1]
      by_cases c2 : z = -1
      · rw [ite_eq_left c2]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) i
      · rw [ite_eq_right c2, ite_eq_right (fun h => by apply c1; linarith)]
        by_cases cw0 : 1 - u - v = 0
        · rw [ite_eq_left cw0, ite_eq_right (fun h => by apply c1; linarith),
            ite_eq_right (fun h => by apply c2; linarith)]
          exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) i
        · rw [ite_eq_right cw0, ite_eq_left (by linarith)]
          exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) i
  · have z0 := hxz (by decide : (0 : Fin 7) ∉ _); have z1 := hxz (by decide : (1 : Fin 7) ∉ _)
    have z3 := hxz (by decide : (3 : Fin 7) ∉ _); have z6 := hxz (by decide : (6 : Fin 7) ∉ _)
    have hu : u = 0 := by dsimp [u]; linarith
    have hv : v = w 2 := by dsimp [v]; linarith
    have hz : z = -w 2 - w 4 + w 5 := by dsimp [z]; linarith
    by_cases c1 : z = 1
    · rw [ite_eq_left c1]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) i
    · rw [ite_eq_right c1]
      by_cases c2 : z = -1
      · rw [ite_eq_left c2]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) i
      · rw [ite_eq_right c2]
        by_cases cv : v = 0
        · rw [ite_eq_left cv, ite_eq_right (fun h => by apply c1; linarith),
            ite_eq_right (fun h => by apply c2; linarith)]
          exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) i
        · rw [ite_eq_right cv, ite_eq_right (fun h => by apply c2; linarith)]
          by_cases hs : 1 - u - v ≤ (z + 1) / 2
          · rw [ite_eq_left hs]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) i
          · rw [ite_eq_right hs]; exact fin7_vec_eq (by linarith) (by linarith) (by linarith)
              (by linarith) (by linarith) (by linarith) (by linarith) i
  · have z0 := hxz (by decide : (0 : Fin 7) ∉ _); have z1 := hxz (by decide : (1 : Fin 7) ∉ _)
    have z5 := hxz (by decide : (5 : Fin 7) ∉ _); have z6 := hxz (by decide : (6 : Fin 7) ∉ _)
    have hz : z = -1 := by dsimp [z]; linarith
    rw [ite_eq_right (fun h => by linarith), ite_eq_left hz]
    exact fin7_vec_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) i

lemma prismToL14Weights_left_inv (x : AbstractSimplicialComplex.Realization l14Complex)
    (i : Fin 7) : prismToL14Weights (l14ToPrismRaw x) i = x.1 i := by
  have hx0 := AbstractSimplicialComplex.Realization.nonneg l14Complex x
  have hsum := AbstractSimplicialComplex.Realization.sum_eq_one l14Complex x
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_seven] at hsum
  obtain ⟨_, t, ht, hsub⟩ := (mem_ofFacetsFinset_iff).mp
    (AbstractSimplicialComplex.support_mem l14Complex x)
  have hxz {j : Fin 7} (hj : j ∉ t) : x.1 j = 0 := by
    by_contra hne; exact hj (hsub (Finsupp.mem_support_iff.mpr hne))
  have hraw : l14ToPrismRaw x =
      (x.1 0 + x.1 3 + x.1 6, x.1 1 + x.1 2,
        x.1 1 - x.1 2 - x.1 3 - x.1 4 + x.1 5 + x.1 6) := by
    ext <;> simp [l14ToPrismRaw, Fin.sum_univ_seven, cL14, Fin.isValue, Matrix.cons_val]; ring
  rw [hraw]
  rw [l14Triangles7_def] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h | h | h | h | h | h | h
  · exact prismToL14Weights_left_inv_part1 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inl h) hxz i
  · exact prismToL14Weights_left_inv_part1 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inr (Or.inl h)) hxz i
  · exact prismToL14Weights_left_inv_part1 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inr (Or.inr h)) hxz i
  · exact prismToL14Weights_left_inv_part2 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inl h) hxz i
  · exact prismToL14Weights_left_inv_part2 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inr (Or.inl h)) hxz i
  · exact prismToL14Weights_left_inv_part2 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inr (Or.inr h)) hxz i
  · exact prismToL14Weights_left_inv_part3 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inl h) hxz i
  · exact prismToL14Weights_left_inv_part3 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inr (Or.inl h)) hxz i
  · exact prismToL14Weights_left_inv_part3 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inr (Or.inr (Or.inl h))) hxz i
  · exact prismToL14Weights_left_inv_part3 x.1 (hx0 0) (hx0 1) (hx0 2) (hx0 3) (hx0 4) (hx0 5)
      (hx0 6) hsum (Or.inr (Or.inr (Or.inr h))) hxz i

lemma mkRealization_l14 (w : Fin 7 → ℝ) (t : Finset (Fin 7)) (ht : t ∈ l14Triangles7)
    (hw0 : ∀ i : Fin 7, 0 ≤ w i) (hsum : ∑ i : Fin 7, w i = 1)
    (hsupp : ∀ i : Fin 7, i ∉ t → w i = 0) :
    ∃ x : AbstractSimplicialComplex.Realization l14Complex,
      (∀ i, x.1 i = w i) ∧ l14ToPrismRaw x = ∑ i : Fin 7, w i • cL14 i := by
  classical
  let f : Fin 7 →₀ ℝ := Finsupp.onFinset Finset.univ w (fun _ _ => Finset.mem_univ _)
  have hf_sum : f.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact hsum
  have hne : f.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h0; rw [h0] at hf_sum; simp at hf_sum
  have hx_mem : f ∈ (AbstractSimplicialComplex.standardGeometricComplex l14Complex).space := by
    rw [AbstractSimplicialComplex.mem_realization_iff]
    refine ⟨f.support, ⟨hne, t, ht, fun i hi => by
      by_contra hnt; exact Finsupp.mem_support_iff.mp hi (hsupp i hnt)⟩, ?_⟩
    simpa only [Finset.coe_image] using
      (AbstractSimplicialComplex.mem_standardSimplex_iff (σ := f.support)).2
        ⟨hw0, hf_sum, Finset.Subset.refl _⟩
  exact ⟨⟨f, hx_mem⟩, fun _ => rfl, rfl⟩

private lemma range_l14ToPrismRaw : Set.range l14ToPrismRaw = frontier prismSet := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩; exact l14ToPrismRaw_mem_frontier x
  · rintro ⟨u, v, z⟩ hq; rw [frontier_prismSet] at hq
    obtain ⟨⟨hu0, hv0, huv1, hz1, hz2⟩, hbdry⟩ := hq
    have hcase (t : Finset (Fin 7)) (ht : t ∈ l14Triangles7)
        (hw0 : ∀ i : Fin 7, 0 ≤ prismToL14Weights (u, v, z) i)
        (hsum : ∑ i : Fin 7, prismToL14Weights (u, v, z) i = 1)
        (hsupp : ∀ i : Fin 7, i ∉ t → prismToL14Weights (u, v, z) i = 0)
        (hrec : ∑ i : Fin 7, prismToL14Weights (u, v, z) i • cL14 i = (u, v, z)) :
        (u, v, z) ∈ Set.range l14ToPrismRaw := by
      obtain ⟨x, _, hx⟩ := mkRealization_l14 (prismToL14Weights (u, v, z)) t ht hw0 hsum hsupp
      exact ⟨x, hx.trans hrec⟩
    by_cases htop : z = 1
    · exact hcase {1, 5, 6} (by decide)
        (fun i => by fin_cases i <;> simp [prismToL14Weights, htop] <;> linarith)
        (by simp [prismToL14Weights, htop, Fin.sum_univ_seven])
        (fun i hi => by fin_cases i <;> simp [prismToL14Weights, htop] at hi ⊢)
        (by ext <;> simp [prismToL14Weights, htop, Fin.sum_univ_seven, cL14, Fin.isValue,
          Matrix.cons_val])
    · by_cases hbot : z = -1
      · have hn1 : (-1 : ℝ) ≠ 1 := by norm_num
        exact hcase {4, 3, 2} (by decide)
          (fun i => by fin_cases i <;> simp [prismToL14Weights, hbot, hn1] <;> linarith)
          (by simp [prismToL14Weights, hbot, hn1, Fin.sum_univ_seven]; ring)
          (fun i hi => by fin_cases i <;> simp [prismToL14Weights, hbot, hn1] at hi ⊢)
          (by ext <;> simp [prismToL14Weights, hbot, hn1, Fin.sum_univ_seven, cL14, Fin.isValue,
            Matrix.cons_val]; linarith)
      · by_cases hv : v = 0
        · by_cases hd1 : 2 ≤ 2 * ((z + 1) / 2) + u
          · exact hcase {0, 5, 6} (by decide)
              (fun i => by
                fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hd1] <;> linarith)
              (by simp [prismToL14Weights, htop, hbot, hv, hd1, Fin.sum_univ_seven]; ring)
              (fun i hi => by
                fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hd1] at hi ⊢)
              (by ext <;> simp [prismToL14Weights, htop, hbot, hv, hd1, Fin.sum_univ_seven, cL14,
                Fin.isValue, Matrix.cons_val]; linarith)
          · by_cases hd2 : 2 * ((z + 1) / 2) ≤ u
            · exact hcase {0, 3, 4} (by decide)
                (fun i => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hd1, hd2] <;> linarith)
                (by simp [prismToL14Weights, htop, hbot, hv, hd1, hd2, Fin.sum_univ_seven])
                (fun i hi => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hd1, hd2] at hi ⊢)
                (by ext <;> simp [prismToL14Weights, htop, hbot, hv, hd1, hd2, Fin.sum_univ_seven,
                  cL14, Fin.isValue, Matrix.cons_val]; linarith)
            · exact hcase {0, 4, 5} (by decide)
                (fun i => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hd1, hd2] <;> linarith)
                (by simp [prismToL14Weights, htop, hbot, hv, hd1, hd2, Fin.sum_univ_seven]; ring)
                (fun i hi => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hd1, hd2] at hi ⊢)
                (by ext <;> simp [prismToL14Weights, htop, hbot, hv, hd1, hd2, Fin.sum_univ_seven,
                  cL14, Fin.isValue, Matrix.cons_val]; linarith)
        · by_cases hw0 : 1 - u - v = 0
          · by_cases hd3 : 1 + v ≤ 2 * ((z + 1) / 2)
            · exact hcase {0, 6, 1} (by decide)
                (fun i => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd3] <;> linarith)
                (by simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, Fin.sum_univ_seven]; ring)
                (fun i hi => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd3] at hi ⊢)
                (by ext <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, Fin.sum_univ_seven,
                  cL14, Fin.isValue, Matrix.cons_val] <;> linarith)
            · by_cases hd4 : 2 * ((z + 1) / 2) ≤ 1 - v
              · exact hcase {0, 2, 3} (by decide)
                  (fun i => by
                    fin_cases i <;>
                      simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, hd4] <;> linarith)
                  (by simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, hd4, Fin.sum_univ_seven])
                  (fun i hi => by
                    fin_cases i <;>
                      simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, hd4] at hi ⊢)
                  (by ext <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, hd4,
                    Fin.sum_univ_seven, cL14, Fin.isValue, Matrix.cons_val] <;> linarith)
              · exact hcase {0, 1, 2} (by decide)
                  (fun i => by
                    fin_cases i <;>
                      simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, hd4] <;> linarith)
                  (by
                    simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, hd4,
                      Fin.sum_univ_seven]; ring)
                  (fun i hi => by
                    fin_cases i <;>
                      simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, hd4] at hi ⊢)
                  (by ext <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd3, hd4,
                    Fin.sum_univ_seven, cL14, Fin.isValue, Matrix.cons_val] <;> linarith)
          · have hu : u = 0 := by
              rcases hbdry with h | h | h | h | h
              · exact h
              · exact absurd h hv
              · exfalso; apply hw0; linarith
              · exact absurd h htop
              · exact absurd h hbot
            by_cases hd5 : 1 - u - v ≤ (z + 1) / 2
            · exact hcase {1, 5, 2} (by decide)
                (fun i => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd5] <;> linarith)
                (by simp [prismToL14Weights, htop, hbot, hv, hw0, hd5, Fin.sum_univ_seven])
                (fun i hi => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd5] at hi ⊢)
                (by ext <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd5, Fin.sum_univ_seven,
                  cL14, Fin.isValue, Matrix.cons_val] <;> linarith)
            · exact hcase {2, 5, 4} (by decide)
                (fun i => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd5] <;> linarith)
                (by simp [prismToL14Weights, htop, hbot, hv, hw0, hd5, Fin.sum_univ_seven])
                (fun i hi => by
                  fin_cases i <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd5] at hi ⊢)
                (by ext <;> simp [prismToL14Weights, htop, hbot, hv, hw0, hd5, Fin.sum_univ_seven,
                  cL14, Fin.isValue, Matrix.cons_val] <;> linarith)

/-- Homeomorphism from the realized link $|L_{14}|$ onto the boundary `frontier prismSet`. -/
noncomputable def l14ToPrismBdry :
    AbstractSimplicialComplex.Realization l14Complex ≃ₜ frontier prismSet :=
  let hc : Continuous (fun x : AbstractSimplicialComplex.Realization l14Complex =>
      (⟨l14ToPrismRaw x, l14ToPrismRaw_mem_frontier x⟩ : frontier prismSet)) := by
    refine Continuous.subtype_mk ?_ _
    have hcoord (i : Fin 7) :
        Continuous (fun x : AbstractSimplicialComplex.Realization l14Complex => x.1 i) :=
      (continuous_apply i).comp (AbstractSimplicialComplex.continuous_realization_coe l14Complex)
    unfold l14ToPrismRaw; simp_rw [Fin.sum_univ_seven]; fun_prop
  let hb : Function.Bijective (fun x : AbstractSimplicialComplex.Realization l14Complex =>
      (⟨l14ToPrismRaw x, l14ToPrismRaw_mem_frontier x⟩ : frontier prismSet)) :=
    ⟨fun x y h => Subtype.ext (Finsupp.ext fun i => by
        rw [← prismToL14Weights_left_inv x i, ← prismToL14Weights_left_inv y i]
        exact congrArg (fun p : frontier prismSet => prismToL14Weights p.1 i) h),
     fun ⟨q, hq⟩ => by obtain ⟨x, rfl⟩ := range_l14ToPrismRaw.symm ▸ hq; exact ⟨x, rfl⟩⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) hc

lemma exists_prismHomeoR3 :
    ∃ h : R3 ≃ₜ R3, h '' interior prismSet = Metric.ball (0 : R3) 1 ∧
      h '' closure prismSet = Metric.closedBall (0 : R3) 1 ∧
      h '' frontier prismSet = Metric.sphere (0 : R3) 1 :=
  exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_prismSet ⟨((1 / 4 : ℝ), (1 / 4 : ℝ), (0 : ℝ)), center_mem_interior_prismSet⟩
    isCompact_prismSet.isBounded

/-- Ambient self-homeomorphism of `R3` mapping `prismSet` onto the closed unit ball. -/
noncomputable def prismHomeoR3 : R3 ≃ₜ R3 := Classical.choose exists_prismHomeoR3
lemma prismHomeoR3_closure : prismHomeoR3 '' prismSet = Metric.closedBall (0 : R3) 1 := by
  rw [show prismSet = closure prismSet from isCompact_prismSet.isClosed.closure_eq.symm]
  exact (Classical.choose_spec exists_prismHomeoR3).2.1
lemma prismHomeoR3_frontier : prismHomeoR3 '' frontier prismSet = Metric.sphere (0 : R3) 1 :=
  (Classical.choose_spec exists_prismHomeoR3).2.2

/-- Homeomorphism from `prismSet` onto the closed unit ball in `R3`. -/
noncomputable def prismToUnitBall : prismSet ≃ₜ Metric.closedBall (0 : R3) 1 :=
  (prismHomeoR3.image prismSet).trans (Homeomorph.setCongr prismHomeoR3_closure)
/-- Homeomorphism from $|L_{14}|$ onto the unit sphere in `R3`. -/
noncomputable def l14ToSphere :
    AbstractSimplicialComplex.Realization l14Complex ≃ₜ Metric.sphere (0 : R3) 1 :=
  l14ToPrismBdry.trans
    ((prismHomeoR3.image (frontier prismSet)).trans (Homeomorph.setCongr prismHomeoR3_frontier))

/-- Apex point of the realization of `AbstractSimplicialComplex.cone l14Complex`. -/
noncomputable def coneApex :
    AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex) :=
  ⟨Finsupp.single (Sum.inr PUnit.unit) 1, by
    rw [AbstractSimplicialComplex.mem_realization_iff]; refine ⟨{Sum.inr PUnit.unit}, ?_, ?_⟩
    · rw [AbstractSimplicialComplex.mem_cone_iff]
      exact ⟨Finset.singleton_nonempty _, Or.inl (by ext i; simp [Finset.mem_toLeft])⟩
    · simpa only [Finset.coe_image] using
        (AbstractSimplicialComplex.mem_standardSimplex_iff (σ := {Sum.inr PUnit.unit})).2
          ⟨fun w => by simp only [Finsupp.single_apply]; split_ifs <;> norm_num,
           by simp, Finsupp.support_single_subset⟩⟩

lemma cone_sum_inl
    (z : AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex)) :
    (∑ i : Fin 7, z.1 (Sum.inl i)) + z.1 (Sum.inr PUnit.unit) = 1 := by
  have h := AbstractSimplicialComplex.Realization.sum_eq_one _ z
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at h
  simpa [Finset.univ_unique, PUnit.default_eq_unit] using h

/-- Barycentric coordinate function scaling a base point `x ∈ |L14|` toward the apex by `r`. -/
noncomputable def coneScaleFun (r : ℝ)
    (x : AbstractSimplicialComplex.Realization l14Complex) : Fin 7 ⊕ PUnit.{1} → ℝ
  | Sum.inl i => r * x.1 i
  | Sum.inr _ => 1 - r

/-- Finitely supported weight function associated with `coneScaleFun r x`. -/
noncomputable def coneScaleFinsupp (r : ℝ)
    (x : AbstractSimplicialComplex.Realization l14Complex) : Fin 7 ⊕ PUnit.{1} →₀ ℝ :=
  Finsupp.onFinset Finset.univ (coneScaleFun r x) (fun _ _ => Finset.mem_univ _)

/-- Point in the cone realization `|cone l14Complex|` at radial parameter `r ∈ [0, 1]` over `x`. -/
noncomputable def coneScale (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x : AbstractSimplicialComplex.Realization l14Complex) :
    AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex) :=
  let hx0 := AbstractSimplicialComplex.Realization.nonneg l14Complex x
  let hxsum : ∑ i : Fin 7, x.1 i = 1 := by
    have h := AbstractSimplicialComplex.Realization.sum_eq_one l14Complex x
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  let hfsum : (coneScaleFinsupp r x).sum (fun _ v => v) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, coneScaleFinsupp,
      coneScaleFun, Finsupp.onFinset_apply, ← Finset.mul_sum, hxsum]; ring
  let hfne : (coneScaleFinsupp r x).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h0; rw [h0] at hfsum; simp at hfsum
  let hsupp : (coneScaleFinsupp r x).support ∈ AbstractSimplicialComplex.cone l14Complex := by
    rw [AbstractSimplicialComplex.mem_cone_iff]; refine ⟨hfne, ?_⟩
    by_cases hr : r = 0
    · left; ext i; simp [Finset.mem_toLeft, coneScaleFinsupp, coneScaleFun, hr]
    · right
      have hsub : (coneScaleFinsupp r x).support.toLeft ⊆ x.1.support := fun i hi => by
        simp only [Finset.mem_toLeft, Finsupp.mem_support_iff, coneScaleFinsupp, coneScaleFun,
          Finsupp.onFinset_apply] at hi ⊢
        exact fun hxi => hi (mul_eq_zero_of_right r hxi)
      obtain ⟨_, t, ht, htsub⟩ := AbstractSimplicialComplex.support_mem l14Complex x
      obtain ⟨i, hi⟩ := l14Complex.isRelLowerSet_faces.prop_of_mem
        (AbstractSimplicialComplex.support_mem l14Complex x)
      exact ⟨⟨i, Finset.mem_toLeft.mpr (Finsupp.mem_support_iff.mpr
        (mul_ne_zero hr (Finsupp.mem_support_iff.mp hi)))⟩, t, ht, hsub.trans htsub⟩
  ⟨coneScaleFinsupp r x, by
    rw [AbstractSimplicialComplex.mem_realization_iff]
    refine ⟨(coneScaleFinsupp r x).support, hsupp, ?_⟩
    simpa only [Finset.coe_image] using
      (AbstractSimplicialComplex.mem_standardSimplex_iff
        (σ := (coneScaleFinsupp r x).support)).2
        ⟨fun w => by cases w with
          | inl i => exact mul_nonneg hr0 (hx0 i)
          | inr _ => exact sub_nonneg.mpr hr1, hfsum, Finset.Subset.refl _⟩⟩

lemma coneScale_inl (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x : AbstractSimplicialComplex.Realization l14Complex) (i : Fin 7) :
    (coneScale r hr0 hr1 x).1 (Sum.inl i) = r * x.1 i := rfl

lemma coneScale_inr (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x : AbstractSimplicialComplex.Realization l14Complex) :
    (coneScale r hr0 hr1 x).1 (Sum.inr PUnit.unit) = 1 - r := rfl

lemma coneScale_one (x : AbstractSimplicialComplex.Realization l14Complex) :
    (coneScale 1 zero_le_one le_rfl x).1 = Finsupp.mapDomain Function.Embedding.inl x.1 := by
  ext w; cases w with
  | inl i =>
    rw [coneScale_inl, one_mul]
    exact (Finsupp.mapDomain_apply_of_injective Function.Embedding.inl.injective x.1 i).symm
  | inr u =>
    cases u; rw [coneScale_inr, sub_self]
    exact (Finsupp.mapDomain_of_notMem_range x.1 (Sum.inr PUnit.unit) (by simp)).symm

/-- Normalized base barycentric weights for a non-apex point in `|cone l14Complex|`. -/
noncomputable def coneBaseFinsupp
    (z : AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex)) :
    Fin 7 →₀ ℝ :=
  Finsupp.onFinset Finset.univ
    (fun i => (1 - z.1 (Sum.inr PUnit.unit))⁻¹ * z.1 (Sum.inl i))
    (fun _ _ => Finset.mem_univ _)

/-- Radial projection of a non-apex point in `|cone l14Complex|` onto the base $|L_{14}|$. -/
noncomputable def coneBase
    (z : AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex))
    (hz : z.1 (Sum.inr PUnit.unit) ≠ 1) :
    AbstractSimplicialComplex.Realization l14Complex :=
  let r := 1 - z.1 (Sum.inr PUnit.unit)
  let hz0 := AbstractSimplicialComplex.Realization.nonneg _ z
  let hzsum := cone_sum_inl z
  let hrpos : 0 < r := sub_pos.mpr (lt_of_le_of_ne
    (by have : 0 ≤ ∑ i : Fin 7, z.1 (Sum.inl i) := Finset.sum_nonneg fun i _ => hz0 _; linarith) hz)
  let hfsum : (coneBaseFinsupp z).sum (fun _ v => v) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [coneBaseFinsupp, Finsupp.onFinset_apply, ← Finset.mul_sum]
    rw [show ∑ i : Fin 7, z.1 (Sum.inl i) =
      r by dsimp only [r]; linarith, inv_mul_cancel₀ hrpos.ne']
  let hfne : (coneBaseFinsupp z).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h0; rw [h0] at hfsum; simp at hfsum
  let hsupp : (coneBaseFinsupp z).support ∈ l14Complex := by
    have hcz := AbstractSimplicialComplex.support_mem _ z
    rw [AbstractSimplicialComplex.mem_cone_iff] at hcz
    rcases hcz.2 with hemp | ⟨_, t, ht, htsub⟩
    · exfalso; obtain ⟨i, hi⟩ := hfne
      simp only [Finsupp.mem_support_iff, coneBaseFinsupp, Finsupp.onFinset_apply,
        mul_ne_zero_iff] at hi
      have : i ∈ z.1.support.toLeft := Finset.mem_toLeft.mpr (Finsupp.mem_support_iff.mpr hi.2)
      rw [hemp] at this; exact Finset.notMem_empty i this
    · exact ⟨hfne, t, ht, fun i hi => htsub (by
        simp only [Finset.mem_toLeft, Finsupp.mem_support_iff, coneBaseFinsupp,
          Finsupp.onFinset_apply, mul_ne_zero_iff] at hi ⊢; exact hi.2)⟩
  ⟨coneBaseFinsupp z, by
    rw [AbstractSimplicialComplex.mem_realization_iff]
    refine ⟨(coneBaseFinsupp z).support, hsupp, ?_⟩
    simpa only [Finset.coe_image] using
      (AbstractSimplicialComplex.mem_standardSimplex_iff
        (σ := (coneBaseFinsupp z).support)).2
        ⟨fun i => mul_nonneg (inv_nonneg.mpr hrpos.le) (hz0 _), hfsum, Finset.Subset.refl _⟩⟩

lemma coneBase_apply
    (z : AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex))
    (hz : z.1 (Sum.inr PUnit.unit) ≠ 1) (i : Fin 7) :
    (coneBase z hz).1 i = (1 - z.1 (Sum.inr PUnit.unit))⁻¹ * z.1 (Sum.inl i) := rfl

/-- Underlying map from `|cone l14Complex|` to the closed unit ball in `R3`. -/
noncomputable def coneToBallToFun
    (z : AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex)) :
    Metric.closedBall (0 : R3) 1 :=
  ⟨if hz : z.1 (Sum.inr PUnit.unit) = 1 then 0
   else (1 - z.1 (Sum.inr PUnit.unit)) • (l14ToSphere (coneBase z hz)).1, by
    split_ifs with hz
    · simp
    · have hz0 := AbstractSimplicialComplex.Realization.nonneg _ z
      have hzsum := cone_sum_inl z
      have hr0 : 0 ≤ 1 - z.1 (Sum.inr PUnit.unit) := by
        have : 0 ≤ ∑ i : Fin 7, z.1 (Sum.inl i) := Finset.sum_nonneg fun i _ => hz0 _; linarith
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0,
        mem_sphere_zero_iff_norm.mp (l14ToSphere _).2, mul_one]
      linarith [hz0 (Sum.inr PUnit.unit)]⟩

/-- Homeomorphism from `|cone l14Complex|` onto the closed unit ball in `R3`. -/
noncomputable def coneToBall :
    AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex) ≃ₜ
      Metric.closedBall (0 : R3) 1 := by
  let unitVec (v : R3) (hv : v ≠ 0) : Metric.sphere (0 : R3) 1 :=
    ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  let invF (w : Metric.closedBall (0 : R3) 1) :
      AbstractSimplicialComplex.Realization (AbstractSimplicialComplex.cone l14Complex) :=
    if hw : w.1 = 0 then coneApex
    else coneScale ‖w.1‖ (norm_nonneg w.1) (mem_closedBall_zero_iff.mp w.2)
      (l14ToSphere.symm (unitVec w.1 hw))
  have hleft : Function.LeftInverse invF coneToBallToFun := by
    intro z; by_cases hz : z.1 (Sum.inr PUnit.unit) = 1
    · have hza : z = coneApex := by
        apply Subtype.ext; ext u; cases u with
        | inl i =>
          have hz0 := AbstractSimplicialComplex.Realization.nonneg _ z
          have hzsum := cone_sum_inl z; rw [hz] at hzsum
          have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hz0 (Sum.inl j)).mp
            (by linarith) i (Finset.mem_univ i)
          simp [coneApex, hi, Finsupp.single_eq_of_ne]
        | inr u => cases u; simp [coneApex, hz]
      have h0 : (coneToBallToFun z).1 = 0 := by
        simp only [coneToBallToFun, eq_true hz, ↓reduceDIte]
      rw [hza]; simp only [invF, show (coneToBallToFun coneApex).1 = 0 from hza ▸ h0, ↓reduceDIte]
    · have hz0 := AbstractSimplicialComplex.Realization.nonneg _ z
      have hzsum := cone_sum_inl z
      have hrpos : 0 < 1 - z.1 (Sum.inr PUnit.unit) := sub_pos.mpr (lt_of_le_of_ne
        (by have : 0 ≤ ∑ i : Fin 7, z.1 (Sum.inl i) := Finset.sum_nonneg fun i _ => hz0 _; linarith)
        hz)
      have hval : (coneToBallToFun z).1 =
          (1 - z.1 (Sum.inr PUnit.unit)) • (l14ToSphere (coneBase z hz)).1 := by
        simp only [coneToBallToFun, eq_false hz, ↓reduceDIte]
      have hw0 : (coneToBallToFun z).1 ≠ 0 := by
        rw [hval]; refine smul_ne_zero hrpos.ne' fun h0 => ?_
        have hn := mem_sphere_zero_iff_norm.mp (l14ToSphere (coneBase z hz)).2; simp [h0] at hn
      have hnorm : ‖(coneToBallToFun z).1‖ = 1 - z.1 (Sum.inr PUnit.unit) := by
        rw [hval, norm_smul, Real.norm_of_nonneg hrpos.le,
          mem_sphere_zero_iff_norm.mp (l14ToSphere _).2, mul_one]
      have hdir : unitVec (coneToBallToFun z).1 hw0 = l14ToSphere (coneBase z hz) := by
        apply Subtype.ext
        change ‖(coneToBallToFun z).1‖⁻¹ • (coneToBallToFun z).1 = (l14ToSphere (coneBase z hz)).1
        rw [hnorm, hval]; exact inv_smul_smul₀ hrpos.ne' _
      have hinv : invF (coneToBallToFun z) = coneScale ‖(coneToBallToFun z).1‖
          (norm_nonneg (coneToBallToFun z).1) (mem_closedBall_zero_iff.mp (coneToBallToFun z).2)
          (l14ToSphere.symm (unitVec (coneToBallToFun z).1 hw0)) := by
        simp only [invF, eq_false hw0, ↓reduceDIte]
      rw [hinv, hdir, Homeomorph.symm_apply_apply]
      apply Subtype.ext; ext u; cases u with
      | inl i =>
        rw [coneScale_inl, coneBase_apply, hnorm]; exact mul_inv_cancel_left₀ hrpos.ne' _
      | inr u => cases u; rw [coneScale_inr, hnorm]; ring
  have hright : Function.RightInverse invF coneToBallToFun := by
    intro w; by_cases hw : w.1 = 0
    · apply Subtype.ext
      have hi : invF w = coneApex := by simp only [invF, eq_true hw, ↓reduceDIte]
      rw [hi]; simp only [coneToBallToFun, coneApex, Finsupp.single_eq_same, ↓reduceDIte, hw]
    · have hrpos : 0 < ‖w.1‖ := norm_pos_iff.mpr hw
      have hi : invF w = coneScale ‖w.1‖ (norm_nonneg w.1) (mem_closedBall_zero_iff.mp w.2)
          (l14ToSphere.symm (unitVec w.1 hw)) := by simp only [invF, eq_false hw, ↓reduceDIte]
      have h1 : (invF w).1 (Sum.inr PUnit.unit) = 1 - ‖w.1‖ := by rw [hi, coneScale_inr]
      have hz : (invF w).1 (Sum.inr PUnit.unit) ≠ 1 := by rw [h1]; linarith
      have hbase : coneBase (invF w) hz = l14ToSphere.symm (unitVec w.1 hw) := by
        apply Subtype.ext; ext i
        rw [coneBase_apply, hi, coneScale_inl, coneScale_inr, sub_sub_cancel]
        exact inv_mul_cancel_left₀ hrpos.ne' _
      apply Subtype.ext
      have hto : (coneToBallToFun (invF w)).1 = (1 - (invF w).1 (Sum.inr PUnit.unit)) •
          (l14ToSphere (coneBase (invF w) hz)).1 := by
        simp only [coneToBallToFun, eq_false hz, ↓reduceDIte]
      rw [hto, h1, sub_sub_cancel, hbase, Homeomorph.apply_symm_apply]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w.1
  have hcont : Continuous coneToBallToFun := by
    refine Continuous.subtype_mk ?_ _
    have hcoord (u : Fin 7 ⊕ PUnit.{1}) :
        Continuous (fun z : AbstractSimplicialComplex.Realization
          (AbstractSimplicialComplex.cone l14Complex) => z.1 u) :=
      (continuous_apply u).comp (AbstractSimplicialComplex.continuous_realization_coe _)
    rw [continuous_iff_continuousAt]; intro z; by_cases hz : z.1 (Sum.inr PUnit.unit) = 1
    · have hle (y : AbstractSimplicialComplex.Realization
          (AbstractSimplicialComplex.cone l14Complex)) :
          ‖(coneToBallToFun y).1‖ = 1 - y.1 (Sum.inr PUnit.unit) := by
        by_cases hy : y.1 (Sum.inr PUnit.unit) = 1
        · have h0 : (coneToBallToFun y).1 = 0 := by
            simp only [coneToBallToFun, eq_true hy, ↓reduceDIte]
          rw [h0, hy, norm_zero, sub_self]
        · have hy0 := AbstractSimplicialComplex.Realization.nonneg _ y
          have hysum := cone_sum_inl y
          have hr0 : 0 ≤ 1 - y.1 (Sum.inr PUnit.unit) := by
            have : 0 ≤ ∑ i : Fin 7, y.1 (Sum.inl i) := Finset.sum_nonneg fun i _ => hy0 _; linarith
          have hv : (coneToBallToFun y).1 =
              (1 - y.1 (Sum.inr PUnit.unit)) • (l14ToSphere (coneBase y hy)).1 := by
            simp only [coneToBallToFun, eq_false hy, ↓reduceDIte]
          rw [hv, norm_smul, Real.norm_of_nonneg hr0,
            mem_sphere_zero_iff_norm.mp (l14ToSphere _).2, mul_one]
      have ht' : Filter.Tendsto (fun y => 1 - y.1 (Sum.inr PUnit.unit)) (𝓝 z)
          (𝓝 (1 - z.1 (Sum.inr PUnit.unit))) :=
        (continuous_const.sub (hcoord (Sum.inr PUnit.unit))).tendsto z
      rw [hz, sub_self] at ht'
      have h0 : (coneToBallToFun z).1 = 0 := by
        simp only [coneToBallToFun, eq_true hz, ↓reduceDIte]
      change ContinuousAt (fun y => (coneToBallToFun y).1) z
      rw [ContinuousAt, h0]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (ht'.congr fun y => (hle y).symm)
    · let U : Set (AbstractSimplicialComplex.Realization
          (AbstractSimplicialComplex.cone l14Complex)) := {y | y.1 (Sum.inr PUnit.unit) ≠ 1}
      have hU : IsOpen U := isOpen_ne.preimage (hcoord (Sum.inr PUnit.unit))
      have hb : Continuous (fun y : U => coneBase y.1 y.2) := by
        rw [(AbstractSimplicialComplex.isClosedEmbedding_realization_coe l14Complex
          (Set.toFinite l14Complex.faces)).isInducing.continuous_iff]
        refine continuous_pi fun i => ?_
        have hsub : Continuous (fun y : U => 1 - y.1.1 (Sum.inr PUnit.unit)) :=
          continuous_const.sub ((hcoord (Sum.inr PUnit.unit)).comp continuous_subtype_val)
        exact ((hsub.inv₀ fun y => sub_ne_zero.mpr (Ne.symm y.2)).mul
          ((hcoord (Sum.inl i)).comp continuous_subtype_val)).congr fun y =>
            (coneBase_apply y.1 y.2 i).symm
      have h1 : ContinuousAt (fun y : U =>
          (1 - y.1.1 (Sum.inr PUnit.unit)) • (l14ToSphere (coneBase y.1 y.2)).1) ⟨z, hz⟩ :=
        (((continuous_const.sub ((hcoord (Sum.inr PUnit.unit)).comp continuous_subtype_val)).smul
          (continuous_subtype_val.comp (l14ToSphere.continuous.comp hb)))).continuousAt
      exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, hz⟩)).mp
        (h1.congr (Filter.Eventually.of_forall fun y => by
          simp only [Function.comp_def, eq_false y.2, ↓reduceDIte]))
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨coneToBallToFun, invF, hleft, hright⟩) hcont

/-- Homeomorphism from `prismSet` to $B_{14}''$. -/
noncomputable def prismToB14DoublePrime : prismSet ≃ₜ B14DoublePrimeSet :=
  prismToUnitBall.trans (coneToBall.symm.trans coneRealizationHomeomorphB14DoublePrime)

lemma prismToB14DoublePrime_bdry (x : AbstractSimplicialComplex.Realization l14Complex) :
    (prismToB14DoublePrime ⟨l14ToPrismRaw x,
      isCompact_prismSet.isClosed.closure_eq ▸
        frontier_subset_closure (l14ToPrismRaw_mem_frontier x)⟩).1.1 =
      Finsupp.mapDomain l14VertexEmbed x.1 := by
  have hφeq : prismToUnitBall ⟨l14ToPrismRaw x, isCompact_prismSet.isClosed.closure_eq ▸
      frontier_subset_closure (l14ToPrismRaw_mem_frontier x)⟩ =
      ⟨(l14ToSphere x).1, Metric.sphere_subset_closedBall (l14ToSphere x).2⟩ := Subtype.ext rfl
  have hcone : coneToBall.symm
      ⟨(l14ToSphere x).1, Metric.sphere_subset_closedBall (l14ToSphere x).2⟩ =
      coneScale 1 zero_le_one le_rfl x := by
    apply coneToBall.injective; rw [coneToBall.apply_symm_apply]; apply Subtype.ext
    have h1 : (coneScale 1 zero_le_one le_rfl x).1 (Sum.inr PUnit.unit) = 0 := by
      rw [coneScale_inr, sub_self]
    have hne : (coneScale 1 zero_le_one le_rfl x).1 (Sum.inr PUnit.unit) ≠ 1 := by rw [h1]; norm_num
    have hbase : coneBase (coneScale 1 zero_le_one le_rfl x) hne = x := by
      apply Subtype.ext; ext i; rw [coneBase_apply, coneScale_inl, coneScale_inr]
      simp [one_mul, inv_one]
    have hval : (coneToBallToFun (coneScale 1 zero_le_one le_rfl x)).1 = (l14ToSphere x).1 := by
      dsimp only [coneToBallToFun]
      split_ifs with hbad
      · exact absurd hbad hne
      · rw [h1, sub_zero, one_smul, hbase]
    exact hval.symm
  dsimp only [prismToB14DoublePrime, Homeomorph.trans_apply]
  rw [hφeq, hcone, coneRealizationHomeomorphB14DoublePrime_val, coneScale_one,
    ← Finsupp.mapDomain_comp]
  rfl

/-- Upper half $D^2 \times S^1_+$ of the solid torus `TauCeti.SolidTorus`. -/
def upperSolidTorus : Set TauCeti.SolidTorus := {p | 0 ≤ (p.2 : ℂ).im}
/-- Lower half $D^2 \times S^1_-$ of the solid torus `TauCeti.SolidTorus`. -/
def lowerSolidTorus : Set TauCeti.SolidTorus := {p | (p.2 : ℂ).im ≤ 0}

lemma continuous_complex_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
  have h : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [h]; exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

/-- Point on the upper semicircle of `Circle` with real part `z ∈ [-1, 1]`. -/
noncomputable def circleUpper (z : ℝ) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) : Circle :=
  ⟨⟨z, Real.sqrt (1 - z ^ 2)⟩, mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt (by nlinarith),
      show z * z + (1 - z ^ 2) = 1 by ring, Real.sqrt_one])⟩

/-- Point on the lower semicircle of `Circle` with real part `z ∈ [-1, 1]`. -/
noncomputable def circleLower (z : ℝ) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) : Circle :=
  ⟨⟨z, -Real.sqrt (1 - z ^ 2)⟩, mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_def, Complex.normSq_mk, neg_mul_neg, Real.mul_self_sqrt (by nlinarith),
      show z * z + (1 - z ^ 2) = 1 by ring, Real.sqrt_one])⟩

/-- Homeomorphism from `upperSolidTorus` to `prismSet`. -/
noncomputable def upperToPrism : upperSolidTorus ≃ₜ prismSet where
  toFun p := ⟨((diskToDelta2 p.1.1).1.1, (diskToDelta2 p.1.1).1.2, (p.1.2 : ℂ).re), by
    have hd := (diskToDelta2 p.1.1).2
    have hre := Complex.abs_re_le_norm (p.1.2 : ℂ); rw [Circle.norm_coe] at hre
    exact ⟨hd.1, hd.2.1, hd.2.2, (abs_le.mp hre).1, (abs_le.mp hre).2⟩⟩
  invFun q := by
    have hq := q.2; rw [mem_prismSet_iff] at hq
    exact ⟨(diskToDelta2.symm ⟨(q.1.1, q.1.2.1), ⟨hq.1, hq.2.1, hq.2.2.1⟩⟩,
      circleUpper q.1.2.2 hq.2.2.2.1 hq.2.2.2.2), Real.sqrt_nonneg _⟩
  left_inv p := by
    apply Subtype.ext; ext
    · exact congrArg Subtype.val (diskToDelta2.symm_apply_apply p.1.1)
    · apply Complex.ext
      · rfl
      · have hsq := Circle.normSq_coe p.1.2; simp only [Complex.normSq_apply] at hsq
        have him : 1 - (p.1.2 : ℂ).re ^ 2 = (p.1.2 : ℂ).im ^ 2 := by nlinarith
        simpa [circleUpper, him] using Real.sqrt_sq p.2
  right_inv q := by
    have hq := q.2; rw [mem_prismSet_iff] at hq
    apply Subtype.ext; dsimp only [circleUpper]
    have hd := diskToDelta2.apply_symm_apply ⟨(q.1.1, q.1.2.1), ⟨hq.1, hq.2.1, hq.2.2.1⟩⟩
    exact Prod.ext (congrArg (fun x : delta2Set => x.1.1) hd)
      (Prod.ext (congrArg (fun x : delta2Set => x.1.2) hd) rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
    · exact continuous_fst.comp (continuous_subtype_val.comp (diskToDelta2.continuous.comp
        (continuous_fst.comp continuous_subtype_val)))
    · exact continuous_snd.comp (continuous_subtype_val.comp (diskToDelta2.continuous.comp
        (continuous_fst.comp continuous_subtype_val)))
    · exact Complex.continuous_re.comp ((continuous_subtype_val (p :=
      (· ∈ Submonoid.unitSphere ℂ))).comp
        (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hq (p : prismSet) := p.2; simp only [mem_prismSet_iff] at hq
    have hq1 : Continuous (fun q : prismSet => q.1.1) := continuous_fst.comp continuous_subtype_val
    have hq2 : Continuous (fun q : prismSet => q.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hq3 : Continuous (fun q : prismSet => q.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    exact (diskToDelta2.symm.continuous.comp (Continuous.subtype_mk (hq1.prodMk hq2)
      fun p => ⟨(hq p).1, (hq p).2.1, (hq p).2.2.1⟩)).prodMk (Continuous.subtype_mk
      (continuous_complex_mk hq3 (Real.continuous_sqrt.comp (continuous_const.sub (hq3.pow 2))))
      (fun q => (circleUpper q.1.2.2 (hq q).2.2.2.1 (hq q).2.2.2.2).2))

/-- Unit complex rotation interpolating from `omega3` at `z = -1` to `1` at `z = 1`. -/
noncomputable def twistArc (z : ℝ) : ℂ := let c := (1 + 3 * z) / 4; ⟨c, Real.sqrt (1 - c ^ 2)⟩

lemma norm_twistArc {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) : ‖twistArc z‖ = 1 := by
  rw [twistArc, Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt (by nlinarith),
    show ((1 + 3 * z) / 4) * ((1 + 3 * z) / 4) + (1 - ((1 + 3 * z) / 4) ^ 2) = 1 by ring,
    Real.sqrt_one]

lemma twistArc_one : twistArc 1 = 1 := by apply Complex.ext <;> simp [twistArc] <;> norm_num
lemma twistArc_neg_one : twistArc (-1) = omega3 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  apply Complex.ext <;> simp [twistArc, omega3_def] <;> norm_num [h4]

/-- Meridional $2$-disk twist on `TauCeti.SolidTorus` rotating by `twistArc (Re p.2)`. -/
noncomputable def twistBall (p : TauCeti.SolidTorus) : Metric.closedBall (0 : ℂ) 1 := by
  have hre := Complex.abs_re_le_norm (p.2 : ℂ); rw [Circle.norm_coe] at hre
  exact ⟨twistArc (p.2 : ℂ).re * p.1.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_mul, norm_twistArc (abs_le.mp hre).1 (abs_le.mp hre).2, one_mul]
    exact mem_closedBall_zero_iff.mp p.1.2)⟩

lemma twistBall_val (p : TauCeti.SolidTorus) :
    (twistBall p).1 = twistArc (p.2 : ℂ).re * p.1.1 := rfl

/-- Homeomorphism from `lowerSolidTorus` to `prismSet`. -/
noncomputable def lowerToPrism : lowerSolidTorus ≃ₜ prismSet where
  toFun p := by
    have hre := Complex.abs_re_le_norm (p.1.2 : ℂ); rw [Circle.norm_coe] at hre
    exact ⟨((diskToDelta2 (twistBall p.1)).1.1, (diskToDelta2 (twistBall p.1)).1.2,
      (p.1.2 : ℂ).re), ⟨(diskToDelta2 _).2.1, (diskToDelta2 _).2.2.1,
      (diskToDelta2 _).2.2.2, (abs_le.mp hre).1, (abs_le.mp hre).2⟩⟩
  invFun q := by
    have hq := q.2; rw [mem_prismSet_iff] at hq
    have htw := norm_twistArc hq.2.2.2.1 hq.2.2.2.2
    let w' := diskToDelta2.symm ⟨(q.1.1, q.1.2.1), ⟨hq.1, hq.2.1, hq.2.2.1⟩⟩
    exact ⟨(⟨starRingEnd ℂ (twistArc q.1.2.2) * w'.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_mul, RCLike.norm_conj, htw, one_mul]; exact mem_closedBall_zero_iff.mp w'.2)⟩,
      circleLower q.1.2.2 hq.2.2.2.1 hq.2.2.2.2), neg_nonpos.mpr (Real.sqrt_nonneg _)⟩
  left_inv p := by
    have hre := Complex.abs_re_le_norm (p.1.2 : ℂ); rw [Circle.norm_coe] at hre
    have htw := norm_twistArc (abs_le.mp hre).1 (abs_le.mp hre).2
    apply Subtype.ext; ext
    · have hd := congrArg Subtype.val (diskToDelta2.symm_apply_apply (twistBall p.1))
      change starRingEnd ℂ (twistArc (p.1.2 : ℂ).re) * _ = p.1.1.1
      rw [hd]; dsimp only [twistBall]; rw [← mul_assoc, Complex.conj_mul', htw]; simp
    · apply Complex.ext
      · rfl
      · have hsq := Circle.normSq_coe p.1.2; simp only [Complex.normSq_apply] at hsq
        have him : 1 - (p.1.2 : ℂ).re ^ 2 = (-(p.1.2 : ℂ).im) ^ 2 := by nlinarith
        simpa [circleLower, him] using congrArg Neg.neg (Real.sqrt_sq (neg_nonneg.mpr p.2))
  right_inv q := by
    have hq := q.2; rw [mem_prismSet_iff] at hq
    have htw := norm_twistArc hq.2.2.2.1 hq.2.2.2.2
    apply Subtype.ext; dsimp only [circleLower]
    have hw : twistBall (⟨starRingEnd ℂ (twistArc q.1.2.2) *
          (diskToDelta2.symm ⟨(q.1.1, q.1.2.1), ⟨hq.1, hq.2.1, hq.2.2.1⟩⟩).1,
          mem_closedBall_zero_iff.mpr (by
            rw [norm_mul, RCLike.norm_conj, htw, one_mul]
            exact mem_closedBall_zero_iff.mp (diskToDelta2.symm _).2)⟩,
        circleLower q.1.2.2 hq.2.2.2.1 hq.2.2.2.2) =
        diskToDelta2.symm ⟨(q.1.1, q.1.2.1), ⟨hq.1, hq.2.1, hq.2.2.1⟩⟩ := by
      apply Subtype.ext; change twistArc q.1.2.2 * (starRingEnd ℂ (twistArc q.1.2.2) * _) = _
      rw [← mul_assoc, Complex.mul_conj', htw]; simp
    have hd := (congrArg diskToDelta2 hw).trans (diskToDelta2.apply_symm_apply _)
    exact Prod.ext (congrArg (fun x : delta2Set => x.1.1) hd)
      (Prod.ext (congrArg (fun x : delta2Set => x.1.2) hd) rfl)
  continuous_toFun := by
    have hre : Continuous (fun p : lowerSolidTorus => (p.1.2 : ℂ).re) :=
      Complex.continuous_re.comp
        ((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ))).comp
          (continuous_snd.comp continuous_subtype_val))
    have hc : Continuous (fun p : lowerSolidTorus => (1 + 3 * (p.1.2 : ℂ).re) / 4) :=
      (continuous_const.add (continuous_const.mul hre)).div_const 4
    have htw : Continuous (fun p : lowerSolidTorus => twistArc (p.1.2 : ℂ).re) :=
      continuous_complex_mk hc (Real.continuous_sqrt.comp (continuous_const.sub (hc.pow 2)))
    have hd : Continuous (fun p : lowerSolidTorus => diskToDelta2 (twistBall p.1)) :=
      diskToDelta2.continuous.comp
        (Continuous.subtype_mk (htw.mul (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))) _)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
    · exact continuous_fst.comp (continuous_subtype_val.comp hd)
    · exact continuous_snd.comp (continuous_subtype_val.comp hd)
    · exact hre
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hq (p : prismSet) := p.2; simp only [mem_prismSet_iff] at hq
    have hq1 : Continuous (fun q : prismSet => q.1.1) := continuous_fst.comp continuous_subtype_val
    have hq2 : Continuous (fun q : prismSet => q.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hq3 : Continuous (fun q : prismSet => q.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have hc : Continuous (fun q : prismSet => (1 + 3 * q.1.2.2) / 4) :=
      (continuous_const.add (continuous_const.mul hq3)).div_const 4
    have htw : Continuous (fun q : prismSet => starRingEnd ℂ (twistArc q.1.2.2)) :=
      Complex.continuous_conj.comp
        (continuous_complex_mk hc (Real.continuous_sqrt.comp (continuous_const.sub (hc.pow 2))))
    have hd := diskToDelta2.symm.continuous.comp
      (Continuous.subtype_mk (hq1.prodMk hq2) fun p => ⟨(hq p).1, (hq p).2.1, (hq p).2.2.1⟩)
    exact (Continuous.subtype_mk (htw.mul (continuous_subtype_val.comp hd))
      (fun q => mem_closedBall_zero_iff.mpr (by
        dsimp only [Pi.mul_apply, Function.comp_def]
        rw [norm_mul, RCLike.norm_conj, norm_twistArc (hq q).2.2.2.1 (hq q).2.2.2.2, one_mul]
        exact mem_closedBall_zero_iff.mp (diskToDelta2.symm _).2))).prodMk (Continuous.subtype_mk
      (continuous_complex_mk hq3 (Real.continuous_sqrt.comp (continuous_const.sub (hq3.pow 2))).neg)
      (fun q => (circleLower q.1.2.2 (hq q).2.2.2.1 (hq q).2.2.2.2).2))

/-- Embedding of `upperSolidTorus` onto $B_{14}' \subseteq B_{14}$. -/
noncomputable def fUpper (p : upperSolidTorus) : B14Set :=
  ⟨(prismToB14Prime (upperToPrism p)).1,
   b14PrimeSet_subset_b14Set (prismToB14Prime (upperToPrism p)).2⟩

/-- Embedding of `lowerSolidTorus` onto $B_{14}'' \subseteq B_{14}$. -/
noncomputable def fLower (p : lowerSolidTorus) : B14Set :=
  ⟨(prismToB14DoublePrime (lowerToPrism p)).1,
   b14DoublePrimeSet_subset_b14Set (prismToB14DoublePrime (lowerToPrism p)).2⟩

lemma fUpper_out_oct (p : upperSolidTorus) {v : CP2SubdivVertex}
    (hv : v ∉ Set.range octVertexEmbed) : (fUpper p).1.1 v = 0 :=
  b14Prime_apply_eq_zero_of_notMem_range (prismToB14Prime (upperToPrism p)) hv

lemma fLower_bdry_eq (p : lowerSolidTorus) {q : R3} (hq : q ∈ frontier prismSet)
    (hpq : (lowerToPrism p).1 = q) :
    (fLower p).1.1 = Finsupp.mapDomain l14VertexEmbed (l14ToPrismBdry.symm ⟨q, hq⟩).1 := by
  have hmem : l14ToPrismRaw (l14ToPrismBdry.symm ⟨q, hq⟩) ∈ prismSet :=
    isCompact_prismSet.isClosed.closure_subset
      (frontier_subset_closure (l14ToPrismRaw_mem_frontier _))
  have hlp : lowerToPrism p = ⟨l14ToPrismRaw (l14ToPrismBdry.symm ⟨q, hq⟩), hmem⟩ :=
    Subtype.ext (hpq.trans (congrArg Subtype.val (l14ToPrismBdry.apply_symm_apply ⟨q, hq⟩)).symm)
  change (prismToB14DoublePrime (lowerToPrism p)).1.1 = _
  rw [hlp, prismToB14DoublePrime_bdry]

lemma fUpper_eq_mapDomain_l14 (p : upperSolidTorus) (w : Fin 7 → ℝ) (hw0 : w 0 = 0)
    (h1 : (fUpper p).1.1 (.orig 1) = w 1) (h2 : (fUpper p).1.1 (.orig 5) = w 2)
    (h3 : (fUpper p).1.1 (.orig 7) = w 3) (h4 : (fUpper p).1.1 (.orig 2) = w 4)
    (h5 : (fUpper p).1.1 (.orig 4) = w 5) (h6 : (fUpper p).1.1 (.orig 8) = w 6) :
    (fUpper p).1.1 = Finsupp.mapDomain l14VertexEmbed
      (Finsupp.onFinset Finset.univ w (fun _ _ => Finset.mem_univ _)) := by
  ext vert
  by_cases hv : vert ∈ Set.range l14VertexEmbed
  · obtain ⟨j, rfl⟩ := hv
    rw [Finsupp.mapDomain_apply_of_injective l14VertexEmbed.injective, Finsupp.onFinset_apply]
    fin_cases j
    · change (fUpper p).1.1 (l14VertexEmbed 0) = w 0
      rw [hw0]
      exact fUpper_out_oct p (fun ⟨k, hk⟩ => by fin_cases k <;> simp [octVertexEmbed_apply] at hk)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  · rw [Finsupp.mapDomain_of_notMem_range _ vert hv]
    by_cases hvo : vert ∈ Set.range octVertexEmbed
    · obtain ⟨i, rfl⟩ := hvo; exfalso; apply hv; fin_cases i
      all_goals
        first
        | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨1, rfl⟩
        | exact ⟨3, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨4, rfl⟩
    · exact fUpper_out_oct _ hvo

lemma fUpper_eq_fLower {p : TauCeti.SolidTorus}
    (hp1 : p ∈ upperSolidTorus) (hp2 : p ∈ lowerSolidTorus) :
    fUpper ⟨p, hp1⟩ = fLower ⟨p, hp2⟩ := by
  have him : (p.2 : ℂ).im = 0 := le_antisymm hp2 hp1
  have hsq : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe p.2
  have hre2 : (p.2 : ℂ).re ^ 2 = 1 := by nlinarith
  set u := (diskToDelta2 p.1).1.1; set v := (diskToDelta2 p.1).1.2
  have hdu := (diskToDelta2 p.1).2; set w₀ := 1 - u - v
  apply Subtype.ext; apply Subtype.ext
  rcases sq_eq_one_iff.mp hre2 with hre | hre
  · have hqU : (upperToPrism ⟨p, hp1⟩).1 = (u, v, 1) := by simp [upperToPrism, hre, u, v]
    have hqL : (lowerToPrism ⟨p, hp2⟩).1 = (u, v, 1) := by
      have hw1 : twistBall p = p.1 := Subtype.ext (by simp [twistBall, hre, twistArc_one])
      change ((diskToDelta2 (twistBall p)).1.1, (diskToDelta2 (twistBall p)).1.2, (p.2 : ℂ).re) = _
      rw [hw1]; simp [hre, u, v]
    have hbnd : (u, v, 1) ∈ frontier prismSet := by
      rw [frontier_prismSet]; exact ⟨⟨hdu.1, hdu.2.1, hdu.2.2, by norm_num, by norm_num⟩,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    have hL : (l14ToPrismBdry.symm ⟨(u, v, 1), hbnd⟩).1 =
        Finsupp.onFinset Finset.univ ![0, v, 0, 0, 0, w₀, u] (fun _ _ => Finset.mem_univ _) := by
      ext i
      have hsub := congrArg Subtype.val (l14ToPrismBdry.apply_symm_apply ⟨(u, v, 1), hbnd⟩)
      change (l14ToPrismRaw (l14ToPrismBdry.symm ⟨(u, v, 1), hbnd⟩)) = (u, v, 1) at hsub
      rw [← prismToL14Weights_left_inv _ i, hsub, Finsupp.onFinset_apply]
      simp [prismToL14Weights, w₀, u, v]
    have hU (i : Fin 6) : (fUpper ⟨p, hp1⟩).1.1 (octVertexEmbed i) = ![w₀, u, v, 0, 0, 0] i := by
      change (prismToB14Prime (upperToPrism ⟨p, hp1⟩)).1.1 (octVertexEmbed i) = _
      rw [prismToB14Prime_apply_oct, hqU, prismToB14PrimeWeights_def]
      simp only [eq_true (by linarith [hdu.2.2] : u + v ≤ (1 + 1) / 2), ↓reduceIte, w₀, u, v]
      ring_nf
    rw [fLower_bdry_eq ⟨p, hp2⟩ hbnd hqL, hL]
    exact fUpper_eq_mapDomain_l14 _ _ rfl (hU 2) (hU 4) (hU 3) (hU 5) (hU 0) (hU 1)
  · have hqU : (upperToPrism ⟨p, hp1⟩).1 = (u, v, -1) := by simp [upperToPrism, hre, u, v]
    have hqL : (lowerToPrism ⟨p, hp2⟩).1 = (w₀, u, -1) := by
      have hw2 : twistBall p = ⟨omega3 * p.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_mul, norm_omega3, one_mul]; exact mem_closedBall_zero_iff.mp p.1.2)⟩ :=
        Subtype.ext (by simp [twistBall, hre, twistArc_neg_one])
      have hrot := diskToDelta2_omega3 p.1
      change ((diskToDelta2 (twistBall p)).1.1, (diskToDelta2 (twistBall p)).1.2, (p.2 : ℂ).re) = _
      rw [hw2]; simp only [hre, u, v, w₀, hrot]
    have hbnd : (w₀, u, -1) ∈ frontier prismSet := by
      rw [frontier_prismSet]
      exact ⟨⟨by linarith [hdu.2.2], hdu.1, by linarith [hdu.2.1], by norm_num, by norm_num⟩,
        Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    have hn1 : (-1 : ℝ) ≠ 1 := by norm_num
    have hL : (l14ToPrismBdry.symm ⟨(w₀, u, -1), hbnd⟩).1 =
        Finsupp.onFinset Finset.univ ![0, 0, u, w₀, v, 0, 0] (fun _ _ => Finset.mem_univ _) := by
      ext i
      have hsub : l14ToPrismRaw (l14ToPrismBdry.symm ⟨(w₀, u, -1), hbnd⟩) = (w₀, u, -1) :=
        congrArg Subtype.val (l14ToPrismBdry.apply_symm_apply ⟨(w₀, u, -1), hbnd⟩)
      rw [← prismToL14Weights_left_inv _ i, hsub, Finsupp.onFinset_apply]
      fin_cases i <;> simp [prismToL14Weights, hn1, w₀, u, v]; ring_nf
    have hU (i : Fin 6) : (fUpper ⟨p, hp1⟩).1.1 (octVertexEmbed i) = ![0, 0, 0, w₀, u, v] i := by
      change (prismToB14Prime (upperToPrism ⟨p, hp1⟩)).1.1 (octVertexEmbed i) = _
      rw [prismToB14Prime_apply_oct, hqU, prismToB14PrimeWeights_def]
      dsimp only
      split_ifs <;> fin_cases i <;> simp [w₀] <;> linarith [hdu.1, hdu.2.1]
    rw [fLower_bdry_eq ⟨p, hp2⟩ hbnd hqL, hL]
    exact fUpper_eq_mapDomain_l14 _ _ rfl (hU 2) (hU 4) (hU 3) (hU 5) (hU 0) (hU 1)

/-- **Lemma 5.2** (`\label{lem}`: "$B_{14}$ is a solid torus"): the intersection
$B_{14} = B_1 \cap B_4 = B_{14}' \cup B_{14}''$ obtained by gluing the two $3$-balls $B_{14}'$ and
$B_{14}''$ along the two disjoint grey triangles `{2, 5, 9}` and `{3, 6, 8}` with compatible
orientations is homeomorphic to the solid torus $S^1 \times D^2$ (`TauCeti.SolidTorus`). -/
noncomputable def solidTorusHomeomorphB14 : TauCeti.SolidTorus ≃ₜ B14Set := by
  let g : TauCeti.SolidTorus → B14Set :=
    fun p => if hp : 0 ≤ (p.2 : ℂ).im then fUpper ⟨p, hp⟩ else fLower ⟨p, le_of_not_ge hp⟩
  have hgU : ∀ p : upperSolidTorus, g p.1 = fUpper p := fun p => by
    dsimp only [g]
    split_ifs with hp
    · rfl
    · exact absurd p.2 hp
  have hgL : ∀ p : lowerSolidTorus, g p.1 = fLower p := fun p => by
    dsimp only [g]
    split_ifs with hp
    · exact fUpper_eq_fLower hp p.2
    · rfl
  have hcont : Continuous g := by
    rw [← continuousOn_univ, show (Set.univ : Set TauCeti.SolidTorus) =
      upperSolidTorus ∪ lowerSolidTorus from Set.ext fun p => by
        simp only [Set.mem_univ, Set.mem_union, true_iff]; exact le_total 0 (p.2 : ℂ).im]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_const (Complex.continuous_im.comp
        ((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ))).comp continuous_snd)))
      (isClosed_le (Complex.continuous_im.comp
        ((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ))).comp continuous_snd))
        continuous_const)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_subtype_val.comp (prismToB14Prime.continuous.comp
        upperToPrism.continuous)).subtype_mk _).congr fun p => (hgU p).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_subtype_val.comp (prismToB14DoublePrime.continuous.comp
        lowerToPrism.continuous)).subtype_mk _).congr fun p => (hgL p).symm
  have hfL_inj : Function.Injective fLower := fun x y h => by
    have h1 : (prismToB14DoublePrime (lowerToPrism x)).1 =
        (prismToB14DoublePrime (lowerToPrism y)).1 := by
      simpa [fLower] using congrArg Subtype.val h
    exact lowerToPrism.injective (prismToB14DoublePrime.injective (Subtype.ext h1))
  have hfU_inj : Function.Injective fUpper := fun x y h => by
    have h1 : (prismToB14Prime (upperToPrism x)).1 =
        (prismToB14Prime (upperToPrism y)).1 := by
      simpa [fUpper] using congrArg Subtype.val h
    exact upperToPrism.injective (prismToB14Prime.injective (Subtype.ext h1))
  have hbij : Function.Bijective g := by
    refine ⟨fun p q hpq => ?_, fun y => ?_⟩
    · have hcase (a : upperSolidTorus) (b : lowerSolidTorus) (hab : fUpper a = fLower b) :
          a.1 = b.1 := by
        have hint : (fUpper a).1 ∈ B14PrimeSet ∩ B14DoublePrimeSet :=
          ⟨(prismToB14Prime (upperToPrism a)).2,
           congrArg Subtype.val hab ▸ (prismToB14DoublePrime (lowerToPrism b)).2⟩
        rw [b14PrimeSet_inter_b14DoublePrimeSet] at hint
        have haL : a.1 ∈ lowerSolidTorus := by
          have hq := (upperToPrism a).2; rw [mem_prismSet_iff] at hq
          have hre : (upperToPrism a).1.2.2 = (a.1.2 : ℂ).re := rfl
          have hre2 : (a.1.2 : ℂ).re ^ 2 = 1 := by
            rcases hint with hg1 | hg2
            · have ho (k : Fin 6) (hk : octVertexEmbed k ∉ greyTriangle1) :
                  (prismToB14Prime (upperToPrism a)).1.1 (octVertexEmbed k) = 0 := by
                by_contra hne; exact hk (hg1 (Finsupp.mem_support_iff.mpr hne))
              have h3 := ho 3 (by decide); have h4 := ho 4 (by decide); have h5 := ho 5 (by decide)
              rw [prismToB14Prime_apply_oct, prismToB14PrimeWeights_def] at h3 h4 h5
              dsimp only at h3 h4 h5
              have hr : (a.1.2 : ℂ).re = 1 := by
                split_ifs at h3 h4 h5 with c1 c2 <;> simp at h3 h4 h5 <;>
                  linarith [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2, hre]
              rw [hr]; norm_num
            · have ho (k : Fin 6) (hk : octVertexEmbed k ∉ greyTriangle2) :
                  (prismToB14Prime (upperToPrism a)).1.1 (octVertexEmbed k) = 0 := by
                by_contra hne; exact hk (hg2 (Finsupp.mem_support_iff.mpr hne))
              have h0 := ho 0 (by decide); have h1 := ho 1 (by decide); have h2 := ho 2 (by decide)
              rw [prismToB14Prime_apply_oct, prismToB14PrimeWeights_def] at h0 h1 h2
              dsimp only at h0 h1 h2
              have hr : (a.1.2 : ℂ).re = -1 := by
                split_ifs at h0 h1 h2 with c1 c2 <;> simp at h0 h1 h2 <;>
                  linarith [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hre]
              rw [hr]; norm_num
          have hsq : (a.1.2 : ℂ).re ^ 2 + (a.1.2 : ℂ).im ^ 2 = 1 := by
            simpa [Complex.normSq_apply, sq] using Circle.normSq_coe a.1.2
          have hi : (a.1.2 : ℂ).im = 0 := by nlinarith
          simp [lowerSolidTorus, hi]
        exact congrArg Subtype.val (hfL_inj ((fUpper_eq_fLower a.2 haL).symm.trans hab))
      by_cases hp : 0 ≤ (p.2 : ℂ).im <;> by_cases hq : 0 ≤ (q.2 : ℂ).im
      · rw [hgU ⟨p, hp⟩, hgU ⟨q, hq⟩] at hpq; exact congrArg Subtype.val (hfU_inj hpq)
      · rw [hgU ⟨p, hp⟩, hgL ⟨q, le_of_not_ge hq⟩] at hpq
        exact hcase ⟨p, hp⟩ ⟨q, le_of_not_ge hq⟩ hpq
      · rw [hgL ⟨p, le_of_not_ge hp⟩, hgU ⟨q, hq⟩] at hpq
        exact (hcase ⟨q, hq⟩ ⟨p, le_of_not_ge hp⟩ hpq.symm).symm
      · rw [hgL ⟨p, le_of_not_ge hp⟩, hgL ⟨q, le_of_not_ge hq⟩] at hpq
        exact congrArg Subtype.val (hfL_inj hpq)
    · obtain ⟨y0, hy⟩ := y
      rw [b14Set_eq_union] at hy
      rcases hy with hy1 | hy2
      · let p := upperToPrism.symm (prismToB14Prime.symm ⟨y0, hy1⟩)
        refine ⟨p.1, ?_⟩; rw [hgU p]; apply Subtype.ext
        dsimp only [fUpper, p]; rw [upperToPrism.apply_symm_apply, prismToB14Prime.apply_symm_apply]
      · let p := lowerToPrism.symm (prismToB14DoublePrime.symm ⟨y0, hy2⟩)
        refine ⟨p.1, ?_⟩; rw [hgL p]; apply Subtype.ext
        dsimp only [fLower, p]
        rw [lowerToPrism.apply_symm_apply, prismToB14DoublePrime.apply_symm_apply]
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij) hcont

/-- Existence form of Lemma 5.2: $B_{14}$ is homeomorphic to `TauCeti.SolidTorus`. -/
theorem nonempty_solidTorusHomeomorphB14 : Nonempty (TauCeti.SolidTorus ≃ₜ B14Set) :=
  ⟨solidTorusHomeomorphB14⟩

lemma solidTorusHomeomorphB14_apply_upper (p : upperSolidTorus) :
    (solidTorusHomeomorphB14 p.1).1 = (fUpper p).1 := by
  change (if hp : 0 ≤ (p.1.2 : ℂ).im then fUpper ⟨p.1, hp⟩
    else fLower ⟨p.1, le_of_not_ge hp⟩).1 = _
  split_ifs with hp
  · rfl
  · exact absurd p.2 hp

lemma solidTorusHomeomorphB14_apply_lower (p : lowerSolidTorus) :
    (solidTorusHomeomorphB14 p.1).1 = (fLower p).1 := by
  change (if hp : 0 ≤ (p.1.2 : ℂ).im then fUpper ⟨p.1, hp⟩
    else fLower ⟨p.1, le_of_not_ge hp⟩).1 = _
  split_ifs with hp
  · exact congrArg Subtype.val (fUpper_eq_fLower hp p.2)
  · rfl

lemma fUpper_val (p : upperSolidTorus) :
    (fUpper p).1 = (prismToB14Prime (upperToPrism p)).1 := rfl

lemma fLower_val (p : lowerSolidTorus) :
    (fLower p).1 = (prismToB14DoublePrime (lowerToPrism p)).1 := rfl

lemma upperToPrism_val (p : upperSolidTorus) :
    (upperToPrism p).1 =
      ((diskToDelta2 p.1.1).1.1, (diskToDelta2 p.1.1).1.2, (p.1.2 : ℂ).re) := rfl

lemma lowerToPrism_val (p : lowerSolidTorus) :
    (lowerToPrism p).1 =
      ((diskToDelta2 (twistBall p.1)).1.1, (diskToDelta2 (twistBall p.1)).1.2,
        (p.1.2 : ℂ).re) := rfl

end Papers.arxiv_2205_00595.SolidTorus
