module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A. V., "On the distance
   spectrum and distance-based topological indices of central vertex-edge join of three graphs",
   arXiv:2210.01497v1, https://arxiv.org/abs/2210.01497v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2210_01497.CentralJoin

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Distance-Based Topological Indices of Central Vertex-Edge Joins (`arXiv:2210.01497v1`)

This module formalizes the distance- and eccentricity-based topological indices introduced in
Section 1 (Equations (1)–(8)) and evaluated on `Papers.arxiv_2210_01497.centralVertexEdgeJoin` in
Section 3 (Equations (10)–(11) and Theorems 3.1–3.5) of Haritha T and Chithra A. V., *On the
distance spectrum and distance-based topological indices of central vertex-edge join of three
graphs* (`arXiv:2210.01497v1`).

We define all nine distance/eccentricity indices on finite simple graphs with isomorphism
invariance and positivity/radicand guards on nontrivial connected graphs, characterize vertex
eccentricities in every block of `centralVertexEdgeJoin G₁ G₂ G₃`, introduce
`Papers.arxiv_2210_01497.IsTriangleCovered` as the exact condition for universal eccentricity `3`,
prove the transmissions and Wiener index formula of Theorem 3.1, prove all eight index formulas of
Theorems 3.2–3.5 for both `G₁.CliqueFree 3` and `IsTriangleCovered G₁`, and formalize a
counterexample on `Papers.arxiv_2210_01497.triangleLeafGraph` (the `4`-vertex paw graph) refuting
unamended Equation (11) and all eight "otherwise" formulas under mere non-triangle-freeness.

## Main declarations

- **Eccentricity guards & topological indices (Equations (1)–(8))**:
  `Papers.arxiv_2210_01497.Iso.toNat_eccent_eq`,
  `Papers.arxiv_2210_01497.Connected.one_le_toNat_eccent`,
  `Papers.arxiv_2210_01497.Connected.toNat_eccent_pos`,
  `Papers.arxiv_2210_01497.Connected.add_toNat_eccent_sub_two_nonneg`,
  `Papers.arxiv_2210_01497.eccentricConnectivityIndex`,
  `Papers.arxiv_2210_01497.connectiveEccentricityIndex`,
  `Papers.arxiv_2210_01497.totalEccentricityIndex`,
  `Papers.arxiv_2210_01497.averageEccentricity`,
  `Papers.arxiv_2210_01497.firstEccentricZagrebIndex`,
  `Papers.arxiv_2210_01497.secondEccentricZagrebIndex`,
  `Papers.arxiv_2210_01497.eccentricGeometricArithmeticIndex`,
  `Papers.arxiv_2210_01497.eccentricAtomBondConnectivityIndex`,
  `Papers.arxiv_2210_01497.wienerIndex`,
  `Papers.arxiv_2210_01497.wienerIndex_eq_half_sum_transmission`, and `Iso.*_eq` invariance lemmas.
- **Triangle-covered graphs**: `Papers.arxiv_2210_01497.IsTriangleCovered`,
  `Papers.arxiv_2210_01497.isTriangleCovered_iff`,
  `Papers.arxiv_2210_01497.Iso.isTriangleCovered_iff`,
  `Papers.arxiv_2210_01497.isTriangleCovered_top`,
  `Papers.arxiv_2210_01497.IsTriangleCovered.forall_incidenceSet_nonempty`,
  `Papers.arxiv_2210_01497.IsTriangleCovered.not_cliqueFree_three`.
- **Exact eccentricities in `centralVertexEdgeJoin` (Equations (10)–(11))**:
  `Papers.arxiv_2210_01497.toNat_eccent_centralVertexEdgeJoin_inl_inl`,
  `Papers.arxiv_2210_01497.toNat_eccent_centralVertexEdgeJoin_inl_inr`,
  `Papers.arxiv_2210_01497.toNat_eccent_centralVertexEdgeJoin_inr_inl`,
  `Papers.arxiv_2210_01497.toNat_eccent_centralVertexEdgeJoin_inr_inr`,
  `Papers.arxiv_2210_01497.toNat_eccent_centralVertexEdgeJoin_of_cliqueFree`,
  `Papers.arxiv_2210_01497.forall_toNat_eccent_centralVertexEdgeJoin_eq_three_iff`,
  `Papers.arxiv_2210_01497.toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered`.
- **Vertex transmissions and Wiener index (Theorem 3.1)**:
  `Papers.arxiv_2210_01497.transmission_centralVertexEdgeJoin_inl_inl`,
  `Papers.arxiv_2210_01497.transmission_centralVertexEdgeJoin_inl_inr`,
  `Papers.arxiv_2210_01497.transmission_centralVertexEdgeJoin_inr_inl`,
  `Papers.arxiv_2210_01497.transmission_centralVertexEdgeJoin_inr_inr`,
  `Papers.arxiv_2210_01497.wienerIndex_centralVertexEdgeJoin_of_cliqueFree`.
- **Topological indices of `centralVertexEdgeJoin` (Theorems 3.2–3.5)**:
  `*_centralVertexEdgeJoin_of_cliqueFree` and `*_centralVertexEdgeJoin_of_isTriangleCovered` for all
  eight eccentricity-based indices (`eccentricConnectivityIndex`, `connectiveEccentricityIndex`,
  `totalEccentricityIndex`, `averageEccentricity`, `firstEccentricZagrebIndex`,
  `secondEccentricZagrebIndex`, `eccentricGeometricArithmeticIndex`,
  `eccentricAtomBondConnectivityIndex`).
- **Counterexample to unamended Equation (11) and Theorems 3.2–3.5 ("otherwise")**:
  `Papers.arxiv_2210_01497.triangleLeafGraph`,
  `Papers.arxiv_2210_01497.connected_triangleLeafGraph`,
  `Papers.arxiv_2210_01497.not_cliqueFree_three_triangleLeafGraph`,
  `Papers.arxiv_2210_01497.not_isTriangleCovered_triangleLeafGraph`,
  `Papers.arxiv_2210_01497.triangleLeafGraph_centralVertexEdgeJoin_erratum_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.01497v1`, 2022-10-04):
- Section 1, Equations (1)–(8) (lines 150–190): `eccentricConnectivityIndex` through `wienerIndex`
  and `wienerIndex_eq_half_sum_transmission`.
- Section 3, Equations (10)–(11) (lines 292–304):
  `toNat_eccent_centralVertexEdgeJoin_of_cliqueFree`,
  `forall_toNat_eccent_centralVertexEdgeJoin_eq_three_iff`,
  `toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered`.
- Section 3, Theorem 3.1 (lines 306–333): `transmission_centralVertexEdgeJoin_*` and
  `wienerIndex_centralVertexEdgeJoin_of_cliqueFree`.
- Section 3, Theorems 3.2–3.5 (lines 334–457): all 16 `*_centralVertexEdgeJoin_of_cliqueFree` and
  `*_centralVertexEdgeJoin_of_isTriangleCovered` theorems.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2210_01497

open SimpleGraph

/-! ## 1. Eccentricity Guards and Topological Indices (Equations (1)–(8)) -/

section MetricGuards

variable {V W : Type*}

private lemma eccent_ne_top_of_connected [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (u : V) : G.eccent u ≠ ⊤ := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  exact hv ▸ edist_ne_top_iff_reachable.mpr (hG u v)

private lemma dist_le_toNat_eccent_of_connected [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) : G.dist u v ≤ (G.eccent u).toNat :=
  ENat.toNat_le_toNat G.edist_le_eccent (eccent_ne_top_of_connected hG u)

private lemma toNat_eccent_eq_of_bounds [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {u : V} {k : ℕ} (hle : ∀ v, G.dist u v ≤ k) (hex : ∃ v, G.dist u v = k) :
    (G.eccent u).toNat = k := by
  obtain ⟨v₁, hv₁⟩ := G.exists_edist_eq_eccent_of_finite u
  have hv₁' : G.dist u v₁ = (G.eccent u).toNat := Nat.cast_injective <| by
    rw [(hG u v₁).coe_dist_eq_edist, hv₁, ENat.natCast_toNat (eccent_ne_top_of_connected hG u)]
  obtain ⟨v₂, hv₂⟩ := hex
  exact le_antisymm (hv₁' ▸ hle v₁) (hv₂ ▸ dist_le_toNat_eccent_of_connected hG u v₂)

/-- Graph isomorphisms preserve `ℕ`-valued vertex eccentricities. -/
theorem Iso.toNat_eccent_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    (H.eccent (e u)).toNat = (G.eccent u).toNat := by
  refine congrArg ENat.toNat ?_
  rw [eccent, eccent, ← e.surjective.iSup_comp (H.edist (e u))]
  exact iSup_congr fun v ↦ e.edist_eq u v

/-- In a finite connected simple graph on a nontrivial vertex type, every vertex has `ℕ`-valued
eccentricity at least `1`. -/
theorem Connected.one_le_toNat_eccent [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) : 1 ≤ (G.eccent u).toNat := by
  obtain ⟨v, hne⟩ := exists_ne u
  exact (hG.pos_dist_of_ne hne.symm).trans_le (dist_le_toNat_eccent_of_connected hG u v)

/-- In a finite connected simple graph on a nontrivial vertex type, every vertex has strictly
positive real-cast `ℕ`-eccentricity. -/
theorem Connected.toNat_eccent_pos [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) : 0 < ((G.eccent u).toNat : ℝ) :=
  Nat.cast_pos.mpr (Connected.one_le_toNat_eccent hG u)

/-- In a finite connected simple graph on a nontrivial vertex type, `ec(u) + ec(v) - 2 ≥ 0` for all
vertices `u, v`, guarding the square-root radicand in `eccentricAtomBondConnectivityIndex`. -/
theorem Connected.add_toNat_eccent_sub_two_nonneg [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) :
    0 ≤ ((G.eccent u).toNat : ℝ) + ((G.eccent v).toNat : ℝ) - 2 := by
  have hu : (1 : ℝ) ≤ ((G.eccent u).toNat : ℝ) :=
    Nat.one_le_cast.mpr (Connected.one_le_toNat_eccent hG u)
  have hv : (1 : ℝ) ≤ ((G.eccent v).toNat : ℝ) :=
    Nat.one_le_cast.mpr (Connected.one_le_toNat_eccent hG v)
  linarith

end MetricGuards

section TopologicalIndexDefs

variable {V W : Type*} [Fintype V]

/-- The *eccentric connectivity index* `ξ^c(G) = ∑ v, deg_G(v) * ec_G(v)` of a finite graph. -/
noncomputable def eccentricConnectivityIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ v : V, (G.degree v : ℝ) * ((G.eccent v).toNat : ℝ)

theorem eccentricConnectivityIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    eccentricConnectivityIndex G = ∑ v : V, (G.degree v : ℝ) * ((G.eccent v).toNat : ℝ) := rfl

/-- The *connective eccentricity index* `ξ^{ce}(G) = ∑ v, deg_G(v) / ec_G(v)` of a finite graph. -/
noncomputable def connectiveEccentricityIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ v : V, (G.degree v : ℝ) / ((G.eccent v).toNat : ℝ)

theorem connectiveEccentricityIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    connectiveEccentricityIndex G = ∑ v : V, (G.degree v : ℝ) / ((G.eccent v).toNat : ℝ) := rfl

/-- The *total eccentricity index* `τ(G) = ∑ v, ec_G(v)` of a finite graph. -/
noncomputable def totalEccentricityIndex (G : SimpleGraph V) : ℝ :=
  ∑ v : V, ((G.eccent v).toNat : ℝ)

theorem totalEccentricityIndex_def (G : SimpleGraph V) :
    totalEccentricityIndex G = ∑ v : V, ((G.eccent v).toNat : ℝ) := rfl

/-- The *average eccentricity* `aveg(G) = τ(G) / |V(G)|` of a finite graph. -/
noncomputable def averageEccentricity (G : SimpleGraph V) : ℝ :=
  totalEccentricityIndex G / (Fintype.card V : ℝ)

theorem averageEccentricity_def (G : SimpleGraph V) :
    averageEccentricity G = totalEccentricityIndex G / (Fintype.card V : ℝ) := rfl

/-- The *first eccentric Zagreb index* `M₁(G) = ∑ v, ec_G(v)^2` of a finite graph. -/
noncomputable def firstEccentricZagrebIndex (G : SimpleGraph V) : ℝ :=
  ∑ v : V, ((G.eccent v).toNat : ℝ) ^ 2

theorem firstEccentricZagrebIndex_def (G : SimpleGraph V) :
    firstEccentricZagrebIndex G = ∑ v : V, ((G.eccent v).toNat : ℝ) ^ 2 := rfl

/-- The *second eccentric Zagreb index* `M₂(G) = ∑_{uv ∈ E(G)} ec_G(u) * ec_G(v)`. -/
noncomputable def secondEccentricZagrebIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ ((G.eccent u).toNat : ℝ) * ((G.eccent v).toNat : ℝ),
      fun _ _ ↦ mul_comm _ _⟩ e

theorem secondEccentricZagrebIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    secondEccentricZagrebIndex G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.eccent u).toNat : ℝ) * ((G.eccent v).toNat : ℝ),
          fun _ _ ↦ mul_comm _ _⟩ e := rfl

/-- The *eccentric geometric-arithmetic index*
`GA₄(G) = ∑_{uv ∈ E(G)} 2 √(ec_G(u) ec_G(v)) / (ec_G(u) + ec_G(v))`. -/
noncomputable def eccentricGeometricArithmeticIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦
        (2 * Real.sqrt (((G.eccent u).toNat : ℝ) * ((G.eccent v).toNat : ℝ))) /
          (((G.eccent u).toNat : ℝ) + ((G.eccent v).toNat : ℝ)),
      fun u v ↦ by dsimp only; rw [mul_comm ((G.eccent u).toNat : ℝ), add_comm]⟩ e

theorem eccentricGeometricArithmeticIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    eccentricGeometricArithmeticIndex G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦
            (2 * Real.sqrt (((G.eccent u).toNat : ℝ) * ((G.eccent v).toNat : ℝ))) /
              (((G.eccent u).toNat : ℝ) + ((G.eccent v).toNat : ℝ)),
          fun u v ↦ by dsimp only; rw [mul_comm ((G.eccent u).toNat : ℝ), add_comm]⟩ e := rfl

/-- The *eccentric atom-bond connectivity index*
`ABC₅(G) = ∑_{uv ∈ E(G)} √((ec_G(u) + ec_G(v) - 2) / (ec_G(u) ec_G(v)))`. -/
noncomputable def eccentricAtomBondConnectivityIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦
        Real.sqrt ((((G.eccent u).toNat : ℝ) + ((G.eccent v).toNat : ℝ) - 2) /
          (((G.eccent u).toNat : ℝ) * ((G.eccent v).toNat : ℝ))),
      fun u v ↦ by dsimp only; rw [add_comm ((G.eccent u).toNat : ℝ), mul_comm]⟩ e

theorem eccentricAtomBondConnectivityIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    eccentricAtomBondConnectivityIndex G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦
            Real.sqrt ((((G.eccent u).toNat : ℝ) + ((G.eccent v).toNat : ℝ) - 2) /
              (((G.eccent u).toNat : ℝ) * ((G.eccent v).toNat : ℝ))),
          fun u v ↦ by dsimp only; rw [add_comm ((G.eccent u).toNat : ℝ), mul_comm]⟩ e := rfl

/-- The *Wiener index* `W(G) = (∑ u, ∑ v, d_G(u, v)) / 2` of a finite simple graph `G`. -/
noncomputable def wienerIndex (G : SimpleGraph V) : ℝ :=
  (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) / 2

theorem wienerIndex_def (G : SimpleGraph V) :
    wienerIndex G = (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) / 2 := rfl

/-- The Wiener index equals one half of the sum of all vertex transmissions. -/
theorem wienerIndex_eq_half_sum_transmission (G : SimpleGraph V) :
    wienerIndex G = (∑ u : V, (G.transmission u : ℝ)) / 2 := by
  simp [wienerIndex_def, transmission_def]

private lemma iso_sum_edgeFinset_eccent [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (w : ℕ → ℕ → ℝ)
    (hw : ∀ x y, w x y = w y x) :
    ∑ a ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (G.eccent u).toNat (G.eccent v).toNat, fun _ _ ↦ hw _ _⟩ a =
      ∑ b ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (H.eccent u).toNat (H.eccent v).toNat, fun _ _ ↦ hw _ _⟩ b := by
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by induction a using Sym2.ind with | _ u v => simp [Iso.toNat_eccent_eq e])

/-- Graph isomorphisms preserve `eccentricConnectivityIndex`. -/
theorem Iso.eccentricConnectivityIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    eccentricConnectivityIndex G = eccentricConnectivityIndex H :=
  Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [e.degree_eq v, Iso.toNat_eccent_eq e v]

/-- Graph isomorphisms preserve `connectiveEccentricityIndex`. -/
theorem Iso.connectiveEccentricityIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    connectiveEccentricityIndex G = connectiveEccentricityIndex H :=
  Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [e.degree_eq v, Iso.toNat_eccent_eq e v]

/-- Graph isomorphisms preserve `totalEccentricityIndex`. -/
theorem Iso.totalEccentricityIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : totalEccentricityIndex G = totalEccentricityIndex H :=
  Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [Iso.toNat_eccent_eq e v]

/-- Graph isomorphisms preserve `averageEccentricity`. -/
theorem Iso.averageEccentricity_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : averageEccentricity G = averageEccentricity H := by
  rw [averageEccentricity_def, averageEccentricity_def, Iso.totalEccentricityIndex_eq e,
    Fintype.card_congr e.toEquiv]

/-- Graph isomorphisms preserve `firstEccentricZagrebIndex`. -/
theorem Iso.firstEccentricZagrebIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : firstEccentricZagrebIndex G = firstEccentricZagrebIndex H :=
  Fintype.sum_equiv e.toEquiv _ _ fun v ↦ by simp [Iso.toNat_eccent_eq e v]

/-- Graph isomorphisms preserve `secondEccentricZagrebIndex`. -/
theorem Iso.secondEccentricZagrebIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    secondEccentricZagrebIndex G = secondEccentricZagrebIndex H :=
  iso_sum_edgeFinset_eccent e (fun x y ↦ (x : ℝ) * (y : ℝ)) fun _ _ ↦ mul_comm _ _

/-- Graph isomorphisms preserve `eccentricGeometricArithmeticIndex`. -/
theorem Iso.eccentricGeometricArithmeticIndex_eq [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    eccentricGeometricArithmeticIndex G = eccentricGeometricArithmeticIndex H :=
  iso_sum_edgeFinset_eccent e
    (fun x y ↦ (2 * Real.sqrt ((x : ℝ) * (y : ℝ))) / ((x : ℝ) + (y : ℝ)))
    fun x y ↦ by rw [mul_comm (x : ℝ), add_comm]

/-- Graph isomorphisms preserve `eccentricAtomBondConnectivityIndex`. -/
theorem Iso.eccentricAtomBondConnectivityIndex_eq [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    eccentricAtomBondConnectivityIndex G = eccentricAtomBondConnectivityIndex H :=
  iso_sum_edgeFinset_eccent e
    (fun x y ↦ Real.sqrt (((x : ℝ) + (y : ℝ) - 2) / ((x : ℝ) * (y : ℝ))))
    fun x y ↦ by rw [add_comm (x : ℝ), mul_comm]

/-- Graph isomorphisms preserve `wienerIndex`. -/
theorem Iso.wienerIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    wienerIndex G = wienerIndex H := by
  rw [wienerIndex_eq_half_sum_transmission, wienerIndex_eq_half_sum_transmission]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦ by simp [e.transmission_eq u]

end TopologicalIndexDefs

/-! ## 2. Triangle-Covered Simple Graphs -/

section TriangleCovered

variable {V W : Type*}

/-- A simple graph `G` is *triangle-covered* if every vertex `u` belongs to a triangle of `G` and
every edge `e` belongs to a triangle of `G`. -/
def IsTriangleCovered (G : SimpleGraph V) : Prop :=
  (∀ u : V, ∃ a b : V, G.Adj u a ∧ G.Adj u b ∧ G.Adj a b) ∧
    (∀ e : G.edgeSet, ∃ u : V, ∀ a ∈ (e : Sym2 V), G.Adj u a)

theorem isTriangleCovered_def (G : SimpleGraph V) :
    IsTriangleCovered G ↔
      (∀ u : V, ∃ a b : V, G.Adj u a ∧ G.Adj u b ∧ G.Adj a b) ∧
        (∀ e : G.edgeSet, ∃ u : V, ∀ a ∈ (e : Sym2 V), G.Adj u a) := Iff.rfl

@[simp, grind =]
theorem isTriangleCovered_iff (G : SimpleGraph V) :
    IsTriangleCovered G ↔
      (∀ u : V, ∃ a b : V, G.Adj u a ∧ G.Adj u b ∧ G.Adj a b) ∧
        (∀ e : G.edgeSet, ∃ u : V, ∀ a ∈ (e : Sym2 V), G.Adj u a) := Iff.rfl

private lemma exists_edge_forall_adj_iff (G : SimpleGraph V) (u : V) :
    (∃ e : G.edgeSet, ∀ a ∈ (e : Sym2 V), G.Adj u a) ↔
      ∃ a b : V, G.Adj u a ∧ G.Adj u b ∧ G.Adj a b :=
  ⟨fun ⟨⟨e, hab⟩, h⟩ ↦ by
      induction e using Sym2.ind with
      | _ a b => exact ⟨a, b, h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b), hab⟩,
    fun ⟨a, b, hua, hub, hab⟩ ↦ ⟨⟨s(a, b), hab⟩, fun x hx ↦ by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩⟩

private lemma iso_isTriangleCovered {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (hG : IsTriangleCovered G) : IsTriangleCovered H := by
  refine ⟨fun w ↦ ?_, fun ⟨e, hxy⟩ ↦ ?_⟩
  · obtain ⟨a, b, h1, h2, h3⟩ := hG.1 (f.symm w)
    exact ⟨f a, f b, by simpa using f.map_adj_iff.mpr h1, by simpa using f.map_adj_iff.mpr h2,
      f.map_adj_iff.mpr h3⟩
  · induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨u, hu⟩ := hG.2 ⟨s(f.symm x, f.symm y), f.symm.map_adj_iff.mpr hxy⟩
      refine ⟨f u, fun b hb ↦ ?_⟩
      rcases Sym2.mem_iff.mp hb with rfl | rfl
      · simpa using f.map_adj_iff.mpr (hu (f.symm b) (Sym2.mem_mk_left _ _))
      · simpa using f.map_adj_iff.mpr (hu (f.symm b) (Sym2.mem_mk_right _ _))

/-- Graph isomorphisms preserve `IsTriangleCovered`. -/
theorem Iso.isTriangleCovered_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsTriangleCovered G ↔ IsTriangleCovered H :=
  ⟨iso_isTriangleCovered f, iso_isTriangleCovered f.symm⟩

/-- Every vertex in a triangle-covered graph has a nonempty incidence set. -/
theorem IsTriangleCovered.forall_incidenceSet_nonempty {G : SimpleGraph V}
    (hG : IsTriangleCovered G) : ∀ u : V, (G.incidenceSet u).Nonempty := fun u ↦ by
  obtain ⟨a, _, hua, _, _⟩ := hG.1 u
  exact ⟨s(u, a), G.mk'_mem_incidenceSet_left_iff.mpr hua⟩

/-- A nonempty triangle-covered graph is not triangle-free. -/
theorem IsTriangleCovered.not_cliqueFree_three [Nonempty V] {G : SimpleGraph V}
    (hG : IsTriangleCovered G) : ¬G.CliqueFree 3 := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨e, he⟩ := (exists_edge_forall_adj_iff G u₀).mpr (hG.1 u₀)
  exact fun hcf ↦ (cliqueFree_three_iff_forall_not_triangle_edge G).mp hcf u₀ e he

/-- The complete graph `⊤` on a finite vertex type with `3 ≤ Fintype.card V` is triangle-covered. -/
theorem isTriangleCovered_top [Fintype V] (hV : 3 ≤ Fintype.card V) :
    IsTriangleCovered (⊤ : SimpleGraph V) := by
  classical
  refine ⟨fun u ↦ ?_, fun ⟨e, hab⟩ ↦ ?_⟩
  · have hcard : 1 < (Finset.univ.erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    exact ⟨a, b, (Finset.mem_erase.mp ha).1.symm, (Finset.mem_erase.mp hb).1.symm, hab⟩
  · induction e using Sym2.ind with
    | _ a b =>
      have hab' : (⊤ : SimpleGraph V).Adj a b := (⊤ : SimpleGraph V).mem_edgeSet.mp hab
      have hcard : 0 < ((Finset.univ.erase a).erase b).card := by
        have hb_mem : b ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨hab'.ne.symm, Finset.mem_univ b⟩
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ]
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard
      refine ⟨u, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      · exact (Finset.mem_erase.mp hu).1

end TriangleCovered

/-! ## 3. Exact Vertex Eccentricities in `centralVertexEdgeJoin` (Equations (10) and (11)) -/

section Eccentricities

private lemma dist_centralVertexEdgeJoin_le_three {V₁ V₂ V₃ : Type*} [Nonempty V₁] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty)
    (x y : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) :
    (centralVertexEdgeJoin G₁ G₂ G₃).dist x y ≤ 3 := by
  classical
  rcases x with (u | e) | (v | w) <;> rcases y with (u' | e') | (v' | w')
  · rw [dist_centralVertexEdgeJoin_inl_inl_inl_inl]; split_ifs <;> omega
  · rw [dist_centralVertexEdgeJoin_inl_inl_inl_inr]; split_ifs <;> omega
  · rw [dist_centralVertexEdgeJoin_inl_inl_inr_inl]; omega
  · rw [dist_centralVertexEdgeJoin_inl_inl_inr_inr G₁ G₂ G₃ h₁]; omega
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inl_inr]; split_ifs <;> omega
  · rw [dist_centralVertexEdgeJoin_inl_inr_inl_inr]; split_ifs <;> omega
  · rw [dist_centralVertexEdgeJoin_inl_inr_inr_inl]; omega
  · rw [dist_centralVertexEdgeJoin_inl_inr_inr_inr]; omega
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inr_inl]; omega
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inr_inr_inl]; omega
  · rw [dist_centralVertexEdgeJoin_inr_inl_inr_inl]; split_ifs <;> omega
  · rw [dist_centralVertexEdgeJoin_inr_inl_inr_inr G₁ G₂ G₃ h₁]
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inr_inr G₁ G₂ G₃ h₁]; omega
  · rw [dist_comm, dist_centralVertexEdgeJoin_inl_inr_inr_inr]; omega
  · rw [dist_comm, dist_centralVertexEdgeJoin_inr_inl_inr_inr G₁ G₂ G₃ h₁]
  · rw [dist_centralVertexEdgeJoin_inr_inr_inr_inr G₁ G₂ G₃ h₁]; split_ifs <;> omega

variable {V₁ V₂ V₃ : Type*} [Finite V₁] [Finite V₂] [Finite V₃]
  [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]

/-- Exact eccentricity of an original `V₁`-vertex `.inl (.inl u)` in
`centralVertexEdgeJoin G₁ G₂ G₃`: `3` if `u` is adjacent in `G₁` to both endpoints of some edge of
`G₁`, and `2` otherwise. -/
theorem toNat_eccent_centralVertexEdgeJoin_inl_inl
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (u : V₁)
    [Decidable (∃ e : G₁.edgeSet, ∀ a ∈ (e : Sym2 V₁), G₁.Adj u a)] :
    ((centralVertexEdgeJoin G₁ G₂ G₃).eccent (.inl (.inl u))).toNat =
      if ∃ e : G₁.edgeSet, ∀ a ∈ (e : Sym2 V₁), G₁.Adj u a then 3 else 2 := by
  have hconn := connected_centralVertexEdgeJoin (G₂ := G₂) (G₃ := G₃) h₁
  split_ifs with htri
  · obtain ⟨e₀, he₀⟩ := htri
    exact toNat_eccent_eq_of_bounds hconn (dist_centralVertexEdgeJoin_le_three h₁ _)
      ⟨.inl (.inr e₀), dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_forall_adj G₁ G₂ G₃ he₀⟩
  · obtain ⟨w₀⟩ := ‹Nonempty V₃›
    refine toNat_eccent_eq_of_bounds hconn (fun y ↦ ?_)
      ⟨.inr (.inr w₀), dist_centralVertexEdgeJoin_inl_inl_inr_inr G₁ G₂ G₃ h₁ u w₀⟩
    classical
    rcases y with (u' | e') | (v | w)
    · rw [dist_centralVertexEdgeJoin_inl_inl_inl_inl]; split_ifs <;> omega
    · have hnot : ¬∀ a ∈ (e' : Sym2 V₁), G₁.Adj u a := fun h ↦ htri ⟨e', h⟩
      rw [dist_centralVertexEdgeJoin_inl_inl_inl_inr]; simp only [hnot, ite_false]; split_ifs <;>
        omega
    · rw [dist_centralVertexEdgeJoin_inl_inl_inr_inl]; omega
    · rw [dist_centralVertexEdgeJoin_inl_inl_inr_inr G₁ G₂ G₃ h₁]

/-- Exact eccentricity of an edge-subdivision vertex `.inl (.inr e)` in
`centralVertexEdgeJoin G₁ G₂ G₃`: `3` if some vertex `u` of `G₁` is adjacent to both endpoints of
`e`, and `2` otherwise. -/
theorem toNat_eccent_centralVertexEdgeJoin_inl_inr
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (e : G₁.edgeSet)
    [Decidable (∃ u : V₁, ∀ a ∈ (e : Sym2 V₁), G₁.Adj u a)] :
    ((centralVertexEdgeJoin G₁ G₂ G₃).eccent (.inl (.inr e))).toNat =
      if ∃ u : V₁, ∀ a ∈ (e : Sym2 V₁), G₁.Adj u a then 3 else 2 := by
  have hconn := connected_centralVertexEdgeJoin (G₂ := G₂) (G₃ := G₃) h₁
  split_ifs with htri
  · obtain ⟨u₀, hu₀⟩ := htri
    refine toNat_eccent_eq_of_bounds hconn (dist_centralVertexEdgeJoin_le_three h₁ _)
      ⟨.inl (.inl u₀), ?_⟩
    rw [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_forall_adj G₁ G₂ G₃ hu₀]
  · obtain ⟨v₀⟩ := ‹Nonempty V₂›
    refine toNat_eccent_eq_of_bounds hconn (fun y ↦ ?_)
      ⟨.inr (.inl v₀), dist_centralVertexEdgeJoin_inl_inr_inr_inl G₁ G₂ G₃ e v₀⟩
    classical
    rcases y with (u' | e') | (v | w)
    · have hnot : ¬∀ a ∈ (e : Sym2 V₁), G₁.Adj u' a := fun h ↦ htri ⟨u', h⟩
      rw [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inl_inr]
      simp only [hnot, ite_false]; split_ifs <;> omega
    · rw [dist_centralVertexEdgeJoin_inl_inr_inl_inr]; split_ifs <;> omega
    · rw [dist_centralVertexEdgeJoin_inl_inr_inr_inl]
    · rw [dist_centralVertexEdgeJoin_inl_inr_inr_inr]; omega

/-- Every `G₂`-vertex `.inr (.inl v)` in `centralVertexEdgeJoin G₁ G₂ G₃` has eccentricity `3`. -/
theorem toNat_eccent_centralVertexEdgeJoin_inr_inl
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (v : V₂) :
    ((centralVertexEdgeJoin G₁ G₂ G₃).eccent (.inr (.inl v))).toNat = 3 := by
  obtain ⟨w₀⟩ := ‹Nonempty V₃›
  exact toNat_eccent_eq_of_bounds (connected_centralVertexEdgeJoin h₁)
    (dist_centralVertexEdgeJoin_le_three h₁ _)
    ⟨.inr (.inr w₀), dist_centralVertexEdgeJoin_inr_inl_inr_inr G₁ G₂ G₃ h₁ v w₀⟩

/-- Every `G₃`-vertex `.inr (.inr w)` in `centralVertexEdgeJoin G₁ G₂ G₃` has eccentricity `3`. -/
theorem toNat_eccent_centralVertexEdgeJoin_inr_inr
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (w : V₃) :
    ((centralVertexEdgeJoin G₁ G₂ G₃).eccent (.inr (.inr w))).toNat = 3 := by
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  refine toNat_eccent_eq_of_bounds (connected_centralVertexEdgeJoin h₁)
    (dist_centralVertexEdgeJoin_le_three h₁ _) ⟨.inr (.inl v₀), ?_⟩
  rw [dist_comm, dist_centralVertexEdgeJoin_inr_inl_inr_inr G₁ G₂ G₃ h₁ v₀ w]

/-- When `G₁` is triangle-free, every vertex in `V₁ ⊕ G₁.edgeSet` has eccentricity `2` in
`centralVertexEdgeJoin G₁ G₂ G₃` and every vertex in `V₂ ⊕ V₃` has eccentricity `3`. -/
theorem toNat_eccent_centralVertexEdgeJoin_of_cliqueFree
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3)
    (x : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) :
    ((centralVertexEdgeJoin G₁ G₂ G₃).eccent x).toNat =
      match x with
      | .inl _ => 2
      | .inr _ => 3 := by
  classical
  have hno := (cliqueFree_three_iff_forall_not_triangle_edge G₁).mp hcf
  rcases x with (u | e) | (v | w)
  · rw [toNat_eccent_centralVertexEdgeJoin_inl_inl G₂ G₃ h₁ u]; simp [hno u]
  · rw [toNat_eccent_centralVertexEdgeJoin_inl_inr G₂ G₃ h₁ e]; simp [fun u ↦ hno u e]
  · exact toNat_eccent_centralVertexEdgeJoin_inr_inl G₂ G₃ h₁ v
  · exact toNat_eccent_centralVertexEdgeJoin_inr_inr G₂ G₃ h₁ w

/-- Under nonemptiness of `V₁, V₂, V₃` and non-isolatedness of `G₁`, every vertex of
`centralVertexEdgeJoin G₁ G₂ G₃` has eccentricity `3` if and only if `IsTriangleCovered G₁`. -/
theorem forall_toNat_eccent_centralVertexEdgeJoin_eq_three_iff
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) :
    (∀ x : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃),
        ((centralVertexEdgeJoin G₁ G₂ G₃).eccent x).toNat = 3) ↔
      IsTriangleCovered G₁ := by
  classical
  refine ⟨fun hecc ↦ ⟨fun u ↦ ?_, fun e ↦ ?_⟩, fun htc x ↦ ?_⟩
  · have hu := hecc (.inl (.inl u))
    rw [toNat_eccent_centralVertexEdgeJoin_inl_inl G₂ G₃ h₁ u] at hu
    split_ifs at hu with htri
    · exact (exists_edge_forall_adj_iff G₁ u).mp htri
    · omega
  · have he := hecc (.inl (.inr e))
    rw [toNat_eccent_centralVertexEdgeJoin_inl_inr G₂ G₃ h₁ e] at he
    split_ifs at he with htri
    · exact htri
    · omega
  · rcases x with (u | e) | (v | w)
    · have h := (exists_edge_forall_adj_iff G₁ u).mpr (htc.1 u)
      rw [toNat_eccent_centralVertexEdgeJoin_inl_inl G₂ G₃ h₁ u]; simp [h]
    · rw [toNat_eccent_centralVertexEdgeJoin_inl_inr G₂ G₃ h₁ e]; simp [htc.2 e]
    · exact toNat_eccent_centralVertexEdgeJoin_inr_inl G₂ G₃ h₁ v
    · exact toNat_eccent_centralVertexEdgeJoin_inr_inr G₂ G₃ h₁ w

/-- When `G₁` is triangle-covered, every vertex of `centralVertexEdgeJoin G₁ G₂ G₃` has
eccentricity `3`. -/
theorem toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (htc : IsTriangleCovered G₁) (x : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)) :
    ((centralVertexEdgeJoin G₁ G₂ G₃).eccent x).toNat = 3 :=
  (forall_toNat_eccent_centralVertexEdgeJoin_eq_three_iff G₂ G₃
    (IsTriangleCovered.forall_incidenceSet_nonempty htc)).mpr htc x

end Eccentricities

/-! ## 4. Vertex Transmissions and Wiener Index (Theorem 3.1) -/

section WienerAndTransmissions

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]

private lemma forall_incidenceSet_nonempty_of_regular_pos {G : SimpleGraph V₁}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    ∀ u : V₁, (G.incidenceSet u).Nonempty := fun u ↦ by
  have hdeg : 0 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree, hreg u]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg
  exact ⟨s(u, v), G.mk'_mem_incidenceSet_left_iff.mpr ((G.mem_neighborFinset u v).mp hv)⟩

private lemma sum_dist_one_two_eq {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (v : α) :
    (∑ v' : α, (if v = v' then 0 else if G.Adj v v' then 1 else 2)) =
      2 * Fintype.card α - G.degree v - 2 := by
  have hpt : ∀ v' : α, (if v = v' then 0 else if G.Adj v v' then 1 else 2) +
      (if v' = v then 2 else 0) + (if G.Adj v v' then 1 else 0) = 2 := fun v' ↦ by
    by_cases h1 : v = v'
    · subst h1; simp
    · by_cases h2 : G.Adj v v' <;> simp [h1, Ne.symm h1, h2]
  have hsum := Finset.sum_congr rfl (s₁ := (Finset.univ : Finset α)) fun v' _ ↦ hpt v'
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  have hs1 : (∑ v' : α, if v' = v then 2 else 0) = 2 := by simp
  have hs2 : (∑ v' : α, if G.Adj v v' then 1 else 0) = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl
  omega

/-- Exact transmission of `.inl (.inl u)` in `centralVertexEdgeJoin G₁ G₂ G₃` for a `k₁`-regular
(`1 ≤ k₁`) triangle-free graph `G₁`. -/
theorem transmission_centralVertexEdgeJoin_inl_inl
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    {k₁ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁) (hk₁ : 1 ≤ k₁) (hcf : G₁.CliqueFree 3)
    (u : V₁) :
    (centralVertexEdgeJoin G₁ G₂ G₃).transmission (.inl (.inl u)) =
      Fintype.card V₁ + Fintype.card V₂ + 2 * Fintype.card V₃ + 2 * #G₁.edgeFinset - 1 := by
  classical
  have h₁ := forall_incidenceSet_nonempty_of_regular_pos hreg₁ hk₁
  rw [transmission_def, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 : ∑ u' : V₁, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inl (.inl u')) =
      Fintype.card V₁ - 1 + k₁ := by
    have hpt : ∀ u' : V₁, (if u = u' then 0 else if G₁.Adj u u' then 2 else 1) =
        (if u' ≠ u then 1 else 0) + (if G₁.Adj u u' then 1 else 0) := fun u' ↦ by
      by_cases h1 : u = u'
      · subst h1; simp
      · by_cases h2 : G₁.Adj u u' <;> simp [h1, Ne.symm h1, h2]
    simp only [dist_centralVertexEdgeJoin_inl_inl_inl_inl, hpt, Finset.sum_add_distrib]
    have ha : (∑ u' : V₁, if u' ≠ u then 1 else 0) = Fintype.card V₁ - 1 := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_eq_sum_ones, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    have hb : (∑ u' : V₁, if G₁.Adj u u' then 1 else 0) = k₁ := by
      rw [← hreg₁ u, ← G₁.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
        ← Finset.sum_filter]
      exact Finset.sum_congr (by ext x; simp [G₁.mem_neighborFinset]) fun _ _ ↦ rfl
    rw [ha, hb]
  have hs2 : (∑ e : G₁.edgeSet,
      (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inl (.inr e))) + k₁ =
      2 * #G₁.edgeFinset := by
    have hpt : ∀ e : G₁.edgeSet,
        (if u ∈ (e : Sym2 V₁) then 1 else 2) + (if u ∈ (e : Sym2 V₁) then 1 else 0) = 2 :=
      fun _ ↦ by split_ifs <;> omega
    have htot := Finset.sum_congr rfl (s₁ := (Finset.univ : Finset G₁.edgeSet)) fun e _ ↦ hpt e
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, G₁.card_edgeSet,
      smul_eq_mul] at htot
    have hinc : (∑ e : G₁.edgeSet, if u ∈ (e : Sym2 V₁) then 1 else 0) = k₁ := by
      rw [← Finset.sum_subtype G₁.edgeFinset (fun _ ↦ G₁.mem_edgeFinset)
        (fun e ↦ if u ∈ e then 1 else 0), ← Finset.sum_filter, ← Finset.card_eq_sum_ones,
        ← G₁.incidenceFinset_eq_filter u, G₁.card_incidenceFinset_eq_degree u, hreg₁ u]
    simp only [dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_cliqueFree G₁ G₂ G₃ hcf]
    omega
  have hs3 : ∑ v : V₂, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inr (.inl v)) =
      Fintype.card V₂ := by simp [dist_centralVertexEdgeJoin_inl_inl_inr_inl]
  have hs4 : ∑ w : V₃, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inl u)) (.inr (.inr w)) =
      2 * Fintype.card V₃ := by
    simp [dist_centralVertexEdgeJoin_inl_inl_inr_inr G₁ G₂ G₃ h₁, mul_comm]
  have hpos : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨u⟩
  rw [hs1, hs3, hs4]; omega

/-- Exact transmission of `.inl (.inr e)` in `centralVertexEdgeJoin G₁ G₂ G₃` for a triangle-free
graph `G₁`. -/
theorem transmission_centralVertexEdgeJoin_inl_inr [Nonempty V₃]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (hcf : G₁.CliqueFree 3) (e : G₁.edgeSet) :
    (centralVertexEdgeJoin G₁ G₂ G₃).transmission (.inl (.inr e)) =
      2 * Fintype.card V₁ + 2 * Fintype.card V₂ + Fintype.card V₃ + 2 * #G₁.edgeFinset - 4 := by
  classical
  rw [transmission_def, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 : (∑ u : V₁, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inr e)) (.inl (.inl u))) +
      2 = 2 * Fintype.card V₁ := by
    have hpt : ∀ u : V₁,
        (if u ∈ (e : Sym2 V₁) then 1 else 2) + (if u ∈ (e : Sym2 V₁) then 1 else 0) = 2 :=
      fun _ ↦ by split_ifs <;> omega
    have htot := Finset.sum_congr rfl (s₁ := (Finset.univ : Finset V₁)) fun u _ ↦ hpt u
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
    have hend : (∑ u : V₁, if u ∈ (e : Sym2 V₁) then 1 else 0) = 2 := by
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones,
        show (Finset.univ.filter fun u : V₁ ↦ u ∈ (e : Sym2 V₁)) = (e : Sym2 V₁).toFinset by
          ext; simp]
      exact Sym2.card_toFinset_of_not_isDiag e.1 (G₁.not_isDiag_of_mem_edgeSet e.2)
    have hcomm : ∀ u : V₁, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inr e)) (.inl (.inl u)) =
        if u ∈ (e : Sym2 V₁) then 1 else 2 := fun u ↦ by
      rw [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_cliqueFree G₁ G₂ G₃ hcf]
    simp only [hcomm]; omega
  have hs2 : (∑ e' : G₁.edgeSet,
      (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inr e)) (.inl (.inr e'))) + 2 =
      2 * #G₁.edgeFinset := by
    have hpt : ∀ e' : G₁.edgeSet, (if e = e' then 0 else 2) + (if e' = e then 2 else 0) = 2 :=
      fun e' ↦ by by_cases h : e = e' <;> simp [h, eq_comm]
    have htot := Finset.sum_congr rfl (s₁ := (Finset.univ : Finset G₁.edgeSet)) fun e' _ ↦ hpt e'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, G₁.card_edgeSet,
      smul_eq_mul] at htot
    have heq : (∑ e' : G₁.edgeSet, if e' = e then 2 else 0) = 2 := by simp
    simp only [dist_centralVertexEdgeJoin_inl_inr_inl_inr]; omega
  have hs3 : ∑ v : V₂, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inr e)) (.inr (.inl v)) =
      2 * Fintype.card V₂ := by simp [dist_centralVertexEdgeJoin_inl_inr_inr_inl, mul_comm]
  have hs4 : ∑ w : V₃, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inl (.inr e)) (.inr (.inr w)) =
      Fintype.card V₃ := by simp [dist_centralVertexEdgeJoin_inl_inr_inr_inr]
  rw [hs3, hs4]; omega

/-- Exact transmission of `.inr (.inl v)` in `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is
`k₁`-regular (`1 ≤ k₁`) and `G₂` is `k₂`-regular. -/
theorem transmission_centralVertexEdgeJoin_inr_inl [Nonempty V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k₁ k₂ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁) (hk₁ : 1 ≤ k₁)
    (hreg₂ : G₂.IsRegularOfDegree k₂) (v : V₂) :
    (centralVertexEdgeJoin G₁ G₂ G₃).transmission (.inr (.inl v)) =
      Fintype.card V₁ + 2 * Fintype.card V₂ + 3 * Fintype.card V₃ +
        2 * #G₁.edgeFinset - k₂ - 2 := by
  classical
  have h₁ := forall_incidenceSet_nonempty_of_regular_pos hreg₁ hk₁
  rw [transmission_def, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 : ∑ u : V₁, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inl v)) (.inl (.inl u)) =
      Fintype.card V₁ := by simp [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inr_inl]
  have hs2 : ∑ e : G₁.edgeSet, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inl v)) (.inl (.inr e))
      = 2 * #G₁.edgeFinset := by
    simp [dist_comm, dist_centralVertexEdgeJoin_inl_inr_inr_inl, G₁.card_edgeSet, mul_comm]
  have hs3 : ∑ v' : V₂, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inl v)) (.inr (.inl v')) =
      2 * Fintype.card V₂ - k₂ - 2 := by
    simpa only [dist_centralVertexEdgeJoin_inr_inl_inr_inl, hreg₂ v] using sum_dist_one_two_eq G₂ v
  have hs4 : ∑ w : V₃, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inl v)) (.inr (.inr w)) =
      3 * Fintype.card V₃ := by
    simp [dist_centralVertexEdgeJoin_inr_inl_inr_inr G₁ G₂ G₃ h₁, mul_comm]
  have hdeg : k₂ < Fintype.card V₂ := hreg₂ v ▸ G₂.degree_lt_card_verts v
  rw [hs1, hs2, hs3, hs4]; omega

/-- Exact transmission of `.inr (.inr w)` in `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is
`k₁`-regular (`1 ≤ k₁`) and `G₃` is `k₃`-regular. -/
theorem transmission_centralVertexEdgeJoin_inr_inr [Nonempty V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) {G₃ : SimpleGraph V₃}
    [DecidableRel G₁.Adj] [DecidableRel G₃.Adj]
    {k₁ k₃ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁) (hk₁ : 1 ≤ k₁)
    (hreg₃ : G₃.IsRegularOfDegree k₃) (w : V₃) :
    (centralVertexEdgeJoin G₁ G₂ G₃).transmission (.inr (.inr w)) =
      2 * Fintype.card V₁ + 3 * Fintype.card V₂ + 2 * Fintype.card V₃ +
        #G₁.edgeFinset - k₃ - 2 := by
  classical
  have h₁ := forall_incidenceSet_nonempty_of_regular_pos hreg₁ hk₁
  rw [transmission_def, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 : ∑ u : V₁, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inr w)) (.inl (.inl u)) =
      2 * Fintype.card V₁ := by
    simp [dist_comm, dist_centralVertexEdgeJoin_inl_inl_inr_inr G₁ G₂ G₃ h₁, mul_comm]
  have hs2 : ∑ e : G₁.edgeSet, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inr w)) (.inl (.inr e))
      = #G₁.edgeFinset := by
    simp [dist_comm, dist_centralVertexEdgeJoin_inl_inr_inr_inr, G₁.card_edgeSet]
  have hs3 : ∑ v : V₂, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inr w)) (.inr (.inl v)) =
      3 * Fintype.card V₂ := by
    simp [dist_comm, dist_centralVertexEdgeJoin_inr_inl_inr_inr G₁ G₂ G₃ h₁, mul_comm]
  have hs4 : ∑ w' : V₃, (centralVertexEdgeJoin G₁ G₂ G₃).dist (.inr (.inr w)) (.inr (.inr w')) =
      2 * Fintype.card V₃ - k₃ - 2 := by
    simpa only [dist_centralVertexEdgeJoin_inr_inr_inr_inr G₁ G₂ G₃ h₁, hreg₃ w] using
      sum_dist_one_two_eq G₃ w
  have hdeg : k₃ < Fintype.card V₃ := hreg₃ w ▸ G₃.degree_lt_card_verts w
  rw [hs1, hs2, hs3, hs4]; omega

/-- Wiener index of `centralVertexEdgeJoin G₁ G₂ G₃` for regular graphs `G₁`, `G₂`, `G₃` of degrees
`k₁`, `k₂`, `k₃` where `1 ≤ k₁` and `G₁` is triangle-free. -/
theorem wienerIndex_centralVertexEdgeJoin_of_cliqueFree
    [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    {k₁ k₂ k₃ : ℕ} (hreg₁ : G₁.IsRegularOfDegree k₁) (hreg₂ : G₂.IsRegularOfDegree k₂)
    (hreg₃ : G₃.IsRegularOfDegree k₃) (hk₁ : 1 ≤ k₁) (hcf : G₁.CliqueFree 3) :
    wienerIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      ((Fintype.card V₁ : ℝ) ^ 2 - (Fintype.card V₁ : ℝ) +
        2 * ((Fintype.card V₂ : ℝ) ^ 2 + (Fintype.card V₃ : ℝ) ^ 2 +
          (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) -
          (Fintype.card V₂ : ℝ) - (Fintype.card V₃ : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ) + (#G₁.edgeFinset : ℝ) ^ 2) +
        4 * ((Fintype.card V₁ : ℝ) * (Fintype.card V₃ : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₁ : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₂ : ℝ) - (#G₁.edgeFinset : ℝ)) -
        ((Fintype.card V₂ : ℝ) * (k₂ : ℝ) + (Fintype.card V₃ : ℝ) * (k₃ : ℝ)) +
        6 * (Fintype.card V₂ : ℝ) * (Fintype.card V₃ : ℝ)) / 2 := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›; obtain ⟨v₀⟩ := ‹Nonempty V₂›; obtain ⟨w₀⟩ := ‹Nonempty V₃›
  obtain ⟨e₀, he₀⟩ := edgeSet_nonempty_of_forall_incidenceSet_nonempty
    (forall_incidenceSet_nonempty_of_regular_pos hreg₁ hk₁)
  have hn₁ : 2 ≤ Fintype.card V₁ := by have hk := hreg₁ u₀ ▸ G₁.degree_lt_card_verts u₀; omega
  have hm₁ : 1 ≤ #G₁.edgeFinset := Finset.card_pos.mpr ⟨e₀, G₁.mem_edgeFinset.mpr he₀⟩
  have hk₂ : k₂ < Fintype.card V₂ := hreg₂ v₀ ▸ G₂.degree_lt_card_verts v₀
  have hk₃ : k₃ < Fintype.card V₃ := hreg₃ w₀ ▸ G₃.degree_lt_card_verts w₀
  rw [wienerIndex_eq_half_sum_transmission, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [transmission_centralVertexEdgeJoin_inl_inl G₂ G₃ hreg₁ hk₁ hcf,
    transmission_centralVertexEdgeJoin_inl_inr G₂ G₃ hcf,
    transmission_centralVertexEdgeJoin_inr_inl G₃ hreg₁ hk₁ hreg₂,
    transmission_centralVertexEdgeJoin_inr_inr G₂ hreg₁ hk₁ hreg₃,
    Finset.sum_const, Finset.card_univ, G₁.card_edgeSet, nsmul_eq_mul]
  rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

end WienerAndTransmissions

/-! ## 5. Eccentricity-Based Topological Indices of `centralVertexEdgeJoin` (Theorems 3.2–3.5) -/

section BlockSumHelpers

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]

private lemma sum_verts_centralVertexEdgeJoin (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    {f : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃) → ℝ} {cL cR : ℝ}
    (hL : ∀ a, f (.inl a) = cL) (hR : ∀ b, f (.inr b) = cR) :
    ∑ x : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃), f x =
      ((Fintype.card V₁ : ℝ) + (#G₁.edgeFinset : ℝ)) * cL +
        ((Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ)) * cR := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hL, hR, Finset.sum_const, Finset.card_univ, G₁.card_edgeSet, nsmul_eq_mul]; ring

private lemma sum_degree_mul_centralVertexEdgeJoin [Nonempty V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    {f : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃) → ℝ} {cL cR : ℝ}
    (hL : ∀ a, f (.inl a) = cL) (hR : ∀ b, f (.inr b) = cR) :
    ∑ x : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃),
        ((centralVertexEdgeJoin G₁ G₂ G₃).degree x : ℝ) * f x =
      ((Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) - 1) +
          (#G₁.edgeFinset : ℝ) * ((Fintype.card V₃ : ℝ) + 2)) * cL +
        ((2 * (#G₂.edgeFinset : ℝ) + (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) +
          (2 * (#G₃.edgeFinset : ℝ) + (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ))) * cR := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  have hn₁ : 1 ≤ Fintype.card V₁ + Fintype.card V₂ := by
    have := Fintype.card_pos_iff.mpr ⟨u₀⟩; omega
  have hdeg₂ : ∑ v : V₂, (G₂.degree v : ℝ) = 2 * (#G₂.edgeFinset : ℝ) := by
    exact_mod_cast G₂.sum_degrees_eq_twice_card_edges
  have hdeg₃ : ∑ w : V₃, (G₃.degree w : ℝ) = 2 * (#G₃.edgeFinset : ℝ) := by
    exact_mod_cast G₃.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hL, hR, degree_centralVertexEdgeJoin_inl_inl, degree_centralVertexEdgeJoin_inl_inr,
    degree_centralVertexEdgeJoin_inr_inl, degree_centralVertexEdgeJoin_inr_inr,
    Nat.cast_sub hn₁, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ← Finset.sum_mul,
    Finset.sum_add_distrib, hdeg₂, hdeg₃, Finset.sum_const, Finset.card_univ, G₁.card_edgeSet,
    nsmul_eq_mul]
  ring

private lemma two_mul_sum_edgeFinset_lift {α : Type*} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (g : α → α → ℝ) (hg : ∀ x y, g x y = g y x) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hg⟩ e =
      ∑ x : α, ∑ y : α, if G.Adj x y then g x y else 0 := by
  classical
  rw [Finset.mul_sum, ← Fintype.sum_prod_type', ← Finset.univ_product_univ, ← Finset.sum_filter]
  have hmaps : ∀ p ∈ ((Finset.univ : Finset α) ×ˢ Finset.univ).filter (fun p ↦ G.Adj p.1 p.2),
      s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    have hfib :
        (((Finset.univ : Finset α) ×ˢ Finset.univ).filter (fun p ↦ G.Adj p.1 p.2)).filter
            (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      exact ⟨And.right, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨hab, Or.inl
        ⟨rfl, rfl⟩⟩, ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩]⟩
    rw [hfib, Finset.sum_pair (by simp [hab.ne])]; simp [two_mul, hg b a]

private lemma sum_adj_const {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : ℝ) : (∑ x : α, ∑ y : α, if G.Adj x y then c else 0) = 2 * (#G.edgeFinset : ℝ) * c := by
  rw [← two_mul_sum_edgeFinset_lift G (fun _ _ ↦ c) (fun _ _ ↦ rfl),
    Finset.sum_congr rfl (g := fun _ ↦ c) fun e _ ↦ by induction e using Sym2.ind; rfl]
  simp [nsmul_eq_mul, mul_assoc]

private lemma cast_choose_two (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Nat.choose_two_right, ← two_mul, mul_assoc, Nat.mul_div_cancel_left _ zero_lt_two]
    cases k with
    | zero => simp
    | succ m => rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; push_cast; ring
  · rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_left_comm,
      Nat.mul_div_cancel_left _ zero_lt_two]
    push_cast; ring

private lemma sum_edgeFinset_centralVertexEdgeJoin_of_blocks [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (g : (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃) → (V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃) → ℝ)
    (hg : ∀ x y, g x y = g y x) {cL cR cX : ℝ}
    (hL : ∀ a b, g (.inl a) (.inl b) = cL) (hR : ∀ a b, g (.inr a) (.inr b) = cR)
    (hX : ∀ a b, g (.inl a) (.inr b) = cX) :
    ∑ e ∈ (centralVertexEdgeJoin G₁ G₂ G₃).edgeFinset, Sym2.lift ⟨g, hg⟩ e =
      ((#G₁.edgeFinset : ℝ) + (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1) / 2) * cL +
        ((#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ)) * cR +
        ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ)) * cX := by
  let H := centralVertexEdgeJoin G₁ G₂ G₃
  have h2 := two_mul_sum_edgeFinset_lift H g hg
  have hX' : ∀ a b, g (.inr b) (.inl a) = cX := fun a b ↦ (hg _ _).trans (hX a b)
  have hLL : (∑ a : V₁ ⊕ G₁.edgeSet, ∑ b : V₁ ⊕ G₁.edgeSet,
      if H.Adj (.inl a) (.inl b) then g (.inl a) (.inl b) else 0) =
      2 * ((#G₁.edgeFinset : ℝ) +
        (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1) / 2) * cL := by
    simp only [H, centralVertexEdgeJoin_adj_inl_inl, hL, sum_adj_const,
      card_edgeFinset_centralGraph, Nat.cast_add, cast_choose_two]
  have hLR : (∑ a : V₁ ⊕ G₁.edgeSet, ∑ b : V₂ ⊕ V₃,
      if H.Adj (.inl a) (.inr b) then g (.inl a) (.inr b) else 0) =
      ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
        (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ)) * cX := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, H, centralVertexEdgeJoin_adj_inl_inl_inr_inl,
      centralVertexEdgeJoin_adj_inl_inl_inr_inr, centralVertexEdgeJoin_adj_inl_inr_inr_inl,
      centralVertexEdgeJoin_adj_inl_inr_inr_inr, hX, ↓reduceIte, Finset.sum_const_zero,
      Finset.sum_const, Finset.card_univ, G₁.card_edgeSet, nsmul_eq_mul]
    ring
  have hRL : (∑ b : V₂ ⊕ V₃, ∑ a : V₁ ⊕ G₁.edgeSet,
      if H.Adj (.inr b) (.inl a) then g (.inr b) (.inl a) else 0) =
      ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
        (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ)) * cX := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, H, centralVertexEdgeJoin_adj_inr_inl_inl_inl,
      centralVertexEdgeJoin_adj_inr_inl_inl_inr, centralVertexEdgeJoin_adj_inr_inr_inl_inl,
      centralVertexEdgeJoin_adj_inr_inr_inl_inr, hX', ↓reduceIte, Finset.sum_const_zero,
      Finset.sum_const, Finset.card_univ, G₁.card_edgeSet, nsmul_eq_mul]
    ring
  have hRR : (∑ a : V₂ ⊕ V₃, ∑ b : V₂ ⊕ V₃,
      if H.Adj (.inr a) (.inr b) then g (.inr a) (.inr b) else 0) =
      2 * ((#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ)) * cR := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, H, centralVertexEdgeJoin_adj_inr_inr,
      hR]
    have h22 : (∑ x : V₂, ∑ y : V₂, if (G₂ ⊕g G₃).Adj (.inl x) (.inl y) then cR else 0) =
        2 * (#G₂.edgeFinset : ℝ) * cR := by simpa using sum_adj_const G₂ cR
    have h33 : (∑ x : V₃, ∑ y : V₃, if (G₂ ⊕g G₃).Adj (.inr x) (.inr y) then cR else 0) =
        2 * (#G₃.edgeFinset : ℝ) * cR := by simpa using sum_adj_const G₃ cR
    have h23 : (∑ x : V₂, ∑ y : V₃, if (G₂ ⊕g G₃).Adj (.inl x) (.inr y) then cR else 0) = 0 := by
      simp
    have h32 : (∑ x : V₃, ∑ y : V₂, if (G₂ ⊕g G₃).Adj (.inr x) (.inl y) then cR else 0) = 0 := by
      simp
    rw [h22, h23, h32, h33]; ring
  rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun a _ ↦ Fintype.sum_sum_type _,
    Finset.sum_congr rfl fun b _ ↦ Fintype.sum_sum_type _, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hLL, hLR, hRL, hRR] at h2
  linarith

end BlockSumHelpers

section Theorems32To35

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [Nonempty V₁] [Nonempty V₂] [Nonempty V₃]

/-! ### Theorem 3.2: Eccentric Connectivity and Connective Eccentricity Indices -/

/-- Eccentric connectivity index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` has no isolated
vertices and is triangle-free. -/
theorem eccentricConnectivityIndex_centralVertexEdgeJoin_of_cliqueFree [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3) :
    eccentricConnectivityIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      2 * (Fintype.card V₁ : ℝ) ^ 2 + 5 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
        5 * (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ) - 2 * (Fintype.card V₁ : ℝ) +
        4 * (#G₁.edgeFinset : ℝ) + 6 * (#G₂.edgeFinset : ℝ) + 6 * (#G₃.edgeFinset : ℝ) := by
  rw [eccentricConnectivityIndex_def,
    sum_degree_mul_centralVertexEdgeJoin G₁ G₂ G₃ (cL := 2) (cR := 3)
      (fun a ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])
      (fun b ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])]
  ring

/-- Eccentric connectivity index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is
triangle-covered. -/
theorem eccentricConnectivityIndex_centralVertexEdgeJoin_of_isTriangleCovered [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (htc : IsTriangleCovered G₁) :
    eccentricConnectivityIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      3 * (Fintype.card V₁ : ℝ) ^ 2 + 6 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
        6 * (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ) - 3 * (Fintype.card V₁ : ℝ) +
        6 * ((#G₁.edgeFinset : ℝ) + (#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ)) := by
  rw [eccentricConnectivityIndex_def,
    sum_degree_mul_centralVertexEdgeJoin G₁ G₂ G₃ (cL := 3) (cR := 3)
      (fun a ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])
      (fun b ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])]
  ring

/-- Connective eccentricity index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` has no isolated
vertices and is triangle-free. -/
theorem connectiveEccentricityIndex_centralVertexEdgeJoin_of_cliqueFree [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3) :
    connectiveEccentricityIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      (3 * (Fintype.card V₁ : ℝ) ^ 2 +
        5 * ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ)) +
        6 * (#G₁.edgeFinset : ℝ) + 4 * ((#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ)) -
        3 * (Fintype.card V₁ : ℝ)) / 6 := by
  simp only [connectiveEccentricityIndex_def, div_eq_mul_inv]
  rw [sum_degree_mul_centralVertexEdgeJoin G₁ G₂ G₃ (cL := 2⁻¹) (cR := 3⁻¹)
    (fun a ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])
    (fun b ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])]
  ring

/-- Connective eccentricity index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is
triangle-covered. -/
theorem connectiveEccentricityIndex_centralVertexEdgeJoin_of_isTriangleCovered [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (htc : IsTriangleCovered G₁) :
    connectiveEccentricityIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      ((Fintype.card V₁ : ℝ) ^ 2 +
        2 * ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ)) - (Fintype.card V₁ : ℝ) +
        2 * ((#G₁.edgeFinset : ℝ) + (#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ))) / 3 := by
  simp only [connectiveEccentricityIndex_def, div_eq_mul_inv]
  rw [sum_degree_mul_centralVertexEdgeJoin G₁ G₂ G₃ (cL := 3⁻¹) (cR := 3⁻¹)
    (fun a ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])
    (fun b ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])]
  ring

/-! ### Theorem 3.3: Total Eccentricity Index and Average Eccentricity -/

/-- Total eccentricity index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` has no isolated vertices
and is triangle-free. -/
theorem totalEccentricityIndex_centralVertexEdgeJoin_of_cliqueFree
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3) :
    totalEccentricityIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      2 * (Fintype.card V₁ : ℝ) + 2 * (#G₁.edgeFinset : ℝ) +
        3 * (Fintype.card V₂ : ℝ) + 3 * (Fintype.card V₃ : ℝ) := by
  rw [totalEccentricityIndex_def,
    sum_verts_centralVertexEdgeJoin G₁ (cL := 2) (cR := 3)
      (fun a ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])
      (fun b ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])]
  ring

/-- Total eccentricity index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is triangle-covered. -/
theorem totalEccentricityIndex_centralVertexEdgeJoin_of_isTriangleCovered
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (htc : IsTriangleCovered G₁) :
    totalEccentricityIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      3 * ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ) +
        (#G₁.edgeFinset : ℝ)) := by
  rw [totalEccentricityIndex_def,
    sum_verts_centralVertexEdgeJoin G₁ (cL := 3) (cR := 3)
      (fun a ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])
      (fun b ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])]
  ring

/-- Average eccentricity of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` has no isolated vertices and
is triangle-free. -/
theorem averageEccentricity_centralVertexEdgeJoin_of_cliqueFree
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3) :
    averageEccentricity (centralVertexEdgeJoin G₁ G₂ G₃) =
      (2 * (Fintype.card V₁ : ℝ) + 2 * (#G₁.edgeFinset : ℝ) +
        3 * (Fintype.card V₂ : ℝ) + 3 * (Fintype.card V₃ : ℝ)) /
        ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ) +
          (#G₁.edgeFinset : ℝ)) := by
  rw [averageEccentricity_def, totalEccentricityIndex_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁
    hcf, card_verts_centralVertexEdgeJoin (V₂ := V₂) (V₃ := V₃) G₁]
  push_cast; congr 1; ring

/-- Average eccentricity of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is triangle-covered. -/
theorem averageEccentricity_centralVertexEdgeJoin_of_isTriangleCovered
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (htc : IsTriangleCovered G₁) :
    averageEccentricity (centralVertexEdgeJoin G₁ G₂ G₃) = 3 := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  have hpos : (0 : ℝ) < (Fintype.card V₁ : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u₀⟩)
  have hden : (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ) +
      (#G₁.edgeFinset : ℝ) ≠ 0 := by positivity
  rw [averageEccentricity_def,
    totalEccentricityIndex_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc,
    card_verts_centralVertexEdgeJoin (V₂ := V₂) (V₃ := V₃) G₁]
  push_cast
  rw [show (Fintype.card V₁ : ℝ) + (#G₁.edgeFinset : ℝ) + (Fintype.card V₂ : ℝ) +
    (Fintype.card V₃ : ℝ) = (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ) +
    (#G₁.edgeFinset : ℝ) by ring, mul_div_cancel_right₀ _ hden]

/-! ### Theorems 3.4 and 3.5: Eccentric Zagreb, Geometric-Arithmetic, and ABC Indices -/

private lemma sum_edgeFinset_eccent_of_cliqueFree [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3)
    (w : ℝ → ℝ → ℝ) (hw : ∀ x y, w x y = w y x) :
    ∑ e ∈ (centralVertexEdgeJoin G₁ G₂ G₃).edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (((centralVertexEdgeJoin G₁ G₂ G₃).eccent u).toNat : ℝ)
          (((centralVertexEdgeJoin G₁ G₂ G₃).eccent v).toNat : ℝ), fun _ _ ↦ hw _ _⟩ e =
      ((#G₁.edgeFinset : ℝ) + (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1) / 2) * w 2 2 +
        ((#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ)) * w 3 3 +
        ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ)) * w 2 3 :=
  sum_edgeFinset_centralVertexEdgeJoin_of_blocks G₁ G₂ G₃ _ _
    (fun _ _ ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])
    (fun _ _ ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])
    (fun _ _ ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])

private lemma sum_edgeFinset_eccent_of_isTriangleCovered [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (htc : IsTriangleCovered G₁) (w : ℝ → ℝ → ℝ) (hw : ∀ x y, w x y = w y x) :
    ∑ e ∈ (centralVertexEdgeJoin G₁ G₂ G₃).edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (((centralVertexEdgeJoin G₁ G₂ G₃).eccent u).toNat : ℝ)
          (((centralVertexEdgeJoin G₁ G₂ G₃).eccent v).toNat : ℝ), fun _ _ ↦ hw _ _⟩ e =
      (((#G₁.edgeFinset : ℝ) + (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1) / 2) +
        ((#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ)) +
        ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ))) * w 3 3 := by
  rw [sum_edgeFinset_centralVertexEdgeJoin_of_blocks G₁ G₂ G₃ _ _
    (cL := w 3 3) (cR := w 3 3) (cX := w 3 3)
    (fun _ _ ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])
    (fun _ _ ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])
    (fun _ _ ↦ by simp [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])]
  ring

private lemma ga_eval_two_two : (2 * Real.sqrt ((2 : ℝ) * 2)) / ((2 : ℝ) + 2) = 1 := by
  rw [show (2 : ℝ) * 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; norm_num

private lemma ga_eval_three_three : (2 * Real.sqrt ((3 : ℝ) * 3)) / ((3 : ℝ) + 3) = 1 := by
  rw [show (3 : ℝ) * 3 = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; norm_num

private lemma abc_eval_two_two : Real.sqrt (((2 : ℝ) + 2 - 2) / ((2 : ℝ) * 2)) = 1 / Real.sqrt 2 :=
  by rw [show ((2 : ℝ) + 2 - 2) / ((2 : ℝ) * 2) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one,
      Real.sqrt_one]

private lemma abc_eval_two_three :
    Real.sqrt (((2 : ℝ) + 3 - 2) / ((2 : ℝ) * 3)) = 1 / Real.sqrt 2 := by
  rw [show ((2 : ℝ) + 3 - 2) / ((2 : ℝ) * 3) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one,
    Real.sqrt_one]

private lemma abc_eval_three_three : Real.sqrt (((3 : ℝ) + 3 - 2) / ((3 : ℝ) * 3)) = 2 / 3 := by
  rw [show ((3 : ℝ) + 3 - 2) / ((3 : ℝ) * 3) = (2 / 3 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- First eccentric Zagreb index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` has no isolated
vertices and is triangle-free. -/
theorem firstEccentricZagrebIndex_centralVertexEdgeJoin_of_cliqueFree
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3) :
    firstEccentricZagrebIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      4 * (Fintype.card V₁ : ℝ) + 4 * (#G₁.edgeFinset : ℝ) +
        9 * (Fintype.card V₂ : ℝ) + 9 * (Fintype.card V₃ : ℝ) := by
  rw [firstEccentricZagrebIndex_def, sum_verts_centralVertexEdgeJoin G₁ (cL := 4) (cR := 9)
    (fun a ↦ by norm_num [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])
    (fun b ↦ by norm_num [toNat_eccent_centralVertexEdgeJoin_of_cliqueFree G₂ G₃ h₁ hcf])]
  ring

/-- First eccentric Zagreb index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is
triangle-covered. -/
theorem firstEccentricZagrebIndex_centralVertexEdgeJoin_of_isTriangleCovered
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (htc : IsTriangleCovered G₁) :
    firstEccentricZagrebIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      9 * ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) + (Fintype.card V₃ : ℝ) +
        (#G₁.edgeFinset : ℝ)) := by
  rw [firstEccentricZagrebIndex_def, sum_verts_centralVertexEdgeJoin G₁ (cL := 9) (cR := 9)
    (fun a ↦ by norm_num [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])
    (fun b ↦ by norm_num [toNat_eccent_centralVertexEdgeJoin_of_isTriangleCovered G₂ G₃ htc])]
  ring

/-- Second eccentric Zagreb index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` has no isolated
vertices and is triangle-free. -/
theorem secondEccentricZagrebIndex_centralVertexEdgeJoin_of_cliqueFree [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3) :
    secondEccentricZagrebIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      4 * (#G₁.edgeFinset : ℝ) + 9 * ((#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ)) +
        2 * ((Fintype.card V₁ : ℝ) ^ 2 - (Fintype.card V₁ : ℝ)) +
        6 * ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
          (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ)) := by
  rw [secondEccentricZagrebIndex_def,
    sum_edgeFinset_eccent_of_cliqueFree G₂ G₃ h₁ hcf (· * ·) mul_comm]
  ring

/-- Second eccentric Zagreb index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is
triangle-covered. -/
theorem secondEccentricZagrebIndex_centralVertexEdgeJoin_of_isTriangleCovered [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (htc : IsTriangleCovered G₁) :
    secondEccentricZagrebIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      9 * ((#G₁.edgeFinset : ℝ) + (#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ) +
        (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
        (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ) +
        ((Fintype.card V₁ : ℝ) ^ 2 - (Fintype.card V₁ : ℝ)) / 2) := by
  rw [secondEccentricZagrebIndex_def,
    sum_edgeFinset_eccent_of_isTriangleCovered G₂ G₃ htc (· * ·) mul_comm]
  ring

/-- Eccentric geometric-arithmetic index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` has no
isolated vertices and is triangle-free. -/
theorem eccentricGeometricArithmeticIndex_centralVertexEdgeJoin_of_cliqueFree [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3) :
    eccentricGeometricArithmeticIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      (#G₁.edgeFinset : ℝ) + (#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ) +
        (2 * Real.sqrt 6 / 5) *
          ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
            (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ)) +
        ((Fintype.card V₁ : ℝ) ^ 2 - (Fintype.card V₁ : ℝ)) / 2 := by
  rw [eccentricGeometricArithmeticIndex_def, sum_edgeFinset_eccent_of_cliqueFree G₂ G₃ h₁ hcf
    (fun x y ↦ (2 * Real.sqrt (x * y)) / (x + y)) (fun x y ↦ by rw [mul_comm x, add_comm]),
    ga_eval_two_two, ga_eval_three_three, show (2 : ℝ) * 3 = 6 by norm_num]
  ring

/-- Eccentric geometric-arithmetic index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is
triangle-covered. -/
theorem eccentricGeometricArithmeticIndex_centralVertexEdgeJoin_of_isTriangleCovered
    [DecidableEq V₁] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (htc : IsTriangleCovered G₁) :
    eccentricGeometricArithmeticIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      (#G₁.edgeFinset : ℝ) + (#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ) +
        (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
        (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ) +
        ((Fintype.card V₁ : ℝ) ^ 2 - (Fintype.card V₁ : ℝ)) / 2 := by
  rw [eccentricGeometricArithmeticIndex_def, sum_edgeFinset_eccent_of_isTriangleCovered G₂ G₃ htc
    (fun x y ↦ (2 * Real.sqrt (x * y)) / (x + y)) (fun x y ↦ by rw [mul_comm x, add_comm]),
    ga_eval_three_three]
  ring

/-- Eccentric atom-bond connectivity index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` has no
isolated vertices and is triangle-free. -/
theorem eccentricAtomBondConnectivityIndex_centralVertexEdgeJoin_of_cliqueFree [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (h₁ : ∀ u : V₁, (G₁.incidenceSet u).Nonempty) (hcf : G₁.CliqueFree 3) :
    eccentricAtomBondConnectivityIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      (2 / 3) * ((#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ)) +
        (1 / Real.sqrt 2) *
          ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
            (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ) + (#G₁.edgeFinset : ℝ) +
            (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1) / 2) := by
  rw [eccentricAtomBondConnectivityIndex_def, sum_edgeFinset_eccent_of_cliqueFree G₂ G₃ h₁ hcf
    (fun x y ↦ Real.sqrt ((x + y - 2) / (x * y))) (fun x y ↦ by rw [add_comm x, mul_comm]),
    abc_eval_two_two, abc_eval_three_three, abc_eval_two_three]
  ring

/-- Eccentric atom-bond connectivity index of `centralVertexEdgeJoin G₁ G₂ G₃` when `G₁` is
triangle-covered. -/
theorem eccentricAtomBondConnectivityIndex_centralVertexEdgeJoin_of_isTriangleCovered
    [DecidableEq V₁] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (htc : IsTriangleCovered G₁) :
    eccentricAtomBondConnectivityIndex (centralVertexEdgeJoin G₁ G₂ G₃) =
      (2 / 3) * ((#G₁.edgeFinset : ℝ) + (#G₂.edgeFinset : ℝ) + (#G₃.edgeFinset : ℝ) +
        (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) +
        (#G₁.edgeFinset : ℝ) * (Fintype.card V₃ : ℝ)) +
        (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1) / 3 := by
  rw [eccentricAtomBondConnectivityIndex_def, sum_edgeFinset_eccent_of_isTriangleCovered G₂ G₃ htc
    (fun x y ↦ Real.sqrt ((x + y - 2) / (x * y))) (fun x y ↦ by rw [add_comm x, mul_comm]),
    abc_eval_three_three]
  ring

end Theorems32To35

/-! ## 6. Counterexample on the `4`-Vertex Paw Graph (`triangleLeafGraph`) -/

section Counterexample

/-- The `4`-vertex paw graph on `Fin 4`, consisting of the triangle `{0, 1, 2}` together with the
pendant edge `{2, 3}`. -/
def triangleLeafGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

theorem triangleLeafGraph_def (u v : Fin 4) :
    triangleLeafGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.triangleLeafGraph`. -/
instance instDecidableRelTriangleLeafGraphAdj : DecidableRel triangleLeafGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (triangleLeafGraph_def u v).symm

@[simp, grind =]
theorem triangleLeafGraph_adj (u v : Fin 4) :
    triangleLeafGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

/-- `SimpleGraph.triangleLeafGraph` is connected. -/
theorem connected_triangleLeafGraph : triangleLeafGraph.Connected :=
  ⟨fun u v ↦ by
    have h2 : ∀ x : Fin 4, triangleLeafGraph.Reachable x 2 := fun x ↦ by
      fin_cases x <;> first | exact Adj.reachable (by decide) | exact Reachable.rfl
    exact (h2 u).trans (h2 v).symm⟩

/-- `SimpleGraph.triangleLeafGraph` contains `{0, 1, 2}` as a triangle and is not triangle-free. -/
theorem not_cliqueFree_three_triangleLeafGraph : ¬triangleLeafGraph.CliqueFree 3 := fun hcf ↦
  hcf {0, 1, 2} (by simp [is3Clique_triple_iff])

/-- `triangleLeafGraph` is not triangle-covered (`3` belongs to no triangle). -/
theorem not_isTriangleCovered_triangleLeafGraph : ¬IsTriangleCovered triangleLeafGraph := by
  rintro ⟨hv, _⟩; obtain ⟨a, b, h1, h2, h3⟩ := hv 3; revert a b h1 h2 h3; decide

/-- Adjacency of the pendant edge `{2, 3}` in `SimpleGraph.triangleLeafGraph`. -/
theorem triangleLeafGraph_adj_two_three : triangleLeafGraph.Adj 2 3 := by decide

private lemma card_edgeFinset_triangleLeafGraph : #triangleLeafGraph.edgeFinset = 4 := by decide

private lemma card_edgeFinset_top_fin_two : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide

private abbrev pawJoin :
    SimpleGraph ((Fin 4 ⊕ triangleLeafGraph.edgeSet) ⊕ (Fin 2 ⊕ Fin 2)) :=
  centralVertexEdgeJoin triangleLeafGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))

private lemma card_verts_pawJoin :
    Fintype.card ((Fin 4 ⊕ triangleLeafGraph.edgeSet) ⊕ (Fin 2 ⊕ Fin 2)) = 12 := by
  rw [card_verts_centralVertexEdgeJoin triangleLeafGraph, card_edgeFinset_triangleLeafGraph]
  norm_num

private lemma card_edgeFinset_pawJoin : #pawJoin.edgeFinset = 28 := by
  rw [card_edgeFinset_centralVertexEdgeJoin, card_edgeFinset_triangleLeafGraph,
    card_edgeFinset_top_fin_two]; decide

private lemma toNat_eccent_pawJoin_inl_inl_three :
    (pawJoin.eccent (.inl (.inl 3))).toNat = 2 := by
  have h₁ := forall_incidenceSet_nonempty_of_connected connected_triangleLeafGraph
  rw [toNat_eccent_centralVertexEdgeJoin_inl_inl _ _ h₁ 3]
  split_ifs with htri
  · rcases htri with ⟨⟨e, hab⟩, hadj⟩
    induction e using Sym2.ind with | _ a b =>
      have h3a := hadj a (Sym2.mem_mk_left a b); have h3b := hadj b (Sym2.mem_mk_right a b)
      rw [triangleLeafGraph.mem_edgeSet] at hab; revert a b hab h3a h3b; decide
  · rfl

private lemma toNat_eccent_pawJoin_inl_inr_pendant :
    (pawJoin.eccent (.inl (.inr ⟨s(2, 3), triangleLeafGraph_adj_two_three⟩))).toNat = 2 := by
  have h₁ := forall_incidenceSet_nonempty_of_connected connected_triangleLeafGraph
  rw [toNat_eccent_centralVertexEdgeJoin_inl_inr _ _ h₁]
  split_ifs with htri
  · rcases htri with ⟨u, hu⟩
    have hu2 := hu 2 (Sym2.mem_mk_left 2 3)
    have hu3 := hu 3 (Sym2.mem_mk_right 2 3)
    revert u hu2 hu3; decide
  · rfl

private lemma toNat_eccent_pawJoin_two_or_three
    (x : (Fin 4 ⊕ triangleLeafGraph.edgeSet) ⊕ (Fin 2 ⊕ Fin 2)) :
    (pawJoin.eccent x).toNat = 2 ∨ (pawJoin.eccent x).toNat = 3 := by
  have h₁ := forall_incidenceSet_nonempty_of_connected connected_triangleLeafGraph
  rcases x with (u | e) | (v | w)
  · rw [toNat_eccent_centralVertexEdgeJoin_inl_inl _ _ h₁ u]; split_ifs <;> simp
  · rw [toNat_eccent_centralVertexEdgeJoin_inl_inr _ _ h₁ e]; split_ifs <;> simp
  · exact Or.inr (toNat_eccent_centralVertexEdgeJoin_inr_inl _ _ h₁ v)
  · exact Or.inr (toNat_eccent_centralVertexEdgeJoin_inr_inr _ _ h₁ w)

private lemma ga_two_three_lt_one : (2 * Real.sqrt ((2 : ℝ) * 3)) / ((2 : ℝ) + 3) < 1 := by
  have hsq : Real.sqrt 6 < 5 / 2 := by
    rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * 3 = 6 by norm_num]; linarith

private lemma two_thirds_lt_abc_two_three :
    (2 / 3 : ℝ) < Real.sqrt (((2 : ℝ) + 3 - 2) / ((2 : ℝ) * 3)) := by
  rw [show ((2 : ℝ) + 3 - 2) / ((2 : ℝ) * 3) = 1 / 2 by norm_num,
    show (2 / 3 : ℝ) = Real.sqrt ((2 / 3 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Compiling counterexample on `G₁ = triangleLeafGraph` (`Fin 4` paw graph) and `G₂ = G₃ = ⊤`
(`K₂`): all three factor graphs and their central vertex-edge join are connected and `G₁` is not
triangle-free, yet Equation (11) fails at `.inl (.inl 3)` and `.inl (.inr ⟨s(2, 3), _⟩)`, and all
eight "otherwise" formulas in Theorems 3.2–3.5 fail. -/
theorem triangleLeafGraph_centralVertexEdgeJoin_erratum_counterexample :
    let K₂ : SimpleGraph (Fin 2) := ⊤
    let H := centralVertexEdgeJoin triangleLeafGraph K₂ K₂
    let n₁ : ℝ := Fintype.card (Fin 4)
    let m₁ : ℝ := #triangleLeafGraph.edgeFinset
    let n₂ : ℝ := Fintype.card (Fin 2)
    let m₂ : ℝ := #K₂.edgeFinset
    let n₃ : ℝ := Fintype.card (Fin 2)
    let m₃ : ℝ := #K₂.edgeFinset
    triangleLeafGraph.Connected ∧ K₂.Connected ∧ H.Connected ∧ ¬triangleLeafGraph.CliqueFree 3 ∧
      (H.eccent (.inl (.inl 3))).toNat ≠ 3 ∧
      (H.eccent (.inl (.inr ⟨s(2, 3), triangleLeafGraph_adj_two_three⟩))).toNat ≠ 3 ∧
      eccentricConnectivityIndex H ≠
        3 * n₁ ^ 2 + 6 * n₁ * n₂ + 6 * m₁ * n₃ - 3 * n₁ + 6 * (m₁ + m₂ + m₃) ∧
      connectiveEccentricityIndex H ≠
        (n₁ ^ 2 + 2 * (n₁ * n₂ + m₁ * n₃) - n₁ + 2 * (m₁ + m₂ + m₃)) / 3 ∧
      totalEccentricityIndex H ≠ 3 * (n₁ + n₂ + n₃ + m₁) ∧
      averageEccentricity H ≠ 3 ∧
      firstEccentricZagrebIndex H ≠ 9 * (n₁ + n₂ + n₃ + m₁) ∧
      secondEccentricZagrebIndex H ≠
        9 * (m₁ + m₂ + m₃ + n₁ * n₂ + m₁ * n₃ + (n₁ ^ 2 - n₁) / 2) ∧
      eccentricGeometricArithmeticIndex H ≠
        m₁ + m₂ + m₃ + n₁ * n₂ + m₁ * n₃ + (n₁ ^ 2 - n₁) / 2 ∧
      eccentricAtomBondConnectivityIndex H ≠
        (2 / 3) * (m₁ + m₂ + m₃ + n₁ * n₂ + m₁ * n₃) + n₁ * (n₁ - 1) / 3 := by
  dsimp only
  have h₁ := forall_incidenceSet_nonempty_of_connected connected_triangleLeafGraph
  have hdeg_sum : ∑ x, (pawJoin.degree x : ℝ) = 56 := by
    have h2 := pawJoin.sum_degrees_eq_twice_card_edges
    rw [card_edgeFinset_pawJoin] at h2; exact_mod_cast h2
  have hdeg3 : pawJoin.degree (.inl (.inl 3)) = 5 := by
    rw [degree_centralVertexEdgeJoin_inl_inl]; decide
  let x₀ : (Fin 4 ⊕ triangleLeafGraph.edgeSet) ⊕ (Fin 2 ⊕ Fin 2) := .inl (.inl 3)
  let y₀ : (Fin 4 ⊕ triangleLeafGraph.edgeSet) ⊕ (Fin 2 ⊕ Fin 2) := .inr (.inl 0)
  have he₀_mem : s(x₀, y₀) ∈ pawJoin.edgeFinset := pawJoin.mem_edgeFinset.mpr (by simp [x₀, y₀])
  have hx₀_ecc : (pawJoin.eccent x₀).toNat = 2 := toNat_eccent_pawJoin_inl_inl_three
  have hy₀_ecc : (pawJoin.eccent y₀).toNat = 3 :=
    toNat_eccent_centralVertexEdgeJoin_inr_inl _ _ h₁ 0
  have hecc_le : ∀ x, ((pawJoin.eccent x).toNat : ℝ) ≤ 3 := fun x ↦ by
    rcases toNat_eccent_pawJoin_two_or_three x with h | h <;> norm_num [h]
  have hecc_pos : ∀ x, (0 : ℝ) < ((pawJoin.eccent x).toNat : ℝ) := fun x ↦ by
    rcases toNat_eccent_pawJoin_two_or_three x with h | h <;> norm_num [h]
  have h_ec_lt : eccentricConnectivityIndex pawJoin < 168 := by
    rw [eccentricConnectivityIndex_def, show (168 : ℝ) = ∑ x, (pawJoin.degree x : ℝ) * 3 by
      rw [← Finset.sum_mul, hdeg_sum]; norm_num]
    exact Finset.sum_lt_sum
      (fun x _ ↦ mul_le_mul_of_nonneg_left (hecc_le x) (Nat.cast_nonneg _))
      ⟨x₀, Finset.mem_univ _, by norm_num [x₀, hdeg3, hx₀_ecc]⟩
  have h_ce_gt : (56 / 3 : ℝ) < connectiveEccentricityIndex pawJoin := by
    rw [connectiveEccentricityIndex_def, show (56 / 3 : ℝ) = ∑ x, (pawJoin.degree x : ℝ) / 3 by
      rw [← Finset.sum_div, hdeg_sum]]
    exact Finset.sum_lt_sum
      (fun x _ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hecc_pos x) (hecc_le x))
      ⟨x₀, Finset.mem_univ _, by norm_num [x₀, hdeg3, hx₀_ecc]⟩
  have h_tot_lt : totalEccentricityIndex pawJoin < 36 := by
    rw [totalEccentricityIndex_def, show (36 : ℝ) = ∑ _x :
      (Fin 4 ⊕ triangleLeafGraph.edgeSet) ⊕ (Fin 2 ⊕ Fin 2), (3 : ℝ) by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_verts_pawJoin]; norm_num]
    exact Finset.sum_lt_sum (fun x _ ↦ hecc_le x)
      ⟨x₀, Finset.mem_univ _, by norm_num [hx₀_ecc]⟩
  have h_avg_lt : averageEccentricity pawJoin < 3 := by
    rw [averageEccentricity_def, card_verts_pawJoin]; linarith
  have h_m1_lt : firstEccentricZagrebIndex pawJoin < 108 := by
    rw [firstEccentricZagrebIndex_def, show (108 : ℝ) = ∑ _x :
      (Fin 4 ⊕ triangleLeafGraph.edgeSet) ⊕ (Fin 2 ⊕ Fin 2), (9 : ℝ) by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_verts_pawJoin]; norm_num]
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ _, by norm_num [hx₀_ecc]⟩
    rcases toNat_eccent_pawJoin_two_or_three x with h | h <;> norm_num [h]
  have h_m2_lt : secondEccentricZagrebIndex pawJoin < 252 := by
    rw [secondEccentricZagrebIndex_def, show (252 : ℝ) = ∑ _e ∈ pawJoin.edgeFinset, (9 : ℝ) by
      rw [Finset.sum_const, nsmul_eq_mul, card_edgeFinset_pawJoin]; norm_num]
    refine Finset.sum_lt_sum (fun e _ ↦ ?_)
      ⟨s(x₀, y₀), he₀_mem, by dsimp only [Sym2.lift_mk]; norm_num [hx₀_ecc, hy₀_ecc]⟩
    induction e using Sym2.ind with | _ u v =>
      rcases toNat_eccent_pawJoin_two_or_three u with hu | hu <;>
        rcases toNat_eccent_pawJoin_two_or_three v with hv | hv <;> norm_num [hu, hv]
  have h_ga_lt : eccentricGeometricArithmeticIndex pawJoin < 28 := by
    rw [eccentricGeometricArithmeticIndex_def, show (28 : ℝ) = ∑ _e ∈ pawJoin.edgeFinset, (1 : ℝ) by
      rw [Finset.sum_const, nsmul_eq_mul, card_edgeFinset_pawJoin]; norm_num]
    refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨s(x₀, y₀), he₀_mem,
      by dsimp only [Sym2.lift_mk]; rw [hx₀_ecc, hy₀_ecc]; exact_mod_cast ga_two_three_lt_one⟩
    induction e using Sym2.ind with | _ u v =>
      dsimp only [Sym2.lift_mk]
      rcases toNat_eccent_pawJoin_two_or_three u with hu | hu <;>
        rcases toNat_eccent_pawJoin_two_or_three v with hv | hv <;>
        simp only [hu, hv, Nat.cast_ofNat]
      · exact ga_eval_two_two.le
      · exact ga_two_three_lt_one.le
      · rw [mul_comm (3 : ℝ) 2, add_comm (3 : ℝ) 2]; exact ga_two_three_lt_one.le
      · exact ga_eval_three_three.le
  have h_abc_gt : (56 / 3 : ℝ) < eccentricAtomBondConnectivityIndex pawJoin := by
    rw [eccentricAtomBondConnectivityIndex_def, show (56 / 3 : ℝ) = ∑ _e ∈ pawJoin.edgeFinset,
      (2 / 3 : ℝ) by rw [Finset.sum_const, nsmul_eq_mul, card_edgeFinset_pawJoin]; norm_num]
    refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨s(x₀, y₀), he₀_mem, by
      dsimp only [Sym2.lift_mk]; rw [hx₀_ecc, hy₀_ecc]; exact_mod_cast two_thirds_lt_abc_two_three⟩
    induction e using Sym2.ind with | _ u v =>
      dsimp only [Sym2.lift_mk]
      rcases toNat_eccent_pawJoin_two_or_three u with hu | hu <;>
        rcases toNat_eccent_pawJoin_two_or_three v with hv | hv <;>
        simp only [hu, hv, Nat.cast_ofNat]
      · rw [abc_eval_two_two, ← abc_eval_two_three]; exact two_thirds_lt_abc_two_three.le
      · exact two_thirds_lt_abc_two_three.le
      · rw [add_comm (3 : ℝ) 2, mul_comm (3 : ℝ) 2]; exact two_thirds_lt_abc_two_three.le
      · exact abc_eval_three_three.ge
  refine ⟨connected_triangleLeafGraph, connected_top, connected_centralVertexEdgeJoin h₁,
    not_cliqueFree_three_triangleLeafGraph, by simp [toNat_eccent_pawJoin_inl_inl_three],
    by simp [toNat_eccent_pawJoin_inl_inr_pendant], ?_, ?_, ?_, h_avg_lt.ne, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [card_edgeFinset_triangleLeafGraph, card_edgeFinset_top_fin_two, Fintype.card_fin,
      Nat.cast_ofNat, Nat.cast_one]; linarith

end Counterexample

end Papers.arxiv_2210_01497
