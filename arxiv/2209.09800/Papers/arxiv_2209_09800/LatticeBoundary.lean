module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09800.HexagonIsoperimetric
public import Papers.arxiv_2209_09800.PlaneFaces
public import Papers.arxiv_2209_09800.PlanarGeometry
public import Papers.arxiv_2209_09800.TriangularLattice

import PaperLib.Geometry.Polygon.InteriorSector
import PaperLib.Geometry.Polygon.Pick
import PaperLib.Geometry.Polygon.SignedArea
import PaperLib.Geometry.Polygon.SimplePick
import PaperLib.Topology.JordanCurve.Enclosure

/-!
# Subgraph Outer-Boundary Separation and Lattice-Component Boundary Lower Bounds

Subgraph outer-boundary face separation (`exists_outside_innerFace_of_mem_subgraph_outerCycle`)
and the geometric boundary lower bound `\label{lattice-boundary}`
(`matchstickPhi_le_outerLength_of_liesOnTriangularLattice`) for $2$-connected matchstick graphs
lying on a triangular lattice, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_09800.exists_outside_innerFace_of_mem_subgraph_outerCycle`
- `Papers.arxiv_2209_09800.matchstickPhi_le_outerLength_of_liesOnTriangularLattice`
- `Papers.arxiv_2209_09800.matchstickPhi_natCard_le_outerLength_of_liesOnTriangularLattice`

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Claim 7 (`\label{lattice-boundary}`, `main.tex:338–347`):
  `matchstickPhi_le_outerLength_of_liesOnTriangularLattice` and
  `matchstickPhi_natCard_le_outerLength_of_liesOnTriangularLattice`, established via Pick's theorem
  on the sheared integer lattice together with the hexagon-constrained isoperimetric inequality
  `eight_sqrt_three_mul_area_le` at `b_* = 0`.
- Section 2.5 (`main.tex:384, 518`):
  `exists_outside_innerFace_of_mem_subgraph_outerCycle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open AlgebraicGeometry EuclideanGeometry Function MeasureTheory Set SimpleGraph Topology
open scoped EuclideanGeometry RealInnerProductSpace unitInterval

/-! ### 1. Outside inner face along an interior boundary edge of a 2-connected subgraph -/

section SubgraphOutsideFace

private lemma val_finRotate_eq_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ k => rw [finRotate_apply, Fin.val_add]; simp

private lemma inner_planeToComplexL2_symm_neg_I_mul_self (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪planeToComplexL2.symm (-(Complex.I * planeToComplexL2 w)), w⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [planeToComplexL2_symm_apply_zero, planeToComplexL2_symm_apply_one,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, planeToComplexL2_re, planeToComplexL2_im, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  ring

private lemma norm_planeToComplexL2_symm_neg_I_mul (w : EuclideanSpace ℝ (Fin 2)) :
    ‖planeToComplexL2.symm (-(Complex.I * planeToComplexL2 w))‖ = ‖w‖ := by
  rw [LinearIsometryEquiv.norm_map, norm_neg, norm_mul, Complex.norm_I, one_mul,
    LinearIsometryEquiv.norm_map]

private lemma notMem_segment_midpoint_add_pos_normal {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : p₁ ≠ p₂) {h : ℝ} (hh : 0 < h) :
    ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) +
        h • planeToComplexL2.symm (-(Complex.I * planeToComplexL2 (p₂ - p₁))) ∉
      segment ℝ p₁ p₂ := by
  let dirR := planeToComplexL2.symm (-(Complex.I * planeToComplexL2 (p₂ - p₁)))
  rintro ⟨c₁, c₂, _, _, hc12, hEq⟩
  have hdiff : h • dirR = (c₂ - 1 / 2) • (p₂ - p₁) := by
    have hsum : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) + h • dirR = c₁ • p₁ + c₂ • p₂ :=
      hEq.symm
    have hc1 : c₁ - 1 / 2 = -(c₂ - 1 / 2) := by linarith
    calc
      h • dirR = (c₁ • p₁ + c₂ • p₂) - ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) := by
        rw [← hsum]; abel
      _ = (c₁ - 1 / 2) • p₁ + (c₂ - 1 / 2) • p₂ := by
        rw [sub_smul, sub_smul]; abel
      _ = (-(c₂ - 1 / 2)) • p₁ + (c₂ - 1 / 2) • p₂ := by rw [hc1]
      _ = (c₂ - 1 / 2) • (p₂ - p₁) := by rw [neg_smul, smul_sub]; abel
  have hinner : ⟪h • dirR, dirR⟫ = ⟪(c₂ - 1 / 2) • (p₂ - p₁), dirR⟫ :=
    congrArg (⟪·, dirR⟫) hdiff
  rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq] at hinner
  have h0 := inner_planeToComplexL2_symm_neg_I_mul_self (p₂ - p₁)
  rw [real_inner_comm] at h0
  rw [h0, mul_zero, norm_planeToComplexL2_symm_neg_I_mul] at hinner
  have hpos : 0 < ‖p₂ - p₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hh0 : h = 0 := (mul_eq_zero.mp hinner).resolve_right hpos.ne'
  exact hh.ne' hh0

private lemma isSimpleCycle_lift_subgraph {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {Γ : List V} (hΓ : ChenYuPlanar.IsSimpleCycle G Γ) (hsub : cycleSubgraph G Γ ≤ H) :
    ∃ Γ_H : List H.verts,
      Γ_H.map Subtype.val = Γ ∧ ChenYuPlanar.IsSimpleCycle H.coe Γ_H := by
  have hverts : ∀ x ∈ Γ, x ∈ H.verts := fun x hx ↦
    hsub.1 (by rw [cycleSubgraph_verts]; exact hx)
  let Γ_H : List H.verts := Γ.attach.map fun x ↦ ⟨x.1, hverts x.1 x.2⟩
  have hmap : Γ_H.map Subtype.val = Γ := by
    dsimp only [Γ_H]
    rw [List.map_map]
    simp
  have hnodup : Γ_H.Nodup := (hmap ▸ hΓ.1).of_map Subtype.val
  have hlen : Γ_H.length = Γ.length := by
    have := congrArg List.length hmap
    simpa only [List.length_map] using this
  have h3 : 3 ≤ Γ_H.length := hlen ▸ hΓ.2.1
  have hget : ∀ (i : ℕ) (hi : i < Γ_H.length),
      (Γ_H[i]'hi).1 = Γ[i]'(hlen ▸ hi) := fun i hi ↦ by
    have hmem := List.getElem_of_eq hmap (i := i) (by rw [List.length_map]; exact hi)
    rwa [List.getElem_map] at hmem
  refine ⟨Γ_H, hmap, hnodup, h3, fun i hi ↦ ?_⟩
  have hi' : i < Γ.length := hlen ▸ hi
  have hnext_H : (i + 1) % Γ_H.length < Γ_H.length := Nat.mod_lt _ (by omega)
  have hnext : (i + 1) % Γ.length < Γ.length := Nat.mod_lt _ (by omega)
  have hmod : (i + 1) % Γ_H.length = (i + 1) % Γ.length := by rw [hlen]
  have hval_i : (Γ_H[i]'hi).1 = Γ[i]'hi' := hget i hi
  have hval_n : (Γ_H[(i + 1) % Γ_H.length]'hnext_H).1 = Γ[(i + 1) % Γ.length]'hnext := by
    simpa only [hmod] using hget ((i + 1) % Γ_H.length) hnext_H
  have hadjG : G.Adj (Γ[i]'hi') (Γ[(i + 1) % Γ.length]'hnext) := hΓ.2.2 i hi'
  have hedge : s(Γ[i]'hi', Γ[(i + 1) % Γ.length]'hnext) ∈ ChenYuPlanar.cycleEdgeSet Γ :=
    ⟨i, hi', rfl⟩
  have hadjC : (cycleSubgraph G Γ).Adj (Γ[i]'hi') (Γ[(i + 1) % Γ.length]'hnext) :=
    (cycleSubgraph_adj G Γ).mpr ⟨hadjG, hedge⟩
  change H.Adj (Γ_H[i]'hi).1 (Γ_H[(i + 1) % Γ_H.length]'hnext_H).1
  rw [hval_i, hval_n]
  exact hsub.2 hadjC

private lemma cycleCurve_lift_eq {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {p : V → EuclideanSpace ℝ (Fin 2)} {Γ : List V} {Γ_H : List H.verts}
    (hΓ : ChenYuPlanar.IsSimpleCycle G Γ) (hΓ_H : ChenYuPlanar.IsSimpleCycle H.coe Γ_H)
    (hmap : Γ_H.map Subtype.val = Γ) :
    ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ (p ∘ Subtype.val))
        (fun u v (_ : H.coe.Adj u v) ↦ straightLineArc (p ∘ Subtype.val) u v) Γ_H =
      ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) Γ := by
  have hlen : Γ_H.length = Γ.length := by
    have := congrArg List.length hmap
    simpa only [List.length_map] using this
  have hget : ∀ (k : ℕ) (hk : k < Γ_H.length),
      (Γ_H[k]'hk).1 = Γ[k]'(hlen ▸ hk) := fun k hk ↦ by
    have hmem := List.getElem_of_eq hmap (i := k) (by rw [List.length_map]; exact hk)
    rwa [List.getElem_map] at hmem
  have hpos : 0 < Γ.length := hΓ.length_pos
  have hpos_H : 0 < Γ_H.length := hlen ▸ hpos
  ext z
  rw [ChenYuPlanar.mem_cycleCurve_iff, ChenYuPlanar.mem_cycleCurve_iff]
  constructor
  · rintro ⟨u, v, huv, ⟨k, hk, heq⟩, hz⟩
    rw [range_straightLineArc] at hz
    have hk' : k < Γ.length := hlen ▸ hk
    have hnext_H : (k + 1) % Γ_H.length < Γ_H.length := Nat.mod_lt _ hpos_H
    have hnext : (k + 1) % Γ.length < Γ.length := Nat.mod_lt _ hpos
    have hmod : (k + 1) % Γ_H.length = (k + 1) % Γ.length := by rw [hlen]
    have heq' : s(u.1, v.1) = s(Γ[k]'hk', Γ[(k + 1) % Γ.length]'hnext) := by
      have hm := congrArg (Sym2.map Subtype.val) heq
      simp only [Sym2.map_mk] at hm
      rw [hget k hk, hget ((k + 1) % Γ_H.length) hnext_H] at hm
      simpa only [hmod] using hm
    refine ⟨u.1, v.1, H.adj_sub huv, ⟨k, hk', heq'⟩, ?_⟩
    rwa [range_straightLineArc]
  · rintro ⟨u, v, _, ⟨k, hk, heq⟩, hz⟩
    rw [range_straightLineArc] at hz
    have hkH : k < Γ_H.length := hlen.symm ▸ hk
    have hnext_H : (k + 1) % Γ_H.length < Γ_H.length := Nat.mod_lt _ hpos_H
    have hmod : (k + 1) % Γ_H.length = (k + 1) % Γ.length := by rw [hlen]
    let uH := Γ_H[k]'hkH
    let vH := Γ_H[(k + 1) % Γ_H.length]'hnext_H
    have hadjH : H.coe.Adj uH vH := hΓ_H.2.2 k hkH
    have heq_sub : s(uH.1, vH.1) = s(u, v) := by
      dsimp only [uH, vH]
      rw [hget k hkH, hget ((k + 1) % Γ_H.length) hnext_H]
      simpa only [hmod] using heq.symm
    have hseg :
        segment ℝ (p u) (p v) = segment ℝ ((p ∘ Subtype.val) uH) ((p ∘ Subtype.val) vH) := by
      rcases Sym2.eq_iff.mp heq_sub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Function.comp_apply, h1, h2]
      · simp only [Function.comp_apply, h1, h2, segment_symm]
    refine ⟨uH, vH, hadjH, ⟨k, hkH, rfl⟩, ?_⟩
    rw [range_straightLineArc, ← hseg]
    exact hz

/-- **Outside inner face along a subgraph outer-boundary edge (`main.tex:384, 518`)**:
if `e` lies on the outer cycle of a $2$-connected subgraph's face decomposition `D_H` but not on
the outer cycle of `D`, then there exists an inner face `Γ ∈ D.innerFaces` containing `e` that
is not contained in `H`. -/
theorem exists_outside_innerFace_of_mem_subgraph_outerCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (D : MatchstickFaceDecomp G p)
    {H : G.Subgraph} (D_H : MatchstickFaceDecomp H.coe (p ∘ Subtype.val))
    {e : Sym2 V}
    (heH : e ∈ Sym2.map Subtype.val '' ChenYuPlanar.cycleEdgeSet D_H.outerCycle)
    (heNotOut : e ∉ ChenYuPlanar.cycleEdgeSet D.outerCycle) :
    ∃ Γ ∈ D.innerFaces, e ∈ ChenYuPlanar.cycleEdgeSet Γ ∧ ¬ (cycleSubgraph G Γ ≤ H) := by
  classical
  obtain ⟨eH, ⟨k, hk, heH_eq⟩, rfl⟩ := heH
  set C_H := D_H.outerCycle
  have hH_cyc : ChenYuPlanar.IsSimpleCycle H.coe C_H := D_H.outer_isOuterCycle.cycle
  have : NeZero C_H.length := neZero_length_of_isSimpleCycle hH_cyc
  let i₀ : Fin C_H.length := ⟨k, hk⟩
  let uH : H.verts := C_H[i₀.1]'i₀.2
  let vH : H.verts := C_H[(finRotate C_H.length i₀).1]'(finRotate C_H.length i₀).2
  have heH_uv : eH = s(uH, vH) := by
    have hmod := val_finRotate_eq_mod hH_cyc.length_pos i₀
    simpa only [uH, vH, hmod] using heH_eq
  let poly_H : Polygon ℂ C_H.length :=
    (cyclePolygon (p ∘ Subtype.val) C_H).map planeToComplexL2
  have hpoly_H_simple : poly_H.IsSimple ℝ := D_H.isSimple_outerCycle.map_planeToComplexL2
  have hpoly_H_bdry :
      poly_H.boundary ℝ =
        ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ (p ∘ Subtype.val))
          (fun u v (_ : H.coe.Adj u v) ↦ straightLineArc (p ∘ Subtype.val) u v) C_H := by
    dsimp only [poly_H]
    rw [← Polygon.image_planeToComplexL2_boundary,
      D_H.matchstick.image_planeToComplexL2_boundary_cyclePolygon hH_cyc]
  have hchoice :
      ∃ (poly₀ : Polygon ℂ C_H.length) (i : Fin C_H.length) (a b : V),
        poly₀.IsPositivelyOriented ∧
        poly₀.boundary ℝ = poly_H.boundary ℝ ∧
        Sym2.map Subtype.val eH = s(a, b) ∧
        G.Adj a b ∧
        poly₀ i = planeToComplexL2 (p a) ∧
        poly₀ (finRotate C_H.length i) = planeToComplexL2 (p b) := by
    have huv_H : H.coe.Adj uH vH := by
      simpa only [uH, vH, val_finRotate_eq_mod hH_cyc.length_pos i₀] using hH_cyc.2.2 k hk
    have huv_G : G.Adj uH.1 vH.1 := H.adj_sub huv_H
    rcases hpoly_H_simple.isPositivelyOriented_or_reverse with hpos | hrev
    · refine ⟨poly_H, i₀, uH.1, vH.1, hpos, rfl, ?_, huv_G, ?_, ?_⟩
      · rw [heH_uv]; rfl
      · simp [poly_H, uH]
      · simp [poly_H, vH]
    · let j : Fin C_H.length := -(finRotate C_H.length i₀)
      refine ⟨poly_H.reverse, j, vH.1, uH.1, hrev, Polygon.boundary_reverse poly_H, ?_,
        huv_G.symm, ?_, ?_⟩
      · rw [heH_uv, Sym2.map_mk, Sym2.eq_swap]
      · simp [poly_H, j, vH]
      · have hrot : finRotate C_H.length j = -i₀ := by
          simpa only [j] using Fin.finRotate_neg_finRotate i₀
        rw [Polygon.reverse_apply, hrot, neg_neg]
        simp [poly_H, uH]
  obtain ⟨poly₀, i, a, b, hpoly₀, hbd_eq, he_ab, hab_G, ha_eq, hb_eq⟩ := hchoice
  have heNotOut_ab : s(a, b) ∉ ChenYuPlanar.cycleEdgeSet D.outerCycle := by
    rwa [← he_ab]
  let midR : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b
  let mid : ℂ := planeToComplexL2 midR
  let dir : ℂ := -(Complex.I * poly₀.outVec i)
  let dirR : EuclideanSpace ℝ (Fin 2) := planeToComplexL2.symm dir
  have hmid_eq : poly₀.edgePath ℝ i (1 / 2) = mid := by
    rw [Polygon.edgePath, AffineMap.lineMap_apply_module, ha_eq, hb_eq]
    simp only [mid, midR, map_add, map_smul]
    norm_num
  have hdirR_eq : dirR = planeToComplexL2.symm (-(Complex.I * planeToComplexL2 (p b - p a))) := by
    dsimp only [dirR, dir]
    rw [Polygon.outVec_def, hb_eq, ha_eq, ← map_sub]
  have hmidR_open : midR ∈ openSegment ℝ (p a) (p b) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmid_arc : mid ∈ straightLineArc p a b '' Ioo (0 : unitInterval) 1 := by
    refine ⟨⟨1 / 2, by norm_num⟩, ⟨Subtype.mk_lt_mk.mpr (by norm_num),
      Subtype.mk_lt_mk.mpr (by norm_num)⟩, ?_⟩
    rw [straightLineArc_apply, AffineMap.lineMap_apply_module]
    simp only [mid, midR]
    norm_num
  have hev_out_H : ∀ᶠ h : ℝ in 𝓝[>] 0,
      mid + h • dir ∉ TauCeti.filledHull (poly₀.boundary ℝ) := by
    have h0 := hpoly₀.right_eventually_notMem_filledHull i (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    refine h0.mono fun h hh ↦ ?_
    rw [hmid_eq, sub_eq_add_neg, ← smul_neg] at hh
    exact hh
  have hev_in_G : ∀ᶠ h : ℝ in 𝓝[>] 0,
      mid + h • dir ∈ TauCeti.jordanInside (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) D.outerCycle) := by
    have hmid_in : mid ∈ TauCeti.jordanInside (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) D.outerCycle) :=
      D.outer_isOuterCycle.edge_image_Ioo_subset_jordanInside hab_G heNotOut_ab hmid_arc
    have hopen : IsOpen (TauCeti.jordanInside (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) D.outerCycle)) :=
      D.outer_isOuterCycle.isJordanCurve.isOpen_jordanInside
    have hcont : Continuous fun h : ℝ ↦ mid + h • dir := by fun_prop
    exact nhdsWithin_le_nhds
      (hcont.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (show mid + (0 : ℝ) • dir ∈ _ by simpa using hmid_in)))
  have hev_avoid_seg : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x y : V, G.Adj x y → midR + h • dirR ∉ segment ℝ (p x) (p y) := by
    have hadj_ev : ∀ e' : {xy : V × V // G.Adj xy.1 xy.2},
        ∀ᶠ h : ℝ in 𝓝[>] 0,
          midR + h • dirR ∉ segment ℝ (p e'.1.1) (p e'.1.2) := by
      rintro ⟨⟨x, y⟩, hxy⟩
      by_cases hsame : s(x, y) = s(a, b)
      · have hseg : segment ℝ (p x) (p y) = segment ℝ (p a) (p b) := by
          rcases Sym2.eq_iff.mp hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, segment_symm]
        refine Filter.eventually_iff_exists_mem.mpr ⟨Ioi 0, self_mem_nhdsWithin, fun h hh ↦ ?_⟩
        rw [hseg, hdirR_eq]
        exact notMem_segment_midpoint_add_pos_normal (D.matchstick.injective.ne hab_G.ne) hh
      · have hmid_not : midR ∉ segment ℝ (p x) (p y) := by
          intro hmem
          obtain ⟨w, _, hpw⟩ := D.matchstick.segment_inter_subset hab_G hxy (Ne.symm hsame)
            ⟨openSegment_subset_segment ℝ _ _ hmidR_open, hmem⟩
          exact D.matchstick.vertex_notMem_openSegment hab_G w (hpw ▸ hmidR_open)
        have hclosed : IsClosed (segment ℝ (p x) (p y)) := by
          rw [← convexHull_pair]
          exact ((Set.toFinite ({p x, p y} : Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull
            ℝ).isClosed
        have hcont : Continuous fun h : ℝ ↦ midR + h • dirR := by fun_prop
        exact nhdsWithin_le_nhds
          (hcont.continuousAt.preimage_mem_nhds
            (hclosed.isOpen_compl.mem_nhds (show midR + (0 : ℝ) • dirR ∈ _ by
              simpa using hmid_not)))
    exact (Filter.eventually_all.mpr hadj_ev).mono fun h hh x y hxy ↦ hh ⟨(x, y), hxy⟩
  have hcomb := hev_out_H.and (hev_in_G.and hev_avoid_seg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hcomb
  let h_seq : ℕ → ℝ := fun m ↦ (δ / 2) / ((m : ℝ) + 1)
  have hseq_prop : ∀ m : ℕ,
      (mid + h_seq m • dir ∉ TauCeti.filledHull (poly₀.boundary ℝ)) ∧
      (mid + h_seq m • dir ∈ TauCeti.jordanInside (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) D.outerCycle)) ∧
      (∀ x y : V, G.Adj x y → midR + h_seq m • dirR ∉ segment ℝ (p x) (p y)) := fun m ↦ by
    have hm_pos : 0 < h_seq m := by dsimp [h_seq]; positivity
    have hm_lt : h_seq m < δ := by
      dsimp [h_seq]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      calc (δ / 2) / ((m : ℝ) + 1) ≤ (δ / 2) / 1 := div_le_div_of_nonneg_left (by positivity)
            zero_lt_one hm1
        _ = δ / 2 := div_one _
        _ < δ := half_lt_self hδ_pos
    exact hδ ⟨by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hm_pos]
      exact hm_lt, hm_pos⟩
  let z_seq : ℕ → ℂ := fun m ↦ mid + h_seq m • dir
  let zR_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ midR + h_seq m • dirR
  have hzR_eq : ∀ m : ℕ, planeToComplexL2.symm (z_seq m) = zR_seq m := fun m ↦ by
    simp only [z_seq, zR_seq, mid, dirR, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hz_out_enc : ∀ m : ℕ, zR_seq m ∈ (cyclePolygon p D.outerCycle).enclosedRegion := fun m ↦ by
    rw [D.matchstick.enclosedRegion_cyclePolygon D.outer_isOuterCycle.cycle, mem_preimage,
      ← hzR_eq m, LinearIsometryEquiv.apply_symm_apply]
    exact TauCeti.jordanInside_subset_filledHull _ (hseq_prop m).2.1
  have hex_face : ∀ m : ℕ, ∃ Γ ∈ D.innerFaces, zR_seq m ∈ (cyclePolygon p Γ).enclosedRegion :=
    fun m ↦ by
    have hm := hz_out_enc m
    rw [D.enclosed_eq_biUnion, mem_iUnion₂] at hm
    rcases hm with ⟨Γ, hΓ_mem, hmem⟩
    exact ⟨Γ, hΓ_mem, hmem⟩
  let g : ℕ → ↥(D.innerFaces : Set (List V)) := fun m ↦
    ⟨Classical.choose (hex_face m), (Classical.choose_spec (hex_face m)).1⟩
  obtain ⟨Γ₀, hΓ₀_inf⟩ := Finite.exists_infinite_fiber g
  let Γ : List V := Γ₀.1
  have hΓ : Γ ∈ D.innerFaces := Γ₀.2
  have hS_inf : (g ⁻¹' {Γ₀}).Infinite := Set.infinite_coe_iff.mp hΓ₀_inf
  have hS_mem : ∀ m ∈ g ⁻¹' {Γ₀}, zR_seq m ∈ (cyclePolygon p Γ).enclosedRegion := fun m hm ↦ by
    have hgm : g m = Γ₀ := hm
    have hg_eq : (Classical.choose (hex_face m)) = Γ := congrArg Subtype.val hgm
    rw [← hg_eq]
    exact (Classical.choose_spec (hex_face m)).2
  obtain ⟨m₀, hm₀⟩ := hS_inf.nonempty
  have hm₀_open : zR_seq m₀ ∈ (cyclePolygon p Γ).openEnclosedRegion := by
    rcases (Polygon.mem_enclosedRegion_iff.mp (hS_mem m₀ hm₀)) with hopen | hbd
    · exact hopen
    · exfalso
      obtain ⟨j, t, ht, hj_eq⟩ := Polygon.mem_boundary_iff.mp hbd
      have hj_seg : zR_seq m₀ ∈ (cyclePolygon p Γ).edgeSet ℝ j := ⟨t, ht, hj_eq⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment] at hj_seg
      simp only [cyclePolygon_apply] at hj_seg
      have hΓ_cyc := D.inner_isSimpleCycle Γ hΓ
      have hadj : G.Adj (Γ[j.1]'j.2)
          (Γ[(finRotate Γ.length j).1]'(finRotate Γ.length j).2) := by
        simpa only [val_finRotate_eq_mod hΓ_cyc.length_pos j] using hΓ_cyc.2.2 j.1 j.2
      exact (hseq_prop m₀).2.2 _ _ hadj hj_seg
  have hmidR_enc : midR ∈ (cyclePolygon p Γ).enclosedRegion := by
    have htend_h : Filter.Tendsto h_seq Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have htend_zR : Filter.Tendsto zR_seq Filter.atTop (𝓝 midR) := by
      have hcont : Continuous fun t : ℝ ↦ midR + t • dirR := by fun_prop
      simpa [zR_seq, Function.comp_def] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.comp htend_h
    rw [← (Polygon.isClosed_enclosedRegion (cyclePolygon p Γ)).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_zR ε hε
    obtain ⟨m, hmS, hm_gt⟩ := hS_inf.exists_gt N
    exact ⟨zR_seq m, hS_mem m hmS, by rw [_root_.dist_comm]; exact hN m hm_gt.le⟩
  have hmidR_not_open : midR ∉ (cyclePolygon p Γ).openEnclosedRegion :=
    disjoint_right.mp (D.inner_open_disjoint_segment Γ hΓ hab_G)
      (openSegment_subset_segment ℝ _ _ hmidR_open)
  have hmidR_bd : midR ∈ (cyclePolygon p Γ).boundary ℝ := by
    rcases Polygon.mem_enclosedRegion_iff.mp hmidR_enc with hopen | hbd
    · exact (hmidR_not_open hopen).elim
    · exact hbd
  obtain ⟨j, t, ht, hj_eq⟩ := Polygon.mem_boundary_iff.mp hmidR_bd
  have hj_seg : midR ∈ (cyclePolygon p Γ).edgeSet ℝ j := ⟨t, ht, hj_eq⟩
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hj_seg
  simp only [cyclePolygon_apply] at hj_seg
  have hΓ_cyc := D.inner_isSimpleCycle Γ hΓ
  let x := Γ[j.1]'j.2
  let y := Γ[(finRotate Γ.length j).1]'(finRotate Γ.length j).2
  have hxy_adj : G.Adj x y := by
    simpa only [x, y, val_finRotate_eq_mod hΓ_cyc.length_pos j] using hΓ_cyc.2.2 j.1 j.2
  have hxy_edge : s(x, y) ∈ ChenYuPlanar.cycleEdgeSet Γ := by
    refine ⟨j.1, j.2, ?_⟩
    simp only [x, y, val_finRotate_eq_mod hΓ_cyc.length_pos j]
  have he_mem_Γ : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet Γ := by
    by_cases hsame : s(x, y) = s(a, b)
    · rwa [← hsame]
    · exfalso
      obtain ⟨w, _, hpw⟩ := D.matchstick.segment_inter_subset hab_G hxy_adj (Ne.symm hsame)
        ⟨openSegment_subset_segment ℝ _ _ hmidR_open, hj_seg⟩
      exact D.matchstick.vertex_notMem_openSegment hab_G w (hpw ▸ hmidR_open)
  refine ⟨Γ, hΓ, he_ab ▸ he_mem_Γ, fun hsub ↦ ?_⟩
  obtain ⟨Γ_H, hmap, hΓ_H⟩ := isSimpleCycle_lift_subgraph hΓ_cyc hsub
  have hcurve_eq := cycleCurve_lift_eq (p := p) hΓ_cyc hΓ_H hmap
  have hsub_curve :
      ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ (p ∘ Subtype.val))
          (fun u v (_ : H.coe.Adj u v) ↦ straightLineArc (p ∘ Subtype.val) u v) Γ_H ⊆
        TauCeti.filledHull (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ (p ∘ Subtype.val))
          (fun u v (_ : H.coe.Adj u v) ↦ straightLineArc (p ∘ Subtype.val) u v) C_H) := by
    intro z hz
    rw [ChenYuPlanar.mem_cycleCurve_iff] at hz
    obtain ⟨u', v', huv', _, hzuv⟩ := hz
    exact D_H.outer_isOuterCycle.edge_subset_filledHull huv' hzuv
  have hsub_fh :
      TauCeti.filledHull (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
          (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) Γ) ⊆
        TauCeti.filledHull (poly₀.boundary ℝ) := by
    rw [hbd_eq, hpoly_H_bdry, ← hcurve_eq]
    exact TauCeti.subset_filledHull_iff.mp hsub_curve
  have hzm₀_in : z_seq m₀ ∈ TauCeti.filledHull (ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
      (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) Γ) := by
    have hm₀_fh : zR_seq m₀ ∈ (cyclePolygon p Γ).enclosedRegion := hS_mem m₀ hm₀
    rw [D.matchstick.enclosedRegion_cyclePolygon hΓ_cyc, mem_preimage, ← hzR_eq m₀,
      LinearIsometryEquiv.apply_symm_apply] at hm₀_fh
    exact hm₀_fh
  exact (hseq_prop m₀).1 (hsub_fh hzm₀_in)

end SubgraphOutsideFace

/-! ### 2. Claim 7 geometric boundary lower bound for 2-connected lattice drawings -/

section LatticeBoundary

private noncomputable def latticeShear :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0 + (1 / 2 : ℝ) * x 1, (Real.sqrt 3 / 2) * x 1]
  map_add' x y := by ext i; fin_cases i <;> (simp; ring)
  map_smul' c x := by ext i; fin_cases i <;> (simp; ring)
  invFun y := !₂[y 0 - y 1 / Real.sqrt 3, (2 / Real.sqrt 3) * y 1]
  left_inv x := by
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i
    · simp; field_simp [hs3]; ring
    · simp; field_simp [hs3]
  right_inv y := by
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i
    · simp; field_simp [hs3]; ring
    · simp; field_simp [hs3]

private lemma latticeShear_intToEuclidean (a : Fin 2 → ℤ) :
    latticeShear (intToEuclidean 2 a) =
      (a 0 : ℝ) • !₂[(1 : ℝ), 0] + (a 1 : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2] := by
  ext i; fin_cases i <;> (simp [latticeShear, intToEuclidean_apply]; ring)

private lemma det_latticeShear :
    LinearMap.det (latticeShear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Real.sqrt 3 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := latticeShear
  have hcomp := stdPlaneOrientation.areaForm_comp_linearMap L e₀ e₁
  have he : stdPlaneOrientation.areaForm e₀ e₁ = 1 := by
    simp [e₀, e₁, stdPlaneOrientation_areaForm_apply]
  have hL : stdPlaneOrientation.areaForm (L e₀) (L e₁) = Real.sqrt 3 / 2 := by
    simp [e₀, e₁, L, latticeShear, stdPlaneOrientation_areaForm_apply]
  rw [he, mul_one, hL] at hcomp
  exact hcomp.symm

private noncomputable def isometryEquivToAffineIsometryEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let f := isometryAffineMap e.isometry
  let fInv := isometryAffineMap e.symm.isometry
  let lin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearMap := f.linear
      invFun := fInv.linear
      left_inv := fun u ↦ by
        have h5 := f.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) u
        have h6 := fInv.map_vadd (e 0) (f.linear u)
        rw [vadd_eq_add, add_zero] at h5
        have he0 : f 0 = e 0 := by simp [f]
        have h7 : f.linear u +ᵥ e 0 = e u := by
          rw [← he0, ← h5]; simp [f]
        rw [h7] at h6
        have h8 : fInv (e u) = u := by simp [fInv]
        have h9 : fInv (e 0) = 0 := by simp [fInv]
        change fInv (e u) = fInv.linear (f.linear u) +ᵥ fInv (e 0) at h6
        rw [h8, h9, vadd_eq_add, add_zero] at h6
        exact h6.symm
      right_inv := fun v ↦ by
        have h5 := fInv.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) v
        have h6 := f.map_vadd (e.symm 0) (fInv.linear v)
        rw [vadd_eq_add, add_zero] at h5
        have he0 : fInv 0 = e.symm 0 := by simp [fInv]
        have h7 : fInv.linear v +ᵥ e.symm 0 = e.symm v := by
          rw [← he0, ← h5]; simp [fInv]
        rw [h7] at h6
        have h8 : f (e.symm v) = v := by simp [f]
        have h9 : f (e.symm 0) = 0 := by simp [f]
        change f (e.symm v) = f.linear (fInv.linear v) +ᵥ f (e.symm 0) at h6
        rw [h8, h9, vadd_eq_add, add_zero] at h6
        exact h6.symm }
  ⟨{ toFun := e
     invFun := e.symm
     left_inv := e.left_inv
     right_inv := e.right_inv
     linear := lin
     map_vadd' := fun p v ↦ by
       change e (v +ᵥ p) = f.linear v +ᵥ e p
       simpa [f] using f.map_vadd p v },
   fun u ↦ by
     have h5 := f.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) u
     simp only [f, isometryAffineMap_apply, vadd_eq_add, add_zero] at h5
     have hlin_eq : lin u = e u - e 0 := by
       change f.linear u = e u - e 0
       rw [h5, add_sub_cancel_right]
     rw [hlin_eq, ← dist_eq_norm, e.dist_eq, dist_zero_right]⟩

private lemma gcd_eq_one_of_unit_triangular_vec {d : Fin 2 → ℤ}
    (hd : (d 0, d 1) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))) :
    Int.gcd (d 0) (d 1) = 1 := by
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hd
  rcases hd with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    (rw [h0, h1]; decide)

private lemma isBounded_enclosedRegion {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    Bornology.IsBounded poly.enclosedRegion := by
  have hEq : poly.enclosedRegion =
      planeToComplexL2.symm '' TauCeti.filledHull ((poly.map planeToComplexL2).boundary ℝ) := by
    rw [Polygon.enclosedRegion_eq_preimage_filledHull]
    ext x
    simp only [mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨planeToComplexL2 x, hx, planeToComplexL2.symm_apply_apply x⟩,
      fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz⟩
  rw [hEq]
  exact planeToComplexL2.symm.lipschitzWith.isBounded_image
    (TauCeti.isBounded_filledHull.mpr (poly.map planeToComplexL2).isBounded_boundary)

/-- **Claim 7 geometric boundary lower bound (`\label{lattice-boundary}`, `main.tex:338–347`)**:
every finite $2$-connected matchstick face decomposition whose vertices lie on a triangular lattice
satisfies `√(12 |W| - 3) - 3 ≤ D_H.outerLength`. -/
theorem matchstickPhi_le_outerLength_of_liesOnTriangularLattice {W : Type*}
    {H : SimpleGraph W} {q : W → EuclideanSpace ℝ (Fin 2)}
    (D_H : MatchstickFaceDecomp H q)
    (hLat : LiesOnTriangularLattice (Set.range q)) :
    Real.sqrt (12 * (Nat.card W : ℝ) - 3) - 3 ≤ (D_H.outerLength : ℝ) := by
  obtain ⟨L, hL, hq_sub⟩ := liesOnTriangularLattice_iff.mp hLat
  obtain ⟨e, hL_eq⟩ := isTriangularLattice_iff.mp hL
  let eAff : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    isometryEquivToAffineIsometryEquiv e
  let φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    latticeShear.toAffineEquiv.trans eAff.toAffineEquiv
  let hShearHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := latticeShear.toEquiv
      continuous_toFun :=
        (latticeShear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2)).continuous_of_finiteDimensional
      continuous_invFun :=
        (latticeShear.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2)).continuous_of_finiteDimensional }
  let ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    e.toHomeomorph.symm.trans hShearHomeo.symm
  have hφ_eq : ∀ x, φ x = e (latticeShear x) := fun _ ↦ rfl
  have hψ_eq : ∀ x, ψ x = φ.symm x := fun x ↦ by
    have h : φ (ψ x) = x := by
      rw [hφ_eq]
      change e (latticeShear (latticeShear.symm (e.symm x))) = x
      simp
    calc
      ψ x = φ.symm (φ (ψ x)) := (φ.symm_apply_apply (ψ x)).symm
      _ = φ.symm x := by rw [h]
  let C := D_H.outerCycle
  have hC_cyc := D_H.outer_isOuterCycle.cycle
  have : NeZero C.length := neZero_length_of_isSimpleCycle hC_cyc
  let P : Polygon (EuclideanSpace ℝ (Fin 2)) C.length := cyclePolygon q C
  let Q : Polygon (EuclideanSpace ℝ (Fin 2)) C.length := P.map φ.symm
  have hP_simple : P.IsSimple ℝ := D_H.isSimple_outerCycle
  have hQ_simple : Q.IsSimple ℝ :=
    (P.isSimple_map_iff (R := ℝ) (f := φ.symm.toAffineMap) φ.symm.injective).mpr hP_simple
  have he_std : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ L →
      ∃ a : Fin 2 → ℤ, ψ x = intToEuclidean 2 a := fun {x} hxL ↦ by
    have hx_img : x ∈ e '' stdTriangularLattice := hL_eq ▸ hxL
    obtain ⟨y, hy_std, hyx⟩ := hx_img
    obtain ⟨m, n, rfl⟩ := mem_stdTriangularLattice_iff.mp hy_std
    refine ⟨![m, n], ?_⟩
    have hy_shear : e.symm x = latticeShear (intToEuclidean 2 ![m, n]) := by
      rw [← hyx, e.symm_apply_apply, latticeShear_intToEuclidean]; rfl
    change latticeShear.symm (e.symm x) = _
    rw [hy_shear, latticeShear.symm_apply_apply]
  have hQ_lat_exists : ∀ i : Fin C.length, ∃ z : Fin 2 → ℤ, Q i = intToEuclidean 2 z := fun i ↦ by
    have hPi : P i ∈ L := by
      dsimp only [P]
      rw [cyclePolygon_apply]
      exact hq_sub (mem_range_self C[i.1])
    simpa only [Q, Polygon.map_apply, hψ_eq] using he_std hPi
  choose z hz using hQ_lat_exists
  have hQ_lat : Q.IsLatticePolygon := Polygon.isLatticePolygon_iff.mpr fun i ↦ ⟨z i, hz i⟩
  have hQ_inj : Function.Injective Q := fun i j hij ↦ by
    have hinj := hQ_simple.map_planeToComplexL2.injective
    exact hinj (by simp only [Polygon.map_apply, hij])
  have hz_inj : Function.Injective z := fun i j hij ↦ hQ_inj (by rw [hz i, hz j, hij])
  have hQ_edge_lat : ∀ i : Fin C.length,
      Polygon.latticePoints (Q.edgeSet ℝ i) = {z i, z (finRotate C.length i)} := fun i ↦ by
    have hdist_P : dist (P i) (P (finRotate C.length i)) = 1 := by
      simpa only [Polygon.edgeLength_def] using D_H.matchstick.edgeLength_cyclePolygon hC_cyc i
    have hnorm_shear :
        ‖latticeShear (intToEuclidean 2 (z (finRotate C.length i) - z i))‖ = 1 := by
      have hPi : P i = e (latticeShear (Q i)) := by
        simpa only [Q, Polygon.map_apply, hφ_eq] using (φ.apply_symm_apply (P i)).symm
      have hPj : P (finRotate C.length i) = e (latticeShear (Q (finRotate C.length i))) := by
        simpa only [Q, Polygon.map_apply, hφ_eq] using
          (φ.apply_symm_apply (P (finRotate C.length i))).symm
      rw [hPi, hPj, e.dist_eq, _root_.dist_comm, dist_eq_norm, ← map_sub,
        hz (finRotate C.length i), hz i, ← map_sub (intToEuclidean 2)] at hdist_P
      exact hdist_P
    rw [latticeShear_intToEuclidean] at hnorm_shear
    have hcop : Int.gcd (z (finRotate C.length i) 0 - z i 0)
        (z (finRotate C.length i) 1 - z i 1) = 1 :=
      gcd_eq_one_of_unit_triangular_vec (norm_stdTriangularLattice_vec_eq_one_iff.mp hnorm_shear)
    have hncard2 : (Polygon.latticePoints (Q.edgeSet ℝ i)).ncard = 2 := by
      rw [Polygon.edgeSet, affineSegment_eq_segment, hz i, hz (finRotate C.length i),
        Polygon.ncard_latticePoints_segment, hcop]
    have hsub : {z i, z (finRotate C.length i)} ⊆ Polygon.latticePoints (Q.edgeSet ℝ i) := by
      rintro w (rfl | rfl)
      · rw [Polygon.mem_latticePoints, ← hz i]
        exact Q.apply_mem_edgeSet_self ℝ i
      · rw [Polygon.mem_latticePoints, ← hz (finRotate C.length i)]
        exact Q.apply_finRotate_mem_edgeSet ℝ i
    have hne_z : z i ≠ z (finRotate C.length i) := fun heq ↦
      hQ_simple.hasNondegenerateEdges i (by rw [hz i, hz (finRotate C.length i), heq])
    have hfin : (Polygon.latticePoints (Q.edgeSet ℝ i)).Finite := by
      refine Polygon.finite_latticePoints_of_isBounded ?_
      rw [Polygon.edgeSet, affineSegment_eq_segment, ← convexHull_pair]
      exact ((Set.toFinite ({Q i, Q (finRotate C.length i)} :
        Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull ℝ).isBounded
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hncard2, Set.ncard_pair hne_z]) hfin).symm
  have hB_eq : (Polygon.latticePoints (Q.boundary ℝ)).ncard = C.length := by
    have hset : Polygon.latticePoints (Q.boundary ℝ) = Set.range z := by
      ext w
      simp only [Polygon.mem_latticePoints, Polygon.boundary, mem_iUnion, mem_range]
      constructor
      · rintro ⟨i, hi⟩
        have hwi : w ∈ Polygon.latticePoints (Q.edgeSet ℝ i) := Polygon.mem_latticePoints.mpr hi
        rw [hQ_edge_lat i] at hwi
        rcases hwi with rfl | rfl
        · exact ⟨i, rfl⟩
        · exact ⟨finRotate C.length i, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        rw [← hz i]
        exact Q.apply_mem_edgeSet_self ℝ i
    rw [hset, Set.ncard_range_of_injective hz_inj, Nat.card_fin]
  have henc_map : ∀ x ∈ P.enclosedRegion, ψ x ∈ Q.enclosedRegion := by
    intro x hx
    let hC : ℂ ≃ₜ ℂ :=
      planeToComplexL2.toHomeomorph.symm.trans (ψ.trans planeToComplexL2.toHomeomorph)
    have hhC_apply : ∀ y : EuclideanSpace ℝ (Fin 2),
        hC (planeToComplexL2 y) = planeToComplexL2 (ψ y) := fun y ↦ by
      change planeToComplexL2 (ψ (planeToComplexL2.symm (planeToComplexL2 y))) =
        planeToComplexL2 (ψ y)
      rw [planeToComplexL2.symm_apply_apply]
    have hbd_img :
        hC '' (P.map planeToComplexL2).boundary ℝ = (Q.map planeToComplexL2).boundary ℝ := by
      have hQ_bd : Q.boundary ℝ = ψ '' P.boundary ℝ := by
        rw [show Q = P.map φ.symm.toAffineMap from rfl, P.boundary_map (R := ℝ) φ.symm.toAffineMap]
        exact Set.image_congr fun y _ ↦ (hψ_eq y).symm
      rw [← Polygon.image_planeToComplexL2_boundary, ← Polygon.image_planeToComplexL2_boundary,
        hQ_bd, Set.image_image, Set.image_image]
      refine Set.image_congr fun y _ ↦ hhC_apply y
    have hfh_img :
        hC '' TauCeti.filledHull ((P.map planeToComplexL2).boundary ℝ) =
          TauCeti.filledHull ((Q.map planeToComplexL2).boundary ℝ) := by
      rw [← hbd_img]
      exact TauCeti.image_filledHull_homeomorph hC _
    rw [Polygon.enclosedRegion_eq_preimage_filledHull, mem_preimage] at hx ⊢
    have hx_img : hC (planeToComplexL2 x) ∈
        TauCeti.filledHull ((Q.map planeToComplexL2).boundary ℝ) := by
      rw [← hfh_img]
      exact mem_image_of_mem hC hx
    rwa [hhC_apply x] at hx_img
  have hN_ge : Nat.card W ≤ (Polygon.latticePoints Q.enclosedRegion).ncard := by
    have hmem_emb : ∀ w : W, ∃ a : Fin 2 → ℤ, ψ (q w) = intToEuclidean 2 a := fun w ↦
      he_std (hq_sub (mem_range_self w))
    choose emb hemb using hmem_emb
    have hemb_inj : Function.Injective emb := fun w₁ w₂ hw ↦ by
      have h1 : ψ (q w₁) = ψ (q w₂) := by rw [hemb w₁, hemb w₂, hw]
      exact D_H.matchstick.injective (ψ.injective h1)
    have hrange_sub : Set.range emb ⊆ Polygon.latticePoints Q.enclosedRegion := by
      rintro _ ⟨w, rfl⟩
      rw [Polygon.mem_latticePoints, ← hemb w]
      refine henc_map (q w) ?_
      rw [D_H.matchstick.enclosedRegion_cyclePolygon hC_cyc, mem_preimage]
      exact D_H.outer_isOuterCycle.vertex_mem_filledHull w
    have hfin_enc : (Polygon.latticePoints Q.enclosedRegion).Finite :=
      Polygon.finite_latticePoints_of_isBounded (isBounded_enclosedRegion Q)
    rw [← Set.ncard_range_of_injective hemb_inj]
    exact Set.ncard_le_ncard hrange_sub hfin_enc
  have harea_scale :
      volume.real P.enclosedRegion = (Real.sqrt 3 / 2) * volume.real Q.enclosedRegion := by
    let R : Polygon (EuclideanSpace ℝ (Fin 2)) C.length := Q.map latticeShear.toAffineMap
    have hP_eq : P = R.map eAff := by
      refine Polygon.ext fun i ↦ ?_
      simp only [R, Q, Polygon.map_apply]
      change P i = e (latticeShear (φ.symm (P i)))
      rw [← hφ_eq, φ.apply_symm_apply]
    rw [hP_simple.measureReal_enclosedRegion_eq_abs_signedArea,
      hQ_simple.measureReal_enclosedRegion_eq_abs_signedArea, hP_eq,
      Polygon.abs_signedArea_map_affineIsometryEquiv stdPlaneOrientation eAff R]
    have hR_area :
        R.signedArea stdPlaneOrientation =
          LinearMap.det (latticeShear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin 2)) * Q.signedArea stdPlaneOrientation :=
      Polygon.signedArea_map_affineMap stdPlaneOrientation latticeShear.toAffineMap Q
    rw [hR_area, det_latticeShear, abs_mul, abs_of_pos (by positivity)]
  have hpick := hQ_simple.pick_theorem_enclosedRegion_total hQ_lat
  rw [hB_eq] at hpick
  have hpick_real :
      2 * (Nat.card W : ℝ) - (D_H.outerLength : ℝ) - 2 ≤ 2 * volume.real Q.enclosedRegion := by
    have hW_cast : (Nat.card W : ℝ) ≤ ((Polygon.latticePoints Q.enclosedRegion).ncard : ℝ) := by
      exact_mod_cast hN_ge
    have hlen_cast : (D_H.outerLength : ℝ) = (C.length : ℝ) := by
      rw [MatchstickFaceDecomp.outerLength_def]
    rw [hpick, hlen_cast]
    linarith
  obtain ⟨H_hex, hH_reg, _, _, hH_par⟩ :=
    exists_isRegular_hexagon_edgeVec_parallel_of_isTriangularLattice hL
  have hnonhex : nonHexagonPerimeter H_hex P = 0 := by
    classical
    rw [nonHexagonPerimeter_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpar : IsParallelToHexagonSide H_hex (P.edgeVec i) := by
      rw [isParallelToHexagonSide_iff, Polygon.edgeVec_def, vsub_eq_sub, cyclePolygon_apply,
        cyclePolygon_apply]
      refine hH_par (hq_sub (mem_range_self _)) (hq_sub (mem_range_self _)) ?_
      simpa only [Polygon.edgeLength_def, cyclePolygon_apply] using
        D_H.matchstick.edgeLength_cyclePolygon hC_cyc i
    simp only [hpar, ↓reduceIte]
  have hiso := eight_sqrt_three_mul_area_le hP_simple hH_reg hnonhex.le
  rw [D_H.perimeter_outerCycle] at hiso
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlow : 12 * (Nat.card W : ℝ) - 6 * (D_H.outerLength : ℝ) - 12 ≤
      8 * Real.sqrt 3 * volume.real P.enclosedRegion := by
    have h1 : Real.sqrt 3 * (2 * (Nat.card W : ℝ) - (D_H.outerLength : ℝ) - 2) ≤
        Real.sqrt 3 * (2 * volume.real Q.enclosedRegion) :=
      mul_le_mul_of_nonneg_left hpick_real hs3_pos.le
    have h2 : 4 * volume.real P.enclosedRegion =
        Real.sqrt 3 * (2 * volume.real Q.enclosedRegion) := by
      rw [harea_scale]; ring
    have h3 : 2 * Real.sqrt 3 * (Real.sqrt 3 * (2 * (Nat.card W : ℝ) - (D_H.outerLength : ℝ) - 2)) ≤
        2 * Real.sqrt 3 * (4 * volume.real P.enclosedRegion) :=
      mul_le_mul_of_nonneg_left (h2 ▸ h1) (by positivity)
    have hlhs : 2 * Real.sqrt 3 * (Real.sqrt 3 * (2 * (Nat.card W : ℝ) -
        (D_H.outerLength : ℝ) - 2)) =
        12 * (Nat.card W : ℝ) - 6 * (D_H.outerLength : ℝ) - 12 := by
      calc 2 * Real.sqrt 3 * (Real.sqrt 3 * (2 * (Nat.card W : ℝ) -
            (D_H.outerLength : ℝ) - 2))
          = 2 * (Real.sqrt 3 ^ 2) * (2 * (Nat.card W : ℝ) - (D_H.outerLength : ℝ) - 2) := by
            ring
        _ = 2 * 3 * (2 * (Nat.card W : ℝ) - (D_H.outerLength : ℝ) - 2) := by rw [hs3_sq]
        _ = 12 * (Nat.card W : ℝ) - 6 * (D_H.outerLength : ℝ) - 12 := by ring
    have hrhs : 2 * Real.sqrt 3 * (4 * volume.real P.enclosedRegion) =
        8 * Real.sqrt 3 * volume.real P.enclosedRegion := by ring
    linarith
  have hiso' :
      (8 * Real.sqrt 3 * volume.real P.enclosedRegion : ℝ) ≤ (D_H.outerLength : ℝ) ^ 2 := by
    simpa using hiso
  have hquad : 12 * (Nat.card W : ℝ) - 3 ≤ ((D_H.outerLength : ℝ) + 3) ^ 2 := by linarith
  have hsqrt : Real.sqrt (12 * (Nat.card W : ℝ) - 3) ≤ (D_H.outerLength : ℝ) + 3 :=
    (Real.sqrt_le_left (by positivity)).mpr hquad
  linarith

/-- Alias of `matchstickPhi_le_outerLength_of_liesOnTriangularLattice` phrased directly in terms of
`matchstickPhi`. -/
theorem matchstickPhi_natCard_le_outerLength_of_liesOnTriangularLattice {W : Type*}
    {H : SimpleGraph W} {q : W → EuclideanSpace ℝ (Fin 2)}
    (D_H : MatchstickFaceDecomp H q)
    (hLat : LiesOnTriangularLattice (Set.range q)) :
    matchstickPhi (Nat.card W : ℝ) ≤ (D_H.outerLength : ℝ) := by
  rw [matchstickPhi_eq]
  exact matchstickPhi_le_outerLength_of_liesOnTriangularLattice D_H hLat

end LatticeBoundary

end Papers.arxiv_2209_09800
