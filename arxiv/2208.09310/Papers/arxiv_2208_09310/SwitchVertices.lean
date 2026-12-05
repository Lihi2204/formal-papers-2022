module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09310.FirstArrivalTree

import Mathlib.Tactic.Linarith

/-!
# Switch, Eastern, and Southern Vertices in the Cutoff Graph

Formalizes Definition 5.6 (switch, eastern, and southern vertices) from §5.2 of Eve Vidalis,
*A Combinatorial Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`), together with the
comparison against the literal vertex-only wording, the eastern/southern partition of non-switch
vertices, and the $y$-axis tree-distance formula `cutoffTreeDist_le_yAxis` across larger cutoffs
`k ≤ k'`.

## Main declarations

- `IsSwitchVert`, `IsSwitchVertLiteral`, `isSwitchVert_imp_isSwitchVertLiteral`: switch-vertex
  definition requiring both `.east` and `.south` incoming edges (`0 < mrscEin` and `0 < mrscSin`),
  comparison against the literal vertex-only wording (`switchVertLiteral_counterexample` is in
  `InvolutionExamples`), and edge characterization (`isSwitchVert_iff_exists_cutoffEdge`).
- `cutoffTreeDist_eq_succ_of_isSwitchVert`: at a switch `u`, every incoming edge `e` satisfies
  `cutoffTreeDist u = cutoffTreeDist (src e) + 1`.
- `IsCutoffEastern`, `IsCutoffSouthern`, `isCutoffSouthern_cutoffRoot`: partition of non-switch
  cutoff vertices into eastern and southern vertices, including `cutoffRoot` as southern.
- `cutoffTreeDist_yAxis_of_gt`, `cutoffTreeDist_le_yAxis`: $y$-axis cutoff tree distances in
  `M^{\le k'}` for vertices with `k' - m * r ≥ k`.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §5.2)

- Def. 5.6 (`L1921–1925`): `IsSwitchVert`, `IsCutoffEastern`, `IsCutoffSouthern`.

## Formalization notes
- Def. 5.6 (line 1921) asks only that `(v + r, [i - 1])` and `(v - s, [i - 1])` lie in
  `V(M_{r,s,c}(\lambda))` at equal first-arrival tree distance, omitting edge existence
  (`0 < mrscEin` and `0 < mrscSin`); see `switchVertLiteral_counterexample` in
  `InvolutionExamples.lean`. Requiring both incoming edge types (`IsSwitchVert`) repairs
  Definition 5.6 for the §5.3 involution and Proposition 6.9.
-/

public section
open scoped BigOperators Graph

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### 1. Switch vertices, literal Def. 5.6, and eastern/southern partition -/

/-- A vertex `u ≠ cutoffRoot` in $M^{\le k}$ is a **switch** if it has both an incoming east edge
and an incoming south edge (`0 < mrscEin` and `0 < mrscSin`) and the two potential predecessors
`(u.1.1 - s, u.1.2 - 1)` and `(u.1.1 + r, u.1.2 - 1)` in $M^{\le k}$ have equal first-arrival
tree distance from `cutoffRoot`. -/
def IsSwitchVert {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) : Prop :=
  u ≠ cutoffRoot hr hs hk hc_dvd hle ∧
    0 < mrscEin r s c lam u.1 ∧ 0 < mrscSin r s c lam u.1 ∧
    ∀ (hE : IsMrscVert r s c lam (u.1.1 - (s : ℤ), u.1.2 - 1) ∧
        (u.1.1 - (s : ℤ), u.1.2 - 1).1 ≤ (k : ℤ))
      (hS : IsMrscVert r s c lam (u.1.1 + (r : ℤ), u.1.2 - 1) ∧
        (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k : ℤ)),
      cutoffTreeDist hr hs hk hc_dvd hle ⟨(u.1.1 - (s : ℤ), u.1.2 - 1), hE⟩ =
        cutoffTreeDist hr hs hk hc_dvd hle ⟨(u.1.1 + (r : ℤ), u.1.2 - 1), hS⟩

theorem isSwitchVert_def {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    IsSwitchVert hr hs hk hc_dvd hle u ↔
      u ≠ cutoffRoot hr hs hk hc_dvd hle ∧
        0 < mrscEin r s c lam u.1 ∧ 0 < mrscSin r s c lam u.1 ∧
        ∀ (hE : IsMrscVert r s c lam (u.1.1 - (s : ℤ), u.1.2 - 1) ∧
            (u.1.1 - (s : ℤ), u.1.2 - 1).1 ≤ (k : ℤ))
          (hS : IsMrscVert r s c lam (u.1.1 + (r : ℤ), u.1.2 - 1) ∧
            (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k : ℤ)),
          cutoffTreeDist hr hs hk hc_dvd hle ⟨(u.1.1 - (s : ℤ), u.1.2 - 1), hE⟩ =
            cutoffTreeDist hr hs hk hc_dvd hle ⟨(u.1.1 + (r : ℤ), u.1.2 - 1), hS⟩ := Iff.rfl

/-- Literal reading of Definition 5.6 (`L1921`), requiring only that `(v - s, [i - 1])` and
`(v + r, [i - 1])` belong to $V(M)$ at equal tree distances without requiring incoming `.east` and
`.south` edges at `u`. -/
def IsSwitchVertLiteral {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) : Prop :=
  u ≠ cutoffRoot hr hs hk hc_dvd hle ∧
    ∃ (hE : IsMrscVert r s c lam (u.1.1 - (s : ℤ), u.1.2 - 1) ∧
        (u.1.1 - (s : ℤ), u.1.2 - 1).1 ≤ (k : ℤ))
      (hS : IsMrscVert r s c lam (u.1.1 + (r : ℤ), u.1.2 - 1) ∧
        (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k : ℤ)),
      cutoffTreeDist hr hs hk hc_dvd hle ⟨(u.1.1 - (s : ℤ), u.1.2 - 1), hE⟩ =
        cutoffTreeDist hr hs hk hc_dvd hle ⟨(u.1.1 + (r : ℤ), u.1.2 - 1), hS⟩

theorem isSwitchVertLiteral_def {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    IsSwitchVertLiteral hr hs hk hc_dvd hle u ↔
      u ≠ cutoffRoot hr hs hk hc_dvd hle ∧
        ∃ (hE : IsMrscVert r s c lam (u.1.1 - (s : ℤ), u.1.2 - 1) ∧
            (u.1.1 - (s : ℤ), u.1.2 - 1).1 ≤ (k : ℤ))
          (hS : IsMrscVert r s c lam (u.1.1 + (r : ℤ), u.1.2 - 1) ∧
            (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k : ℤ)),
          cutoffTreeDist hr hs hk hc_dvd hle ⟨(u.1.1 - (s : ℤ), u.1.2 - 1), hE⟩ =
            cutoffTreeDist hr hs hk hc_dvd hle ⟨(u.1.1 + (r : ℤ), u.1.2 - 1), hS⟩ := Iff.rfl

theorem exists_cutoffEdge_east_of_mrscEin_pos {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : CutoffVert r s c lam k} (hE : 0 < mrscEin r s c lam u.1) :
    ∃ e : CutoffEdge r s c lam k, (cutoffGraph r s c lam k).tgt e = u ∧ e.1.dir = .east := by
  obtain ⟨j, htgt, hdir⟩ := (mrscEin_pos_iff hr hs).mp hE
  have hsrc_w := congrArg Prod.fst
    (mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hdir)
  rw [htgt] at hsrc_w; dsimp only at hsrc_w
  exact ⟨⟨mrscTour r s c lam j, by rw [htgt]; exact ⟨by omega, u.2.2⟩⟩,
    Subtype.ext (by rw [cutoffGraph_tgt_coe]; exact htgt), hdir⟩

theorem exists_cutoffEdge_south_of_mrscSin_pos {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} (hne : u ≠ cutoffRoot hr hs hk hc_dvd hle)
    (hS : 0 < mrscSin r s c lam u.1) :
    ∃ e : CutoffEdge r s c lam k, (cutoffGraph r s c lam k).tgt e = u ∧ e.1.dir = .south := by
  obtain ⟨j, htgt, hdir⟩ := (mrscSin_pos_iff hr hs).mp hS
  have hne' : (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) ≠ ((k : ℤ), 0) :=
    fun h ↦ hne (Subtype.ext
      ((htgt.symm.trans h).trans (cutoffRoot_coe hr hs hk hc_dvd hle).symm))
  exact ⟨⟨mrscTour r s c lam j,
    ⟨tgt_cutoff_src_le_of_ne_root hr hs hk hc_dvd hle (htgt ▸ u.2.2) hne', htgt ▸ u.2.2⟩⟩,
    Subtype.ext (by rw [cutoffGraph_tgt_coe]; exact htgt), hdir⟩

theorem isSwitchVert_imp_isSwitchVertLiteral {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} (h : IsSwitchVert hr hs hk hc_dvd hle u) :
    IsSwitchVertLiteral hr hs hk hc_dvd hle u := by
  obtain ⟨hne, hE_pos, hS_pos, hdist⟩ := h
  obtain ⟨eE, htE, hdE⟩ := exists_cutoffEdge_east_of_mrscEin_pos hr hs hE_pos
  obtain ⟨eS, htS, hdS⟩ := exists_cutoffEdge_south_of_mrscSin_pos hr hs hk hc_dvd hle hne hS_pos
  have hsE := mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hdE
  have hsS := mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) hdS
  rw [show (mrscAmbientGraph r s c lam).tgt eE.1 = u.1 by rw [← cutoffGraph_tgt_coe, htE],
    ← cutoffGraph_src_coe (k := (k : ℤ))] at hsE
  rw [show (mrscAmbientGraph r s c lam).tgt eS.1 = u.1 by rw [← cutoffGraph_tgt_coe, htS],
    ← cutoffGraph_src_coe (k := (k : ℤ))] at hsS
  exact ⟨hne, hsE ▸ ((cutoffGraph r s c lam k).src eE).2,
    hsS ▸ ((cutoffGraph r s c lam k).src eS).2, hdist _ _⟩

theorem isSwitchVert_iff_exists_cutoffEdge {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} :
    IsSwitchVert hr hs hk hc_dvd hle u ↔
      u ≠ cutoffRoot hr hs hk hc_dvd hle ∧
        ∃ eE eS : CutoffEdge r s c lam k,
          (cutoffGraph r s c lam k).tgt eE = u ∧ eE.1.dir = .east ∧
          (cutoffGraph r s c lam k).tgt eS = u ∧ eS.1.dir = .south ∧
          cutoffTreeDist hr hs hk hc_dvd hle ((cutoffGraph r s c lam k).src eE) =
            cutoffTreeDist hr hs hk hc_dvd hle ((cutoffGraph r s c lam k).src eS) := by
  constructor
  · intro ⟨hne, hE_pos, hS_pos, hdist⟩
    obtain ⟨eE, htE, hdE⟩ := exists_cutoffEdge_east_of_mrscEin_pos hr hs hE_pos
    obtain ⟨eS, htS, hdS⟩ := exists_cutoffEdge_south_of_mrscSin_pos hr hs hk hc_dvd hle hne hS_pos
    have hsE := mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hdE
    have hsS := mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) hdS
    rw [show (mrscAmbientGraph r s c lam).tgt eE.1 = u.1 by rw [← cutoffGraph_tgt_coe, htE]]
      at hsE
    rw [show (mrscAmbientGraph r s c lam).tgt eS.1 = u.1 by rw [← cutoffGraph_tgt_coe, htS]]
      at hsS
    have hE_prop : IsMrscVert r s c lam (u.1.1 - (s : ℤ), u.1.2 - 1) ∧
        (u.1.1 - (s : ℤ), u.1.2 - 1).1 ≤ (k : ℤ) := by
      have hp := ((cutoffGraph r s c lam k).src eE).2; rwa [cutoffGraph_src_coe, hsE] at hp
    have hS_prop : IsMrscVert r s c lam (u.1.1 + (r : ℤ), u.1.2 - 1) ∧
        (u.1.1 + (r : ℤ), u.1.2 - 1).1 ≤ (k : ℤ) := by
      have hp := ((cutoffGraph r s c lam k).src eS).2; rwa [cutoffGraph_src_coe, hsS] at hp
    refine ⟨hne, eE, eS, htE, hdE, htS, hdS, ?_⟩
    rw [show (cutoffGraph r s c lam k).src eE = ⟨_, hE_prop⟩ from
        Subtype.ext (by rw [cutoffGraph_src_coe, hsE]),
      show (cutoffGraph r s c lam k).src eS = ⟨_, hS_prop⟩ from
        Subtype.ext (by rw [cutoffGraph_src_coe, hsS])]
    exact hdist hE_prop hS_prop
  · rintro ⟨hne, eE, eS, htE, hdE, htS, hdS, hdist⟩
    refine ⟨hne, (mrscEin_pos_iff hr hs).mpr ⟨boundaryEdgeIndex eE.1, ?_, ?_⟩,
      (mrscSin_pos_iff hr hs).mpr ⟨boundaryEdgeIndex eS.1, ?_, ?_⟩, fun hE hS ↦ ?_⟩
    · rw [mrscTour_apply, boundaryTour_boundaryEdgeIndex, ← cutoffGraph_tgt_coe, htE]
    · rw [mrscAmbientGraph_dir, mrscTour_apply, boundaryTour_boundaryEdgeIndex]; exact hdE
    · rw [mrscTour_apply, boundaryTour_boundaryEdgeIndex, ← cutoffGraph_tgt_coe, htS]
    · rw [mrscAmbientGraph_dir, mrscTour_apply, boundaryTour_boundaryEdgeIndex]; exact hdS
    · have hsE := mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hdE
      have hsS := mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) hdS
      rw [← cutoffGraph_tgt_coe, htE] at hsE; rw [← cutoffGraph_tgt_coe, htS] at hsS
      rw [show (⟨(u.1.1 - (s : ℤ), u.1.2 - 1), hE⟩ : CutoffVert r s c lam k) =
          (cutoffGraph r s c lam k).src eE from Subtype.ext (by rw [cutoffGraph_src_coe, hsE]),
        show (⟨(u.1.1 + (r : ℤ), u.1.2 - 1), hS⟩ : CutoffVert r s c lam k) =
          (cutoffGraph r s c lam k).src eS from Subtype.ext (by rw [cutoffGraph_src_coe, hsS])]
      exact hdist

/-- At any switch vertex `u`, every incoming edge `e` in $M^{\le k}$ satisfies
`cutoffTreeDist u = cutoffTreeDist (src e) + 1`. -/
theorem cutoffTreeDist_eq_succ_of_isSwitchVert {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} (hsw : IsSwitchVert hr hs hk hc_dvd hle u)
    {e : CutoffEdge r s c lam k} (htgt : (cutoffGraph r s c lam k).tgt e = u) :
    cutoffTreeDist hr hs hk hc_dvd hle u =
      cutoffTreeDist hr hs hk hc_dvd hle ((cutoffGraph r s c lam k).src e) + 1 := by
  obtain ⟨hne, eE, eS, htE, hdE, htS, hdS, hdist⟩ :=
    (isSwitchVert_iff_exists_cutoffEdge hr hs hk hc_dvd hle).mp hsw
  obtain ⟨eT, ⟨heT, htT⟩, _⟩ := (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle).2.1 u hne
  have hT_dist := cutoffTreeDist_tgt hr hs hk hc_dvd hle heT
  rw [htT] at hT_dist
  have hsrc_eq : ∀ e₁ e₂ : CutoffEdge r s c lam k,
      (cutoffGraph r s c lam k).tgt e₁ = (cutoffGraph r s c lam k).tgt e₂ →
      e₁.1.dir = e₂.1.dir →
      (cutoffGraph r s c lam k).src e₁ = (cutoffGraph r s c lam k).src e₂ :=
    fun e₁ e₂ ht hd ↦ Subtype.ext <| by
      rw [cutoffGraph_src_coe, cutoffGraph_src_coe]
      exact mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq
        (by rw [← cutoffGraph_tgt_coe, ← cutoffGraph_tgt_coe, ht]) hd
  have hsrc_dist : cutoffTreeDist hr hs hk hc_dvd hle ((cutoffGraph r s c lam k).src e) =
      cutoffTreeDist hr hs hk hc_dvd hle ((cutoffGraph r s c lam k).src eT) := by
    rcases SEDir.eq_south_or_eq_east e.1.dir with hd | hd <;>
      rcases SEDir.eq_south_or_eq_east eT.1.dir with hdT | hdT
    · rw [hsrc_eq e eT (htgt.trans htT.symm) (hd.trans hdT.symm)]
    · rw [hsrc_eq e eS (htgt.trans htS.symm) (hd.trans hdS.symm),
        hsrc_eq eT eE (htT.trans htE.symm) (hdT.trans hdE.symm), hdist]
    · rw [hsrc_eq e eE (htgt.trans htE.symm) (hd.trans hdE.symm),
        hsrc_eq eT eS (htT.trans htS.symm) (hdT.trans hdS.symm), hdist]
    · rw [hsrc_eq e eT (htgt.trans htT.symm) (hd.trans hdT.symm)]
  rw [hT_dist, hsrc_dist]

/-- A vertex `u : CutoffVert r s c lam k` is **eastern** in $M^{\le k}$ if it is not a switch
and its arrival word begins with `.east`. -/
def IsCutoffEastern {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) : Prop :=
  ¬ IsSwitchVert hr hs hk hc_dvd hle u ∧ (mrscArrivalWord r s c lam u.1).head? = some .east

theorem isCutoffEastern_def {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    IsCutoffEastern hr hs hk hc_dvd hle u ↔
      ¬ IsSwitchVert hr hs hk hc_dvd hle u ∧
        (mrscArrivalWord r s c lam u.1).head? = some .east := Iff.rfl

/-- A vertex `u : CutoffVert r s c lam k` is **southern** in $M^{\le k}$ if it is not a switch
and its arrival word begins with `.south`. -/
def IsCutoffSouthern {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) : Prop :=
  ¬ IsSwitchVert hr hs hk hc_dvd hle u ∧ (mrscArrivalWord r s c lam u.1).head? = some .south

theorem isCutoffSouthern_def {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    IsCutoffSouthern hr hs hk hc_dvd hle u ↔
      ¬ IsSwitchVert hr hs hk hc_dvd hle u ∧
        (mrscArrivalWord r s c lam u.1).head? = some .south := Iff.rfl

theorem isCutoffSouthern_cutoffRoot {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    IsCutoffSouthern hr hs hk hc_dvd hle (cutoffRoot hr hs hk hc_dvd hle) :=
  ⟨fun h ↦ h.1 rfl,
    by rw [cutoffRoot_coe, mrscArrivalWord_cutoffRoot_eq hr hs hk hc_dvd hle]; rfl⟩

theorem isCutoffEastern_or_isCutoffSouthern_of_not_isSwitchVert {r s c k k₁ : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {u : CutoffVert r s c lam k}
    (hnot : ¬ IsSwitchVert hr hs hk hc_dvd hle u) :
    IsCutoffEastern hr hs hk hc_dvd hle u ∨ IsCutoffSouthern hr hs hk hc_dvd hle u := by
  obtain ⟨d, _, hd⟩ := List.exists_cons_of_ne_nil ((mrscArrivalWord_ne_nil_iff hr hs).mpr u.2.1)
  rcases SEDir.eq_south_or_eq_east d with rfl | rfl
  · exact Or.inr ⟨hnot, by rw [hd]; rfl⟩
  · exact Or.inl ⟨hnot, by rw [hd]; rfl⟩

theorem not_isCutoffEastern_and_isCutoffSouthern {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    ¬ (IsCutoffEastern hr hs hk hc_dvd hle u ∧ IsCutoffSouthern hr hs hk hc_dvd hle u) :=
  fun ⟨hE, hS⟩ ↦ by cases hE.2.symm.trans hS.2

theorem dir_eq_east_of_isCutoffEastern_of_mem_cutoffTreeEdges {r s c k k₁ : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {u : CutoffVert r s c lam k}
    (hE : IsCutoffEastern hr hs hk hc_dvd hle u) {e : CutoffEdge r s c lam k}
    (he : e ∈ cutoffTreeEdges hr hs hk hc_dvd hle)
    (htgt : (cutoffGraph r s c lam k).tgt e = u) :
    e.1.dir = .east := by
  have hhd := (head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle he).2
  rw [htgt, hE.2] at hhd; exact (Option.some.inj hhd).symm

theorem dir_eq_south_of_isCutoffSouthern_of_mem_cutoffTreeEdges {r s c k k₁ : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {u : CutoffVert r s c lam k}
    (hS : IsCutoffSouthern hr hs hk hc_dvd hle u) {e : CutoffEdge r s c lam k}
    (he : e ∈ cutoffTreeEdges hr hs hk hc_dvd hle)
    (htgt : (cutoffGraph r s c lam k).tgt e = u) :
    e.1.dir = .south := by
  have hhd := (head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle he).2
  rw [htgt, hS.2] at hhd; exact (Option.some.inj hhd).symm

/-! ### 2. $y$-axis tree distances for larger cutoffs `k' ≥ k` -/

private theorem yAxis_cutoffVert_of_le {r s c k' k₁' : ℕ} (hk' : k' = r * s * k₁')
    (hc_dvd' : c ∣ k₁') {lam : YoungDiagram} (hcol : lam.colLen 0 ≤ k₁' * s) :
    ∀ t : ℕ, t ≤ k₁' * s - lam.colLen 0 →
      IsMrscVert r s c lam ((k' : ℤ) - (t : ℤ) * r, (t : ZMod c)) ∧
        ((k' : ℤ) - (t : ℤ) * r) ≤ (k' : ℤ) := fun t ht ↦ by
  have hS : IsBoundarySouthStep lam 0 (k₁' * s - t) :=
    (isBoundarySouthStep_def _ _ _).mpr (Or.inl ⟨rfl, by omega⟩)
  have ⟨qc', hqc'⟩ := hc_dvd'
  refine ⟨⟨⟨(0, k₁' * s - t), Or.inr ⟨.south 0 (k₁' * s - t) hS, rfl⟩⟩, Prod.ext ?_ ?_⟩, ?_⟩
  · rw [mrscVertexMap_apply, hk', Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_sub (by omega : t ≤ k₁' * s)]; push_cast; ring
  · have hcast : (-((k₁' * s - t : ℕ) : ℤ) : ZMod c) = (t : ZMod c) := by
      rw [Int.ofNat_sub (by omega), hqc']; push_cast; simp
    rw [mrscVertexMap_apply]; simpa using hcast
  · have : (0 : ℤ) ≤ (t : ℤ) * r := by positivity
    linarith

/-- For any `k : ℕ` with `lam ≤ rskDiagram r s k` and `k' = r * s * k₁'` (`c ∣ k₁'`,
`lam ≤ rskDiagram r s k'`), every $y$-axis vertex `((k' : ℤ) - m * r, [m])` strictly above `k`
has `cutoffTreeDist = m` in `M^{\le k'}`. -/
theorem cutoffTreeDist_yAxis_of_gt {r s c k k' k₁' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk' : k' = r * s * k₁') (hc_dvd' : c ∣ k₁') {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (hle' : lam ≤ rskDiagram r s k') :
    ∀ m : ℕ, (k : ℤ) < (k' : ℤ) - (m : ℤ) * r →
      ∃ hm : IsMrscVert r s c lam ((k' : ℤ) - (m : ℤ) * r, (m : ZMod c)) ∧
          ((k' : ℤ) - (m : ℤ) * r) ≤ (k' : ℤ),
        cutoffTreeDist hr hs hk' hc_dvd' hle'
          ⟨((k' : ℤ) - (m : ℤ) * r, (m : ZMod c)), hm⟩ = m := by
  have hk'_r : (k' : ℤ) = (r : ℤ) * ((k₁' * s : ℕ) : ℤ) := by rw [hk']; push_cast; ring
  have hcol_le : ∀ m : ℕ, (k : ℤ) < (k' : ℤ) - (m : ℤ) * r → m ≤ k₁' * s - lam.colLen 0 := by
    intro m hm_gt
    have hm_lt : m < k₁' * s := by
      exact_mod_cast lt_of_mul_lt_mul_right
        (by linarith : (m : ℤ) * r < ((k₁' * s : ℕ) : ℤ) * r) (by positivity : (0 : ℤ) ≤ r)
    suffices lam.colLen 0 ≤ k₁' * s - m by omega
    by_contra hlt; push Not at hlt
    have hb := topRight_weight_le_of_le_rskDiagram hr hs hle (k₁' * s - m, 0)
      (mem_iff_lt_colLen.mpr hlt)
    dsimp only at hb
    have hmul : (r : ℤ) * ((k₁' * s - m : ℕ) : ℤ) < k := by
      have : (s : ℤ) * 1 + (r : ℤ) * (((k₁' * s - m : ℕ) : ℤ) + 1) ≤ k := by exact_mod_cast hb
      nlinarith
    rw [Nat.cast_sub hm_lt.le] at hmul; linarith
  have hcol0 : lam.colLen 0 ≤ k₁' * s := by
    by_contra hlt; push Not at hlt
    have hb := topRight_weight_le_of_le_rskDiagram hr hs hle' (k₁' * s, 0)
      (mem_iff_lt_colLen.mpr hlt)
    dsimp only at hb; rw [hk'] at hb; nlinarith
  have ⟨qc', hqc'⟩ := hc_dvd'
  intro m; induction m with
  | zero =>
    intro hm_gt
    have hm := yAxis_cutoffVert_of_le hk' hc_dvd' hcol0 0 (Nat.zero_le _)
    refine ⟨hm, ?_⟩
    rw [show (⟨((k' : ℤ) - (0 : ℕ) * r, ((0 : ℕ) : ZMod c)), hm⟩ : CutoffVert r s c lam k') =
        cutoffRoot hr hs hk' hc_dvd' hle' from Subtype.ext (by simp [cutoffRoot_coe]),
      cutoffTreeDist_root]
  | succ m ih =>
    intro hm_gt
    have hr0 : (0 : ℤ) ≤ r := by positivity
    obtain ⟨hm_prev, hdist_prev⟩ := ih (by push_cast at hm_gt ⊢; nlinarith)
    have hm_cur := yAxis_cutoffVert_of_le hk' hc_dvd' hcol0 (m + 1) (hcol_le (m + 1) hm_gt)
    let u_prev : CutoffVert r s c lam k' := ⟨_, hm_prev⟩
    let u_cur : CutoffVert r s c lam k' := ⟨_, hm_cur⟩
    have hne_rt : u_cur ≠ cutoffRoot hr hs hk' hc_dvd' hle' := fun h ↦ by
      have h1 := congrArg (fun z : CutoffVert r s c lam k' ↦ z.1.1) h
      simp only [u_cur, cutoffRoot_coe, Nat.cast_add, Nat.cast_one] at h1
      have : ((m : ℤ) + 1) * r > 0 := by positivity
      omega
    obtain ⟨eT, ⟨heT, htT⟩, _⟩ :=
      (isOutArborescence_cutoffTreeEdges hr hs hk' hc_dvd' hle').2.1 u_cur hne_rt
    have hhd := (head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges hr hs hk' hc_dvd' hle' heT).2
    rw [htT, mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram (c := c) hr hs hle
      (by push_cast at hm_gt ⊢; exact hm_gt : (k : ℤ) < u_cur.1.1) u_cur.1.2,
      boringArrivalWord_def] at hhd
    have hdirS : eT.1.dir = .south := by
      have hdvd : (r : ℤ) ∣ u_cur.1.1 :=
        ⟨((s * k₁' : ℕ) : ℤ) - (m + 1 : ℕ), by dsimp only [u_cur]; rw [hk']; push_cast; ring⟩
      have hdiv : u_cur.1.1 / r = ((s * k₁' : ℕ) : ℤ) - (m + 1 : ℕ) := by
        rw [show u_cur.1.1 = (((s * k₁' : ℕ) : ℤ) - (m + 1 : ℕ)) * r by
          dsimp only [u_cur]; rw [hk']; push_cast; ring, Int.mul_ediv_cancel _ (by positivity)]
      have hmod : ((-(u_cur.1.1 / r) : ℤ) : ZMod c) = u_cur.1.2 := by
        rw [hdiv]; dsimp only [u_cur]; rw [hqc']; simp
      split_ifs at hhd with h1 h2 <;>
        first | exact (Option.some.inj hhd).symm | exact absurd ⟨hdvd, hmod⟩ h1
    have hsrc_eq : (cutoffGraph r s c lam k').src eT = u_prev := by
      have hs' := mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) hdirS
      rw [← cutoffGraph_tgt_coe, htT, ← cutoffGraph_src_coe] at hs'
      exact Subtype.ext (hs'.trans (Prod.ext (by dsimp only [u_cur, u_prev]; push_cast; ring)
        (by dsimp only [u_cur, u_prev]; push_cast; ring)))
    have hdist := cutoffTreeDist_tgt hr hs hk' hc_dvd' hle' heT
    rw [htT, hsrc_eq, hdist_prev] at hdist
    exact ⟨hm_cur, hdist⟩

/-- For `k = r * s * k₁ ≤ k' = r * s * k₁'` (`c ∣ k₁`, `c ∣ k₁'`, `lam ≤ rskDiagram r s k`), the
$y$-axis vertex `(k' - m * r, [m])` (`m ≤ (k₁' - k₁) * s`) lies in `CutoffVert r s c lam k'` at
tree distance `m` from `cutoffRoot`. -/
theorem cutoffTreeDist_le_yAxis {r s c k k₁ k' k₁' : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hk' : k' = r * s * k₁') (hc_dvd : c ∣ k₁) (hc_dvd' : c ∣ k₁')
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (hle' : lam ≤ rskDiagram r s k')
    (hle_k₁ : k₁ ≤ k₁') :
    ∀ m : ℕ, m ≤ (k₁' - k₁) * s →
      ∃ hm : IsMrscVert r s c lam ((k' : ℤ) - (m : ℤ) * r, (m : ZMod c)) ∧
          ((k' : ℤ) - (m : ℤ) * r) ≤ (k' : ℤ),
        cutoffTreeDist hr hs hk' hc_dvd' hle'
          ⟨((k' : ℤ) - (m : ℤ) * r, (m : ZMod c)), hm⟩ = m := by
  intro m hm_le
  rcases lt_or_eq_of_le hm_le with hm_lt | rfl
  · refine cutoffTreeDist_yAxis_of_gt hr hs hk' hc_dvd' hle hle' m ?_
    have : (m : ℤ) * r < (((k₁' - k₁) * s : ℕ) : ℤ) * r := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hm_lt hr
    rw [Nat.cast_mul, Nat.cast_sub hle_k₁] at this
    rw [hk, hk']; push_cast at this ⊢; linarith
  · rcases eq_or_lt_of_le hle_k₁ with rfl | hk1_lt
    · obtain rfl : k = k' := by rw [hk, hk']
      simp only [Nat.sub_self, zero_mul, Nat.cast_zero, sub_zero]
      have hm : IsMrscVert r s c lam ((k : ℤ), 0) ∧ ((k : ℤ), 0).1 ≤ (k : ℤ) :=
        ⟨(cutoffRoot_coe hr hs hk hc_dvd hle) ▸ (cutoffRoot hr hs hk hc_dvd hle).2.1, le_rfl⟩
      refine ⟨hm, ?_⟩
      rw [show (⟨((k : ℤ), 0), hm⟩ : CutoffVert r s c lam k) = cutoffRoot hr hs hk hc_dvd hle from
        Subtype.ext (cutoffRoot_coe hr hs hk hc_dvd hle).symm, cutoffTreeDist_root]
    · have hm_pos : 1 ≤ (k₁' - k₁) * s := Nat.mul_pos (Nat.sub_pos_of_lt hk1_lt) hs
      obtain ⟨hm_prev, hdist_prev⟩ := cutoffTreeDist_yAxis_of_gt hr hs hk' hc_dvd' hle hle'
        ((k₁' - k₁) * s - 1) (by
          rw [Nat.cast_sub hm_pos, Nat.cast_mul, Nat.cast_sub hle_k₁, hk, hk']
          push_cast; nlinarith [show (0 : ℤ) < r by positivity])
      have hcol0 : lam.colLen 0 ≤ k₁' * s :=
        (colLen_zero_le_of_le_rskDiagram hr hs hk hle).trans (Nat.mul_le_mul_right s hle_k₁)
      have hm_cur := yAxis_cutoffVert_of_le hk' hc_dvd' hcol0 ((k₁' - k₁) * s) (by
        have h1 := colLen_zero_le_of_le_rskDiagram hr hs hk hle
        have h2 : (k₁' - k₁) * s = k₁' * s - k₁ * s := Nat.sub_mul k₁' k₁ s
        omega)
      let u_prev : CutoffVert r s c lam k' := ⟨_, hm_prev⟩
      let u_cur : CutoffVert r s c lam k' := ⟨_, hm_cur⟩
      have hcur_pt : u_cur.1 = ((k : ℤ), 0) := Prod.ext (by
          dsimp only [u_cur]; rw [Nat.cast_mul, Nat.cast_sub hle_k₁, hk, hk']; push_cast; ring)
        (by obtain ⟨qc, hqc⟩ := hc_dvd; obtain ⟨qc', hqc'⟩ := hc_dvd'
            dsimp only [u_cur]; rw [Nat.cast_mul, Nat.cast_sub hle_k₁, hqc, hqc']; simp)
      have hne_rt : u_cur ≠ cutoffRoot hr hs hk' hc_dvd' hle' := fun h ↦ by
        have h1 : u_cur.1 = ((k' : ℤ), 0) :=
          (congrArg Subtype.val h).trans (cutoffRoot_coe hr hs hk' hc_dvd' hle')
        have h2 := congrArg Prod.fst (hcur_pt.symm.trans h1)
        have : (k : ℤ) < (k' : ℤ) := by
          rw [hk, hk']; exact_mod_cast Nat.mul_lt_mul_of_pos_left hk1_lt (Nat.mul_pos hr hs)
        omega
      obtain ⟨eT, ⟨heT, htT⟩, _⟩ :=
        (isOutArborescence_cutoffTreeEdges hr hs hk' hc_dvd' hle').2.1 u_cur hne_rt
      have hhd := (head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges hr hs hk' hc_dvd' hle' heT).2
      rw [htT, hcur_pt, mrscArrivalWord_cutoffRoot_eq hr hs hk hc_dvd hle, List.head?_cons] at hhd
      have hs' := mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c)
        (Option.some.inj hhd).symm
      rw [← cutoffGraph_tgt_coe, htT, hcur_pt, ← cutoffGraph_src_coe] at hs'
      have hsrc_eq : (cutoffGraph r s c lam k').src eT = u_prev := Subtype.ext <| hs'.trans <|
        Prod.ext (by
          dsimp only [u_prev]
          rw [Nat.cast_sub hm_pos, Nat.cast_mul, Nat.cast_sub hle_k₁, hk, hk']; push_cast; ring)
        (by obtain ⟨qc, hqc⟩ := hc_dvd; obtain ⟨qc', hqc'⟩ := hc_dvd'
            dsimp only [u_prev]; rw [Nat.cast_sub hm_pos, Nat.cast_mul, Nat.cast_sub hle_k₁,
              hqc, hqc']; simp)
      have hdist := cutoffTreeDist_tgt hr hs hk' hc_dvd' hle' heT
      rw [htT, hsrc_eq, hdist_prev, Nat.sub_add_cancel hm_pos] at hdist
      exact ⟨hm_cur, hdist⟩

end Papers.arxiv_2208_09310
end
