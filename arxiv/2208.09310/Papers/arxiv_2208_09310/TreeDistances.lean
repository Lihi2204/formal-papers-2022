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

public import Papers.arxiv_2208_09310.SwitchInvariance
public import Papers.arxiv_2208_09310.CtotFormula

import Mathlib.Tactic.Linarith

/-!
# First-Arrival Tree Distance Differences Along the Cutoff Tour (Proposition 6.9)

Formalizes Proposition 6.9 (`di-di-1`) from §6.3 of Eve Vidalis, *A Combinatorial Proof of
Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`), under standard Lean axioms.

## Main declarations

- `cutoffTourVert`, `cutoffTourVert_zero`, `cutoffTourVert_last`, `cutoffTourVert_succ_eq_tgt`,
  `cutoffTourEdge_src_tgt`: ordered vertices visited by `cutoffTour` from `cutoffRoot`.
- `cutoffStripPt`, `cutoffStripPt_sub_eq`, `cutoffTreeWalk`, `cylWindingNumber_cutoffTreeWalk`:
  strip lattice embedding and cylindrical winding numbers along `cutoffTreeEdges`.
- `cutoffStripPt_southwest_mono`: southwest monotonicity of winding numbers on `x - y = -(k₁ * s)`.
- `cutoffTour_dist_sub_eq_one_of_switch_or_tree`,
  `cutoffTour_dist_sub_eq_one_add_lcm_of_eastern`,
  `cutoffTour_dist_sub_eq_one_sub_lcm_of_southern`, `cutoffTour_dist_sub_cases`:
  the three distance-difference cases of Proposition 6.9 (`di-di-1`).

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §6.3)

- Prop. 6.9 (`di-di-1`, `L2352–2422`): `cutoffTour_dist_sub_eq_one_of_switch_or_tree`,
  `cutoffTour_dist_sub_eq_one_add_lcm_of_eastern`,
  `cutoffTour_dist_sub_eq_one_sub_lcm_of_southern`, `cutoffTour_dist_sub_cases`.

## Formalization notes
None (see `CtotFormula.lean` for the Proposition 6.8(2) boundary-inequality erratum).
-/

public section
open scoped BigOperators Graph

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### 1. Ordered vertices of the cutoff tour -/

/-- The `t`-th vertex (`0 ≤ t ≤ (r + s) * k₁`) visited along `cutoffTour`, anchored at
`cutoffRoot`. -/
noncomputable def cutoffTourVert {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (t : ℕ) : CutoffVert r s c lam k :=
  if ht : t < (r + s) * k₁ then
    (cutoffGraph r s c lam k).src (cutoffTour hr hs hk hle ⟨t, ht⟩)
  else
    cutoffRoot hr hs hk hc_dvd hle

theorem cutoffTourVert_def {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (t : ℕ) :
    cutoffTourVert hr hs hk hc_dvd hle t =
      if ht : t < (r + s) * k₁ then
        (cutoffGraph r s c lam k).src (cutoffTour hr hs hk hle ⟨t, ht⟩)
      else
        cutoffRoot hr hs hk hc_dvd hle := by
  rw [cutoffTourVert]

@[simp] theorem cutoffTourVert_zero {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    cutoffTourVert hr hs hk hc_dvd hle 0 = cutoffRoot hr hs hk hc_dvd hle := by
  rw [cutoffTourVert_def]
  split_ifs with ht
  · exact (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).src_zero ht
  · rfl

theorem cutoffTourVert_of_ge {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {t : ℕ} (ht : (r + s) * k₁ ≤ t) :
    cutoffTourVert hr hs hk hc_dvd hle t = cutoffRoot hr hs hk hc_dvd hle := by
  rw [cutoffTourVert_def, dite_eq_right (not_lt.mpr ht)]

@[simp] theorem cutoffTourVert_last {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    cutoffTourVert hr hs hk hc_dvd hle ((r + s) * k₁) = cutoffRoot hr hs hk hc_dvd hle :=
  cutoffTourVert_of_ge hr hs hk hc_dvd hle le_rfl

theorem cutoffTourVert_succ_eq_tgt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (i : Fin ((r + s) * k₁)) :
    (cutoffGraph r s c lam k).tgt (cutoffTour hr hs hk hle i) =
      cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1) := by
  have htour := isAnchoredEulerianTour_cutoffTour (c := c) hr hs hk hc_dvd hle
  rw [cutoffTourVert_def]
  split_ifs with hlt
  · exact htour.tgt_eq_src_succ hlt
  · have hm : 0 < (r + s) * k₁ := Nat.zero_lt_of_lt i.2
    have hi_last : i = ⟨(r + s) * k₁ - 1, Nat.sub_lt hm zero_lt_one⟩ :=
      Fin.ext (by have := i.2; dsimp only; omega)
    rw [hi_last]; exact htour.tgt_last hm

theorem cutoffTourEdge_src_tgt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (i : Fin ((r + s) * k₁)) :
    (cutoffGraph r s c lam k).src (cutoffTour hr hs hk hle i) =
        cutoffTourVert hr hs hk hc_dvd hle i.1 ∧
      (cutoffGraph r s c lam k).tgt (cutoffTour hr hs hk hle i) =
        cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1) :=
  ⟨by rw [cutoffTourVert_def, dite_eq_left i.2], cutoffTourVert_succ_eq_tgt hr hs hk hc_dvd hle i⟩

/-! ### 2. Strip lattice embedding, discrete non-crossing, and southwest monotonicity -/

private def latticeStep (dir : SEDir) (p : ℤ × ℤ) : ℤ × ℤ :=
  match dir with
  | .east => (p.1 + 1, p.2)
  | .south => (p.1, p.2 - 1)

private theorem latticeStep_sub (dir : SEDir) (p : ℤ × ℤ) :
    (latticeStep dir p).1 - (latticeStep dir p).2 = p.1 - p.2 + 1 := by
  cases dir <;> simp [latticeStep] <;> ring

private theorem latticeStep_fst_step (dir : SEDir) (p : ℤ × ℤ) :
    (latticeStep dir p).1 = p.1 ∨ (latticeStep dir p).1 = p.1 + 1 := by
  cases dir <;> simp [latticeStep]

private theorem mrscIntVertexMap_latticeStep {r s c : ℕ} {lam : YoungDiagram}
    {e : BoundaryEdge lam} {p : ℤ × ℤ}
    (hp : mrscIntVertexMap r s c p = (mrscAmbientGraph r s c lam).src e) :
    mrscIntVertexMap r s c (latticeStep e.dir p) = (mrscAmbientGraph r s c lam).tgt e := by
  rcases SEDir.eq_south_or_eq_east e.dir with hS | hE
  · have ht := mrscAmbientGraph_tgt_of_dir_south (r := r) (s := s) (c := c) hS
    rw [hS, latticeStep, ht, ← hp, mrscIntVertexMap_apply, mrscIntVertexMap_apply]
    ext <;> dsimp only
    · ring
    · push_cast; ring
  · have ht := mrscAmbientGraph_tgt_of_dir_east (r := r) (s := s) (c := c) hE
    rw [hE, latticeStep, ht, ← hp, mrscIntVertexMap_apply, mrscIntVertexMap_apply]
    ext <;> dsimp only
    · ring
    · push_cast; ring

private def liftMrscWalk (p₀ : ℤ × ℤ) {r s c : ℕ} {lam : YoungDiagram} :
    ∀ {u w : ℤ × ZMod c}, MrscDirectedWalk r s c lam u w → ℤ × ℤ
  | _, _, .nil _ => p₀
  | _, _, .cons e _ _ rest => liftMrscWalk (latticeStep e.dir p₀) rest

private theorem liftMrscWalk_sub {r s c : ℕ} {lam : YoungDiagram} {u w : ℤ × ZMod c}
    (p₀ : ℤ × ℤ) (p : MrscDirectedWalk r s c lam u w) :
    (liftMrscWalk p₀ p).1 - (liftMrscWalk p₀ p).2 = p₀.1 - p₀.2 + (p.length : ℤ) := by
  induction p generalizing p₀ with
  | nil _ => simp [liftMrscWalk]
  | cons e _ _ _ ih =>
    rw [liftMrscWalk, ih, latticeStep_sub, MrscDirectedWalk.length_cons]
    push_cast; ring

private theorem mrscIntVertexMap_liftMrscWalk {r s c : ℕ} {lam : YoungDiagram} {u w : ℤ × ZMod c}
    {p₀ : ℤ × ℤ} (hp₀ : mrscIntVertexMap r s c p₀ = u) (p : MrscDirectedWalk r s c lam u w) :
    mrscIntVertexMap r s c (liftMrscWalk p₀ p) = w := by
  induction p generalizing p₀ with
  | nil _ => exact hp₀
  | cons e hs ht _ ih =>
    rw [liftMrscWalk]
    exact ih ((mrscIntVertexMap_latticeStep (hp₀.trans hs.symm)).trans ht)

private def cutoffWalkToMrsc {r s c k : ℕ} {lam : YoungDiagram}
    {T : Finset (CutoffEdge r s c lam k)} :
    ∀ {a b : CutoffVert r s c lam k},
      (cutoffGraph r s c lam k).toDirectedMultigraph.DirectedWalk T a b →
        MrscDirectedWalk r s c lam a.1 b.1
  | _, _, .nil _ => .nil _
  | _, _, .cons e _ hs ht rest =>
    .cons e.1 (by rw [← cutoffGraph_src_coe, hs]) (by rw [← cutoffGraph_tgt_coe, ht])
      (cutoffWalkToMrsc rest)

private theorem length_cutoffWalkToMrsc {r s c k : ℕ} {lam : YoungDiagram}
    {T : Finset (CutoffEdge r s c lam k)} {a b : CutoffVert r s c lam k}
    (w : (cutoffGraph r s c lam k).toDirectedMultigraph.DirectedWalk T a b) :
    (cutoffWalkToMrsc w).length = w.length := by
  induction w with
  | nil _ => simp [cutoffWalkToMrsc]
  | cons _ _ _ _ _ ih => simp [cutoffWalkToMrsc, ih]

/-- Canonical first-arrival tree walk from `cutoffRoot` to `u` embedded in `MrscDirectedWalk`. -/
noncomputable def cutoffTreeWalk {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    MrscDirectedWalk r s c lam (cutoffRoot hr hs hk hc_dvd hle).1 u.1 :=
  cutoffWalkToMrsc
    (((cutoffGraph r s c lam k).toDirectedMultigraph.reachesIn_iff_nonempty_directedWalk
      (cutoffTreeEdges hr hs hk hc_dvd hle) (cutoffRoot hr hs hk hc_dvd hle) u).mp
      ((isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle).2.2 u)).some

@[simp] theorem length_cutoffTreeWalk {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    (cutoffTreeWalk hr hs hk hc_dvd hle u).length = cutoffTreeDist hr hs hk hc_dvd hle u := by
  rw [cutoffTreeWalk, length_cutoffWalkToMrsc, cutoffTreeDist_def,
    directedTreeDist_eq_length (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle)]

private theorem mrscIntVertexMap_cutoffRoot_pt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    mrscIntVertexMap r s c (0, ((k₁ * s : ℕ) : ℤ)) = (cutoffRoot hr hs hk hc_dvd hle).1 := by
  rw [cutoffRoot_coe, ← mrscVertexMap_yAxis_cutoff hk hc_dvd, ← mrscIntVertexMap_natCast]
  rfl

/-- Cylindrical winding number of the canonical tree walk to `u` is `cutoffTreeDist u / L`. -/
theorem cylWindingNumber_cutoffTreeWalk {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (u : CutoffVert r s c lam k) :
    cylWindingNumber r s c (-((k₁ * s : ℕ) : ℤ)) (cutoffTreeWalk hr hs hk hc_dvd hle u) =
      cutoffTreeDist hr hs hk hc_dvd hle u / Nat.lcm c (r + s) := by
  have hL : (0 : ℤ) < (Nat.lcm c (r + s) : ℤ) :=
    Nat.cast_pos.mpr (Nat.lcm_pos hc (by omega))
  rw [cylWindingNumber_eq_div hr hs hc hrs (mrscIntVertexMap_cutoffRoot_pt hr hs hk hc_dvd hle)
    (by dsimp only; omega) (by dsimp only; linarith), length_cutoffTreeWalk]
  simp

/-- Cylindrical winding number of the tree walk to `u` extended by one edge `e : u → v` is
`(cutoffTreeDist u + 1) / L`. -/
theorem cylWindingNumber_cutoffTreeWalk_append {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) {u v : CutoffVert r s c lam k}
    (e : CutoffEdge r s c lam k) (hs_e : (cutoffGraph r s c lam k).src e = u)
    (ht_e : (cutoffGraph r s c lam k).tgt e = v) :
    cylWindingNumber r s c (-((k₁ * s : ℕ) : ℤ))
        ((cutoffTreeWalk hr hs hk hc_dvd hle u).append
          (.cons e.1 (by rw [← cutoffGraph_src_coe, hs_e])
            (by rw [← cutoffGraph_tgt_coe, ht_e]) (.nil v.1))) =
      (cutoffTreeDist hr hs hk hc_dvd hle u + 1) / Nat.lcm c (r + s) := by
  have hL : (0 : ℤ) < (Nat.lcm c (r + s) : ℤ) :=
    Nat.cast_pos.mpr (Nat.lcm_pos hc (by omega))
  rw [cylWindingNumber_eq_div hr hs hc hrs (mrscIntVertexMap_cutoffRoot_pt hr hs hk hc_dvd hle)
    (by dsimp only; omega) (by dsimp only; linarith),
    MrscDirectedWalk.length_append, length_cutoffTreeWalk]
  simp

/-- Canonical strip lattice representative of an active vertex `u` in
`-(k₁ * s) ≤ x - y < -(k₁ * s) + lcm(c, r + s)`. -/
noncomputable def cutoffStripPt {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (k₁ : ℕ) {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hu : IsMrscVert r s c lam u) : ℤ × ℤ :=
  (existsUnique_lattice_point_mrsc_strip_int hr hs hc hrs (v := u.1) (i := u.2)
    (let ⟨⟨p, _⟩, hp⟩ := hu
    ⟨(p.1, p.2), congrArg Prod.fst hp, congrArg Prod.snd hp⟩) (-((k₁ * s : ℕ) : ℤ))).choose

theorem cutoffStripPt_spec {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (k₁ : ℕ) {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hu : IsMrscVert r s c lam u) :
    mrscIntVertexMap r s c (cutoffStripPt hr hs hc hrs k₁ hu) = u ∧
      -((k₁ * s : ℕ) : ℤ) ≤
          (cutoffStripPt hr hs hc hrs k₁ hu).1 - (cutoffStripPt hr hs hc hrs k₁ hu).2 ∧
        (cutoffStripPt hr hs hc hrs k₁ hu).1 - (cutoffStripPt hr hs hc hrs k₁ hu).2 <
          -((k₁ * s : ℕ) : ℤ) + (Nat.lcm c (r + s) : ℤ) := by
  have hspec := (existsUnique_lattice_point_mrsc_strip_int hr hs hc hrs (v := u.1) (i := u.2)
    (let ⟨⟨p, _⟩, hp⟩ := hu
    ⟨(p.1, p.2), congrArg Prod.fst hp, congrArg Prod.snd hp⟩) (-((k₁ * s : ℕ) : ℤ))).choose_spec.1
  exact ⟨Prod.ext hspec.1 hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

theorem cutoffStripPt_unique {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (k₁ : ℕ) {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hu : IsMrscVert r s c lam u) {p : ℤ × ℤ} (hp : mrscIntVertexMap r s c p = u)
    (hlo : -((k₁ * s : ℕ) : ℤ) ≤ p.1 - p.2)
    (hhi : p.1 - p.2 < -((k₁ * s : ℕ) : ℤ) + (Nat.lcm c (r + s) : ℤ)) :
    p = cutoffStripPt hr hs hc hrs k₁ hu :=
  (existsUnique_lattice_point_mrsc_strip_int hr hs hc hrs (v := u.1) (i := u.2)
    (let ⟨⟨q, _⟩, hq⟩ := hu
    ⟨(q.1, q.2), congrArg Prod.fst hq, congrArg Prod.snd hq⟩) (-((k₁ * s : ℕ) : ℤ))).choose_spec.2
    p ⟨congrArg Prod.fst hp, congrArg Prod.snd hp, hlo, hhi⟩

theorem cutoffStripPt_cutoffRoot {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) :
    cutoffStripPt hr hs hc hrs k₁ (cutoffRoot hr hs hk hc_dvd hle).2.1 =
      (0, ((k₁ * s : ℕ) : ℤ)) :=
  (cutoffStripPt_unique hr hs hc hrs k₁ _ (mrscIntVertexMap_cutoffRoot_pt hr hs hk hc_dvd hle)
    (by dsimp only; omega)
    (by
      have hL : (0 : ℤ) < (Nat.lcm c (r + s) : ℤ) :=
        Nat.cast_pos.mpr (Nat.lcm_pos hc (by omega))
      dsimp only; linarith)).symm

/-- For every `u : CutoffVert r s c lam k`, its strip representative has height
`-(k₁ * s) + cutoffTreeDist u % lcm(c, r + s)`. -/
theorem cutoffStripPt_sub_eq {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (u : CutoffVert r s c lam k) :
    (cutoffStripPt hr hs hc hrs k₁ u.2.1).1 - (cutoffStripPt hr hs hc hrs k₁ u.2.1).2 =
      -((k₁ * s : ℕ) : ℤ) +
        ((cutoffTreeDist hr hs hk hc_dvd hle u % Nat.lcm c (r + s) : ℕ) : ℤ) := by
  set L := Nat.lcm c (r + s)
  set d := L / (r + s)
  have hL : 0 < L := Nat.lcm_pos hc (by omega)
  have hd_mul : (d : ℤ) * ((r : ℤ) + (s : ℤ)) = (L : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
  let w := cutoffTreeWalk hr hs hk hc_dvd hle u
  let p_end := liftMrscWalk (0, ((k₁ * s : ℕ) : ℤ)) w
  have hp_end_map : mrscIntVertexMap r s c p_end = u.1 :=
    mrscIntVertexMap_liftMrscWalk (mrscIntVertexMap_cutoffRoot_pt hr hs hk hc_dvd hle) w
  have hp_end_sub : p_end.1 - p_end.2 =
      -((k₁ * s : ℕ) : ℤ) + (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) := by
    dsimp only [p_end]; rw [liftMrscWalk_sub, length_cutoffTreeWalk]; dsimp only; ring
  let q := cutoffTreeDist hr hs hk hc_dvd hle u / L
  let t := cutoffTreeDist hr hs hk hc_dvd hle u % L
  let p_strip : ℤ × ℤ :=
    (p_end.1 - (q : ℤ) * (d : ℤ) * (r : ℤ), p_end.2 + (q : ℤ) * (d : ℤ) * (s : ℤ))
  have hp_strip_map : mrscIntVertexMap r s c p_strip = u.1 := by
    rw [← hp_end_map]
    exact (mrscIntVertexMap_eq_iff_shift hr hs hrs).mpr
      ⟨-(q : ℤ), by dsimp only [p_strip]; ring, by dsimp only [p_strip]; ring⟩
  have hdiv_mod : (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) = (q : ℤ) * (L : ℤ) + (t : ℤ) := by
    have hdm := Nat.div_add_mod (cutoffTreeDist hr hs hk hc_dvd hle u) L
    have hdm' : cutoffTreeDist hr hs hk hc_dvd hle u = q * L + t := by
      dsimp only [q, t]; linarith
    exact_mod_cast hdm'
  have hp_strip_sub : p_strip.1 - p_strip.2 = -((k₁ * s : ℕ) : ℤ) + (t : ℤ) := by
    dsimp only [p_strip]
    calc p_end.1 - (q : ℤ) * (d : ℤ) * (r : ℤ) - (p_end.2 + (q : ℤ) * (d : ℤ) * (s : ℤ))
        = (p_end.1 - p_end.2) - (q : ℤ) * ((d : ℤ) * ((r : ℤ) + (s : ℤ))) := by ring
      _ = -((k₁ * s : ℕ) : ℤ) + (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) -
          (q : ℤ) * (L : ℤ) := by rw [hp_end_sub, hd_mul]
      _ = -((k₁ * s : ℕ) : ℤ) + (t : ℤ) := by rw [hdiv_mod]; ring
  have ht_lt : (t : ℤ) < (L : ℤ) := Int.ofNat_lt.mpr (Nat.mod_lt _ hL)
  have ht_nn : (0 : ℤ) ≤ (t : ℤ) := Nat.cast_nonneg _
  rw [← cutoffStripPt_unique hr hs hc hrs k₁ u.2.1 hp_strip_map (by omega) (by omega),
    hp_strip_sub]

/-- Maximal root property on `x - y = -(k₁ * s)`: any `CutoffVert` lattice point on this line
has `p.1 ≤ 0`, with equality iff `u = cutoffRoot`. -/
theorem fst_le_zero_of_sub_eq {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} {p : ℤ × ℤ} (hp : mrscIntVertexMap r s c p = u.1)
    (hsub : p.1 - p.2 = -((k₁ * s : ℕ) : ℤ)) :
    p.1 ≤ 0 ∧ (p.1 = 0 ↔ u = cutoffRoot hr hs hk hc_dvd hle) := by
  have hk_r : (k : ℤ) = (r : ℤ) * ((k₁ * s : ℕ) : ℤ) := by rw [hk]; push_cast; ring
  have hwt : (s : ℤ) * p.1 + (r : ℤ) * p.2 = u.1.1 := by
    simpa [mrscIntVertexMap_apply] using congrArg Prod.fst hp
  have hlin : ((r : ℤ) + (s : ℤ)) * p.1 + (r : ℤ) * ((k₁ * s : ℕ) : ℤ) = u.1.1 := by nlinarith
  have hle_k : u.1.1 ≤ (r : ℤ) * ((k₁ * s : ℕ) : ℤ) := by rw [← hk_r]; exact u.2.2
  have hrs_pos : (0 : ℤ) < (r : ℤ) + (s : ℤ) := by positivity
  have hp1_le : p.1 ≤ 0 := by nlinarith
  refine ⟨hp1_le, ⟨fun hp0 ↦ Subtype.ext ?_, fun hu ↦ ?_⟩⟩
  · have hp_eq : p = (0, ((k₁ * s : ℕ) : ℤ)) := Prod.ext hp0 (by omega)
    rw [← hp, hp_eq, mrscIntVertexMap_cutoffRoot_pt hr hs hk hc_dvd hle]
  · have hu_fst : u.1.1 = (r : ℤ) * ((k₁ * s : ℕ) : ℤ) := by rw [← hk_r, hu, cutoffRoot_coe]
    nlinarith

private noncomputable def cutoffTreeInEdge {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} (hu : u ≠ cutoffRoot hr hs hk hc_dvd hle) :
    CutoffEdge r s c lam k :=
  ((isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle).2.1 u hu).choose

private theorem cutoffTreeInEdge_mem {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} (hu : u ≠ cutoffRoot hr hs hk hc_dvd hle) :
    cutoffTreeInEdge hr hs hk hc_dvd hle hu ∈ cutoffTreeEdges hr hs hk hc_dvd hle :=
  ((isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle).2.1 u hu).choose_spec.1.1

private theorem cutoffTreeInEdge_tgt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} (hu : u ≠ cutoffRoot hr hs hk hc_dvd hle) :
    (cutoffGraph r s c lam k).tgt (cutoffTreeInEdge hr hs hk hc_dvd hle hu) = u :=
  ((isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle).2.1 u hu).choose_spec.1.2

private noncomputable def cutoffAnc {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) : ℕ → CutoffVert r s c lam k
  | 0 => u
  | j + 1 =>
    let v := cutoffAnc hr hs hk hc_dvd hle u j
    if hv : v = cutoffRoot hr hs hk hc_dvd hle then v
    else (cutoffGraph r s c lam k).src (cutoffTreeInEdge hr hs hk hc_dvd hle hv)

private theorem cutoffTreeDist_cutoffAnc {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    ∀ j ≤ cutoffTreeDist hr hs hk hc_dvd hle u,
      cutoffTreeDist hr hs hk hc_dvd hle (cutoffAnc hr hs hk hc_dvd hle u j) =
        cutoffTreeDist hr hs hk hc_dvd hle u - j := by
  intro j; induction j with
  | zero => intro _; simp [cutoffAnc]
  | succ j ih =>
    intro hj
    have hj_le : j ≤ cutoffTreeDist hr hs hk hc_dvd hle u := Nat.le_of_succ_le hj
    have hdist_j := ih hj_le
    set v := cutoffAnc hr hs hk hc_dvd hle u j
    have hv_ne : v ≠ cutoffRoot hr hs hk hc_dvd hle := fun h ↦ by
      rw [h, cutoffTreeDist_root] at hdist_j; omega
    have hstep := cutoffTreeDist_tgt hr hs hk hc_dvd hle
      (cutoffTreeInEdge_mem hr hs hk hc_dvd hle hv_ne)
    rw [cutoffTreeInEdge_tgt] at hstep
    change cutoffTreeDist hr hs hk hc_dvd hle
      (if hv : v = cutoffRoot hr hs hk hc_dvd hle then v
      else (cutoffGraph r s c lam k).src (cutoffTreeInEdge hr hs hk hc_dvd hle hv)) = _
    rw [dite_eq_right hv_ne]
    omega

private theorem cutoffAnc_add {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) (a b : ℕ) :
    cutoffAnc hr hs hk hc_dvd hle u (a + b) =
      cutoffAnc hr hs hk hc_dvd hle (cutoffAnc hr hs hk hc_dvd hle u a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, cutoffAnc, ih]; rfl

private noncomputable def cutoffAncestorAt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) (m : ℕ) : CutoffVert r s c lam k :=
  cutoffAnc hr hs hk hc_dvd hle u (cutoffTreeDist hr hs hk hc_dvd hle u - m)

private theorem cutoffTreeDist_cutoffAncestorAt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} {m : ℕ} (hm : m ≤ cutoffTreeDist hr hs hk hc_dvd hle u) :
    cutoffTreeDist hr hs hk hc_dvd hle (cutoffAncestorAt hr hs hk hc_dvd hle u m) = m := by
  rw [cutoffAncestorAt, cutoffTreeDist_cutoffAnc hr hs hk hc_dvd hle u _ (Nat.sub_le _ _)]
  omega

private theorem cutoffAncestorAt_self {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    cutoffAncestorAt hr hs hk hc_dvd hle u (cutoffTreeDist hr hs hk hc_dvd hle u) = u := by
  rw [cutoffAncestorAt, Nat.sub_self, cutoffAnc]

private theorem cutoffAncestorAt_step {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} {m : ℕ} (hm : m + 1 ≤ cutoffTreeDist hr hs hk hc_dvd hle u) :
    ∃ hv : cutoffAncestorAt hr hs hk hc_dvd hle u (m + 1) ≠ cutoffRoot hr hs hk hc_dvd hle,
      cutoffAncestorAt hr hs hk hc_dvd hle u m =
        (cutoffGraph r s c lam k).src (cutoffTreeInEdge hr hs hk hc_dvd hle hv) := by
  have hdist := cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hm
  have hv : cutoffAncestorAt hr hs hk hc_dvd hle u (m + 1) ≠ cutoffRoot hr hs hk hc_dvd hle :=
    fun h ↦ by rw [h, cutoffTreeDist_root] at hdist; omega
  refine ⟨hv, ?_⟩
  dsimp only [cutoffAncestorAt]
  rw [show cutoffTreeDist hr hs hk hc_dvd hle u - m =
    (cutoffTreeDist hr hs hk hc_dvd hle u - (m + 1)) + 1 by omega, cutoffAnc]
  exact dite_eq_right hv

private theorem cutoffAncestorAt_eq_of_eq {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u v : CutoffVert r s c lam k} {m : ℕ} (hu : m ≤ cutoffTreeDist hr hs hk hc_dvd hle u)
    (hv : m ≤ cutoffTreeDist hr hs hk hc_dvd hle v)
    (heq : cutoffAncestorAt hr hs hk hc_dvd hle u m =
      cutoffAncestorAt hr hs hk hc_dvd hle v m) :
    ∀ i ≤ m, cutoffAncestorAt hr hs hk hc_dvd hle u i =
      cutoffAncestorAt hr hs hk hc_dvd hle v i := by
  intro i hi
  rw [cutoffAncestorAt, cutoffAncestorAt,
    show cutoffTreeDist hr hs hk hc_dvd hle u - i =
      (cutoffTreeDist hr hs hk hc_dvd hle u - m) + (m - i) by omega,
    show cutoffTreeDist hr hs hk hc_dvd hle v - i =
      (cutoffTreeDist hr hs hk hc_dvd hle v - m) + (m - i) by omega,
    cutoffAnc_add, cutoffAnc_add]
  exact congrArg (fun z ↦ cutoffAnc hr hs hk hc_dvd hle z (m - i)) heq

private theorem cutoffAncestorAt_src_treeEdge {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {w v : CutoffVert r s c lam k} {eT : CutoffEdge r s c lam k}
    (heT : eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle)
    (hsT : (cutoffGraph r s c lam k).src eT = w)
    (htT : (cutoffGraph r s c lam k).tgt eT = v) :
    cutoffAncestorAt hr hs hk hc_dvd hle v (cutoffTreeDist hr hs hk hc_dvd hle w) = w := by
  have hdist := cutoffTreeDist_tgt hr hs hk hc_dvd hle heT
  rw [hsT, htT] at hdist
  have hne : v ≠ cutoffRoot hr hs hk hc_dvd hle := fun h ↦ by
    rw [h, cutoffTreeDist_root] at hdist; omega
  have heq : eT = cutoffTreeInEdge hr hs hk hc_dvd hle hne :=
    ((isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle).2.1 v hne).unique
      ⟨heT, htT⟩ ⟨cutoffTreeInEdge_mem hr hs hk hc_dvd hle hne,
        cutoffTreeInEdge_tgt hr hs hk hc_dvd hle hne⟩
  rw [cutoffAncestorAt, hdist, Nat.add_sub_cancel_left]
  change (if hv : v = cutoffRoot hr hs hk hc_dvd hle then v
    else (cutoffGraph r s c lam k).src (cutoffTreeInEdge hr hs hk hc_dvd hle hv)) = w
  rw [dite_eq_right hne, ← heq, hsT]

private noncomputable def cutoffBranchPt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) (base : ℕ) (p₀ : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => p₀
  | j + 1 =>
    let v := cutoffAncestorAt hr hs hk hc_dvd hle u (base + (j + 1))
    if hv : v = cutoffRoot hr hs hk hc_dvd hle then
      cutoffBranchPt hr hs hk hc_dvd hle u base p₀ j
    else
      latticeStep (cutoffTreeInEdge hr hs hk hc_dvd hle hv).1.dir
        (cutoffBranchPt hr hs hk hc_dvd hle u base p₀ j)

private theorem cutoffBranchPt_sub {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) (base : ℕ) (p₀ : ℤ × ℤ) :
    ∀ j, base + j ≤ cutoffTreeDist hr hs hk hc_dvd hle u →
      (cutoffBranchPt hr hs hk hc_dvd hle u base p₀ j).1 -
        (cutoffBranchPt hr hs hk hc_dvd hle u base p₀ j).2 = p₀.1 - p₀.2 + (j : ℤ) := by
  intro j; induction j with
  | zero => intro _; simp [cutoffBranchPt]
  | succ j ih =>
    intro hj
    obtain ⟨hv, _⟩ := cutoffAncestorAt_step hr hs hk hc_dvd hle hj
    have hv' : cutoffAncestorAt hr hs hk hc_dvd hle u (base + (j + 1)) ≠
        cutoffRoot hr hs hk hc_dvd hle := hv
    have ih' := ih (Nat.le_of_succ_le hj)
    dsimp only [cutoffBranchPt]
    rw [dite_eq_right hv', latticeStep_sub, ih']; push_cast; ring

private theorem cutoffBranchPt_fst_step {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) (base : ℕ) (p₀ : ℤ × ℤ) (j : ℕ) :
    (cutoffBranchPt hr hs hk hc_dvd hle u base p₀ (j + 1)).1 =
        (cutoffBranchPt hr hs hk hc_dvd hle u base p₀ j).1 ∨
      (cutoffBranchPt hr hs hk hc_dvd hle u base p₀ (j + 1)).1 =
        (cutoffBranchPt hr hs hk hc_dvd hle u base p₀ j).1 + 1 := by
  dsimp only [cutoffBranchPt]
  split_ifs with hv
  · exact Or.inl rfl
  · exact latticeStep_fst_step _ _

private theorem mrscIntVertexMap_cutoffBranchPt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) (base : ℕ) (p₀ : ℤ × ℤ)
    (hp₀ : mrscIntVertexMap r s c p₀ = (cutoffAncestorAt hr hs hk hc_dvd hle u base).1) :
    ∀ j, base + j ≤ cutoffTreeDist hr hs hk hc_dvd hle u →
      mrscIntVertexMap r s c (cutoffBranchPt hr hs hk hc_dvd hle u base p₀ j) =
        (cutoffAncestorAt hr hs hk hc_dvd hle u (base + j)).1 := by
  intro j; induction j with
  | zero => intro _; simpa [cutoffBranchPt] using hp₀
  | succ j ih =>
    intro hj
    obtain ⟨hv, hanc⟩ := cutoffAncestorAt_step hr hs hk hc_dvd hle hj
    have hv' : cutoffAncestorAt hr hs hk hc_dvd hle u (base + (j + 1)) ≠
        cutoffRoot hr hs hk hc_dvd hle := hv
    have ih' := ih (Nat.le_of_succ_le hj)
    dsimp only [cutoffBranchPt]
    rw [dite_eq_right hv']
    have hanc' : cutoffAncestorAt hr hs hk hc_dvd hle u (base + j) =
        (cutoffGraph r s c lam k).src (cutoffTreeInEdge hr hs hk hc_dvd hle hv') := hanc
    have hsrc : mrscIntVertexMap r s c (cutoffBranchPt hr hs hk hc_dvd hle u base p₀ j) =
        (mrscAmbientGraph r s c lam).src (cutoffTreeInEdge hr hs hk hc_dvd hle hv').1 := by
      rw [ih', hanc', ← cutoffGraph_src_coe]
    have ht := mrscIntVertexMap_latticeStep hsrc
    rw [← cutoffGraph_tgt_coe, cutoffTreeInEdge_tgt] at ht
    exact ht

private noncomputable def stripAnc {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (x : CutoffVert r s c lam k) (q : ℕ) : ℤ × ℤ :=
  cutoffStripPt hr hs hc hrs k₁
    (cutoffAncestorAt hr hs hk hc_dvd hle x (q * Nat.lcm c (r + s))).2.1

private noncomputable def stripBranch {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (x : CutoffVert r s c lam k) (q j : ℕ) : ℤ × ℤ :=
  cutoffBranchPt hr hs hk hc_dvd hle x (q * Nat.lcm c (r + s))
    (stripAnc hr hs hc hrs hk hc_dvd hle x q) j

private theorem stripAnc_eq_of_dist_eq {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {x : CutoffVert r s c lam k} {q : ℕ}
    (h : q * Nat.lcm c (r + s) = cutoffTreeDist hr hs hk hc_dvd hle x) :
    stripAnc hr hs hc hrs hk hc_dvd hle x q = cutoffStripPt hr hs hc hrs k₁ x.2.1 := by
  simp only [stripAnc, h, cutoffAncestorAt_self]

private theorem stripAnc_sub {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (x : CutoffVert r s c lam k) {q : ℕ}
    (hq : q * Nat.lcm c (r + s) ≤ cutoffTreeDist hr hs hk hc_dvd hle x) :
    (stripAnc hr hs hc hrs hk hc_dvd hle x q).1 -
      (stripAnc hr hs hc hrs hk hc_dvd hle x q).2 = -((k₁ * s : ℕ) : ℤ) := by
  set L := Nat.lcm c (r + s)
  set A_vert := cutoffAncestorAt hr hs hk hc_dvd hle x (q * L)
  have hdA : cutoffTreeDist hr hs hk hc_dvd hle A_vert = q * L :=
    cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hq
  dsimp only [stripAnc]
  rw [cutoffStripPt_sub_eq hr hs hc hrs hk hc_dvd hle A_vert, hdA, Nat.mul_mod_left]; simp

private theorem stripBranch_sub {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (x : CutoffVert r s c lam k) {q j : ℕ}
    (hle_x : q * Nat.lcm c (r + s) + j ≤ cutoffTreeDist hr hs hk hc_dvd hle x) :
    (stripBranch hr hs hc hrs hk hc_dvd hle x q j).1 -
      (stripBranch hr hs hc hrs hk hc_dvd hle x q j).2 = -((k₁ * s : ℕ) : ℤ) + (j : ℤ) := by
  rw [stripBranch, cutoffBranchPt_sub hr hs hk hc_dvd hle x _ _ j hle_x,
    stripAnc_sub hr hs hc hrs hk hc_dvd hle x (Nat.le_trans (Nat.le_add_right _ _) hle_x)]

private theorem stripBranch_fst_step {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (x : CutoffVert r s c lam k) (q j : ℕ) :
    (stripBranch hr hs hc hrs hk hc_dvd hle x q (j + 1)).1 =
        (stripBranch hr hs hc hrs hk hc_dvd hle x q j).1 ∨
      (stripBranch hr hs hc hrs hk hc_dvd hle x q (j + 1)).1 =
        (stripBranch hr hs hc hrs hk hc_dvd hle x q j).1 + 1 :=
  cutoffBranchPt_fst_step hr hs hk hc_dvd hle x (q * Nat.lcm c (r + s)) _ j

private theorem mrscIntVertexMap_stripBranch {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (x : CutoffVert r s c lam k)
    {q j : ℕ} (hle_x : q * Nat.lcm c (r + s) + j ≤ cutoffTreeDist hr hs hk hc_dvd hle x) :
    mrscIntVertexMap r s c (stripBranch hr hs hc hrs hk hc_dvd hle x q j) =
      (cutoffAncestorAt hr hs hk hc_dvd hle x (q * Nat.lcm c (r + s) + j)).1 :=
  mrscIntVertexMap_cutoffBranchPt hr hs hk hc_dvd hle x (q * Nat.lcm c (r + s))
    (stripAnc hr hs hc hrs hk hc_dvd hle x q) (cutoffStripPt_spec hr hs hc hrs k₁ _).1 j hle_x

private theorem stripBranch_eq_stripPt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {x : CutoffVert r s c lam k} {q j : ℕ}
    (hj_lt : j < Nat.lcm c (r + s))
    (hj_le : q * Nat.lcm c (r + s) + j ≤ cutoffTreeDist hr hs hk hc_dvd hle x) :
    stripBranch hr hs hc hrs hk hc_dvd hle x q j =
      cutoffStripPt hr hs hc hrs k₁
        (cutoffAncestorAt hr hs hk hc_dvd hle x (q * Nat.lcm c (r + s) + j)).2.1 := by
  have hsub := stripBranch_sub hr hs hc hrs hk hc_dvd hle x hj_le
  have hmap := mrscIntVertexMap_stripBranch hr hs hc hrs hk hc_dvd hle x hj_le
  exact cutoffStripPt_unique hr hs hc hrs k₁ _ hmap (by omega) (by omega)

private theorem stripBranch_upper_shift {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {x : CutoffVert r s c lam k} {q : ℕ}
    (hle_x : (q + 1) * Nat.lcm c (r + s) ≤ cutoffTreeDist hr hs hk hc_dvd hle x) :
    stripBranch hr hs hc hrs hk hc_dvd hle x q (Nat.lcm c (r + s)) =
      ((stripAnc hr hs hc hrs hk hc_dvd hle x (q + 1)).1 +
          ((Nat.lcm c (r + s) / (r + s) : ℕ) : ℤ) * (r : ℤ),
        (stripAnc hr hs hc hrs hk hc_dvd hle x (q + 1)).2 -
          ((Nat.lcm c (r + s) / (r + s) : ℕ) : ℤ) * (s : ℤ)) := by
  set L := Nat.lcm c (r + s); set d := L / (r + s)
  have hd_mul : (d : ℤ) * ((r : ℤ) + (s : ℤ)) = (L : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
  have hle_L : q * L + L ≤ cutoffTreeDist hr hs hk hc_dvd hle x := by
    simpa [Nat.succ_mul] using hle_x
  set P := stripBranch hr hs hc hrs hk hc_dvd hle x q L
  have hP_sub : P.1 - P.2 = -((k₁ * s : ℕ) : ℤ) + (L : ℤ) :=
    stripBranch_sub hr hs hc hrs hk hc_dvd hle x hle_L
  have hP_map : mrscIntVertexMap r s c P =
      (cutoffAncestorAt hr hs hk hc_dvd hle x ((q + 1) * L)).1 := by
    have hmap := mrscIntVertexMap_stripBranch hr hs hc hrs hk hc_dvd hle x hle_L
    rwa [show q * L + L = (q + 1) * L by ring] at hmap
  let P_shift : ℤ × ℤ := (P.1 - (d : ℤ) * (r : ℤ), P.2 + (d : ℤ) * (s : ℤ))
  have hPs_map : mrscIntVertexMap r s c P_shift =
      (cutoffAncestorAt hr hs hk hc_dvd hle x ((q + 1) * L)).1 := by
    rw [← hP_map]
    exact (mrscIntVertexMap_eq_iff_shift hr hs hrs).mpr
      ⟨-1, by dsimp only [P_shift]; ring, by dsimp only [P_shift]; ring⟩
  have hPs_sub : P_shift.1 - P_shift.2 = -((k₁ * s : ℕ) : ℤ) := by
    dsimp only [P_shift]
    calc P.1 - (d : ℤ) * (r : ℤ) - (P.2 + (d : ℤ) * (s : ℤ))
        = (P.1 - P.2) - (d : ℤ) * ((r : ℤ) + (s : ℤ)) := by ring
      _ = -((k₁ * s : ℕ) : ℤ) := by rw [hP_sub, hd_mul]; ring
  have hL_pos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr (Nat.lcm_pos hc (by omega))
  have hPs_eq := cutoffStripPt_unique hr hs hc hrs k₁
    (cutoffAncestorAt hr hs hk hc_dvd hle x ((q + 1) * L)).2.1 hPs_map (by omega) (by omega)
  change P = ((stripAnc hr hs hc hrs hk hc_dvd hle x (q + 1)).1 + (d : ℤ) * (r : ℤ),
    (stripAnc hr hs hc hrs hk hc_dvd hle x (q + 1)).2 - (d : ℤ) * (s : ℤ))
  dsimp only [stripAnc]; rw [← hPs_eq]; ext <;> dsimp only [P_shift] <;> ring

private theorem discrete_nonCrossing {n : ℤ} {γ₁ γ₂ : ℕ → ℤ × ℤ} {M : ℕ}
    (hsub₁ : ∀ j ≤ M, (γ₁ j).1 - (γ₁ j).2 = n + (j : ℤ))
    (hsub₂ : ∀ j ≤ M, (γ₂ j).1 - (γ₂ j).2 = n + (j : ℤ))
    (hstep₁ : ∀ j < M, (γ₁ (j + 1)).1 = (γ₁ j).1 ∨ (γ₁ (j + 1)).1 = (γ₁ j).1 + 1)
    (hstep₂ : ∀ j < M, (γ₂ (j + 1)).1 = (γ₂ j).1 ∨ (γ₂ (j + 1)).1 = (γ₂ j).1 + 1)
    (hstart : (γ₁ 0).1 < (γ₂ 0).1)
    (hend : (γ₂ M).1 ≤ (γ₁ M).1) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ m₀ ≤ M ∧ γ₁ m₀ = γ₂ m₀ := by
  have hf : ∀ m ≤ M, (γ₂ m).1 ≤ (γ₁ m).1 →
      ∃ m₀ : ℕ, 0 < m₀ ∧ m₀ ≤ m ∧ (γ₁ m₀).1 = (γ₂ m₀).1 := by
    intro m; induction m with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro hm hle
      by_cases hm_le : (γ₂ m).1 ≤ (γ₁ m).1
      · obtain ⟨m₀, hm₀_pos, hm₀_le, hm₀_eq⟩ := ih (Nat.le_of_succ_le hm) hm_le
        exact ⟨m₀, hm₀_pos, hm₀_le.trans (Nat.le_succ m), hm₀_eq⟩
      · have := hstep₁ m (Nat.lt_of_succ_le hm); have := hstep₂ m (Nat.lt_of_succ_le hm)
        exact ⟨m + 1, Nat.succ_pos m, le_rfl, by omega⟩
  obtain ⟨m₀, hm₀_pos, hm₀_le, hm₀_fst⟩ := hf M le_rfl hend
  have := hsub₁ m₀ hm₀_le; have := hsub₂ m₀ hm₀_le
  exact ⟨m₀, hm₀_pos, hm₀_le, Prod.ext hm₀_fst (by omega)⟩

private theorem ne_quot_of_stripBranch_eq {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) {x y : CutoffVert r s c lam k}
    {q₁ q₂ m : ℕ}
    (hx : q₁ * Nat.lcm c (r + s) + m ≤ cutoffTreeDist hr hs hk hc_dvd hle x)
    (hy : q₂ * Nat.lcm c (r + s) + m ≤ cutoffTreeDist hr hs hk hc_dvd hle y)
    (heq : stripBranch hr hs hc hrs hk hc_dvd hle x q₁ m =
      stripBranch hr hs hc hrs hk hc_dvd hle y q₂ m) : q₁ = q₂ := by
  set L := Nat.lcm c (r + s)
  have hL : 0 < L := Nat.lcm_pos hc (by omega)
  have hmap₁ := mrscIntVertexMap_stripBranch hr hs hc hrs hk hc_dvd hle x hx
  have hmap₂ := mrscIntVertexMap_stripBranch hr hs hc hrs hk hc_dvd hle y hy
  have hanc_eq : cutoffAncestorAt hr hs hk hc_dvd hle x (q₁ * L + m) =
      cutoffAncestorAt hr hs hk hc_dvd hle y (q₂ * L + m) :=
    Subtype.ext (hmap₁.symm.trans ((congrArg (mrscIntVertexMap r s c) heq).trans hmap₂))
  have hdist_eq : q₁ * L + m = q₂ * L + m := by
    rw [← cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hx, hanc_eq,
      cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hy]
  exact mul_right_cancel₀ hL.ne' (Nat.add_right_cancel hdist_eq)

private theorem ne_of_stripBranch_cross {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {x y : CutoffVert r s c lam k} {qx qy M : ℕ}
    (hx : qx * Nat.lcm c (r + s) + M ≤ cutoffTreeDist hr hs hk hc_dvd hle x)
    (hy : qy * Nat.lcm c (r + s) + M ≤ cutoffTreeDist hr hs hk hc_dvd hle y)
    (hstart : (stripAnc hr hs hc hrs hk hc_dvd hle x qx).1 <
      (stripAnc hr hs hc hrs hk hc_dvd hle y qy).1)
    (hend : (stripBranch hr hs hc hrs hk hc_dvd hle y qy M).1 ≤
      (stripBranch hr hs hc hrs hk hc_dvd hle x qx M).1) : qx = qy := by
  obtain ⟨m₀, _, hm₀_le, hm₀_eq⟩ := discrete_nonCrossing
    (fun j hj ↦ stripBranch_sub hr hs hc hrs hk hc_dvd hle x
      (Nat.le_trans (Nat.add_le_add_left hj _) hx))
    (fun j hj ↦ stripBranch_sub hr hs hc hrs hk hc_dvd hle y
      (Nat.le_trans (Nat.add_le_add_left hj _) hy))
    (fun j _ ↦ stripBranch_fst_step hr hs hc hrs hk hc_dvd hle x qx j)
    (fun j _ ↦ stripBranch_fst_step hr hs hc hrs hk hc_dvd hle y qy j)
    hstart hend
  exact ne_quot_of_stripBranch_eq hr hs hc hrs hk hc_dvd hle
    (Nat.le_trans (Nat.add_le_add_left hm₀_le _) hx)
    (Nat.le_trans (Nat.add_le_add_left hm₀_le _) hy) hm₀_eq

/-- Southwest monotonicity on the lower boundary `x - y = -(k₁ * s)`:
if `d(A) = q_A * L`, `d(B) = q_B * L`, and `B_pt.1 ≤ A_pt.1`, then `q_A ≤ q_B`. -/
theorem cutoffStripPt_southwest_mono {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {A B : CutoffVert r s c lam k} {qA qB : ℕ}
    (hdA : cutoffTreeDist hr hs hk hc_dvd hle A = qA * Nat.lcm c (r + s))
    (hdB : cutoffTreeDist hr hs hk hc_dvd hle B = qB * Nat.lcm c (r + s))
    (hle_pt : (cutoffStripPt hr hs hc hrs k₁ B.2.1).1 ≤
      (cutoffStripPt hr hs hc hrs k₁ A.2.1).1) : qA ≤ qB := by
  set L := Nat.lcm c (r + s); have hL : 0 < L := Nat.lcm_pos hc (by omega)
  suffices hmain : ∀ qA : ℕ, ∀ {A B : CutoffVert r s c lam k} {qB : ℕ},
      cutoffTreeDist hr hs hk hc_dvd hle A = qA * L →
      cutoffTreeDist hr hs hk hc_dvd hle B = qB * L →
      (cutoffStripPt hr hs hc hrs k₁ B.2.1).1 ≤
        (cutoffStripPt hr hs hc hrs k₁ A.2.1).1 → qA ≤ qB from hmain qA hdA hdB hle_pt
  intro qA; induction qA using Nat.strong_induction_on with
  | ind qA ih =>
    intro A B qB hdA hdB hle_pt
    rcases Nat.eq_zero_or_pos qA with rfl | hqA_pos
    · exact Nat.zero_le qB
    have hA_sub : (cutoffStripPt hr hs hc hrs k₁ A.2.1).1 -
        (cutoffStripPt hr hs hc hrs k₁ A.2.1).2 = -((k₁ * s : ℕ) : ℤ) := by
      rw [cutoffStripPt_sub_eq hr hs hc hrs hk hc_dvd hle A, hdA, Nat.mul_mod_left]; simp
    have hB_sub : (cutoffStripPt hr hs hc hrs k₁ B.2.1).1 -
        (cutoffStripPt hr hs hc hrs k₁ B.2.1).2 = -((k₁ * s : ℕ) : ℤ) := by
      rw [cutoffStripPt_sub_eq hr hs hc hrs hk hc_dvd hle B, hdB, Nat.mul_mod_left]; simp
    have hA_max := fst_le_zero_of_sub_eq hr hs hk hc_dvd hle
      (cutoffStripPt_spec hr hs hc hrs k₁ A.2.1).1 hA_sub
    have hB_max := fst_le_zero_of_sub_eq hr hs hk hc_dvd hle
      (cutoffStripPt_spec hr hs hc hrs k₁ B.2.1).1 hB_sub
    rcases Nat.eq_zero_or_pos qB with rfl | hqB_pos
    · exfalso
      have hB_rt : B = cutoffRoot hr hs hk hc_dvd hle := by
        by_contra hne; have := cutoffTreeDist_pos_of_ne hr hs hk hc_dvd hle hne; omega
      have hB0 : (cutoffStripPt hr hs hc hrs k₁ B.2.1).1 = 0 := hB_max.2.mpr hB_rt
      have hA_rt : A = cutoffRoot hr hs hk hc_dvd hle := hA_max.2.mp (by omega)
      rw [hA_rt, cutoffTreeDist_root] at hdA; have := Nat.mul_pos hqA_pos hL; omega
    · rcases eq_or_lt_of_le hle_pt with heq_fst | hlt_fst
      · have hpt_eq : cutoffStripPt hr hs hc hrs k₁ B.2.1 =
            cutoffStripPt hr hs hc hrs k₁ A.2.1 := Prod.ext heq_fst (by omega)
        have hBA : B = A := Subtype.ext <| by
          rw [← (cutoffStripPt_spec hr hs hc hrs k₁ B.2.1).1,
            ← (cutoffStripPt_spec hr hs hc hrs k₁ A.2.1).1, hpt_eq]
        rw [hBA, hdA] at hdB; have := mul_right_cancel₀ hL.ne' hdB; omega
      · set qA' := qA - 1; set qB' := qB - 1
        have hqA_eq : (qA' + 1) * L = cutoffTreeDist hr hs hk hc_dvd hle A := by
          rw [hdA, show qA' + 1 = qA by omega]
        have hqB_eq : (qB' + 1) * L = cutoffTreeDist hr hs hk hc_dvd hle B := by
          rw [hdB, show qB' + 1 = qB by omega]
        have hA_le_L : qA' * L + L ≤ cutoffTreeDist hr hs hk hc_dvd hle A := by
          rw [← hqA_eq]; exact le_of_eq (Nat.succ_mul qA' L).symm
        have hB_le_L : qB' * L + L ≤ cutoffTreeDist hr hs hk hc_dvd hle B := by
          rw [← hqB_eq]; exact le_of_eq (Nat.succ_mul qB' L).symm
        have hdA' := cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle
          (Nat.le_trans (Nat.le_add_right _ L) hA_le_L)
        have hdB' := cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle
          (Nat.le_trans (Nat.le_add_right _ L) hB_le_L)
        by_cases hle' : (stripAnc hr hs hc hrs hk hc_dvd hle B qB').1 ≤
            (stripAnc hr hs hc hrs hk hc_dvd hle A qA').1
        · have hle_q := ih qA' (by omega) hdA' hdB' hle'; omega
        · exfalso; push Not at hle'
          have hupA := stripBranch_upper_shift hr hs hc hrs hk hc_dvd hle (x := A) (q := qA')
            hqA_eq.le
          have hupB := stripBranch_upper_shift hr hs hc hrs hk hc_dvd hle (x := B) (q := qB')
            hqB_eq.le
          have hγAL : (stripBranch hr hs hc hrs hk hc_dvd hle A qA' L).1 =
              (cutoffStripPt hr hs hc hrs k₁ A.2.1).1 +
                ((L / (r + s) : ℕ) : ℤ) * (r : ℤ) := by
            have := congrArg Prod.fst hupA
            rwa [stripAnc_eq_of_dist_eq hr hs hc hrs hk hc_dvd hle hqA_eq] at this
          have hγBL : (stripBranch hr hs hc hrs hk hc_dvd hle B qB' L).1 =
              (cutoffStripPt hr hs hc hrs k₁ B.2.1).1 +
                ((L / (r + s) : ℕ) : ℤ) * (r : ℤ) := by
            have := congrArg Prod.fst hupB
            rwa [stripAnc_eq_of_dist_eq hr hs hc hrs hk hc_dvd hle hqB_eq] at this
          obtain ⟨m₀, _, hm₀_le, hm₀_eq⟩ := discrete_nonCrossing
            (fun j hj ↦ stripBranch_sub hr hs hc hrs hk hc_dvd hle A
              (Nat.le_trans (Nat.add_le_add_left hj _) hA_le_L))
            (fun j hj ↦ stripBranch_sub hr hs hc hrs hk hc_dvd hle B
              (Nat.le_trans (Nat.add_le_add_left hj _) hB_le_L))
            (fun j _ ↦ stripBranch_fst_step hr hs hc hrs hk hc_dvd hle A qA' j)
            (fun j _ ↦ stripBranch_fst_step hr hs hc hrs hk hc_dvd hle B qB' j)
            hle' (by linarith)
          rcases lt_or_eq_of_le hm₀_le with hm₀_lt | rfl
          · have hq_eq := ne_quot_of_stripBranch_eq hr hs hc hrs hk hc_dvd hle
              (Nat.le_trans (Nat.add_le_add_left hm₀_le _) hA_le_L)
              (Nat.le_trans (Nat.add_le_add_left hm₀_le _) hB_le_L) hm₀_eq
            have hmapA := mrscIntVertexMap_stripBranch hr hs hc hrs hk hc_dvd hle A
              (Nat.le_trans (Nat.add_le_add_left hm₀_le _) hA_le_L)
            have hmapB := mrscIntVertexMap_stripBranch hr hs hc hrs hk hc_dvd hle B
              (Nat.le_trans (Nat.add_le_add_left hm₀_le _) hB_le_L)
            have hanc_eq : cutoffAncestorAt hr hs hk hc_dvd hle A (qA' * L + m₀) =
                cutoffAncestorAt hr hs hk hc_dvd hle B (qB' * L + m₀) := Subtype.ext
              (hmapA.symm.trans ((congrArg (mrscIntVertexMap r s c) hm₀_eq).trans hmapB))
            rw [hq_eq] at hanc_eq
            have hA'B' := cutoffAncestorAt_eq_of_eq hr hs hk hc_dvd hle
              (by rw [← hq_eq]; exact Nat.le_trans (Nat.add_le_add_left hm₀_le _) hA_le_L)
              (Nat.le_trans (Nat.add_le_add_left hm₀_le _) hB_le_L)
              hanc_eq (qB' * L) (Nat.le_add_right _ _)
            have hp_eq : stripAnc hr hs hc hrs hk hc_dvd hle A qA' =
                stripAnc hr hs hc hrs hk hc_dvd hle B qB' := by
              dsimp only [stripAnc]; rw [hq_eq]
              exact congrArg (fun z : CutoffVert r s c lam k ↦ cutoffStripPt hr hs hc hrs k₁ z.2.1)
                hA'B'
            exact absurd (congrArg Prod.fst hp_eq) (ne_of_lt hle')
          · have hfst_eq := congrArg Prod.fst hm₀_eq; linarith

/-! ### 3. Proposition 6.9 (`di-di-1`): distance differences along `cutoffTour` -/

private theorem mul_add_le_of_eq {a q L t j : ℕ} (h : a = q * L + t) (hj : j ≤ t) :
    q * L + j ≤ a := by rw [h]; exact Nat.add_le_add_left hj _

private theorem mul_add_le_succ_mul {q q' L j : ℕ} (hq : q' + 1 = q) (hj : j ≤ L)
    {a : ℕ} (ha : q * L ≤ a) : q' * L + j ≤ a := by
  calc q' * L + j ≤ q' * L + L := Nat.add_le_add_left hj _
    _ = (q' + 1) * L := (Nat.succ_mul q' L).symm
    _ = q * L := by rw [hq]
    _ ≤ a := ha

private theorem eq_of_mrscIntVertexMap_eq_of_sub_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) {p₁ p₂ : ℤ × ℤ}
    (hmap : mrscIntVertexMap r s c p₁ = mrscIntVertexMap r s c p₂)
    (hsub : p₁.1 - p₁.2 = p₂.1 - p₂.2) : p₁ = p₂ := by
  set L := Nat.lcm c (r + s); set d := L / (r + s)
  have hd_mul : (d : ℤ) * ((r : ℤ) + (s : ℤ)) = (L : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
  have hL_pos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr (Nat.lcm_pos hc (by omega))
  obtain ⟨k, hx, hy⟩ := (mrscIntVertexMap_eq_iff_shift hr hs hrs).mp hmap
  have hkL : k * (L : ℤ) = 0 := by
    calc k * (L : ℤ) = k * ((d : ℤ) * ((r : ℤ) + (s : ℤ))) := by rw [hd_mul]
      _ = (p₁.1 - p₁.2) - (p₂.1 - p₂.2) := by rw [hx, hy]; ring
      _ = 0 := by rw [hsub, sub_self]
  have hk0 : k = 0 := (mul_eq_zero.mp hkL).resolve_right hL_pos.ne'
  subst hk0; ext <;> simp [hx, hy]

private theorem lcm_dvd_cutoffTreeDist_sub_succ {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {u v : CutoffVert r s c lam k}
    (e : CutoffEdge r s c lam k) (hs_e : (cutoffGraph r s c lam k).src e = u)
    (ht_e : (cutoffGraph r s c lam k).tgt e = v) :
    (Nat.lcm c (r + s) : ℤ) ∣
      (cutoffTreeDist hr hs hk hc_dvd hle v : ℤ) -
        ((cutoffTreeDist hr hs hk hc_dvd hle u + 1 : ℕ) : ℤ) := by
  have hdvd := MrscDirectedWalk.lcm_dvd_length_sub hr hs hrs
    (cutoffTreeWalk hr hs hk hc_dvd hle v)
    ((cutoffTreeWalk hr hs hk hc_dvd hle u).append
      (.cons e.1 (by rw [← cutoffGraph_src_coe, hs_e])
        (by rw [← cutoffGraph_tgt_coe, ht_e]) (.nil v.1)))
  simpa [MrscDirectedWalk.length_append, length_cutoffTreeWalk] using hdvd

private theorem mod_eq_and_div_sub_of_lcm_dvd {L a b : ℕ} (hL : 0 < L)
    (hdvd : (L : ℤ) ∣ (a : ℤ) - (b : ℤ)) :
    a % L = b % L ∧
      (a : ℤ) - (b : ℤ) = (((a / L : ℕ) : ℤ) - ((b / L : ℕ) : ℤ)) * (L : ℤ) := by
  have ha : (a : ℤ) = ((a / L : ℕ) : ℤ) * (L : ℤ) + ((a % L : ℕ) : ℤ) := by
    have := Nat.div_add_mod a L; exact_mod_cast (by linarith : a = (a / L) * L + a % L)
  have hb : (b : ℤ) = ((b / L : ℕ) : ℤ) * (L : ℤ) + ((b % L : ℕ) : ℤ) := by
    have := Nat.div_add_mod b L; exact_mod_cast (by linarith : b = (b / L) * L + b % L)
  obtain ⟨k, hk⟩ := hdvd
  have hmod_dvd : (L : ℤ) ∣ ((a % L : ℕ) : ℤ) - ((b % L : ℕ) : ℤ) :=
    ⟨k - (((a / L : ℕ) : ℤ) - ((b / L : ℕ) : ℤ)), by linarith⟩
  have := Int.ofNat_lt.mpr (Nat.mod_lt a hL); have := Int.ofNat_lt.mpr (Nat.mod_lt b hL)
  have hmod_eq_Z : ((a % L : ℕ) : ℤ) = ((b % L : ℕ) : ℤ) := by
    obtain ⟨m, hm⟩ := hmod_dvd
    have : -1 < m := by nlinarith
    have : m < 1 := by nlinarith
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm; linarith
  exact ⟨Int.ofNat.inj hmod_eq_Z, by linarith⟩

private theorem cutoffTreeInEdge_eq_of_mem {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {v : CutoffVert r s c lam k} (hv : v ≠ cutoffRoot hr hs hk hc_dvd hle)
    {eT : CutoffEdge r s c lam k} (heT : eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle)
    (htT : (cutoffGraph r s c lam k).tgt eT = v) :
    cutoffTreeInEdge hr hs hk hc_dvd hle hv = eT :=
  ((isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle).2.1 v hv).unique
    ⟨cutoffTreeInEdge_mem hr hs hk hc_dvd hle hv,
      cutoffTreeInEdge_tgt hr hs hk hc_dvd hle hv⟩ ⟨heT, htT⟩

private theorem stripAnc_fst_lt_of_quot_lt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {x y : CutoffVert r s c lam k} {qx qy : ℕ} (hlt : qy < qx)
    (hx : qx * Nat.lcm c (r + s) ≤ cutoffTreeDist hr hs hk hc_dvd hle x)
    (hy : qy * Nat.lcm c (r + s) ≤ cutoffTreeDist hr hs hk hc_dvd hle y) :
    (stripAnc hr hs hc hrs hk hc_dvd hle x qx).1 <
      (stripAnc hr hs hc hrs hk hc_dvd hle y qy).1 := by
  by_contra hle'; push Not at hle'
  have hq := cutoffStripPt_southwest_mono hr hs hc hrs hk hc_dvd hle
    (cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hx)
    (cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hy) hle'
  omega

private theorem stripAnc_fst_lt_and_quot_succ_of_branch_lt {r s c k k₁ : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) {x y : CutoffVert r s c lam k}
    {qx qy t : ℕ} (hne : qx ≠ qy)
    (hx : qx * Nat.lcm c (r + s) + t ≤ cutoffTreeDist hr hs hk hc_dvd hle x)
    (hy : qy * Nat.lcm c (r + s) + t ≤ cutoffTreeDist hr hs hk hc_dvd hle y)
    (hend : (stripBranch hr hs hc hrs hk hc_dvd hle x qx t).1 <
      (stripBranch hr hs hc hrs hk hc_dvd hle y qy t).1) :
    (stripAnc hr hs hc hrs hk hc_dvd hle x qx).1 <
        (stripAnc hr hs hc hrs hk hc_dvd hle y qy).1 ∧ qy + 1 ≤ qx := by
  set L := Nat.lcm c (r + s); have hL : 0 < L := Nat.lcm_pos hc (by omega)
  set Ax := cutoffAncestorAt hr hs hk hc_dvd hle x (qx * L)
  set By := cutoffAncestorAt hr hs hk hc_dvd hle y (qy * L)
  have hqx_le := Nat.le_trans (Nat.le_add_right _ _) hx
  have hqy_le := Nat.le_trans (Nat.le_add_right _ _) hy
  have hdAx := cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hqx_le
  have hdBy := cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hqy_le
  have hlt_pt : (stripAnc hr hs hc hrs hk hc_dvd hle x qx).1 <
      (stripAnc hr hs hc hrs hk hc_dvd hle y qy).1 := by
    by_contra hle_pt; push Not at hle_pt
    rcases eq_or_lt_of_le hle_pt with heq | hlt
    · have hAx_sub := stripAnc_sub hr hs hc hrs hk hc_dvd hle x hqx_le
      have hBy_sub := stripAnc_sub hr hs hc hrs hk hc_dvd hle y hqy_le
      have hpt : stripAnc hr hs hc hrs hk hc_dvd hle x qx =
          stripAnc hr hs hc hrs hk hc_dvd hle y qy := Prod.ext heq.symm (by omega)
      have hvert : Ax = By := Subtype.ext <|
        (cutoffStripPt_spec hr hs hc hrs k₁ Ax.2.1).1.symm.trans
          ((congrArg (mrscIntVertexMap r s c) hpt).trans
            (cutoffStripPt_spec hr hs hc hrs k₁ By.2.1).1)
      have hdist : qx * L = qy * L := by
        dsimp only [Ax, By] at hvert
        rw [← hdAx, ← hdBy, hvert]
      exact hne (mul_right_cancel₀ hL.ne' hdist)
    · exact hne (ne_of_stripBranch_cross hr hs hc hrs hk hc_dvd hle hy hx hlt hend.le).symm
  have hle_q := cutoffStripPt_southwest_mono hr hs hc hrs hk hc_dvd hle hdBy hdAx hlt_pt.le
  exact ⟨hlt_pt, by omega⟩

private theorem cutoffEdge_nonTree_setup {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {u v : CutoffVert r s c lam k}
    (e : CutoffEdge r s c lam k) (hs_e : (cutoffGraph r s c lam k).src e = u)
    (ht_e : (cutoffGraph r s c lam k).tgt e = v)
    (hv_ne : v ≠ cutoffRoot hr hs hk hc_dvd hle)
    (hns : ¬ IsSwitchVert hr hs hk hc_dvd hle v)
    (hno : ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
      (cutoffGraph r s c lam k).src eT = u ∧ (cutoffGraph r s c lam k).tgt eT = v) :
    ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
      (cutoffGraph r s c lam k).tgt eT = v ∧
      let w := (cutoffGraph r s c lam k).src eT
      let L := Nat.lcm c (r + s)
      let qw := cutoffTreeDist hr hs hk hc_dvd hle w / L
      let qu := cutoffTreeDist hr hs hk hc_dvd hle u / L
      let t := cutoffTreeDist hr hs hk hc_dvd hle u % L
      e.1.dir ≠ eT.1.dir ∧ cutoffTreeDist hr hs hk hc_dvd hle w = qw * L + t ∧
      cutoffTreeDist hr hs hk hc_dvd hle u = qu * L + t ∧
      cutoffTreeDist hr hs hk hc_dvd hle v = qw * L + (t + 1) ∧ qw ≠ qu ∧
      (cutoffTreeDist hr hs hk hc_dvd hle v : ℤ) -
          (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) =
        1 + ((qw : ℤ) - (qu : ℤ)) * (L : ℤ) ∧
      latticeStep eT.1.dir (cutoffStripPt hr hs hc hrs k₁ w.2.1) =
        latticeStep e.1.dir (cutoffStripPt hr hs hc hrs k₁ u.2.1) ∧
      stripBranch hr hs hc hrs hk hc_dvd hle v qw t =
        cutoffStripPt hr hs hc hrs k₁ w.2.1 ∧
      stripBranch hr hs hc hrs hk hc_dvd hle u qu t =
        cutoffStripPt hr hs hc hrs k₁ u.2.1 := by
  set L := Nat.lcm c (r + s); have hL : 0 < L := Nat.lcm_pos hc (by omega)
  obtain ⟨eT, ⟨heT, htT⟩, _⟩ := (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle).2.1 v hv_ne
  set w := (cutoffGraph r s c lam k).src eT
  have hne_dir : e.1.dir ≠ eT.1.dir := fun hdir ↦ hno ⟨eT, heT, Subtype.ext <| by
    rw [cutoffGraph_src_coe, ← hs_e, cutoffGraph_src_coe]
    exact mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq
      (by rw [← cutoffGraph_tgt_coe, ← cutoffGraph_tgt_coe, htT, ht_e]) hdir.symm, htT⟩
  have hdv_w : cutoffTreeDist hr hs hk hc_dvd hle v = cutoffTreeDist hr hs hk hc_dvd hle w + 1 := by
    rw [← htT]; exact cutoffTreeDist_tgt hr hs hk hc_dvd hle heT
  have hdvd : (L : ℤ) ∣
      (cutoffTreeDist hr hs hk hc_dvd hle w : ℤ) - (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) := by
    have h0 := lcm_dvd_cutoffTreeDist_sub_succ hr hs hrs hk hc_dvd hle e hs_e ht_e
    rw [hdv_w] at h0; simpa using h0
  obtain ⟨hmod_eq, hsub_eq⟩ := mod_eq_and_div_sub_of_lcm_dvd hL hdvd
  set qw := cutoffTreeDist hr hs hk hc_dvd hle w / L
  set qu := cutoffTreeDist hr hs hk hc_dvd hle u / L
  set t := cutoffTreeDist hr hs hk hc_dvd hle u % L
  have ht_lt : t < L := Nat.mod_lt _ hL
  have hdw_eq : cutoffTreeDist hr hs hk hc_dvd hle w = qw * L + t := by
    have := Nat.div_add_mod (cutoffTreeDist hr hs hk hc_dvd hle w) L
    rw [hmod_eq, mul_comm] at this; exact this.symm
  have hdu_eq : cutoffTreeDist hr hs hk hc_dvd hle u = qu * L + t := by
    have := Nat.div_add_mod (cutoffTreeDist hr hs hk hc_dvd hle u) L
    rw [mul_comm] at this; exact this.symm
  have hdv_eq : cutoffTreeDist hr hs hk hc_dvd hle v = qw * L + (t + 1) := by
    rw [hdv_w, hdw_eq, Nat.add_assoc]
  have hne_q : qw ≠ qu := fun hq ↦ hns <| by
    rw [isSwitchVert_iff_exists_cutoffEdge]
    rcases SEDir.eq_south_or_eq_east eT.1.dir with hT | hT <;>
      rcases SEDir.eq_south_or_eq_east e.1.dir with hE | hE
    · exact absurd (hE.trans hT.symm) hne_dir
    · exact ⟨hv_ne, e, eT, ht_e, hE, htT, hT, by rw [hs_e, hdu_eq, hdw_eq, hq]⟩
    · exact ⟨hv_ne, eT, e, htT, hT, ht_e, hE, by rw [hs_e, hdw_eq, hdu_eq, hq]⟩
    · exact absurd (hE.trans hT.symm) hne_dir
  set pw := cutoffStripPt hr hs hc hrs k₁ w.2.1; set pu := cutoffStripPt hr hs hc hrs k₁ u.2.1
  have hpw_map : mrscIntVertexMap r s c pw = (mrscAmbientGraph r s c lam).src eT.1 := by
    rw [(cutoffStripPt_spec hr hs hc hrs k₁ w.2.1).1, ← cutoffGraph_src_coe]
  have hpu_map : mrscIntVertexMap r s c pu = (mrscAmbientGraph r s c lam).src e.1 := by
    rw [(cutoffStripPt_spec hr hs hc hrs k₁ u.2.1).1, ← hs_e, ← cutoffGraph_src_coe]
  have hstep_eq : latticeStep eT.1.dir pw = latticeStep e.1.dir pu :=
    eq_of_mrscIntVertexMap_eq_of_sub_eq hr hs hc hrs
      ((mrscIntVertexMap_latticeStep hpw_map).trans
        ((by rw [← cutoffGraph_tgt_coe, htT, ← ht_e, cutoffGraph_tgt_coe] :
          (mrscAmbientGraph r s c lam).tgt eT.1 = (mrscAmbientGraph r s c lam).tgt e.1).trans
          (mrscIntVertexMap_latticeStep hpu_map).symm))
      (by
        rw [latticeStep_sub, latticeStep_sub]
        have h1 : pw.1 - pw.2 = -((k₁ * s : ℕ) : ℤ) + (t : ℤ) := by
          dsimp only [pw]; rw [cutoffStripPt_sub_eq hr hs hc hrs hk hc_dvd hle w, hmod_eq]
        have h2 : pu.1 - pu.2 = -((k₁ * s : ℕ) : ℤ) + (t : ℤ) :=
          cutoffStripPt_sub_eq hr hs hc hrs hk hc_dvd hle u
        rw [h1, h2])
  have hγvt : stripBranch hr hs hc hrs hk hc_dvd hle v qw t = pw := by
    rw [stripBranch_eq_stripPt hr hs hc hrs hk hc_dvd hle ht_lt
      (mul_add_le_of_eq hdv_eq (Nat.le_succ t))]
    have hanc := cutoffAncestorAt_src_treeEdge hr hs hk hc_dvd hle heT (w := w) rfl htT
    dsimp only [pw]; rw [← hdw_eq]
    exact congrArg (fun z : CutoffVert r s c lam k ↦ cutoffStripPt hr hs hc hrs k₁ z.2.1) hanc
  have hγut : stripBranch hr hs hc hrs hk hc_dvd hle u qu t = pu := by
    rw [stripBranch_eq_stripPt hr hs hc hrs hk hc_dvd hle ht_lt hdu_eq.ge]
    have hanc : cutoffAncestorAt hr hs hk hc_dvd hle u (qu * L + t) = u := by
      rw [← hdu_eq, cutoffAncestorAt_self]
    exact congrArg (fun z : CutoffVert r s c lam k ↦ cutoffStripPt hr hs hc hrs k₁ z.2.1) hanc
  have hdiff : (cutoffTreeDist hr hs hk hc_dvd hle v : ℤ) -
      (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) = 1 + ((qw : ℤ) - (qu : ℤ)) * (L : ℤ) := by
    rw [hdv_w]; push_cast; linarith [hsub_eq]
  exact ⟨eT, heT, htT, hne_dir, hdw_eq, hdu_eq, hdv_eq, hne_q, hdiff, hstep_eq, hγvt, hγut⟩

private theorem cutoffEdge_dist_sub_eq_one_add_lcm_of_eastern {r s c k k₁ : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) {u v : CutoffVert r s c lam k}
    (e : CutoffEdge r s c lam k) (hs_e : (cutoffGraph r s c lam k).src e = u)
    (ht_e : (cutoffGraph r s c lam k).tgt e = v)
    (hE : IsCutoffEastern hr hs hk hc_dvd hle v)
    (hno : ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
      (cutoffGraph r s c lam k).src eT = u ∧ (cutoffGraph r s c lam k).tgt eT = v) :
    (cutoffTreeDist hr hs hk hc_dvd hle v : ℤ) -
      (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) = 1 + (Nat.lcm c (r + s) : ℤ) := by
  have hE_not : ¬ IsSwitchVert hr hs hk hc_dvd hle v :=
    ((isCutoffEastern_def hr hs hk hc_dvd hle v).mp hE).1
  have hv_ne : v ≠ cutoffRoot hr hs hk hc_dvd hle := fun h ↦
    not_isCutoffEastern_and_isCutoffSouthern hr hs hk hc_dvd hle v
      ⟨hE, h ▸ isCutoffSouthern_cutoffRoot hr hs hk hc_dvd hle⟩
  obtain ⟨eT, heT, htT, hne_dir, _, hdu_eq, hdv_eq, hne_q, hdiff, hstep_eq, hγvt, hγut⟩ :=
    cutoffEdge_nonTree_setup hr hs hc hrs hk hc_dvd hle e hs_e ht_e hv_ne hE_not hno
  set L := Nat.lcm c (r + s); set w := (cutoffGraph r s c lam k).src eT
  set qw := cutoffTreeDist hr hs hk hc_dvd hle w / L
  set qu := cutoffTreeDist hr hs hk hc_dvd hle u / L
  set t := cutoffTreeDist hr hs hk hc_dvd hle u % L
  have ht_lt : t < L := Nat.mod_lt _ (Nat.lcm_pos hc (by omega))
  have heT_dir : eT.1.dir = .east :=
    dir_eq_east_of_isCutoffEastern_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle hE heT htT
  have he_dir : e.1.dir = .south :=
    SEDir.eq_south_or_eq_east e.1.dir |>.elim id fun h ↦ absurd (h.trans heT_dir.symm) hne_dir
  rw [heT_dir, he_dir] at hstep_eq
  have hpw_eq_pu : (cutoffStripPt hr hs hc hrs k₁ w.2.1).1 + 1 =
      (cutoffStripPt hr hs hc hrs k₁ u.2.1).1 := by
    have := congrArg Prod.fst hstep_eq; simp only [latticeStep] at this; exact this
  have hpw_lt_pu : (cutoffStripPt hr hs hc hrs k₁ w.2.1).1 <
      (cutoffStripPt hr hs hc hrs k₁ u.2.1).1 := by omega
  have hqw_le := mul_add_le_of_eq hdv_eq (Nat.zero_le _)
  have hqu_le := mul_add_le_of_eq hdu_eq (Nat.zero_le _)
  obtain ⟨_, hqu_succ_le⟩ := stripAnc_fst_lt_and_quot_succ_of_branch_lt
    hr hs hc hrs hk hc_dvd hle hne_q (mul_add_le_of_eq hdv_eq (Nat.le_succ t)) hdu_eq.ge
    (by rw [hγvt, hγut]; exact hpw_lt_pu)
  set qw' := qw - 1
  have hqw_succ : qw' + 1 = qw :=
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 qu) hqu_succ_le)
  have hqw'_le_t1 := mul_add_le_succ_mul hqw_succ (Nat.succ_le_of_lt ht_lt) hqw_le
  have hqw'_le_t := mul_add_le_succ_mul hqw_succ ht_lt.le hqw_le
  have hqw_eq : qw = qu + 1 := by
    by_cases hBpA' : (stripAnc hr hs hc hrs hk hc_dvd hle u qu).1 ≤
        (stripAnc hr hs hc hrs hk hc_dvd hle v qw').1
    · have := cutoffStripPt_southwest_mono hr hs hc hrs hk hc_dvd hle
        (cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle
          (mul_add_le_succ_mul hqw_succ (Nat.zero_le L) hqw_le))
        (cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hqu_le) hBpA'
      omega
    · push Not at hBpA'
      by_cases hcross : (stripBranch hr hs hc hrs hk hc_dvd hle u qu t).1 ≤
          (stripBranch hr hs hc hrs hk hc_dvd hle v qw' t).1
      · have := ne_of_stripBranch_cross hr hs hc hrs hk hc_dvd hle
          hqw'_le_t hdu_eq.ge hBpA' hcross; omega
      · push Not at hcross
        have hγvt1 : (stripBranch hr hs hc hrs hk hc_dvd hle v qw (t + 1)).1 =
            (cutoffStripPt hr hs hc hrs k₁ w.2.1).1 + 1 := by
          have hanc_v : cutoffAncestorAt hr hs hk hc_dvd hle v (qw * L + (t + 1)) = v := by
            rw [← hdv_eq, cutoffAncestorAt_self]
          have hv' : cutoffAncestorAt hr hs hk hc_dvd hle v (qw * L + (t + 1)) ≠
              cutoffRoot hr hs hk hc_dvd hle := by rwa [hanc_v]
          have heqT := cutoffTreeInEdge_eq_of_mem hr hs hk hc_dvd hle hv' heT
            (htT.trans hanc_v.symm)
          rw [stripBranch, cutoffBranchPt, dite_eq_right hv', heqT, heT_dir]
          change (latticeStep .east (stripBranch hr hs hc hrs hk hc_dvd hle v qw t)).1 = _
          rw [hγvt]; rfl
        have hstep_A' := stripBranch_fst_step hr hs hc hrs hk hc_dvd hle v qw' t
        rw [hγut] at hcross
        have hle_end : (stripBranch hr hs hc hrs hk hc_dvd hle v qw' (t + 1)).1 ≤
            (stripBranch hr hs hc hrs hk hc_dvd hle v qw (t + 1)).1 := by
          rw [hγvt1]; rcases hstep_A' with h | h <;> omega
        have hA_lt_pA' := stripAnc_fst_lt_of_quot_lt hr hs hc hrs hk hc_dvd hle (x := v) (y := v)
          (by omega : qw' < qw) hqw_le (mul_add_le_succ_mul hqw_succ (Nat.zero_le L) hqw_le)
        have := ne_of_stripBranch_cross hr hs hc hrs hk hc_dvd hle
          hdv_eq.ge hqw'_le_t1 hA_lt_pA' hle_end; omega
  rw [hdiff, hqw_eq]; push_cast; ring

private theorem cutoffEdge_dist_sub_eq_one_sub_lcm_of_southern_root {r s c k k₁ : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} (e : CutoffEdge r s c lam k)
    (hs_e : (cutoffGraph r s c lam k).src e = u)
    (ht_e : (cutoffGraph r s c lam k).tgt e = cutoffRoot hr hs hk hc_dvd hle) :
    (cutoffTreeDist hr hs hk hc_dvd hle (cutoffRoot hr hs hk hc_dvd hle) : ℤ) -
      (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) = 1 - (Nat.lcm c (r + s) : ℤ) := by
  set L := Nat.lcm c (r + s); have hL : 0 < L := Nat.lcm_pos hc (by omega)
  have hL_ge2 : 2 ≤ L := Nat.le_trans (by omega : 2 ≤ r + s)
    (Nat.le_of_dvd hL (Nat.dvd_lcm_right c (r + s)))
  have he_dir : e.1.dir = .east :=
    cutoffEdge_tgt_root_dir_east hr e (by rw [ht_e, cutoffRoot_coe])
  have hdvd := lcm_dvd_cutoffTreeDist_sub_succ hr hs hrs hk hc_dvd hle e hs_e ht_e
  rw [cutoffTreeDist_root, Nat.cast_zero, zero_sub, dvd_neg, Int.natCast_dvd_natCast] at hdvd
  obtain ⟨q₁', hq₁'⟩ := hdvd
  have hq₁'_pos : 1 ≤ q₁' := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq₁'
  set qu := q₁' - 1; set t := L - 1; have ht_lt : t < L := by omega
  have hdu_eq : cutoffTreeDist hr hs hk hc_dvd hle u = qu * L + t := by
    have hmul : L * q₁' = qu * L + L := by
      calc L * q₁' = (qu + 1) * L := by rw [show qu + 1 = q₁' by omega, mul_comm]
        _ = qu * L + L := Nat.succ_mul qu L
    have hsum : cutoffTreeDist hr hs hk hc_dvd hle u + 1 = qu * L + t + 1 := by
      rw [hq₁'.trans hmul, show L = t + 1 by omega]; ring
    exact Nat.add_right_cancel hsum
  have hqu0 : qu = 0 := by
    by_contra hqu_ne
    have hqu_pos : 1 ≤ qu := Nat.pos_of_ne_zero hqu_ne
    set q' := qu - 1; have hq'_succ : q' + 1 = qu := by omega
    have hqu_le : qu * L ≤ cutoffTreeDist hr hs hk hc_dvd hle u := by
      simpa using mul_add_le_of_eq hdu_eq (Nat.zero_le t)
    have hq'_le_t := mul_add_le_succ_mul hq'_succ ht_lt.le hqu_le
    have hB_lt_pB' := stripAnc_fst_lt_of_quot_lt hr hs hc hrs hk hc_dvd hle (x := u) (y := u)
      (by omega : q' < qu) hqu_le (mul_add_le_succ_mul hq'_succ (Nat.zero_le L) hqu_le)
    set B_vert := cutoffAncestorAt hr hs hk hc_dvd hle u (qu * L)
    have hdB := cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hqu_le
    set B := stripAnc hr hs hc hrs hk hc_dvd hle u qu
    have hB_sub := stripAnc_sub hr hs hc hrs hk hc_dvd hle u hqu_le
    have hB_ne_rt : B_vert ≠ cutoffRoot hr hs hk hc_dvd hle := fun h ↦ by
      dsimp only [B_vert] at h; rw [h, cutoffTreeDist_root] at hdB
      have := Nat.mul_pos hqu_pos hL; omega
    have hB_max := fst_le_zero_of_sub_eq hr hs hk hc_dvd hle
      (cutoffStripPt_spec hr hs hc hrs k₁ B_vert.2.1).1 hB_sub
    have hB_neg : B.1 ≤ -1 :=
      Int.le_sub_one_of_lt (lt_of_le_of_ne hB_max.1 fun h ↦ hB_ne_rt (hB_max.2.mp h))
    set pu := cutoffStripPt hr hs hc hrs k₁ u.2.1
    have hpu_sub : pu.1 - pu.2 = -((k₁ * s : ℕ) : ℤ) + (t : ℤ) := by
      dsimp only [pu]; rw [cutoffStripPt_sub_eq hr hs hc hrs hk hc_dvd hle u, hdu_eq,
        show qu * L + t = t + L * qu by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht_lt]
    have hpu_map : mrscIntVertexMap r s c pu = (mrscAmbientGraph r s c lam).src e.1 := by
      rw [(cutoffStripPt_spec hr hs hc hrs k₁ u.2.1).1, ← hs_e, ← cutoffGraph_src_coe]
    set P₀ := latticeStep .east pu
    have hP₀_map : mrscIntVertexMap r s c P₀ = (cutoffRoot hr hs hk hc_dvd hle).1 := by
      dsimp only [P₀]; rw [← he_dir]
      exact (mrscIntVertexMap_latticeStep hpu_map).trans (by rw [← cutoffGraph_tgt_coe, ht_e])
    have hP₀_sub : P₀.1 - P₀.2 = -((k₁ * s : ℕ) : ℤ) + (L : ℤ) := by
      dsimp only [P₀]; rw [latticeStep_sub, hpu_sub]; omega
    set d := L / (r + s)
    have hd_mul : (d : ℤ) * ((r : ℤ) + (s : ℤ)) = (L : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
    let P₀_shift : ℤ × ℤ := (P₀.1 - (d : ℤ) * (r : ℤ), P₀.2 + (d : ℤ) * (s : ℤ))
    have hPs_map : mrscIntVertexMap r s c P₀_shift =
        mrscIntVertexMap r s c (0, ((k₁ * s : ℕ) : ℤ)) := by
      rw [mrscIntVertexMap_cutoffRoot_pt hr hs hk hc_dvd hle, ← hP₀_map]
      exact (mrscIntVertexMap_eq_iff_shift hr hs hrs).mpr
        ⟨-1, by dsimp only [P₀_shift]; ring, by dsimp only [P₀_shift]; ring⟩
    have hPs_sub : P₀_shift.1 - P₀_shift.2 = (0 : ℤ) - ((k₁ * s : ℕ) : ℤ) := by
      dsimp only [P₀_shift]
      calc P₀.1 - (d : ℤ) * (r : ℤ) - (P₀.2 + (d : ℤ) * (s : ℤ))
          = (P₀.1 - P₀.2) - (d : ℤ) * ((r : ℤ) + (s : ℤ)) := by ring
        _ = (0 : ℤ) - ((k₁ * s : ℕ) : ℤ) := by rw [hP₀_sub, hd_mul]; ring
    have hPs_eq := eq_of_mrscIntVertexMap_eq_of_sub_eq hr hs hc hrs hPs_map hPs_sub
    have hpu_fst : pu.1 = (d : ℤ) * (r : ℤ) - 1 := by
      have := congrArg Prod.fst hPs_eq
      dsimp only [P₀_shift, P₀, latticeStep] at this ⊢; linarith
    have hγut : stripBranch hr hs hc hrs hk hc_dvd hle u qu t = pu := by
      rw [stripBranch_eq_stripPt hr hs hc hrs hk hc_dvd hle ht_lt hdu_eq.ge]
      exact congrArg (fun z : CutoffVert r s c lam k ↦ cutoffStripPt hr hs hc hrs k₁ z.2.1)
        (by rw [← hdu_eq, cutoffAncestorAt_self])
    have hup_B' := stripBranch_upper_shift hr hs hc hrs hk hc_dvd hle (x := u) (q := q')
      (by rw [hq'_succ]; exact hqu_le)
    have hγB'L : (stripBranch hr hs hc hrs hk hc_dvd hle u q' L).1 =
        B.1 + (d : ℤ) * (r : ℤ) := by
      have := congrArg Prod.fst hup_B'; dsimp only [B] at this ⊢; rwa [hq'_succ] at this
    have hstep_B' := stripBranch_fst_step hr hs hc hrs hk hc_dvd hle u q' t
    have hB'_le_L : (stripBranch hr hs hc hrs hk hc_dvd hle u q' t).1 ≤
        (stripBranch hr hs hc hrs hk hc_dvd hle u q' L).1 := by
      rw [show t + 1 = L by omega] at hstep_B'; rcases hstep_B' with h | h <;> omega
    have hle_end : (stripBranch hr hs hc hrs hk hc_dvd hle u q' t).1 ≤
        (stripBranch hr hs hc hrs hk hc_dvd hle u qu t).1 := by
      rw [hγut, hpu_fst]; have := hB'_le_L.trans_eq hγB'L; omega
    have := ne_of_stripBranch_cross hr hs hc hrs hk hc_dvd hle
      hdu_eq.ge hq'_le_t hB_lt_pB' hle_end
    omega
  rw [cutoffTreeDist_root, hdu_eq, hqu0, zero_mul, zero_add]; omega

private theorem cutoffEdge_dist_sub_eq_one_sub_lcm_of_southern {r s c k k₁ : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) {u v : CutoffVert r s c lam k}
    (e : CutoffEdge r s c lam k) (hs_e : (cutoffGraph r s c lam k).src e = u)
    (ht_e : (cutoffGraph r s c lam k).tgt e = v)
    (hS : IsCutoffSouthern hr hs hk hc_dvd hle v)
    (hno : ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
      (cutoffGraph r s c lam k).src eT = u ∧ (cutoffGraph r s c lam k).tgt eT = v) :
    (cutoffTreeDist hr hs hk hc_dvd hle v : ℤ) -
      (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) = 1 - (Nat.lcm c (r + s) : ℤ) := by
  by_cases hv_rt : v = cutoffRoot hr hs hk hc_dvd hle
  · subst hv_rt
    exact cutoffEdge_dist_sub_eq_one_sub_lcm_of_southern_root hr hs hc hrs hk hc_dvd hle e hs_e ht_e
  have hS_not : ¬ IsSwitchVert hr hs hk hc_dvd hle v :=
    ((isCutoffSouthern_def hr hs hk hc_dvd hle v).mp hS).1
  obtain ⟨eT, heT, htT, hne_dir, _, hdu_eq, hdv_eq, hne_q, hdiff, hstep_eq, hγvt, hγut⟩ :=
    cutoffEdge_nonTree_setup hr hs hc hrs hk hc_dvd hle e hs_e ht_e hv_rt hS_not hno
  set L := Nat.lcm c (r + s); have hL : 0 < L := Nat.lcm_pos hc (by omega)
  set w := (cutoffGraph r s c lam k).src eT
  set qw := cutoffTreeDist hr hs hk hc_dvd hle w / L
  set qu := cutoffTreeDist hr hs hk hc_dvd hle u / L
  set t := cutoffTreeDist hr hs hk hc_dvd hle u % L
  have ht_lt : t < L := Nat.mod_lt _ hL
  have heT_dir : eT.1.dir = .south :=
    dir_eq_south_of_isCutoffSouthern_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle hS heT htT
  have he_dir : e.1.dir = .east :=
    SEDir.eq_south_or_eq_east e.1.dir |>.elim (fun h ↦ absurd (h.trans heT_dir.symm) hne_dir) id
  rw [heT_dir, he_dir] at hstep_eq
  have hpu_lt_pw : (cutoffStripPt hr hs hc hrs k₁ u.2.1).1 <
      (cutoffStripPt hr hs hc hrs k₁ w.2.1).1 ∧
      (cutoffStripPt hr hs hc hrs k₁ w.2.1).1 =
        (cutoffStripPt hr hs hc hrs k₁ u.2.1).1 + 1 := by
    have := congrArg Prod.fst hstep_eq; simp only [latticeStep] at this; exact ⟨by omega, this⟩
  have hqw_le := mul_add_le_of_eq hdv_eq (Nat.zero_le _)
  have hqu_le := mul_add_le_of_eq hdu_eq (Nat.zero_le _)
  obtain ⟨_, hqw_succ_le⟩ := stripAnc_fst_lt_and_quot_succ_of_branch_lt
    hr hs hc hrs hk hc_dvd hle hne_q.symm hdu_eq.ge (mul_add_le_of_eq hdv_eq (Nat.le_succ t))
    (by rw [hγvt, hγut]; exact hpu_lt_pw.1)
  set qu' := qu - 1
  have hqu_succ : qu' + 1 = qu :=
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 qw) hqw_succ_le)
  have hqu'_le_t1 := mul_add_le_succ_mul hqu_succ (Nat.succ_le_of_lt ht_lt) hqu_le
  have hqu'_le_t := mul_add_le_succ_mul hqu_succ ht_lt.le hqu_le
  have hqu_eq : qu = qw + 1 := by
    by_cases hApB' : (stripAnc hr hs hc hrs hk hc_dvd hle v qw).1 ≤
        (stripAnc hr hs hc hrs hk hc_dvd hle u qu').1
    · have := cutoffStripPt_southwest_mono hr hs hc hrs hk hc_dvd hle
        (cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle
          (mul_add_le_succ_mul hqu_succ (Nat.zero_le L) hqu_le))
        (cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hqw_le) hApB'
      omega
    · push Not at hApB'
      by_cases hcross : (stripBranch hr hs hc hrs hk hc_dvd hle v qw t).1 ≤
          (stripBranch hr hs hc hrs hk hc_dvd hle u qu' t).1
      · have := ne_of_stripBranch_cross hr hs hc hrs hk hc_dvd hle
          hqu'_le_t (mul_add_le_of_eq hdv_eq (Nat.le_succ t)) hApB' hcross; omega
      · push Not at hcross
        have hB_lt_pB' := stripAnc_fst_lt_of_quot_lt hr hs hc hrs hk hc_dvd hle (x := u) (y := u)
          (by omega : qu' < qu) hqu_le (mul_add_le_succ_mul hqu_succ (Nat.zero_le L) hqu_le)
        have hstep_B' := stripBranch_fst_step hr hs hc hrs hk hc_dvd hle u qu' t
        let Q := latticeStep .east (cutoffStripPt hr hs hc hrs k₁ u.2.1)
        have hQ_map : mrscIntVertexMap r s c Q = v.1 := by
          have hpu_map : mrscIntVertexMap r s c (cutoffStripPt hr hs hc hrs k₁ u.2.1) =
              (mrscAmbientGraph r s c lam).src e.1 := by
            rw [(cutoffStripPt_spec hr hs hc hrs k₁ u.2.1).1, ← hs_e, ← cutoffGraph_src_coe]
          dsimp only [Q]; rw [← he_dir]
          exact (mrscIntVertexMap_latticeStep hpu_map).trans (by rw [← cutoffGraph_tgt_coe, ht_e])
        let γ_u_ext : ℕ → ℤ × ℤ := fun j ↦
          if j ≤ t then stripBranch hr hs hc hrs hk hc_dvd hle u qu j else Q
        have hsub_ext : ∀ j ≤ t + 1,
            (γ_u_ext j).1 - (γ_u_ext j).2 = -((k₁ * s : ℕ) : ℤ) + (j : ℤ) := by
          intro j hj; dsimp only [γ_u_ext]
          split_ifs with hjt
          · exact stripBranch_sub hr hs hc hrs hk hc_dvd hle u (mul_add_le_of_eq hdu_eq hjt)
          · have hj_eq : j = t + 1 := by omega
            subst hj_eq; dsimp only [Q]; rw [latticeStep_sub,
              cutoffStripPt_sub_eq hr hs hc hrs hk hc_dvd hle u]
            dsimp only [t, L]; push_cast; ring
        have hstep_ext : ∀ j < t + 1,
            (γ_u_ext (j + 1)).1 = (γ_u_ext j).1 ∨ (γ_u_ext (j + 1)).1 = (γ_u_ext j).1 + 1 := by
          intro j hj; dsimp only [γ_u_ext]
          by_cases hj1 : j + 1 ≤ t
          · rw [ite_eq_left hj1, ite_eq_left (Nat.le_of_succ_le hj1)]
            exact stripBranch_fst_step hr hs hc hrs hk hc_dvd hle u qu j
          · have hj_eq : j = t := by omega
            subst hj_eq; rw [ite_eq_right (by omega), ite_eq_left le_rfl, hγut]
            exact latticeStep_fst_step .east _
        have hQ_fst : (γ_u_ext (t + 1)).1 = (cutoffStripPt hr hs hc hrs k₁ w.2.1).1 := by
          dsimp only [γ_u_ext, Q, latticeStep]; rw [ite_eq_right (by omega)]; exact hpu_lt_pw.2.symm
        rw [hγvt] at hcross
        have hle_end : (stripBranch hr hs hc hrs hk hc_dvd hle u qu' (t + 1)).1 ≤
            (γ_u_ext (t + 1)).1 := by
          rw [hQ_fst]; rcases hstep_B' with h | h <;> omega
        obtain ⟨m₀, _, hm₀_le, hm₀_eq⟩ := discrete_nonCrossing hsub_ext
          (fun j hj ↦ stripBranch_sub hr hs hc hrs hk hc_dvd hle u
            (Nat.le_trans (Nat.add_le_add_left hj _) hqu'_le_t1))
          hstep_ext (fun j _ ↦ stripBranch_fst_step hr hs hc hrs hk hc_dvd hle u qu' j)
          (by dsimp only [γ_u_ext]; rw [ite_eq_left (Nat.zero_le t)]; exact hB_lt_pB') hle_end
        rcases lt_or_eq_of_le hm₀_le with hm₀_lt | rfl
        · have hm₀_le_t : m₀ ≤ t := Nat.lt_succ_iff.mp hm₀_lt
          have hmem : stripBranch hr hs hc hrs hk hc_dvd hle u qu m₀ =
              stripBranch hr hs hc hrs hk hc_dvd hle u qu' m₀ := by
            dsimp only [γ_u_ext] at hm₀_eq; rwa [ite_eq_left hm₀_le_t] at hm₀_eq
          have := ne_quot_of_stripBranch_eq hr hs hc hrs hk hc_dvd hle
            (mul_add_le_of_eq hdu_eq hm₀_le_t)
            (Nat.le_trans (Nat.add_le_add_left hm₀_le _) hqu'_le_t1) hmem
          omega
        · have hQ_eq : Q = stripBranch hr hs hc hrs hk hc_dvd hle u qu' (t + 1) := by
            dsimp only [γ_u_ext] at hm₀_eq; rwa [ite_eq_right (by omega)] at hm₀_eq
          have hmap_B' := mrscIntVertexMap_stripBranch hr hs hc hrs hk hc_dvd hle u hqu'_le_t1
          have hv_anc : v = cutoffAncestorAt hr hs hk hc_dvd hle u (qu' * L + (t + 1)) :=
            Subtype.ext
              (hQ_map.symm.trans ((congrArg (mrscIntVertexMap r s c) hQ_eq).trans hmap_B'))
          have hdist_v : cutoffTreeDist hr hs hk hc_dvd hle v = qu' * L + (t + 1) := by
            rw [hv_anc]; exact cutoffTreeDist_cutoffAncestorAt hr hs hk hc_dvd hle hqu'_le_t1
          have hmul_eq : qw * L = qu' * L := Nat.add_right_cancel (hdv_eq.symm.trans hdist_v)
          have hq' := mul_right_cancel₀ hL.ne' hmul_eq; omega
  rw [hdiff, hqu_eq]; push_cast; ring

/-- Proposition 6.9 (`di-di-1`), Case 1: if `v_i` is a switch or `(v_{i-1}, v_i)` has a copy in
`cutoffTreeEdges`, then `d_i - d_{i-1} = 1`. -/
theorem cutoffTour_dist_sub_eq_one_of_switch_or_tree {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (i : Fin ((r + s) * k₁))
    (h : IsSwitchVert hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∨
      ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
        (cutoffGraph r s c lam k).src eT = cutoffTourVert hr hs hk hc_dvd hle i.1 ∧
        (cutoffGraph r s c lam k).tgt eT = cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) :
    (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) : ℤ) -
      (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle i.1) : ℤ) = 1 := by
  obtain ⟨hs_e, ht_e⟩ := cutoffTourEdge_src_tgt hr hs hk hc_dvd hle i
  rcases h with hsw | ⟨eT, heT, hsT, htT⟩
  · have hd := cutoffTreeDist_eq_succ_of_isSwitchVert hr hs hk hc_dvd hle hsw ht_e
    rw [hs_e] at hd; omega
  · have hd := cutoffTreeDist_tgt hr hs hk hc_dvd hle heT; rw [hsT, htT] at hd; omega

/-- Proposition 6.9 (`di-di-1`), Case 2: if `v_i` is eastern and `(v_{i-1}, v_i)` has no copy in
`cutoffTreeEdges`, then `d_i - d_{i-1} = 1 + lcm(c, r + s)`. -/
theorem cutoffTour_dist_sub_eq_one_add_lcm_of_eastern {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (i : Fin ((r + s) * k₁))
    (hE : IsCutoffEastern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)))
    (hno : ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
      (cutoffGraph r s c lam k).src eT = cutoffTourVert hr hs hk hc_dvd hle i.1 ∧
      (cutoffGraph r s c lam k).tgt eT = cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) :
    (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) : ℤ) -
      (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle i.1) : ℤ) =
      1 + (Nat.lcm c (r + s) : ℤ) :=
  let ⟨hs_e, ht_e⟩ := cutoffTourEdge_src_tgt hr hs hk hc_dvd hle i
  cutoffEdge_dist_sub_eq_one_add_lcm_of_eastern hr hs hc hrs hk hc_dvd hle
    (cutoffTour hr hs hk hle i) hs_e ht_e hE hno

/-- Proposition 6.9 (`di-di-1`), Case 3: if `v_i` is southern and `(v_{i-1}, v_i)` has no copy in
`cutoffTreeEdges`, then `d_i - d_{i-1} = 1 - lcm(c, r + s)`. -/
theorem cutoffTour_dist_sub_eq_one_sub_lcm_of_southern {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (i : Fin ((r + s) * k₁))
    (hS : IsCutoffSouthern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)))
    (hno : ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
      (cutoffGraph r s c lam k).src eT = cutoffTourVert hr hs hk hc_dvd hle i.1 ∧
      (cutoffGraph r s c lam k).tgt eT = cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) :
    (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) : ℤ) -
      (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle i.1) : ℤ) =
      1 - (Nat.lcm c (r + s) : ℤ) :=
  let ⟨hs_e, ht_e⟩ := cutoffTourEdge_src_tgt hr hs hk hc_dvd hle i
  cutoffEdge_dist_sub_eq_one_sub_lcm_of_southern hr hs hc hrs hk hc_dvd hle
    (cutoffTour hr hs hk hle i) hs_e ht_e hS hno

/-- Unified trichotomy form of Proposition 6.9 (`di-di-1`) along `cutoffTour`. -/
theorem cutoffTour_dist_sub_cases {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (i : Fin ((r + s) * k₁)) :
    let u := cutoffTourVert hr hs hk hc_dvd hle i.1
    let v := cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)
    ((IsSwitchVert hr hs hk hc_dvd hle v ∨
        ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
          (cutoffGraph r s c lam k).src eT = u ∧ (cutoffGraph r s c lam k).tgt eT = v) ∧
      (cutoffTreeDist hr hs hk hc_dvd hle v : ℤ) -
        (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) = 1) ∨
    ((IsCutoffEastern hr hs hk hc_dvd hle v ∧
        ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
          (cutoffGraph r s c lam k).src eT = u ∧ (cutoffGraph r s c lam k).tgt eT = v) ∧
      (cutoffTreeDist hr hs hk hc_dvd hle v : ℤ) -
        (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) = 1 + (Nat.lcm c (r + s) : ℤ)) ∨
    ((IsCutoffSouthern hr hs hk hc_dvd hle v ∧
        ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
          (cutoffGraph r s c lam k).src eT = u ∧ (cutoffGraph r s c lam k).tgt eT = v) ∧
      (cutoffTreeDist hr hs hk hc_dvd hle v : ℤ) -
        (cutoffTreeDist hr hs hk hc_dvd hle u : ℤ) = 1 - (Nat.lcm c (r + s) : ℤ)) := by
  by_cases h1 : IsSwitchVert hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∨
      ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
        (cutoffGraph r s c lam k).src eT = cutoffTourVert hr hs hk hc_dvd hle i.1 ∧
        (cutoffGraph r s c lam k).tgt eT = cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)
  · exact Or.inl ⟨h1, cutoffTour_dist_sub_eq_one_of_switch_or_tree hr hs hk hc_dvd hle i h1⟩
  · have hns : ¬ IsSwitchVert hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) :=
      fun h ↦ h1 (Or.inl h)
    have hno : ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
        (cutoffGraph r s c lam k).src eT = cutoffTourVert hr hs hk hc_dvd hle i.1 ∧
        (cutoffGraph r s c lam k).tgt eT = cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1) :=
      fun h ↦ h1 (Or.inr h)
    rcases isCutoffEastern_or_isCutoffSouthern_of_not_isSwitchVert hr hs hk hc_dvd hle hns with
      hE | hS
    · exact Or.inr (Or.inl ⟨⟨hE, hno⟩,
        cutoffTour_dist_sub_eq_one_add_lcm_of_eastern hr hs hc hrs hk hc_dvd hle i hE hno⟩)
    · exact Or.inr (Or.inr ⟨⟨hS, hno⟩,
        cutoffTour_dist_sub_eq_one_sub_lcm_of_southern hr hs hc hrs hk hc_dvd hle i hS hno⟩)

/-- Characterization of unit tree-distance steps along `cutoffTour`. -/
theorem cutoffTour_dist_sub_eq_one_iff {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (i : Fin ((r + s) * k₁)) :
    (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) : ℤ) -
        (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle i.1) : ℤ) = 1 ↔
      IsSwitchVert hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∨
        ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
          (cutoffGraph r s c lam k).src eT = cutoffTourVert hr hs hk hc_dvd hle i.1 ∧
          (cutoffGraph r s c lam k).tgt eT = cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1) := by
  have hL : 0 < Nat.lcm c (r + s) := Nat.lcm_pos hc (by omega)
  refine ⟨fun h1 ↦ ?_, cutoffTour_dist_sub_eq_one_of_switch_or_tree hr hs hk hc_dvd hle i⟩
  rcases cutoffTour_dist_sub_cases hr hs hc hrs hk hc_dvd hle i with ⟨h, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
  · exact h
  · exfalso; omega
  · exfalso; omega

/-- Telescoping sum of first-arrival tree-distance differences around `cutoffTour` is zero. -/
theorem sum_cutoffTour_dist_sub_eq_zero {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    ∑ i : Fin ((r + s) * k₁),
      ((cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) : ℤ) -
        (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle i.1) : ℤ)) =
      0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦
      (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (j + 1)) : ℤ) -
        (cutoffTreeDist hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle j) : ℤ)),
    Finset.sum_range_sub (fun j ↦ (cutoffTreeDist hr hs hk hc_dvd hle
      (cutoffTourVert hr hs hk hc_dvd hle j) : ℤ)),
    cutoffTourVert_last, cutoffTourVert_zero, sub_self]

end Papers.arxiv_2208_09310
end
