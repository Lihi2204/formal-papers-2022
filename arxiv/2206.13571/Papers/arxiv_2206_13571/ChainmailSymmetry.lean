module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Ferschweiler, Ryan Blair,
   Alexander R. Klotz, "Percolation and Dissolution of Borromean Networks", arXiv:2206.13571
   (v1), https://arxiv.org/abs/2206.13571, DOI: https://doi.org/10.1103/PhysRevE.107.024304.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13571.Defs

/-!
# Lattice Symmetries and Asymmetric Chainmail Sublattices

Proves lattice translation and $90^\circ$ rotation invariance for symmetric Borromean square
networks alongside sublattice parity invariance and unit-shift symmetry breaking for the asymmetric
$2 \times 2$ chainmail Borromean network under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.13571».chainmailGraphZ2_le_borromean`,
  `Papers.«arxiv-2206.13571».chainmailRectGraph_le_borromean`: subgraph inclusions of the
  asymmetric chainmail network into the symmetric Borromean network.
- `Papers.«arxiv-2206.13571».chainmailGraphZ2_not_adj_blue_yellow`,
  `Papers.«arxiv-2206.13571».chainmailRectGraph_not_adj_blue_yellow`: absence of direct chainmail
  adjacencies between blue and yellow sublattice sites on $\mathbb{Z}^2$ and
  $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$.
- `Papers.«arxiv-2206.13571».isChainmailTriangle_greenOrRed_partners`,
  `Papers.«arxiv-2206.13571».isChainmailTriangle_blueOrYellow_partners`: geometric partner
  characterizations for green/red sites (one orthogonal blue/yellow neighbor and one diagonal
  opposite-color green/red neighbor) and blue/yellow sites (two orthogonal green/red neighbors).
- `Papers.«arxiv-2206.13571».borromeanGraphZ2_translateIso`,
  `Papers.«arxiv-2206.13571».borromeanGraphZ2_rotate90Iso`: full $\mathbb{Z}^2$ translation and
  $90^\circ$ rotation graph isomorphisms of `borromeanGraphZ2`.
- `Papers.«arxiv-2206.13571».chainmailGraphZ2_evenTranslateIso`,
  `Papers.«arxiv-2206.13571».chainmailGraphZ2_full_not_unit_shift_invariant`: parity-preserving
  translation invariance and unit-shift symmetry breaking ($8$ versus $4$ neighbors) in
  `chainmailGraphZ2`.
- `Papers.«arxiv-2206.13571».borromeanCandidateNeighbors`,
  `Papers.«arxiv-2206.13571».instFintypeBorromeanGraphZ2NeighborSet`,
  `Papers.«arxiv-2206.13571».borromeanGraphZ2_full_degree`: finite neighborhood representation and
  uniform $8$-regularity of `borromeanGraphZ2` on the fully occupied lattice.
- `Papers.«arxiv-2206.13571».chainmailCandidateNeighbors`,
  `Papers.«arxiv-2206.13571».instFintypeChainmailGraphZ2NeighborSet`,
  `Papers.«arxiv-2206.13571».chainmailGraphZ2_full_no_aut_unit_shift`,
  `Papers.«arxiv-2206.13571».chainmailGraphZ2_full_not_iso_borromean`: finite neighborhood
  representation of `chainmailGraphZ2` and explicit non-existence of unit-shift automorphisms or
  graph isomorphisms onto `borromeanGraphZ2`.

## Source correspondence

- `main.tex` (`arXiv:2206.13571v1`), Section II (`Mapping and
  Computation`, lines 66 and 158) and Appendix (line 241).
-/

public section

namespace Papers.arxiv_2206_13571

open Combinatorics.Grid SimpleGraph

section SymmetryAndBreaking

/-- Every adjacency in `chainmailGraphZ2 ω` is also an adjacency in `borromeanGraphZ2 ω`
(Section II, line 158; Appendix, line 241). -/
theorem chainmailGraphZ2_le_borromean (ω : ℤ × ℤ → Bool) :
    chainmailGraphZ2 ω ≤ borromeanGraphZ2 ω := by
  intro u v hadj
  rw [chainmailGraphZ2_adj] at hadj
  rw [borromeanGraphZ2_adj]
  rcases hadj with ⟨w, hw, htri⟩
  exact ⟨w, hw, htri.isUnitRightTriangle⟩

/-- Every adjacency in `chainmailRectGraph ω` is also an adjacency in `borromeanRectGraph ω`
(Section II, line 158; Appendix, line 241). -/
theorem chainmailRectGraph_le_borromean {m n : ℕ} (ω : Fin m × Fin n → Bool) :
    chainmailRectGraph ω ≤ borromeanRectGraph ω := by
  intro u v hadj
  rw [chainmailRectGraph_adj] at hadj
  rw [borromeanRectGraph_adj]
  rcases hadj with ⟨w, hw, htri⟩
  exact ⟨w, hw, htri.isUnitRightTriangle⟩

private lemma not_isChainmailTriangle_of_blue_yellow {a b c : ℤ × ℤ}
    (ha : ¬IsGreenOrRed a) (hb : ¬IsGreenOrRed b) :
    ¬IsChainmailTriangle a b c := by
  intro htri
  rcases (isChainmailTriangle_def.mp htri).2 with ⟨hrc, _⟩ | ⟨hrc, _⟩ | ⟨hrc, hc⟩
  · rw [isGreenOrRed_iff_even_sum] at ha hb
    rw [isRightAngleCorner_iff_coords] at hrc
    omega
  · rw [isGreenOrRed_iff_even_sum] at ha hb
    rw [isRightAngleCorner_iff_coords] at hrc
    omega
  · rw [isGreenOrRed_iff_even_sum] at ha hb hc
    rw [isRightAngleCorner_iff_coords] at hrc
    omega

/-- In the $2 \times 2$ chainmail network, blue and yellow sites ($\neg\mathrm{IsGreenOrRed}$)
never share a Borromean adjacency with each other (Section II, line 158; Appendix, line 241). -/
theorem chainmailGraphZ2_not_adj_blue_yellow {ω : ℤ × ℤ → Bool} {u v : OccupiedSite ω}
    (hu : ¬IsGreenOrRed u.1) (hv : ¬IsGreenOrRed v.1) :
    ¬(chainmailGraphZ2 ω).Adj u v := by
  intro hadj
  rw [chainmailGraphZ2_adj] at hadj
  rcases hadj with ⟨w, _, htri⟩
  exact not_isChainmailTriangle_of_blue_yellow hu hv htri

/-- In the finite rectangular $2 \times 2$ chainmail network, blue and yellow sites
($\neg\mathrm{IsGreenOrRed}$) never share a Borromean adjacency with each other (Section II,
line 158; Appendix, line 241). -/
theorem chainmailRectGraph_not_adj_blue_yellow {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω}
    (hu : ¬IsGreenOrRed (rectSiteToZ2 u.1)) (hv : ¬IsGreenOrRed (rectSiteToZ2 v.1)) :
    ¬(chainmailRectGraph ω).Adj u v := by
  intro hadj
  rw [chainmailRectGraph_adj] at hadj
  rcases hadj with ⟨w, _, htri⟩
  exact not_isChainmailTriangle_of_blue_yellow hu hv htri

private lemma chainmailColor_ne_of_diag {v x : ℤ × ℤ}
    (hx1 : (x.1 - v.1).natAbs = 1) (hx2 : (x.2 - v.2).natAbs = 1) :
    chainmailColor x ≠ chainmailColor v := by
  have h1 : (v.1 % 2 == 0) = decide (v.1 % 2 = 0) := rfl
  have h2 : (v.2 % 2 == 0) = decide (v.2 % 2 = 0) := rfl
  have h3 : (x.1 % 2 == 0) = decide (x.1 % 2 = 0) := rfl
  have h4 : (x.2 % 2 == 0) = decide (x.2 % 2 = 0) := rfl
  rw [chainmailColor_def x, chainmailColor_def v, h1, h2, h3, h4]
  by_cases hv1 : v.1 % 2 = 0 <;> by_cases hv2 : v.2 % 2 = 0
  · have hx1' : x.1 % 2 ≠ 0 := by omega
    have hx2' : x.2 % 2 ≠ 0 := by omega
    simp [hv1, hv2, hx1', hx2']
  · have hx1' : x.1 % 2 ≠ 0 := by omega
    have hx2' : x.2 % 2 = 0 := by omega
    simp [hv1, hv2, hx1', hx2']
  · have hx1' : x.1 % 2 = 0 := by omega
    have hx2' : x.2 % 2 ≠ 0 := by omega
    simp [hv1, hv2, hx1', hx2']
  · have hx1' : x.1 % 2 = 0 := by omega
    have hx2' : x.2 % 2 = 0 := by omega
    simp [hv1, hv2, hx1', hx2']

/-- In an allowed $2 \times 2$ chainmail triangle $\{v, a, b\}$ where $v$ lies in the green/red
sublattice ($\mathrm{IsGreenOrRed}\,v$), one of $(a, b)$ is an orthogonal nearest neighbor of $v$
in the blue/yellow sublattice and the other is a diagonal next-nearest neighbor along the
hypotenuse in the opposite green/red color (green links with red, never green-green or red-red)
(Section II, line 158; Appendix, line 241). -/
theorem isChainmailTriangle_greenOrRed_partners {v a b : ℤ × ℤ}
    (htri : IsChainmailTriangle v a b) (hv : IsGreenOrRed v) :
    (gridGraphZ2.Adj v a ∧ ¬IsGreenOrRed a ∧
      (b.1 - v.1).natAbs = 1 ∧ (b.2 - v.2).natAbs = 1 ∧
      IsGreenOrRed b ∧ chainmailColor b ≠ chainmailColor v) ∨
    (gridGraphZ2.Adj v b ∧ ¬IsGreenOrRed b ∧
      (a.1 - v.1).natAbs = 1 ∧ (a.2 - v.2).natAbs = 1 ∧
      IsGreenOrRed a ∧ chainmailColor a ≠ chainmailColor v) := by
  rcases (isChainmailTriangle_def.mp htri).2 with ⟨_, hnv⟩ | ⟨hrc, hna⟩ | ⟨hrc, hnb⟩
  · exact absurd hv hnv
  · rcases isRightAngleCorner_def.mp hrc with ⟨hav, _, hvb1, hvb2⟩
    have hb1 : (b.1 - v.1).natAbs = 1 := by omega
    have hb2 : (b.2 - v.2).natAbs = 1 := by omega
    have hbgr : IsGreenOrRed b := by
      rw [isGreenOrRed_iff_even_sum] at hv ⊢
      omega
    exact Or.inl ⟨hav.symm, hna, hb1, hb2, hbgr, chainmailColor_ne_of_diag hb1 hb2⟩
  · rcases isRightAngleCorner_def.mp hrc with ⟨hbv, _, hva1, hva2⟩
    have ha1 : (a.1 - v.1).natAbs = 1 := by omega
    have ha2 : (a.2 - v.2).natAbs = 1 := by omega
    have hagr : IsGreenOrRed a := by
      rw [isGreenOrRed_iff_even_sum] at hv ⊢
      omega
    exact Or.inr ⟨hbv.symm, hnb, ha1, ha2, hagr, chainmailColor_ne_of_diag ha1 ha2⟩

/-- In an allowed $2 \times 2$ chainmail triangle $\{v, a, b\}$ where $v$ lies in the
blue/yellow sublattice ($\neg\mathrm{IsGreenOrRed}\,v$), $v$ is the right-angle apex and $a, b$
are two orthogonal nearest neighbors of $v$ in the green/red sublattice (Section II, line 158;
Appendix, line 241). -/
theorem isChainmailTriangle_blueOrYellow_partners {v a b : ℤ × ℤ}
    (htri : IsChainmailTriangle v a b) (hv : ¬IsGreenOrRed v) :
    IsRightAngleCorner v a b ∧ IsGreenOrRed a ∧ IsGreenOrRed b := by
  rcases (isChainmailTriangle_def.mp htri).2 with ⟨hrc, _⟩ | ⟨hrc, hna⟩ | ⟨hrc, hnb⟩
  · refine ⟨hrc, ?_, ?_⟩
    · rw [isGreenOrRed_iff_even_sum] at hv ⊢
      rw [isRightAngleCorner_iff_coords] at hrc
      omega
    · rw [isGreenOrRed_iff_even_sum] at hv ⊢
      rw [isRightAngleCorner_iff_coords] at hrc
      omega
  · rw [isGreenOrRed_iff_even_sum] at hv hna
    rw [isRightAngleCorner_iff_coords] at hrc
    omega
  · rw [isGreenOrRed_iff_even_sum] at hv hnb
    rw [isRightAngleCorner_iff_coords] at hrc
    omega

/-- In an allowed $2 \times 2$ chainmail triangle $\{v, a, b\}$ centered at a blue/yellow site
$v$, the two green/red orthogonal neighbors $a$ and $b$ have distinct chainmail colors (one green
and one red) (Section II, line 158; Appendix, line 241). -/
theorem isChainmailTriangle_blueOrYellow_partner_colors_ne {v a b : ℤ × ℤ}
    (htri : IsChainmailTriangle v a b) (hv : ¬IsGreenOrRed v) :
    chainmailColor a ≠ chainmailColor b := by
  rcases isRightAngleCorner_def.mp (isChainmailTriangle_blueOrYellow_partners htri hv).1 with
    ⟨_, _, hab1, hab2⟩
  exact chainmailColor_ne_of_diag hab1 hab2

private lemma isRightAngleCorner_translate (d v a b : ℤ × ℤ) :
    IsRightAngleCorner (v.1 + d.1, v.2 + d.2) (a.1 + d.1, a.2 + d.2) (b.1 + d.1, b.2 + d.2) ↔
      IsRightAngleCorner v a b := by
  simp only [isRightAngleCorner_iff_coords]
  omega

private lemma isUnitRightTriangle_translate (d a b c : ℤ × ℤ) :
    IsUnitRightTriangle (a.1 + d.1, a.2 + d.2) (b.1 + d.1, b.2 + d.2) (c.1 + d.1, c.2 + d.2) ↔
      IsUnitRightTriangle a b c := by
  simp only [isUnitRightTriangle_def, isRightAngleCorner_translate]

/-- Arbitrary lattice translations $z \mapsto z + d$ induce graph isomorphisms of
`borromeanGraphZ2` (Section II, line 158; Appendix, line 241). -/
def borromeanGraphZ2_translateIso (d : ℤ × ℤ) (ω : ℤ × ℤ → Bool) :
    borromeanGraphZ2 ω ≃g borromeanGraphZ2 (fun z ↦ ω (z.1 - d.1, z.2 - d.2)) where
  toFun u := ⟨(u.1.1 + d.1, u.1.2 + d.2), by
    have hx : u.1.1 + d.1 - d.1 = u.1.1 := by omega
    have hy : u.1.2 + d.2 - d.2 = u.1.2 := by omega
    simpa [hx, hy] using u.2⟩
  invFun v := ⟨(v.1.1 - d.1, v.1.2 - d.2), v.2⟩
  left_inv u := by
    ext <;> dsimp <;> omega
  right_inv v := by
    ext <;> dsimp <;> omega
  map_rel_iff' {u v} := by
    simp only [borromeanGraphZ2_adj, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨w', hw', htri'⟩
      refine ⟨(w'.1 - d.1, w'.2 - d.2), hw', ?_⟩
      have hw1 : w'.1 - d.1 + d.1 = w'.1 := by omega
      have hw2 : w'.2 - d.2 + d.2 = w'.2 := by omega
      have htri'' : IsUnitRightTriangle (u.1.1 + d.1, u.1.2 + d.2) (v.1.1 + d.1, v.1.2 + d.2)
          ((w'.1 - d.1) + d.1, (w'.2 - d.2) + d.2) := by
        simpa [hw1, hw2] using htri'
      exact (isUnitRightTriangle_translate d u.1 v.1 (w'.1 - d.1, w'.2 - d.2)).mp htri''
    · rintro ⟨w, hw, htri⟩
      refine ⟨(w.1 + d.1, w.2 + d.2), ?_, (isUnitRightTriangle_translate d u.1 v.1 w).mpr htri⟩
      have hx : w.1 + d.1 - d.1 = w.1 := by omega
      have hy : w.2 + d.2 - d.2 = w.2 := by omega
      simpa [hx, hy] using hw

/-- Forward coordinate action of `borromeanGraphZ2_translateIso`. -/
@[simp, grind =] lemma borromeanGraphZ2_translateIso_apply (d : ℤ × ℤ) (ω : ℤ × ℤ → Bool)
    (u : OccupiedSite ω) :
    (borromeanGraphZ2_translateIso d ω u).1 = (u.1.1 + d.1, u.1.2 + d.2) := by
  unfold borromeanGraphZ2_translateIso; rfl

/-- Inverse coordinate action of `borromeanGraphZ2_translateIso`. -/
@[simp, grind =] lemma borromeanGraphZ2_translateIso_symm_apply (d : ℤ × ℤ) (ω : ℤ × ℤ → Bool)
    (v : OccupiedSite (fun z ↦ ω (z.1 - d.1, z.2 - d.2))) :
    ((borromeanGraphZ2_translateIso d ω).symm v).1 = (v.1.1 - d.1, v.1.2 - d.2) := by
  unfold borromeanGraphZ2_translateIso; rfl

private lemma isRightAngleCorner_rotate90 (v a b : ℤ × ℤ) :
    IsRightAngleCorner (-v.2, v.1) (-a.2, a.1) (-b.2, b.1) ↔
      IsRightAngleCorner v a b := by
  simp only [isRightAngleCorner_iff_coords]
  omega

private lemma isUnitRightTriangle_rotate90 (a b c : ℤ × ℤ) :
    IsUnitRightTriangle (-a.2, a.1) (-b.2, b.1) (-c.2, c.1) ↔
      IsUnitRightTriangle a b c := by
  simp only [isUnitRightTriangle_def, isRightAngleCorner_rotate90]

/-- Counterclockwise $90^\circ$ lattice rotations $(x, y) \mapsto (-y, x)$ induce graph
isomorphisms of `borromeanGraphZ2` (Section II, line 158). -/
def borromeanGraphZ2_rotate90Iso (ω : ℤ × ℤ → Bool) :
    borromeanGraphZ2 ω ≃g borromeanGraphZ2 (fun z ↦ ω (z.2, -z.1)) where
  toFun u := ⟨(-u.1.2, u.1.1), by
    have h : -(-u.1.2) = u.1.2 := by omega
    simpa [h] using u.2⟩
  invFun v := ⟨(v.1.2, -v.1.1), v.2⟩
  left_inv u := by
    ext <;> dsimp; omega
  right_inv v := by
    ext <;> dsimp; omega
  map_rel_iff' {u v} := by
    simp only [borromeanGraphZ2_adj, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨w', hw', htri'⟩
      refine ⟨(w'.2, -w'.1), hw', ?_⟩
      have hw : -(-w'.1) = w'.1 := by omega
      have htri'' : IsUnitRightTriangle (-u.1.2, u.1.1) (-v.1.2, v.1.1)
          (-(-w'.1), w'.2) := by
        simpa [hw] using htri'
      exact (isUnitRightTriangle_rotate90 u.1 v.1 (w'.2, -w'.1)).mp htri''
    · rintro ⟨w, hw, htri⟩
      refine ⟨(-w.2, w.1), ?_, (isUnitRightTriangle_rotate90 u.1 v.1 w).mpr htri⟩
      have h : -(-w.2) = w.2 := by omega
      simpa [h] using hw

/-- Forward coordinate action of `borromeanGraphZ2_rotate90Iso`. -/
@[simp, grind =] lemma borromeanGraphZ2_rotate90Iso_apply (ω : ℤ × ℤ → Bool)
    (u : OccupiedSite ω) :
    (borromeanGraphZ2_rotate90Iso ω u).1 = (-u.1.2, u.1.1) := by
  unfold borromeanGraphZ2_rotate90Iso; rfl

/-- Inverse coordinate action of `borromeanGraphZ2_rotate90Iso`. -/
@[simp, grind =] lemma borromeanGraphZ2_rotate90Iso_symm_apply (ω : ℤ × ℤ → Bool)
    (v : OccupiedSite (fun z ↦ ω (z.2, -z.1))) :
    ((borromeanGraphZ2_rotate90Iso ω).symm v).1 = (v.1.2, -v.1.1) := by
  unfold borromeanGraphZ2_rotate90Iso; rfl

private lemma isGreenOrRed_translate_of_even {d : ℤ × ℤ} (hd : (d.1 + d.2) % 2 = 0)
    (z : ℤ × ℤ) :
    IsGreenOrRed (z.1 + d.1, z.2 + d.2) ↔ IsGreenOrRed z := by
  simp only [isGreenOrRed_iff_even_sum]
  omega

private lemma isChainmailTriangle_translate_of_even {d : ℤ × ℤ} (hd : (d.1 + d.2) % 2 = 0)
    (a b c : ℤ × ℤ) :
    IsChainmailTriangle (a.1 + d.1, a.2 + d.2) (b.1 + d.1, b.2 + d.2) (c.1 + d.1, c.2 + d.2) ↔
      IsChainmailTriangle a b c := by
  simp only [isChainmailTriangle_def, isUnitRightTriangle_translate, isRightAngleCorner_translate,
    isGreenOrRed_translate_of_even hd]

/-- Parity-preserving lattice translations $z \mapsto z + d$ with $(d_1 + d_2) \bmod 2 = 0$
induce graph isomorphisms of the $2 \times 2$ chainmail graph `chainmailGraphZ2` (Section II,
line 158; Appendix, line 241). -/
def chainmailGraphZ2_evenTranslateIso (d : ℤ × ℤ) (hd : (d.1 + d.2) % 2 = 0)
    (ω : ℤ × ℤ → Bool) :
    chainmailGraphZ2 ω ≃g chainmailGraphZ2 (fun z ↦ ω (z.1 - d.1, z.2 - d.2)) where
  toFun u := ⟨(u.1.1 + d.1, u.1.2 + d.2), by
    have hx : u.1.1 + d.1 - d.1 = u.1.1 := by omega
    have hy : u.1.2 + d.2 - d.2 = u.1.2 := by omega
    simpa [hx, hy] using u.2⟩
  invFun v := ⟨(v.1.1 - d.1, v.1.2 - d.2), v.2⟩
  left_inv u := by
    ext <;> dsimp <;> omega
  right_inv v := by
    ext <;> dsimp <;> omega
  map_rel_iff' {u v} := by
    simp only [chainmailGraphZ2_adj, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨w', hw', htri'⟩
      refine ⟨(w'.1 - d.1, w'.2 - d.2), hw', ?_⟩
      have hw1 : w'.1 - d.1 + d.1 = w'.1 := by omega
      have hw2 : w'.2 - d.2 + d.2 = w'.2 := by omega
      have htri'' : IsChainmailTriangle (u.1.1 + d.1, u.1.2 + d.2) (v.1.1 + d.1, v.1.2 + d.2)
          ((w'.1 - d.1) + d.1, (w'.2 - d.2) + d.2) := by
        simpa [hw1, hw2] using htri'
      exact (isChainmailTriangle_translate_of_even hd u.1 v.1 (w'.1 - d.1, w'.2 - d.2)).mp htri''
    · rintro ⟨w, hw, htri⟩
      refine ⟨(w.1 + d.1, w.2 + d.2), ?_,
        (isChainmailTriangle_translate_of_even hd u.1 v.1 w).mpr htri⟩
      have hx : w.1 + d.1 - d.1 = w.1 := by omega
      have hy : w.2 + d.2 - d.2 = w.2 := by omega
      simpa [hx, hy] using hw

/-- Forward coordinate action of `chainmailGraphZ2_evenTranslateIso`. -/
@[simp, grind =] lemma chainmailGraphZ2_evenTranslateIso_apply (d : ℤ × ℤ)
    (hd : (d.1 + d.2) % 2 = 0) (ω : ℤ × ℤ → Bool) (u : OccupiedSite ω) :
    (chainmailGraphZ2_evenTranslateIso d hd ω u).1 = (u.1.1 + d.1, u.1.2 + d.2) := by
  unfold chainmailGraphZ2_evenTranslateIso; rfl

/-- Inverse coordinate action of `chainmailGraphZ2_evenTranslateIso`. -/
@[simp, grind =] lemma chainmailGraphZ2_evenTranslateIso_symm_apply (d : ℤ × ℤ)
    (hd : (d.1 + d.2) % 2 = 0) (ω : ℤ × ℤ → Bool)
    (v : OccupiedSite (fun z ↦ ω (z.1 - d.1, z.2 - d.2))) :
    ((chainmailGraphZ2_evenTranslateIso d hd ω).symm v).1 = (v.1.1 - d.1, v.1.2 - d.2) := by
  unfold chainmailGraphZ2_evenTranslateIso; rfl

private def mooreNeighborsZ2 (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  { (v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1),
    (v.1 + 1, v.2 + 1), (v.1 + 1, v.2 - 1), (v.1 - 1, v.2 + 1), (v.1 - 1, v.2 - 1) }

private lemma mem_mooreNeighborsZ2_of_unitRightTriangle {a b c : ℤ × ℤ}
    (htri : IsUnitRightTriangle a b c) :
    b ∈ mooreNeighborsZ2 a := by
  simp only [mooreNeighborsZ2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
    isRightAngleCorner_iff_coords] at htri
  omega

/-- The finite candidate neighbor set of an occupied site $u$ in `borromeanGraphZ2 ω`,
carved out from the $8$-element Moore neighborhood of $u$ (Section II, line 66). -/
def borromeanCandidateNeighbors {ω : ℤ × ℤ → Bool} (u : OccupiedSite ω) :
    Finset (OccupiedSite ω) :=
  ((mooreNeighborsZ2 u.1).subtype fun z ↦ ω z = true).filter fun v ↦
    ∃ w ∈ mooreNeighborsZ2 u.1, ω w = true ∧ IsUnitRightTriangle u.1 v.1 w

/-- Membership in `borromeanCandidateNeighbors` characterizes adjacency in
`borromeanGraphZ2 ω`. -/
@[simp] lemma mem_borromeanCandidateNeighbors_iff {ω : ℤ × ℤ → Bool}
    {u v : OccupiedSite ω} :
    v ∈ borromeanCandidateNeighbors u ↔ (borromeanGraphZ2 ω).Adj u v := by
  simp only [borromeanCandidateNeighbors, Finset.mem_filter, Finset.mem_subtype,
    borromeanGraphZ2_adj]
  constructor
  · rintro ⟨_, w, _, hw, htri⟩
    exact ⟨w, hw, htri⟩
  · rintro ⟨w, hw, htri⟩
    exact ⟨mem_mooreNeighborsZ2_of_unitRightTriangle htri, w,
      mem_mooreNeighborsZ2_of_unitRightTriangle htri.symm₂₃, hw, htri⟩

/-- Every occupied site in `borromeanGraphZ2 ω` has a finite neighbor set bounded by the
$8$-element Moore neighborhood. -/
instance instFintypeBorromeanGraphZ2NeighborSet (ω : ℤ × ℤ → Bool) (u : OccupiedSite ω) :
    Fintype ((borromeanGraphZ2 ω).neighborSet u) :=
  Fintype.ofFinset (borromeanCandidateNeighbors u) fun _ ↦ mem_borromeanCandidateNeighbors_iff

private lemma card_borromeanCandidateNeighbors_full (v : ℤ × ℤ) :
    (borromeanCandidateNeighbors (ω := fun _ ↦ true) ⟨v, rfl⟩).card =
      ((mooreNeighborsZ2 v).filter fun z ↦
        ∃ w ∈ mooreNeighborsZ2 v, IsUnitRightTriangle v z w).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext z
  simp only [borromeanCandidateNeighbors, Finset.mem_map, Finset.mem_filter, Finset.mem_subtype,
    Function.Embedding.coe_subtype, true_and, Subtype.exists, exists_prop, exists_eq_right]

/-- On the fully occupied square lattice $\omega_{\mathrm{full}} \equiv \mathrm{true}$, every site
$v \in \mathbb{Z} \times \mathbb{Z}$ has degree $8$ in `borromeanGraphZ2 ω_full` (Section II,
line 66). -/
theorem borromeanGraphZ2_full_degree (v : ℤ × ℤ) :
    (borromeanGraphZ2 (fun _ ↦ true)).degree ⟨v, rfl⟩ = 8 := by
  have hset : (borromeanGraphZ2 (fun _ ↦ true)).neighborFinset ⟨v, rfl⟩ =
      borromeanCandidateNeighbors (ω := fun _ ↦ true) ⟨v, rfl⟩ := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, mem_borromeanCandidateNeighbors_iff]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, card_borromeanCandidateNeighbors_full]
  have hfilt : ((mooreNeighborsZ2 v).filter fun z ↦
      ∃ w ∈ mooreNeighborsZ2 v, IsUnitRightTriangle v z w) = mooreNeighborsZ2 v := by
    rw [Finset.filter_eq_self]
    intro z hz
    simp only [mooreNeighborsZ2, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(v.1 + 1, v.2 + 1), by simp, isUnitRightTriangle_def.mpr (Or.inr (Or.inl ?_))⟩
      rw [isRightAngleCorner_iff_coords]; omega
    · refine ⟨(v.1 - 1, v.2 + 1), by simp, isUnitRightTriangle_def.mpr (Or.inr (Or.inl ?_))⟩
      rw [isRightAngleCorner_iff_coords]; omega
    · refine ⟨(v.1 + 1, v.2 + 1), by simp, isUnitRightTriangle_def.mpr (Or.inr (Or.inl ?_))⟩
      rw [isRightAngleCorner_iff_coords]; omega
    · refine ⟨(v.1 + 1, v.2 - 1), by simp, isUnitRightTriangle_def.mpr (Or.inr (Or.inl ?_))⟩
      rw [isRightAngleCorner_iff_coords]; omega
    · refine ⟨(v.1 + 1, v.2), by simp, isUnitRightTriangle_def.mpr (Or.inr (Or.inr ?_))⟩
      rw [isRightAngleCorner_iff_coords]; omega
    · refine ⟨(v.1 + 1, v.2), by simp, isUnitRightTriangle_def.mpr (Or.inr (Or.inr ?_))⟩
      rw [isRightAngleCorner_iff_coords]; omega
    · refine ⟨(v.1 - 1, v.2), by simp, isUnitRightTriangle_def.mpr (Or.inr (Or.inr ?_))⟩
      rw [isRightAngleCorner_iff_coords]; omega
    · refine ⟨(v.1 - 1, v.2), by simp, isUnitRightTriangle_def.mpr (Or.inr (Or.inr ?_))⟩
      rw [isRightAngleCorner_iff_coords]; omega
  rw [hfilt, mooreNeighborsZ2]
  repeat rw [Finset.card_insert_of_notMem]
  · rw [Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega

/-- The finite candidate neighbor set of an occupied site $u$ in `chainmailGraphZ2 ω`,
carved out from the $8$-element Moore neighborhood of $u$. -/
def chainmailCandidateNeighbors {ω : ℤ × ℤ → Bool} (u : OccupiedSite ω) :
    Finset (OccupiedSite ω) :=
  ((mooreNeighborsZ2 u.1).subtype fun z ↦ ω z = true).filter fun v ↦
    ∃ w ∈ mooreNeighborsZ2 u.1, ω w = true ∧ IsChainmailTriangle u.1 v.1 w

/-- Membership in `chainmailCandidateNeighbors` characterizes adjacency in
`chainmailGraphZ2 ω`. -/
@[simp] lemma mem_chainmailCandidateNeighbors_iff {ω : ℤ × ℤ → Bool}
    {u v : OccupiedSite ω} :
    v ∈ chainmailCandidateNeighbors u ↔ (chainmailGraphZ2 ω).Adj u v := by
  simp only [chainmailCandidateNeighbors, Finset.mem_filter, Finset.mem_subtype,
    chainmailGraphZ2_adj]
  constructor
  · rintro ⟨_, w, _, hw, htri⟩
    exact ⟨w, hw, htri⟩
  · rintro ⟨w, hw, htri⟩
    exact ⟨mem_mooreNeighborsZ2_of_unitRightTriangle htri.isUnitRightTriangle, w,
      mem_mooreNeighborsZ2_of_unitRightTriangle htri.isUnitRightTriangle.symm₂₃, hw, htri⟩

/-- Every occupied site in `chainmailGraphZ2 ω` has a finite neighbor set bounded by the
$8$-element Moore neighborhood. -/
instance instFintypeChainmailGraphZ2NeighborSet (ω : ℤ × ℤ → Bool) (u : OccupiedSite ω) :
    Fintype ((chainmailGraphZ2 ω).neighborSet u) :=
  Fintype.ofFinset (chainmailCandidateNeighbors u) fun _ ↦ mem_chainmailCandidateNeighbors_iff

private lemma card_chainmailCandidateNeighbors_full (v : ℤ × ℤ) :
    (chainmailCandidateNeighbors (ω := fun _ ↦ true) ⟨v, rfl⟩).card =
      ((mooreNeighborsZ2 v).filter fun z ↦
        ∃ w ∈ mooreNeighborsZ2 v, IsChainmailTriangle v z w).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext z
  simp only [chainmailCandidateNeighbors, Finset.mem_map, Finset.mem_filter, Finset.mem_subtype,
    Function.Embedding.coe_subtype, true_and, Subtype.exists, exists_prop, exists_eq_right]

private lemma mooreNeighborsZ2_origin :
    mooreNeighborsZ2 (0, 0) =
      {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} := by
  simp [mooreNeighborsZ2]

private lemma mooreNeighborsZ2_one_zero :
    mooreNeighborsZ2 (1, 0) =
      {(2, 0), (0, 0), (1, 1), (1, -1), (2, 1), (2, -1), (0, 1), (0, -1)} := by
  simp [mooreNeighborsZ2]

private lemma isChainmailTriangle_of_rightAngleCorner_fst {r a b : ℤ × ℤ}
    (hrc : IsRightAngleCorner r a b) (hr : (r.1 + r.2) % 2 ≠ 0) :
    IsChainmailTriangle r a b :=
  isChainmailTriangle_def.mpr
    ⟨isUnitRightTriangle_def.mpr (Or.inl hrc),
     Or.inl ⟨hrc, by rwa [isGreenOrRed_iff_even_sum]⟩⟩

private lemma isChainmailTriangle_of_rightAngleCorner_mid {a r b : ℤ × ℤ}
    (hrc : IsRightAngleCorner r a b) (hr : (r.1 + r.2) % 2 ≠ 0) :
    IsChainmailTriangle a r b :=
  isChainmailTriangle_def.mpr
    ⟨isUnitRightTriangle_def.mpr (Or.inr (Or.inl hrc)),
     Or.inr (Or.inl ⟨hrc, by rwa [isGreenOrRed_iff_even_sum]⟩)⟩

private lemma isChainmailTriangle_of_rightAngleCorner_last {a b r : ℤ × ℤ}
    (hrc : IsRightAngleCorner r a b) (hr : (r.1 + r.2) % 2 ≠ 0) :
    IsChainmailTriangle a b r :=
  isChainmailTriangle_def.mpr
    ⟨isUnitRightTriangle_def.mpr (Or.inr (Or.inr hrc)),
     Or.inr (Or.inr ⟨hrc, by rwa [isGreenOrRed_iff_even_sum]⟩)⟩

private lemma chainmail_full_origin_filter :
    ((mooreNeighborsZ2 (0, 0)).filter fun z ↦
      ∃ w ∈ mooreNeighborsZ2 (0, 0), IsChainmailTriangle (0, 0) z w) =
      {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} := by
  rw [mooreNeighborsZ2_origin, Finset.filter_eq_self]
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1, 1), by decide, isChainmailTriangle_of_rightAngleCorner_mid
      (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
  · exact ⟨(-1, 1), by decide, isChainmailTriangle_of_rightAngleCorner_mid
      (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
  · exact ⟨(1, 1), by decide, isChainmailTriangle_of_rightAngleCorner_mid
      (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
  · exact ⟨(1, -1), by decide, isChainmailTriangle_of_rightAngleCorner_mid
      (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
  · exact ⟨(1, 0), by decide, isChainmailTriangle_of_rightAngleCorner_last
      (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
  · exact ⟨(1, 0), by decide, isChainmailTriangle_of_rightAngleCorner_last
      (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
  · exact ⟨(-1, 0), by decide, isChainmailTriangle_of_rightAngleCorner_last
      (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
  · exact ⟨(-1, 0), by decide, isChainmailTriangle_of_rightAngleCorner_last
      (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩

private lemma chainmail_full_yellow_filter :
    ((mooreNeighborsZ2 (1, 0)).filter fun z ↦
      ∃ w ∈ mooreNeighborsZ2 (1, 0), IsChainmailTriangle (1, 0) z w) =
      {(2, 0), (0, 0), (1, 1), (1, -1)} := by
  ext z
  rw [Finset.mem_filter, mooreNeighborsZ2_one_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, w, _, htri⟩
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · exfalso
      exact chainmailGraphZ2_not_adj_blue_yellow (ω := fun _ ↦ true)
        (u := ⟨(1, 0), rfl⟩) (v := ⟨(2, 1), rfl⟩)
        (by rw [isGreenOrRed_iff_even_sum]; dsimp; omega)
        (by rw [isGreenOrRed_iff_even_sum]; dsimp; omega)
        (chainmailGraphZ2_adj.mpr ⟨w, rfl, htri⟩)
    · exfalso
      exact chainmailGraphZ2_not_adj_blue_yellow (ω := fun _ ↦ true)
        (u := ⟨(1, 0), rfl⟩) (v := ⟨(2, -1), rfl⟩)
        (by rw [isGreenOrRed_iff_even_sum]; dsimp; omega)
        (by rw [isGreenOrRed_iff_even_sum]; dsimp; omega)
        (chainmailGraphZ2_adj.mpr ⟨w, rfl, htri⟩)
    · exfalso
      exact chainmailGraphZ2_not_adj_blue_yellow (ω := fun _ ↦ true)
        (u := ⟨(1, 0), rfl⟩) (v := ⟨(0, 1), rfl⟩)
        (by rw [isGreenOrRed_iff_even_sum]; dsimp; omega)
        (by rw [isGreenOrRed_iff_even_sum]; dsimp; omega)
        (chainmailGraphZ2_adj.mpr ⟨w, rfl, htri⟩)
    · exfalso
      exact chainmailGraphZ2_not_adj_blue_yellow (ω := fun _ ↦ true)
        (u := ⟨(1, 0), rfl⟩) (v := ⟨(0, -1), rfl⟩)
        (by rw [isGreenOrRed_iff_even_sum]; dsimp; omega)
        (by rw [isGreenOrRed_iff_even_sum]; dsimp; omega)
        (chainmailGraphZ2_adj.mpr ⟨w, rfl, htri⟩)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by decide, (1, 1), by decide, isChainmailTriangle_of_rightAngleCorner_fst
        (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
    · exact ⟨by decide, (1, 1), by decide, isChainmailTriangle_of_rightAngleCorner_fst
        (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
    · exact ⟨by decide, (2, 0), by decide, isChainmailTriangle_of_rightAngleCorner_fst
        (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩
    · exact ⟨by decide, (2, 0), by decide, isChainmailTriangle_of_rightAngleCorner_fst
        (isRightAngleCorner_iff_coords.mpr (by decide)) (by omega)⟩

/-- On the fully occupied lattice $\omega_{\mathrm{full}} \equiv \mathrm{true}$, the green site
$(0, 0)$ has degree $8$ while the yellow site $(1, 0)$ has degree $4$ in
`chainmailGraphZ2 ω_full`, proving that unit lattice translation $(1, 0)$ breaks symmetry
(Section II, line 158; Appendix, line 241). -/
theorem chainmailGraphZ2_full_not_unit_shift_invariant :
    let ω_full : ℤ × ℤ → Bool := fun _ ↦ true
    (chainmailGraphZ2 ω_full).degree ⟨(0, 0), rfl⟩ = 8 ∧
      (chainmailGraphZ2 ω_full).degree ⟨(1, 0), rfl⟩ = 4 := by
  intro ω_full
  have hdeg0 : (chainmailGraphZ2 ω_full).degree ⟨(0, 0), rfl⟩ =
      (chainmailCandidateNeighbors (ω := ω_full) ⟨(0, 0), rfl⟩).card := by
    have hset : (chainmailGraphZ2 ω_full).neighborFinset ⟨(0, 0), rfl⟩ =
        chainmailCandidateNeighbors (ω := ω_full) ⟨(0, 0), rfl⟩ := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, mem_chainmailCandidateNeighbors_iff]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
  have hdeg1 : (chainmailGraphZ2 ω_full).degree ⟨(1, 0), rfl⟩ =
      (chainmailCandidateNeighbors (ω := ω_full) ⟨(1, 0), rfl⟩).card := by
    have hset : (chainmailGraphZ2 ω_full).neighborFinset ⟨(1, 0), rfl⟩ =
        chainmailCandidateNeighbors (ω := ω_full) ⟨(1, 0), rfl⟩ := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, mem_chainmailCandidateNeighbors_iff]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
  rw [hdeg0, hdeg1, card_chainmailCandidateNeighbors_full, card_chainmailCandidateNeighbors_full,
    chainmail_full_origin_filter, chainmail_full_yellow_filter]
  constructor
  · repeat rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega
  · repeat rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega

private lemma simpleGraph_degree_eq_of_eq {V : Type*} (G : SimpleGraph V)
    {u v : V} (h : u = v)
    [inst1 : Fintype (G.neighborSet u)] [inst2 : Fintype (G.neighborSet v)] :
    @SimpleGraph.degree V G u inst1 = @SimpleGraph.degree V G v inst2 := by
  subst h
  rw [Subsingleton.elim inst1 inst2]

/-- No graph automorphism of the fully occupied asymmetric $2 \times 2$ chainmail network
`chainmailGraphZ2 (fun _ ↦ true)` can map $(0, 0)$ to $(1, 0)$, because their degrees are $8$ and
$4$ respectively (Section II, line 158; Appendix, line 241). -/
theorem chainmailGraphZ2_full_no_aut_unit_shift :
    ¬∃ e : chainmailGraphZ2 (fun _ ↦ true) ≃g chainmailGraphZ2 (fun _ ↦ true),
      e ⟨(0, 0), rfl⟩ = ⟨(1, 0), rfl⟩ := by
  rintro ⟨e, he⟩
  have h1 := e.degree_eq ⟨(0, 0), rfl⟩
  have h2 := simpleGraph_degree_eq_of_eq (chainmailGraphZ2 (fun _ ↦ true)) he
  have hdeg := chainmailGraphZ2_full_not_unit_shift_invariant
  dsimp only at hdeg
  omega

/-- The fully occupied asymmetric $2 \times 2$ chainmail network
`chainmailGraphZ2 (fun _ ↦ true)` is not graph-isomorphic to the fully occupied symmetric
Borromean network `borromeanGraphZ2 (fun _ ↦ true)`, as the former has degree-$4$ blue/yellow
sites whereas the latter is $8$-regular (Section II, line 158; Appendix, line 241). -/
theorem chainmailGraphZ2_full_not_iso_borromean :
    IsEmpty (chainmailGraphZ2 (fun _ ↦ true) ≃g borromeanGraphZ2 (fun _ ↦ true)) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 := e.degree_eq ⟨(1, 0), rfl⟩
  have h2 := borromeanGraphZ2_full_degree (e ⟨(1, 0), rfl⟩).1
  have h3 : (borromeanGraphZ2 (fun _ ↦ true)).degree (e ⟨(1, 0), rfl⟩) =
      (borromeanGraphZ2 (fun _ ↦ true)).degree ⟨(e ⟨(1, 0), rfl⟩).1, rfl⟩ :=
    simpleGraph_degree_eq_of_eq (borromeanGraphZ2 (fun _ ↦ true)) rfl
  have hdeg := chainmailGraphZ2_full_not_unit_shift_invariant.2
  dsimp only at hdeg
  omega

end SymmetryAndBreaking

end Papers.arxiv_2206_13571
