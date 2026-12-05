module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07039.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Squares, Z-Order, and LCA Structure (`arXiv:2211.07039`)

Formalizes canonical squares (Section 3.1) and the `Z`-order / LCA structure of Appendix B from
Gudmundsson, Huang, and Wong, *Approximating the $\lambda$-low-density value* (`arXiv:2211.07039`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2211_07039.CanonicalSquare`: dyadic grid squares inside `[0, 1)²` of side
  length `2⁻ˡ`, with bijection `toPath`/`ofPath` to quadrant paths `List (Fin 4)`.
- `Papers.arxiv_2211_07039.CanonicalSquare.lca`: lowest common ancestor canonical square.

## Main results

- `Papers.arxiv_2211_07039.CanonicalSquare.toSet_subset_iff_isPrefix` and `laminar`:
  laminarity and prefix-order characterization of canonical squares.
- `Papers.arxiv_2211_07039.CanonicalSquare.exists_adjacent_lca`: adjacent-LCA theorem for
  `Z`-sorted lists.
- `Papers.arxiv_2211_07039.CanonicalSquare.root_center_mem_tr_halfOpen`: formalization note
  witness for Appendix B (`main.tex:740`).
-/

public section

namespace Papers.arxiv_2211_07039

/-- A canonical square in the infinite quadtree rooted at `[0, 1)²`: cell `[ix/2^l, (ix+1)/2^l) ×
[iy/2^l, (iy+1)/2^l)` in grid `G_{1/2^l}` (`main.tex:368-377`, `main.tex:710-715`). -/
@[ext]
structure CanonicalSquare where
  /-- Subdivision depth `l` (side length `2⁻ˡ`). -/
  level : ℕ
  /-- Horizontal cell index `0 ≤ ix < 2^level`. -/
  ix : ℕ
  /-- Vertical cell index `0 ≤ iy < 2^level`. -/
  iy : ℕ
  /-- Upper bound `ix < 2^level` keeping the cell inside `[0, 1)²`. -/
  hx : ix < 2 ^ level
  /-- Upper bound `iy < 2^level` keeping the cell inside `[0, 1)²`. -/
  hy : iy < 2 ^ level

instance instDecidableEqCanonicalSquare : DecidableEq CanonicalSquare := fun a b ↦
  if h : a.level = b.level ∧ a.ix = b.ix ∧ a.iy = b.iy then
    isTrue (CanonicalSquare.ext h.1 h.2.1 h.2.2)
  else
    isFalse fun hab ↦ h (by subst hab; exact ⟨rfl, rfl, rfl⟩)

namespace CanonicalSquare

/-- The root canonical square `[0, 1) × [0, 1)` at level `0`. -/
def root : CanonicalSquare :=
  ⟨0, 0, 0, by omega, by omega⟩

/-- Side length `1 / 2^level` of a canonical square. -/
noncomputable def side (c : CanonicalSquare) : ℝ :=
  (1 : ℝ) / (2 : ℝ) ^ c.level

lemma side_eq (c : CanonicalSquare) : c.side = (1 : ℝ) / (2 : ℝ) ^ c.level := by
  rfl

lemma side_pos (c : CanonicalSquare) : 0 < c.side := by
  unfold side
  positivity

lemma side_le_one (c : CanonicalSquare) : c.side ≤ 1 := by
  unfold side
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ c.level := one_le_pow₀ (by norm_num)
  exact div_le_one_of_le₀ h1 (by positivity)

lemma side_le_iff {c₁ c₂ : CanonicalSquare} : c₁.side ≤ c₂.side ↔ c₂.level ≤ c₁.level := by
  unfold side
  have h1 : (0 : ℝ) < (2 : ℝ) ^ c₁.level := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ c₂.level := by positivity
  rw [div_le_div_iff₀ h1 h2, one_mul, one_mul]
  exact pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)

/-- Half-open point set `[ix/2^l, (ix+1)/2^l) × [iy/2^l, (iy+1)/2^l)` (`main.tex:710-715`). -/
def toSet (c : CanonicalSquare) : Set Point :=
  {p : Point |
    (c.ix : ℝ) * c.side ≤ p 0 ∧ p 0 < ((c.ix + 1 : ℕ) : ℝ) * c.side ∧
    (c.iy : ℝ) * c.side ≤ p 1 ∧ p 1 < ((c.iy + 1 : ℕ) : ℝ) * c.side}

lemma mem_toSet_iff (c : CanonicalSquare) (p : Point) :
    p ∈ c.toSet ↔
      (c.ix : ℝ) * c.side ≤ p 0 ∧ p 0 < ((c.ix + 1 : ℕ) : ℝ) * c.side ∧
      (c.iy : ℝ) * c.side ≤ p 1 ∧ p 1 < ((c.iy + 1 : ℕ) : ℝ) * c.side := by
  rfl

/-- Open interior `(ix/2^l, (ix+1)/2^l) × (iy/2^l, (iy+1)/2^l)` of a canonical square. -/
def openSet (c : CanonicalSquare) : Set Point :=
  {p : Point |
    (c.ix : ℝ) * c.side < p 0 ∧ p 0 < ((c.ix + 1 : ℕ) : ℝ) * c.side ∧
    (c.iy : ℝ) * c.side < p 1 ∧ p 1 < ((c.iy + 1 : ℕ) : ℝ) * c.side}

lemma mem_openSet_iff (c : CanonicalSquare) (p : Point) :
    p ∈ c.openSet ↔
      (c.ix : ℝ) * c.side < p 0 ∧ p 0 < ((c.ix + 1 : ℕ) : ℝ) * c.side ∧
      (c.iy : ℝ) * c.side < p 1 ∧ p 1 < ((c.iy + 1 : ℕ) : ℝ) * c.side := by
  rfl

/-- Center point `((ix + 1/2) / 2^l, (iy + 1/2) / 2^l)` of a canonical square. -/
noncomputable def center (c : CanonicalSquare) : Point :=
  mkPoint (((c.ix : ℝ) + 1 / 2) * c.side) (((c.iy : ℝ) + 1 / 2) * c.side)

lemma center_mem_openSet (c : CanonicalSquare) : c.center ∈ c.openSet := by
  rw [mem_openSet_iff]
  have hs := c.side_pos
  simp only [center, mkPoint_zero, mkPoint_one, Nat.cast_add, Nat.cast_one]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma center_mem_toSet (c : CanonicalSquare) : c.center ∈ c.toSet := by
  have h := c.center_mem_openSet
  rw [mem_openSet_iff] at h
  rw [mem_toSet_iff]
  exact ⟨h.1.le, h.2.1, h.2.2.1.le, h.2.2.2⟩

lemma toSet_subset_unitSquare (c : CanonicalSquare) :
    c.toSet ⊆ {p : Point | 0 ≤ p 0 ∧ p 0 < 1 ∧ 0 ≤ p 1 ∧ p 1 < 1} := by
  intro p hp
  rw [mem_toSet_iff] at hp
  have hs := c.side_pos
  have hix : ((c.ix + 1 : ℕ) : ℝ) * c.side ≤ 1 := by
    unfold side
    rw [mul_one_div, div_le_one (by positivity)]
    exact_mod_cast (Nat.succ_le_of_lt c.hx)
  have hiy : ((c.iy + 1 : ℕ) : ℝ) * c.side ≤ 1 := by
    unfold side
    rw [mul_one_div, div_le_one (by positivity)]
    exact_mod_cast (Nat.succ_le_of_lt c.hy)
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) c.ix], by linarith,
    by nlinarith [Nat.cast_nonneg (α := ℝ) c.iy], by linarith⟩

/-- A canonical square of side `r` is contained in the closed ball of radius `r` around its center.
-/
lemma toSet_subset_closedBall (c : CanonicalSquare) :
    c.toSet ⊆ Metric.closedBall c.center c.side := by
  intro p hp
  rw [Metric.mem_closedBall]
  rw [mem_toSet_iff] at hp
  have hs := c.side_pos
  apply dist_le_of_sq_le hs.le
  simp only [center, mkPoint_zero, mkPoint_one, Nat.cast_add, Nat.cast_one] at hp ⊢
  have hx0 : |p 0 - ((c.ix : ℝ) + 1 / 2) * c.side| ≤ c.side / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hy0 : |p 1 - ((c.iy : ℝ) + 1 / 2) * c.side| ≤ c.side / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hxsq : (p 0 - ((c.ix : ℝ) + 1 / 2) * c.side) ^ 2 ≤ (c.side / 2) ^ 2 := by
    nlinarith [sq_abs (p 0 - ((c.ix : ℝ) + 1 / 2) * c.side),
      abs_nonneg (p 0 - ((c.ix : ℝ) + 1 / 2) * c.side)]
  have hysq : (p 1 - ((c.iy : ℝ) + 1 / 2) * c.side) ^ 2 ≤ (c.side / 2) ^ 2 := by
    nlinarith [sq_abs (p 1 - ((c.iy : ℝ) + 1 / 2) * c.side),
      abs_nonneg (p 1 - ((c.iy : ℝ) + 1 / 2) * c.side)]
  nlinarith

/-- Any `lam`-low-density set `S` has at most `lam` segments of length `≥ c.side` intersecting
canonical square `c`. -/
theorem card_segmentsIntersecting_le {S : Finset Segment} {lam : ℕ}
    (hS : IsLowDensity S lam) (c : CanonicalSquare) :
    (segmentsIntersectingSet S c.side c.toSet).card ≤ lam := by
  let B : Ball := ⟨c.center, ⟨c.side, c.side_pos.le⟩⟩
  have hsub : segmentsIntersectingSet S c.side c.toSet ⊆ intersectingSegments S B := by
    intro s hs
    rw [mem_segmentsIntersectingSet] at hs
    rw [mem_intersectingSegments, Segment.densityIntersects_iff]
    refine ⟨hs.1, hs.2.1, ?_⟩
    rcases hs.2.2 with ⟨p, hps, hpc⟩
    exact ⟨p, hps, by rw [Ball.toSet_eq_closedBall]; exact c.toSet_subset_closedBall hpc⟩
  exact (Finset.card_le_card hsub).trans (hS.card_le B)

/-- Quadrant child `q ∈ {0=BL, 1=BR, 2=TL, 3=TR}` of a canonical square (`main.tex:729`). -/
def child (c : CanonicalSquare) (q : Fin 4) : CanonicalSquare where
  level := c.level + 1
  ix := 2 * c.ix + q.val % 2
  iy := 2 * c.iy + q.val / 2
  hx := by
    have hcx := c.hx
    have hq := q.isLt
    have h2 : 2 ^ (c.level + 1) = 2 * 2 ^ c.level := by rw [pow_succ']
    omega
  hy := by
    have hcy := c.hy
    have hq := q.isLt
    have h2 : 2 ^ (c.level + 1) = 2 * 2 ^ c.level := by rw [pow_succ']
    omega

private def toPathAux : (lvl ix iy : ℕ) → ix < 2 ^ lvl → iy < 2 ^ lvl → List (Fin 4)
  | 0, _, _, _, _ => []
  | k + 1, ix, iy, hx, hy =>
    have hx' : ix / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    have hy' : iy / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    toPathAux k (ix / 2) (iy / 2) hx' hy' ++ [⟨2 * (iy % 2) + ix % 2, by omega⟩]

/-- Unique root-to-node quadrant path in `List (Fin 4)` (`0=BL, 1=BR, 2=TL, 3=TR`). -/
def toPath (c : CanonicalSquare) : List (Fin 4) :=
  toPathAux c.level c.ix c.iy c.hx c.hy

/-- Construct a canonical square from its root-to-node quadrant path. -/
def ofPath (p : List (Fin 4)) : CanonicalSquare :=
  p.foldl child root

@[simp]
lemma toPath_root : root.toPath = [] := by
  rfl

@[simp]
lemma ofPath_nil : ofPath [] = root := by
  rfl

lemma ofPath_concat (p : List (Fin 4)) (q : Fin 4) :
    ofPath (p ++ [q]) = (ofPath p).child q := by
  simp [ofPath]

private lemma toPathAux_length : ∀ (lvl ix iy : ℕ) (hx : ix < 2 ^ lvl) (hy : iy < 2 ^ lvl),
    (toPathAux lvl ix iy hx hy).length = lvl
  | 0, _, _, _, _ => rfl
  | k + 1, ix, iy, hx, hy => by
    simp [toPathAux, toPathAux_length k (ix / 2) (iy / 2)]

lemma toPath_length (c : CanonicalSquare) : c.toPath.length = c.level :=
  toPathAux_length c.level c.ix c.iy c.hx c.hy

lemma toPath_child (c : CanonicalSquare) (q : Fin 4) :
    (c.child q).toPath = c.toPath ++ [q] := by
  change toPathAux (c.level + 1) (2 * c.ix + q.val % 2) (2 * c.iy + q.val / 2) _ _ =
    toPathAux c.level c.ix c.iy c.hx c.hy ++ [q]
  simp only [toPathAux]
  have h1 : (2 * c.ix + q.val % 2) / 2 = c.ix := by omega
  have h2 : (2 * c.iy + q.val / 2) / 2 = c.iy := by omega
  have hq : (⟨2 * ((2 * c.iy + q.val / 2) % 2) + (2 * c.ix + q.val % 2) % 2, by omega⟩ : Fin 4) =
      q := by
    apply Fin.ext
    have := q.isLt
    dsimp only
    omega
  simp only [h1, h2, hq]

lemma ofPath_toPath (c : CanonicalSquare) : ofPath c.toPath = c := by
  rcases c with ⟨lvl, ix, iy, hx, hy⟩
  induction lvl generalizing ix iy with
  | zero =>
    have hix : ix = 0 := by simpa using hx
    have hiy : iy = 0 := by simpa using hy
    subst hix hiy
    rfl
  | succ k ih =>
    have hx' : ix / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    have hy' : iy / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    let parent : CanonicalSquare := ⟨k, ix / 2, iy / 2, hx', hy'⟩
    let q : Fin 4 := ⟨2 * (iy % 2) + ix % 2, by omega⟩
    have hpath : (⟨k + 1, ix, iy, hx, hy⟩ : CanonicalSquare).toPath = parent.toPath ++ [q] := rfl
    rw [hpath, ofPath_concat, ih (ix / 2) (iy / 2) hx' hy']
    ext
    · rfl
    · simp only [child, q]; omega
    · simp only [child, q]; omega

lemma toPath_ofPath (p : List (Fin 4)) : (ofPath p).toPath = p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton l q ih =>
    rw [ofPath_concat, toPath_child, ih]

lemma toPath_injective : Function.Injective toPath := by
  intro a b h
  have := congrArg ofPath h
  rwa [ofPath_toPath, ofPath_toPath] at this

lemma ofPath_level (p : List (Fin 4)) : (ofPath p).level = p.length := by
  rw [← toPath_length, toPath_ofPath]

private lemma toPath_prefix_div : ∀ (d : ℕ) (c₁ c₂ : CanonicalSquare),
    c₁.level = c₂.level + d →
    (c₂.toPath <+: c₁.toPath ↔ c₁.ix / 2 ^ d = c₂.ix ∧ c₁.iy / 2 ^ d = c₂.iy)
  | 0, c₁, c₂, hl => by
    have hlev : c₁.level = c₂.level := by omega
    constructor
    · intro hpre
      rcases hpre with ⟨t, ht⟩
      have htlen : t = [] := by
        have := congrArg List.length ht
        simp only [List.length_append, toPath_length] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst htlen
      rw [List.append_nil] at ht
      have heq := toPath_injective ht.symm
      subst heq
      simp
    · rintro ⟨hix, hiy⟩
      simp only [pow_zero, Nat.div_one] at hix hiy
      have heq : c₁ = c₂ := CanonicalSquare.ext hlev hix hiy
      subst heq
      exact List.prefix_refl _
  | d + 1, c₁, c₂, hl => by
    rcases c₁ with ⟨lvl₁, ix₁, iy₁, hx₁, hy₁⟩
    cases lvl₁ with
    | zero => simp only at hl; omega
    | succ k =>
      simp only at hl
      have hk : k = c₂.level + d := by omega
      have hx' : ix₁ / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
      have hy' : iy₁ / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
      let p₁ : CanonicalSquare := ⟨k, ix₁ / 2, iy₁ / 2, hx', hy'⟩
      let q : Fin 4 := ⟨2 * (iy₁ % 2) + ix₁ % 2, by omega⟩
      have hpath : (⟨k + 1, ix₁, iy₁, hx₁, hy₁⟩ : CanonicalSquare).toPath = p₁.toPath ++ [q] := rfl
      have hih := toPath_prefix_div d p₁ c₂ hk
      have hdivx : ix₁ / 2 ^ (d + 1) = (ix₁ / 2) / 2 ^ d := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      have hdivy : iy₁ / 2 ^ (d + 1) = (iy₁ / 2) / 2 ^ d := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      change c₂.toPath <+: (⟨k + 1, ix₁, iy₁, hx₁, hy₁⟩ : CanonicalSquare).toPath ↔
        ix₁ / 2 ^ (d + 1) = c₂.ix ∧ iy₁ / 2 ^ (d + 1) = c₂.iy
      rw [hdivx, hdivy, ← hih, hpath]
      constructor
      · intro hpre
        rcases hpre with ⟨t, ht⟩
        cases t using List.reverseRecOn with
        | nil =>
          have := congrArg List.length ht
          simp only [List.append_nil, List.length_append, List.length_singleton,
            toPath_length, p₁] at this
          omega
        | append_singleton u r =>
          rw [← List.append_assoc] at ht
          have hleft := List.append_inj_left' ht rfl
          exact ⟨u, hleft⟩
      · rintro ⟨t, ht⟩
        exact ⟨t ++ [q], by rw [← List.append_assoc, ht]⟩

lemma isPrefix_toPath_iff_div {c₁ c₂ : CanonicalSquare} :
    c₂.toPath <+: c₁.toPath ↔
      c₂.level ≤ c₁.level ∧
        c₁.ix / 2 ^ (c₁.level - c₂.level) = c₂.ix ∧
        c₁.iy / 2 ^ (c₁.level - c₂.level) = c₂.iy := by
  constructor
  · intro hpre
    have hle : c₂.level ≤ c₁.level := by
      have := hpre.length_le
      simpa [toPath_length] using this
    exact ⟨hle, (toPath_prefix_div (c₁.level - c₂.level) c₁ c₂ (by omega)).mp hpre⟩
  · rintro ⟨hle, hx, hy⟩
    exact (toPath_prefix_div (c₁.level - c₂.level) c₁ c₂ (by omega)).mpr ⟨hx, hy⟩

lemma toSet_subset_iff_div {c₁ c₂ : CanonicalSquare} :
    c₁.toSet ⊆ c₂.toSet ↔
      c₂.level ≤ c₁.level ∧
        c₁.ix / 2 ^ (c₁.level - c₂.level) = c₂.ix ∧
        c₁.iy / 2 ^ (c₁.level - c₂.level) = c₂.iy := by
  constructor
  · intro hsub
    have hle : c₂.level ≤ c₁.level := by
      by_contra hlt
      push Not at hlt
      let d := c₂.level - c₁.level
      have hd : 1 ≤ d := by omega
      have hpow : (2 : ℝ) ^ c₂.level = (2 : ℝ) ^ c₁.level * (2 : ℝ) ^ d := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      have h1 : (mkPoint ((c₁.ix : ℝ) * c₁.side) ((c₁.iy : ℝ) * c₁.side)) ∈ c₁.toSet := by
        rw [mem_toSet_iff]
        have hs := c₁.side_pos
        simp only [mkPoint_zero, mkPoint_one, Nat.cast_add, Nat.cast_one]
        exact ⟨le_rfl, by nlinarith, le_rfl, by nlinarith⟩
      have h2 : (mkPoint (((c₁.ix : ℝ) + 3 / 4) * c₁.side)
          (((c₁.iy : ℝ) + 3 / 4) * c₁.side)) ∈ c₁.toSet := by
        rw [mem_toSet_iff]
        have hs := c₁.side_pos
        simp only [mkPoint_zero, mkPoint_one, Nat.cast_add, Nat.cast_one]
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      have hm1 := (mem_toSet_iff c₂ _).mp (hsub h1)
      have hm2 := (mem_toSet_iff c₂ _).mp (hsub h2)
      simp only [mkPoint_zero, Nat.cast_add, Nat.cast_one] at hm1 hm2
      have hdiff : (3 / 4 : ℝ) * c₁.side < c₂.side := by linarith
      have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
      have hside_rel : c₁.side = (2 : ℝ) ^ d * c₂.side := by
        unfold side
        rw [hpow]
        have hp1 : (0 : ℝ) < (2 : ℝ) ^ c₁.level := by positivity
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        field_simp [hp1.ne', hp2.ne']
      rw [hside_rel] at hdiff
      nlinarith [c₂.side_pos]
    have hcmem := (mem_toSet_iff c₂ c₁.center).mp (hsub c₁.center_mem_toSet)
    simp only [center, mkPoint_zero, mkPoint_one, Nat.cast_add, Nat.cast_one] at hcmem
    let d := c₁.level - c₂.level
    have hpow : (2 : ℝ) ^ c₁.level = (2 : ℝ) ^ c₂.level * (2 : ℝ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hscale : c₂.side = (2 : ℝ) ^ d * c₁.side := by
      unfold side
      rw [hpow]
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ c₂.level := by positivity
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      field_simp [hp1.ne', hp2.ne']
    rw [hscale] at hcmem
    have hs := c₁.side_pos
    have hx_lo : (c₂.ix : ℝ) * (2 : ℝ) ^ d ≤ (c₁.ix : ℝ) + 1 / 2 := by nlinarith
    have hx_hi : (c₁.ix : ℝ) + 1 / 2 < ((c₂.ix : ℝ) + 1) * (2 : ℝ) ^ d := by nlinarith
    have hy_lo : (c₂.iy : ℝ) * (2 : ℝ) ^ d ≤ (c₁.iy : ℝ) + 1 / 2 := by nlinarith
    have hy_hi : (c₁.iy : ℝ) + 1 / 2 < ((c₂.iy : ℝ) + 1) * (2 : ℝ) ^ d := by nlinarith
    have hix_nat : c₂.ix * 2 ^ d ≤ c₁.ix ∧ c₁.ix < (c₂.ix + 1) * 2 ^ d := by
      constructor
      · have hlt : ((c₂.ix * 2 ^ d : ℕ) : ℝ) < ((c₁.ix + 1 : ℕ) : ℝ) := by push_cast; linarith
        have := Nat.cast_lt.mp hlt
        omega
      · have hlt : (c₁.ix : ℝ) < (((c₂.ix + 1) * 2 ^ d : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.cast_lt.mp hlt
    have hiy_nat : c₂.iy * 2 ^ d ≤ c₁.iy ∧ c₁.iy < (c₂.iy + 1) * 2 ^ d := by
      constructor
      · have hlt : ((c₂.iy * 2 ^ d : ℕ) : ℝ) < ((c₁.iy + 1 : ℕ) : ℝ) := by push_cast; linarith
        have := Nat.cast_lt.mp hlt
        omega
      · have hlt : (c₁.iy : ℝ) < (((c₂.iy + 1) * 2 ^ d : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.cast_lt.mp hlt
    refine ⟨hle, ?_, ?_⟩
    · exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using hix_nat.1)
        (by simpa [Nat.mul_comm] using hix_nat.2)
    · exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using hiy_nat.1)
        (by simpa [Nat.mul_comm] using hiy_nat.2)
  · rintro ⟨hle, hix, hiy⟩ p hp
    rw [mem_toSet_iff] at hp ⊢
    let d := c₁.level - c₂.level
    have hpow : (2 : ℝ) ^ c₁.level = (2 : ℝ) ^ c₂.level * (2 : ℝ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hscale : c₂.side = (2 : ℝ) ^ d * c₁.side := by
      unfold side
      rw [hpow]
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ c₂.level := by positivity
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      field_simp [hp1.ne', hp2.ne']
    have hpos : 0 < 2 ^ d := Nat.pos_of_ne_zero (by positivity)
    have hx_ge : c₂.ix * 2 ^ d ≤ c₁.ix := by
      rw [← hix, Nat.mul_comm]; exact Nat.mul_div_le c₁.ix (2 ^ d)
    have hx_lt : c₁.ix + 1 ≤ (c₂.ix + 1) * 2 ^ d := by
      have := Nat.lt_mul_div_succ c₁.ix hpos
      rw [hix, Nat.mul_comm] at this
      omega
    have hy_ge : c₂.iy * 2 ^ d ≤ c₁.iy := by
      rw [← hiy, Nat.mul_comm]; exact Nat.mul_div_le c₁.iy (2 ^ d)
    have hy_lt : c₁.iy + 1 ≤ (c₂.iy + 1) * 2 ^ d := by
      have := Nat.lt_mul_div_succ c₁.iy hpos
      rw [hiy, Nat.mul_comm] at this
      omega
    have hx_geR : (c₂.ix : ℝ) * (2 : ℝ) ^ d ≤ (c₁.ix : ℝ) := by exact_mod_cast hx_ge
    have hx_ltR : ((c₁.ix + 1 : ℕ) : ℝ) ≤ ((c₂.ix + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by
      exact_mod_cast hx_lt
    have hy_geR : (c₂.iy : ℝ) * (2 : ℝ) ^ d ≤ (c₁.iy : ℝ) := by exact_mod_cast hy_ge
    have hy_ltR : ((c₁.iy + 1 : ℕ) : ℝ) ≤ ((c₂.iy + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by
      exact_mod_cast hy_lt
    have hs := c₁.side_pos
    rw [hscale]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma toSet_subset_iff_isPrefix {c₁ c₂ : CanonicalSquare} :
    c₁.toSet ⊆ c₂.toSet ↔ c₂.toPath <+: c₁.toPath :=
  toSet_subset_iff_div.trans isPrefix_toPath_iff_div.symm

/-- Laminarity of canonical squares: if two canonical squares intersect and `c₂.level ≤ c₁.level`,
then `c₁.toSet ⊆ c₂.toSet`. -/
theorem laminar {c₁ c₂ : CanonicalSquare} (hne : (c₁.toSet ∩ c₂.toSet).Nonempty)
    (hle : c₂.level ≤ c₁.level) : c₁.toSet ⊆ c₂.toSet := by
  rcases hne with ⟨p, hp1, hp2⟩
  rw [mem_toSet_iff] at hp1 hp2
  rw [toSet_subset_iff_div]
  let d := c₁.level - c₂.level
  have hpow : (2 : ℝ) ^ c₁.level = (2 : ℝ) ^ c₂.level * (2 : ℝ) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hscale : c₂.side = (2 : ℝ) ^ d * c₁.side := by
    unfold side
    rw [hpow]
    have hp1' : (0 : ℝ) < (2 : ℝ) ^ c₂.level := by positivity
    have hp2' : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    field_simp [hp1'.ne', hp2'.ne']
  rw [hscale] at hp2
  simp only [Nat.cast_add, Nat.cast_one] at hp1 hp2
  have hs := c₁.side_pos
  have hx1 : ((c₂.ix * 2 ^ d : ℕ) : ℝ) < ((c₁.ix + 1 : ℕ) : ℝ) := by push_cast; nlinarith
  have hx2 : (c₁.ix : ℝ) < (((c₂.ix + 1) * 2 ^ d : ℕ) : ℝ) := by push_cast; nlinarith
  have hy1 : ((c₂.iy * 2 ^ d : ℕ) : ℝ) < ((c₁.iy + 1 : ℕ) : ℝ) := by push_cast; nlinarith
  have hy2 : (c₁.iy : ℝ) < (((c₂.iy + 1) * 2 ^ d : ℕ) : ℝ) := by push_cast; nlinarith
  have hx1' : c₂.ix * 2 ^ d ≤ c₁.ix := by have := Nat.cast_lt.mp hx1; omega
  have hx2' : c₁.ix < (c₂.ix + 1) * 2 ^ d := Nat.cast_lt.mp hx2
  have hy1' : c₂.iy * 2 ^ d ≤ c₁.iy := by have := Nat.cast_lt.mp hy1; omega
  have hy2' : c₁.iy < (c₂.iy + 1) * 2 ^ d := Nat.cast_lt.mp hy2
  refine ⟨hle, ?_, ?_⟩
  · exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using hx1')
      (by simpa [Nat.mul_comm] using hx2')
  · exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using hy1')
      (by simpa [Nat.mul_comm] using hy2')

lemma disjoint_of_same_level {c₁ c₂ : CanonicalSquare} (hl : c₁.level = c₂.level)
    (hne : c₁ ≠ c₂) : Disjoint c₁.toSet c₂.toSet := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra h
  have hne' : (c₁.toSet ∩ c₂.toSet).Nonempty := Set.nonempty_iff_ne_empty.mpr h
  have h1 := toSet_subset_iff_div.mp (laminar hne' hl.symm.le)
  have h2 : c₁ = c₂ := by
    have hd : c₁.level - c₂.level = 0 := by omega
    rw [hd, pow_zero, Nat.div_one, Nat.div_one] at h1
    exact CanonicalSquare.ext hl h1.2.1 h1.2.2
  exact hne h2

/-- Distinct canonical squares have distinct centers (`main.tex:740`). -/
theorem center_inj : Function.Injective center := by
  intro c₁ c₂ h
  have h0 : ((c₁.ix : ℝ) + 1 / 2) * c₁.side = ((c₂.ix : ℝ) + 1 / 2) * c₂.side := by
    have := congrArg (fun p : Point ↦ p 0) h
    simpa [center] using this
  have h1 : ((c₁.iy : ℝ) + 1 / 2) * c₁.side = ((c₂.iy : ℝ) + 1 / 2) * c₂.side := by
    have := congrArg (fun p : Point ↦ p 1) h
    simpa [center] using this
  have hodd_eq : ∀ (a₁ l₁ a₂ l₂ : ℕ),
      ((a₁ : ℝ) + 1 / 2) / (2 : ℝ) ^ l₁ = ((a₂ : ℝ) + 1 / 2) / (2 : ℝ) ^ l₂ →
      l₁ = l₂ ∧ a₁ = a₂ := by
    intro a₁ l₁ a₂ l₂ heq
    have hmul : (2 * a₁ + 1) * 2 ^ l₂ = (2 * a₂ + 1) * 2 ^ l₁ := by
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ l₁ := by positivity
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ l₂ := by positivity
      have hr : ((2 * a₁ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ l₂ =
          ((2 * a₂ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ l₁ := by
        have h' := (div_eq_div_iff hp1.ne' hp2.ne').mp heq
        push_cast
        linarith
      exact_mod_cast hr
    have hle_eq : l₁ = l₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd : 1 ≤ l₂ - l₁ := by omega
        have hp : 2 ^ l₂ = 2 ^ l₁ * 2 ^ (l₂ - l₁) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hp] at hmul
        have hpos1 : 0 < 2 ^ l₁ := Nat.pos_of_ne_zero (by positivity)
        have hcan : (2 * a₁ + 1) * 2 ^ (l₂ - l₁) = 2 * a₂ + 1 := by
          apply Nat.eq_of_mul_eq_mul_right hpos1
          linarith
        have heven : 2 ∣ 2 ^ (l₂ - l₁) := dvd_pow_self 2 (by omega)
        have hdiv : 2 ∣ 2 * a₂ + 1 := by rw [← hcan]; exact dvd_mul_of_dvd_right heven _
        omega
      · have hd : 1 ≤ l₁ - l₂ := by omega
        have hp : 2 ^ l₁ = 2 ^ l₂ * 2 ^ (l₁ - l₂) := by rw [← pow_add, Nat.add_sub_of_le hgt.le]
        rw [hp] at hmul
        have hpos2 : 0 < 2 ^ l₂ := Nat.pos_of_ne_zero (by positivity)
        have hcan : 2 * a₁ + 1 = (2 * a₂ + 1) * 2 ^ (l₁ - l₂) := by
          apply Nat.eq_of_mul_eq_mul_right hpos2
          linarith
        have heven : 2 ∣ 2 ^ (l₁ - l₂) := dvd_pow_self 2 (by omega)
        have hdiv : 2 ∣ 2 * a₁ + 1 := by rw [hcan]; exact dvd_mul_of_dvd_right heven _
        omega
    subst hle_eq
    have hpos1 : 0 < 2 ^ l₁ := Nat.pos_of_ne_zero (by positivity)
    have ha : 2 * a₁ + 1 = 2 * a₂ + 1 := Nat.eq_of_mul_eq_mul_right hpos1 hmul
    exact ⟨rfl, by omega⟩
  unfold side at h0 h1
  rw [mul_one_div, mul_one_div] at h0 h1
  have hx := hodd_eq c₁.ix c₁.level c₂.ix c₂.level h0
  have hy := hodd_eq c₁.iy c₁.level c₂.iy c₂.level h1
  exact CanonicalSquare.ext hx.1 hx.2 hy.2

/-- Ancestor characterization via open square interior (`main.tex:740`): `c₁.center ∈ c₂.openSet`
if and only if `c₁.toSet ⊆ c₂.toSet`. -/
theorem center_mem_openSet_iff {c₁ c₂ : CanonicalSquare} :
    c₁.center ∈ c₂.openSet ↔ c₁.toSet ⊆ c₂.toSet := by
  constructor
  · intro hc
    have hne : (c₁.toSet ∩ c₂.toSet).Nonempty := by
      refine ⟨c₁.center, c₁.center_mem_toSet, ?_⟩
      rw [mem_openSet_iff] at hc
      rw [mem_toSet_iff]
      exact ⟨hc.1.le, hc.2.1, hc.2.2.1.le, hc.2.2.2⟩
    by_cases hle : c₂.level ≤ c₁.level
    · exact laminar hne hle
    · push Not at hle
      exfalso
      let d := c₂.level - c₁.level
      have hd : 1 ≤ d := by omega
      rw [mem_openSet_iff] at hc
      simp only [center, mkPoint_zero, Nat.cast_add, Nat.cast_one] at hc
      have hpow : (2 : ℝ) ^ c₂.level = (2 : ℝ) ^ c₁.level * (2 : ℝ) ^ d := by
        rw [← pow_add, Nat.add_sub_of_le hle.le]
      have hscale : c₁.side = (2 : ℝ) ^ d * c₂.side := by
        unfold side
        rw [hpow]
        have hp1 : (0 : ℝ) < (2 : ℝ) ^ c₁.level := by positivity
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        field_simp [hp1.ne', hp2.ne']
      rw [hscale] at hc
      have hs := c₂.side_pos
      have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hint : ((c₁.ix : ℝ) + 1 / 2) * (2 : ℝ) ^ d =
          (((2 * c₁.ix + 1) * 2 ^ (d - 1) : ℕ) : ℝ) := by
        rw [h2d]; push_cast; ring
      have hlt1 : (c₂.ix : ℝ) < (((2 * c₁.ix + 1) * 2 ^ (d - 1) : ℕ) : ℝ) := by
        rw [← hint]; nlinarith
      have hlt2 : (((2 * c₁.ix + 1) * 2 ^ (d - 1) : ℕ) : ℝ) < ((c₂.ix + 1 : ℕ) : ℝ) := by
        rw [← hint]; push_cast; nlinarith
      have hn1 := Nat.cast_lt.mp hlt1
      have hn2 := Nat.cast_lt.mp hlt2
      omega
  · intro hsub
    have hmem := (mem_toSet_iff c₂ c₁.center).mp (hsub c₁.center_mem_toSet)
    have hdiv := toSet_subset_iff_div.mp hsub
    rw [mem_openSet_iff]
    refine ⟨?_, hmem.2.1, ?_, hmem.2.2.2⟩
    · refine lt_of_le_of_ne hmem.1 ?_
      intro heq
      simp only [center, mkPoint_zero] at heq
      let d := c₁.level - c₂.level
      have hpow : (2 : ℝ) ^ c₁.level = (2 : ℝ) ^ c₂.level * (2 : ℝ) ^ d := by
        rw [← pow_add, Nat.add_sub_of_le hdiv.1]
      have hscale : c₂.side = (2 : ℝ) ^ d * c₁.side := by
        unfold side; rw [hpow]
        have hp1 : (0 : ℝ) < (2 : ℝ) ^ c₂.level := by positivity
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        field_simp [hp1.ne', hp2.ne']
      rw [hscale] at heq
      have hs := c₁.side_pos
      have h2 : (2 * (c₂.ix : ℝ) * (2 : ℝ) ^ d) = (2 * (c₁.ix : ℝ) + 1) := by nlinarith
      have hnat : 2 * (c₂.ix * 2 ^ d) = 2 * c₁.ix + 1 := by
        have : ((2 * (c₂.ix * 2 ^ d) : ℕ) : ℝ) = ((2 * c₁.ix + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      omega
    · refine lt_of_le_of_ne hmem.2.2.1 ?_
      intro heq
      simp only [center, mkPoint_one] at heq
      let d := c₁.level - c₂.level
      have hpow : (2 : ℝ) ^ c₁.level = (2 : ℝ) ^ c₂.level * (2 : ℝ) ^ d := by
        rw [← pow_add, Nat.add_sub_of_le hdiv.1]
      have hscale : c₂.side = (2 : ℝ) ^ d * c₁.side := by
        unfold side; rw [hpow]
        have hp1 : (0 : ℝ) < (2 : ℝ) ^ c₂.level := by positivity
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        field_simp [hp1.ne', hp2.ne']
      rw [hscale] at heq
      have hs := c₁.side_pos
      have h2 : (2 * (c₂.iy : ℝ) * (2 : ℝ) ^ d) = (2 * (c₁.iy : ℝ) + 1) := by nlinarith
      have hnat : 2 * (c₂.iy * 2 ^ d) = 2 * c₁.iy + 1 := by
        have : ((2 * (c₂.iy * 2 ^ d) : ℕ) : ℝ) = ((2 * c₁.iy + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      omega

/-- Formalization note witness (`main.tex:740`): for half-open canonical squares, `root.center`
lies in `(root.child 3).toSet` (on its bottom-left corner `(1/2, 1/2)`), even though
`root.toSet ⊈ (root.child 3).toSet`. -/
theorem root_center_mem_tr_halfOpen :
    root.center ∈ (root.child 3).toSet ∧ ¬ (root.toSet ⊆ (root.child 3).toSet) := by
  constructor
  · rw [mem_toSet_iff]
    simp only [root, child, center, side, mkPoint_zero, mkPoint_one]
    norm_num
  · intro hsub
    have hdiv := (toSet_subset_iff_div.mp hsub).1
    simp [root, child] at hdiv

/-- Strict lexicographic DFS-preorder (`Z`-order) comparison on quadrant paths `List (Fin 4)`
(`main.tex:729`: parent precedes child, and children are ordered BL < BR < TL < TR). -/
def pathLT : List (Fin 4) → List (Fin 4) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.val < b.val then true
    else if a.val = b.val then pathLT as bs
    else false

lemma pathLT_irrefl (p : List (Fin 4)) : pathLT p p = false := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [pathLT, ih]

lemma pathLT_trans {p q r : List (Fin 4)} (hpq : pathLT p q = true) (hqr : pathLT q r = true) :
    pathLT p r = true := by
  induction p generalizing q r with
  | nil =>
    cases q with
    | nil => simp [pathLT] at hpq
    | cons _ _ =>
      cases r with
      | nil => simp [pathLT] at hqr
      | cons _ _ => rfl
  | cons a as ih =>
    cases q with
    | nil => simp [pathLT] at hpq
    | cons b bs =>
      cases r with
      | nil => simp [pathLT] at hqr
      | cons c cs =>
        simp only [pathLT] at hpq hqr ⊢
        split_ifs at hpq hqr ⊢ <;> try omega
        exact ih hpq hqr

lemma pathLT_trichotomy (p q : List (Fin 4)) :
    pathLT p q = true ∨ p = q ∨ pathLT q p = true := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons a as ih =>
    cases q with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b bs =>
      by_cases hlt : a.val < b.val
      · left; simp [pathLT, hlt]
      · by_cases heq : a.val = b.val
        · have hab : a = b := Fin.ext heq
          subst hab
          rcases ih bs with h1 | rfl | h2
          · left; simp [pathLT, h1]
          · right; left; rfl
          · right; right; simp [pathLT, h2]
        · right; right
          have hgt : b.val < a.val := by omega
          simp [pathLT, hgt]

/-- `Z`-order (`LinearOrder`) on `CanonicalSquare` induced by DFS preorder (`main.tex:729`). -/
instance instLinearOrderCanonicalSquare : LinearOrder CanonicalSquare where
  le a b := a = b ∨ pathLT a.toPath b.toPath = true
  lt a b := pathLT a.toPath b.toPath = true
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (pathLT_trans h1 h2)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · rw [pathLT_irrefl] at h; exact Bool.false_ne_true h
      · have := pathLT_trans h hba
        rw [pathLT_irrefl] at this; exact Bool.false_ne_true this
    · rintro ⟨rfl | h, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact h
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exfalso
        have := pathLT_trans h1 h2
        rw [pathLT_irrefl] at this
        exact Bool.false_ne_true this
  le_total a b := by
    rcases pathLT_trichotomy a.toPath b.toPath with h1 | heq | h2
    · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl (toPath_injective heq))
    · exact Or.inr (Or.inr h2)
  toDecidableLE a b :=
    if h : a = b ∨ pathLT a.toPath b.toPath = true then isTrue h else isFalse h
  toDecidableEq := instDecidableEqCanonicalSquare
  toDecidableLT a b :=
    if h : pathLT a.toPath b.toPath = true then isTrue h else isFalse h

lemma lt_iff_pathLT {a b : CanonicalSquare} : a < b ↔ pathLT a.toPath b.toPath = true := by
  rfl

lemma le_iff_eq_or_pathLT {a b : CanonicalSquare} :
    a ≤ b ↔ a = b ∨ pathLT a.toPath b.toPath = true := by
  rfl

lemma pathLT_nil_cons (b : Fin 4) (bs : List (Fin 4)) :
    pathLT [] (b :: bs) = true := by
  rfl

lemma pathLT_cons_nil (a : Fin 4) (as : List (Fin 4)) :
    pathLT (a :: as) [] = false := by
  rfl

lemma pathLT_cons_cons (a b : Fin 4) (as bs : List (Fin 4)) :
    pathLT (a :: as) (b :: bs) =
      if a.val < b.val then true else if a.val = b.val then pathLT as bs else false := by
  rfl

lemma pathLT_of_strict_prefix {p q : List (Fin 4)} (hpre : p <+: q) (hne : p ≠ q) :
    pathLT p q = true := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact (hne rfl).elim
    | cons _ _ => rfl
  | cons a as ih =>
    cases q with
    | nil => simp at hpre
    | cons b bs =>
      have hab : a = b := by
        rcases hpre with ⟨t, ht⟩
        injection ht
      subst hab
      have hpre' : as <+: bs := by
        rcases hpre with ⟨t, ht⟩
        exact ⟨t, by injection ht⟩
      have hne' : as ≠ bs := fun h ↦ hne (by rw [h])
      simp [pathLT, ih hpre' hne']

lemma le_of_isPrefix {a b : CanonicalSquare} (hpre : a.toPath <+: b.toPath) : a ≤ b := by
  rw [le_iff_eq_or_pathLT]
  by_cases h : a = b
  · exact Or.inl h
  · exact Or.inr (pathLT_of_strict_prefix hpre (fun hp ↦ h (toPath_injective hp)))

lemma lt_of_strict_prefix {a b : CanonicalSquare} (hpre : a.toPath <+: b.toPath) (hne : a ≠ b) :
    a < b :=
  lt_of_le_of_ne (le_of_isPrefix hpre) hne

lemma root_le (c : CanonicalSquare) : root ≤ c :=
  le_of_isPrefix (by simp)

/-- Longest common prefix of two quadrant paths. -/
def lcp : List (Fin 4) → List (Fin 4) → List (Fin 4)
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => if a = b then a :: lcp as bs else []

lemma lcp_nil_left (q : List (Fin 4)) : lcp [] q = [] := by
  rfl

lemma lcp_nil_right (p : List (Fin 4)) : lcp p [] = [] := by
  cases p <;> rfl

lemma lcp_cons_cons (a b : Fin 4) (as bs : List (Fin 4)) :
    lcp (a :: as) (b :: bs) = if a = b then a :: lcp as bs else [] := by
  rfl

lemma lcp_comm (p q : List (Fin 4)) : lcp p q = lcp q p := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a as ih =>
    cases q with
    | nil => rfl
    | cons b bs =>
      by_cases h : a = b
      · subst h; simp [lcp, ih]
      · have h' : b ≠ a := Ne.symm h
        simp [lcp, h, h']

lemma lcp_self (p : List (Fin 4)) : lcp p p = p := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [lcp, ih]

lemma lcp_isPrefix_left (p q : List (Fin 4)) : lcp p q <+: p := by
  induction p generalizing q with
  | nil => exact List.nil_prefix
  | cons a as ih =>
    cases q with
    | nil => exact List.nil_prefix
    | cons b bs =>
      simp only [lcp]
      split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih bs⟩
      · exact List.nil_prefix

lemma lcp_isPrefix_right (p q : List (Fin 4)) : lcp p q <+: q := by
  rw [lcp_comm]
  exact lcp_isPrefix_left q p

lemma isPrefix_lcp_iff {r p q : List (Fin 4)} :
    r <+: lcp p q ↔ r <+: p ∧ r <+: q := by
  induction r generalizing p q with
  | nil => simp
  | cons c cs ih =>
    cases p with
    | nil => simp [lcp]
    | cons a as =>
      cases q with
      | nil => simp [lcp]
      | cons b bs =>
        by_cases hab : a = b
        · subst hab
          simp only [lcp, ↓reduceIte, List.cons_prefix_cons, ih]
          tauto
        · simp only [lcp, hab, ↓reduceIte, List.cons_prefix_cons]
          constructor
          · intro h; simp at h
          · rintro ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩; exact (hab rfl).elim

lemma lcp_of_isPrefix {p q : List (Fin 4)} (h : p <+: q) : lcp p q = p := by
  apply List.IsPrefix.eq_of_length (lcp_isPrefix_left p q)
  have h1 := (lcp_isPrefix_left p q).length_le
  have h2 := (isPrefix_lcp_iff.mpr ⟨List.prefix_refl p, h⟩).length_le
  omega

/-- Lowest common ancestor (smallest canonical square containing both `a` and `b`,
`main.tex:742-746`). -/
def lca (a b : CanonicalSquare) : CanonicalSquare :=
  ofPath (lcp a.toPath b.toPath)

lemma toPath_lca (a b : CanonicalSquare) : (lca a b).toPath = lcp a.toPath b.toPath :=
  toPath_ofPath _

lemma lca_comm (a b : CanonicalSquare) : lca a b = lca b a := by
  apply toPath_injective
  simp [toPath_lca, lcp_comm]

lemma lca_self (a : CanonicalSquare) : lca a a = a := by
  apply toPath_injective
  simp [toPath_lca, lcp_self]

lemma lca_isPrefix_left (a b : CanonicalSquare) : (lca a b).toPath <+: a.toPath := by
  rw [toPath_lca]; exact lcp_isPrefix_left _ _

lemma lca_isPrefix_right (a b : CanonicalSquare) : (lca a b).toPath <+: b.toPath := by
  rw [toPath_lca]; exact lcp_isPrefix_right _ _

lemma isPrefix_lca_iff {c a b : CanonicalSquare} :
    c.toPath <+: (lca a b).toPath ↔ c.toPath <+: a.toPath ∧ c.toPath <+: b.toPath := by
  rw [toPath_lca]
  exact isPrefix_lcp_iff

lemma lca_le_left (a b : CanonicalSquare) : lca a b ≤ a :=
  le_of_isPrefix (lca_isPrefix_left a b)

lemma lca_le_right (a b : CanonicalSquare) : lca a b ≤ b :=
  le_of_isPrefix (lca_isPrefix_right a b)

lemma lca_of_isPrefix {a b : CanonicalSquare} (h : a.toPath <+: b.toPath) : lca a b = a := by
  apply toPath_injective
  rw [toPath_lca]
  exact lcp_of_isPrefix h

lemma lca_assoc (a b c : CanonicalSquare) : lca (lca a b) c = lca a (lca b c) := by
  apply toPath_injective
  have hfwd : ((a.lca b).lca c).toPath <+: (a.lca (b.lca c)).toPath :=
    isPrefix_lca_iff.mpr
      ⟨(lca_isPrefix_left _ _).trans (lca_isPrefix_left _ _),
       isPrefix_lca_iff.mpr ⟨(lca_isPrefix_left _ _).trans (lca_isPrefix_right _ _),
         lca_isPrefix_right _ _⟩⟩
  have hrev : (a.lca (b.lca c)).toPath <+: ((a.lca b).lca c).toPath :=
    isPrefix_lca_iff.mpr
      ⟨isPrefix_lca_iff.mpr ⟨lca_isPrefix_left _ _,
         (lca_isPrefix_right _ _).trans (lca_isPrefix_left _ _)⟩,
       (lca_isPrefix_right _ _).trans (lca_isPrefix_right _ _)⟩
  exact List.IsPrefix.eq_of_length hfwd (le_antisymm hfwd.length_le hrev.length_le)

lemma pathLT_append_iff (pre p q : List (Fin 4)) :
    pathLT (pre ++ p) (pre ++ q) = pathLT p q := by
  induction pre with
  | nil => rfl
  | cons a as ih => simp [pathLT, ih]

private lemma isPrefix_of_pathLT_between : ∀ (up ap bp cp : List (Fin 4)),
    pathLT ap bp = true → pathLT bp cp = true → up <+: ap → up <+: cp → up <+: bp
  | [], _, _, _, _, _, _, _ => List.nil_prefix
  | x :: xs, [], _, _, _, _, hua, _ => by simp at hua
  | x :: xs, _, _, [], _, _, _, huc => by simp at huc
  | x :: xs, a0 :: as, [], c0 :: cs, hab', _, _, _ => by simp [pathLT] at hab'
  | x :: xs, a0 :: as, b0 :: bs, c0 :: cs, hab', hbc', hua, huc => by
    have hxa : x = a0 := by rcases hua with ⟨t, ht⟩; injection ht
    have hxc : x = c0 := by rcases huc with ⟨t, ht⟩; injection ht
    subst hxa hxc
    simp only [pathLT] at hab' hbc'
    have hxb : x = b0 := by
      apply Fin.ext
      split_ifs at hab' hbc' <;> omega
    subst hxb
    simp only [lt_self_iff_false, ↓reduceIte] at hab' hbc'
    have hua' : xs <+: as := by rcases hua with ⟨t, ht⟩; exact ⟨t, by injection ht⟩
    have huc' : xs <+: cs := by rcases huc with ⟨t, ht⟩; exact ⟨t, by injection ht⟩
    exact List.cons_prefix_cons.mpr
      ⟨rfl, isPrefix_of_pathLT_between xs as bs cs hab' hbc' hua' huc'⟩

/-- Subtree contiguity in `Z`-order: if `a ≤ b ≤ c` and both `a` and `c` lie in subtree `u`,
then `b` also lies in subtree `u`. -/
lemma isPrefix_of_le_of_le {u a b c : CanonicalSquare}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hua : u.toPath <+: a.toPath) (huc : u.toPath <+: c.toPath) :
    u.toPath <+: b.toPath := by
  rcases hab with rfl | hab'
  · exact hua
  · rcases hbc with rfl | hbc'
    · exact huc
    · exact isPrefix_of_pathLT_between u.toPath a.toPath b.toPath c.toPath hab' hbc' hua huc

/-- In `Z`-order, if `a ≤ b ≤ c`, then `lca a c` equals either `lca a b` or `lca b c`. -/
lemma lca_eq_lca_of_le_of_le {a b c : CanonicalSquare} (hab : a ≤ b) (hbc : b ≤ c) :
    lca a c = lca a b ∨ lca a c = lca b c := by
  have hpre_b : (lca a c).toPath <+: b.toPath :=
    isPrefix_of_le_of_le hab hbc (lca_isPrefix_left a c) (lca_isPrefix_right a c)
  have h1 : (lca a c).toPath <+: (lca a b).toPath :=
    isPrefix_lca_iff.mpr ⟨lca_isPrefix_left a c, hpre_b⟩
  have h2 : (lca a c).toPath <+: (lca b c).toPath :=
    isPrefix_lca_iff.mpr ⟨hpre_b, lca_isPrefix_right a c⟩
  by_cases heq1 : (lca a c).toPath = (lca a b).toPath
  · exact Or.inl (toPath_injective heq1)
  · by_cases heq2 : (lca a c).toPath = (lca b c).toPath
    · exact Or.inr (toPath_injective heq2)
    · exfalso
      rcases h1 with ⟨t1, ht1⟩
      rcases h2 with ⟨t2, ht2⟩
      cases t1 with
      | nil => exact heq1 (by simpa using ht1)
      | cons q1 r1 =>
        cases t2 with
        | nil => exact heq2 (by simpa using ht2)
        | cons q2 r2 =>
          have hq1_b : (lca a c).toPath ++ [q1] <+: b.toPath := by
            have h := lca_isPrefix_right a b
            rw [← ht1] at h
            rcases h with ⟨u, hu⟩
            exact ⟨r1 ++ u, by simpa [List.append_assoc] using hu⟩
          have hq2_b : (lca a c).toPath ++ [q2] <+: b.toPath := by
            have h := lca_isPrefix_left b c
            rw [← ht2] at h
            rcases h with ⟨u, hu⟩
            exact ⟨r2 ++ u, by simpa [List.append_assoc] using hu⟩
          have hqeq : q1 = q2 := by
            rcases hq1_b with ⟨u1, hu1⟩
            rcases hq2_b with ⟨u2, hu2⟩
            rw [List.append_assoc] at hu1 hu2
            have hc := List.append_cancel_left (hu1.trans hu2.symm)
            simp only [List.cons_append, List.nil_append] at hc
            injection hc
          subst hqeq
          have hq_a : (lca a c).toPath ++ [q1] <+: a.toPath := by
            have h := lca_isPrefix_left a b
            rw [← ht1] at h
            rcases h with ⟨u, hu⟩
            exact ⟨r1 ++ u, by simpa [List.append_assoc] using hu⟩
          have hq_c : (lca a c).toPath ++ [q1] <+: c.toPath := by
            have h := lca_isPrefix_right b c
            rw [← ht2] at h
            rcases h with ⟨u, hu⟩
            exact ⟨r2 ++ u, by simpa [List.append_assoc] using hu⟩
          have hpre_lca : (lca a c).toPath ++ [q1] <+: (lca a c).toPath := by
            conv_rhs => rw [toPath_lca]
            exact isPrefix_lcp_iff.mpr ⟨hq_a, hq_c⟩
          have hlen := hpre_lca.length_le
          simp at hlen

/-- Adjacent-LCA theorem: in any `Z`-sorted list `L`, the LCA of any two elements `L[i]` and `L[j]`
(`i < j`) equals the LCA of some adjacent pair `L[k]` and `L[k + 1]` (`i ≤ k < j`). -/
theorem exists_adjacent_lca {L : List CanonicalSquare} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    ∃ (k : ℕ) (hk1 : k < L.length) (hk2 : k + 1 < L.length),
      i ≤ k ∧ k + 1 ≤ j ∧ lca (L[i]'(by omega)) (L[j]'hj) = lca (L[k]'hk1) (L[k + 1]'hk2) := by
  have hd : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  rcases hd with ⟨d, rfl⟩
  induction d generalizing i with
  | zero => exact ⟨i, by omega, hj, le_rfl, le_rfl, rfl⟩
  | succ d ih =>
    have h1 : L[i]'(by omega) ≤ L[i + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hsort i (i + 1) (by omega) (by omega) (by omega)
    have h2 : L[i + 1]'(by omega) ≤ L[i + (d + 1) + 1]'hj :=
      List.pairwise_iff_getElem.mp hsort (i + 1) (i + (d + 1) + 1) (by omega) hj (by omega)
    rcases lca_eq_lca_of_le_of_le h1 h2 with hleft | hright
    · exact ⟨i, by omega, by omega, le_rfl, by omega, hleft⟩
    · have hj' : i + 1 + d + 1 < L.length := by omega
      rcases ih (i := i + 1) (by omega) hj' with ⟨k, hk1, hk2, hki, hkj, heq⟩
      have hidx : (L[i + (d + 1) + 1]'hj) = (L[i + 1 + d + 1]'hj') := by
        congr 1; omega
      rw [← hidx] at heq
      exact ⟨k, hk1, hk2, by omega, by omega, hright.trans heq⟩

lemma toPath_getElem_eq {c : CanonicalSquare} {d : ℕ} (hd : d < c.level) :
    (c.toPath[d]'(by rw [toPath_length]; exact hd)).val =
      2 * ((c.iy / 2 ^ (c.level - 1 - d)) % 2) + (c.ix / 2 ^ (c.level - 1 - d)) % 2 := by
  rcases c with ⟨lvl, ix, iy, hx, hy⟩
  induction lvl generalizing ix iy d with
  | zero => simp only at hd; omega
  | succ k ih =>
    have hx' : ix / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    have hy' : iy / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    let par : CanonicalSquare := ⟨k, ix / 2, iy / 2, hx', hy'⟩
    let q : Fin 4 := ⟨2 * (iy % 2) + ix % 2, by omega⟩
    have hpath : (⟨k + 1, ix, iy, hx, hy⟩ : CanonicalSquare).toPath = par.toPath ++ [q] := rfl
    by_cases hdk : d < k
    · have hlen : d < par.toPath.length := by rw [toPath_length]; exact hdk
      simp only [hpath, List.getElem_append_left hlen]
      rw [ih (ix / 2) (iy / 2) hx' hy' hdk]
      have hs : k + 1 - 1 - d = (k - 1 - d) + 1 := by omega
      rw [hs, pow_succ', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    · simp only at hd
      have hdeq : d = k := by omega
      subst hdeq
      have hlen : par.toPath.length = d := toPath_length par
      have hget : (par.toPath ++ [q])[d]'(by rw [List.length_append, hlen]; simp) = q := by
        rw [List.getElem_append_right (le_of_eq hlen)]
        simp [hlen]
      simp only [hpath, hget, q]
      simp

end CanonicalSquare

end Papers.arxiv_2211_07039
