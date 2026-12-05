module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.GenSeriesCore
public import Papers.arxiv_2212_02700.ParallelChains1to3

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Series and Closed Rational Forms for Parallel Chain Families $C_1, C_2, C_3$

This module defines the graded grid families `fam1GridSet`, `fam2GridSet`, `fam3GridSet`, their
rectangular chain grids `fam1GridOf`, `fam2GridOf`, `fam3GridOf`, and their formal generating
series `fam1Series`, `fam2Series`, `fam3Series`, and proves that their images in the fraction
field `K6` equal the closed-form rational generating functions `fam1Rat X6`, `fam2Rat X6`, and
`fam3Rat X6` of Section 4 of `arXiv:2212.02700`.

## Main declarations

- `Papers.arxiv_2212_02700.fam1GridSet`, `Papers.arxiv_2212_02700.fam1GridOf`,
  `Papers.arxiv_2212_02700.fam1Series`, `Papers.arxiv_2212_02700.coeff_fam1Series`,
  `Papers.arxiv_2212_02700.toK6_fam1Series`.
- `Papers.arxiv_2212_02700.fam2GridSet`, `Papers.arxiv_2212_02700.fam2GridOf`,
  `Papers.arxiv_2212_02700.fam2Series`, `Papers.arxiv_2212_02700.coeff_fam2Series`,
  `Papers.arxiv_2212_02700.toK6_fam2Series`.
- `Papers.arxiv_2212_02700.fam3GridSet`, `Papers.arxiv_2212_02700.fam3GridOf`,
  `Papers.arxiv_2212_02700.fam3Series`, `Papers.arxiv_2212_02700.coeff_fam3Series`,
  `Papers.arxiv_2212_02700.toK6_fam3Series`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Sections 2–4,
Tables 1–3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

/-! ### Private linear-segment specification and piecewise telescoping machinery -/

private def gapOf5 (n a0 a1 a2 a3 a4 : ℕ) : Fin 6 → ℕ :=
  ![n - a4, a4 - a3, a3 - a2, a2 - a1, a1 - a0, a0]

private lemma gapTuple_eq_gapOf5 {n : ℕ} (a : YoungLattice 5 n) :
    a.gapTuple = gapOf5 n (a.val 0) (a.val 1) (a.val 2) (a.val 3) (a.val 4) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := YoungLattice.gapTuple_five_eq a
  ext c
  fin_cases c <;> simp [gapOf5, h0, h1, h2, h3, h4, h5]

private lemma funext_fin6 {f g : Fin 6 → ℕ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : f = g := by
  ext c
  fin_cases c
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma vec5_0 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 0 = a := rfl
private lemma vec5_1 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 1 = b := rfl
private lemma vec5_2 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 2 = c := rfl
private lemma vec5_3 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl
private lemma vec5_4 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 4 = e := rfl

private lemma vec6_0 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Fin 6 → ℕ) 0 = a := rfl
private lemma vec6_1 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Fin 6 → ℕ) 1 = b := rfl
private lemma vec6_2 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Fin 6 → ℕ) 2 = c := rfl
private lemma vec6_3 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Fin 6 → ℕ) 3 = d := rfl
private lemma vec6_4 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Fin 6 → ℕ) 4 = e := rfl
private lemma vec6_5 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Fin 6 → ℕ) 5 = f := rfl

/-- Specification of a single affine linear gap segment over five nonnegative cone parameters. -/
private structure LinSegSpec where
  cLen : ℕ
  wLen : Fin 5 → ℕ
  δm : Fin 6 → ℕ
  δp : Fin 6 → ℕ
  b₀ : Fin 6 → ℕ
  b₁ : Fin 6 → ℕ
  v₀ : Fin 5 → Fin 6 → ℕ
  v₁ : Fin 5 → Fin 6 → ℕ

private def LinSegSpec.len (S : LinSegSpec) (t : Fin 5 → ℕ) : ℕ :=
  S.cLen + ∑ j : Fin 5, t j * S.wLen j

private def LinSegSpec.gap (S : LinSegSpec) (t : Fin 5 → ℕ) (r : ℕ) : Fin 6 → ℕ :=
  fun c ↦ coneGap S.b₀ S.v₀ t c + r * S.δp c - r * S.δm c

private noncomputable def LinSegSpec.openRat (S : LinSegSpec) : K6 :=
  openSegRat X6 S.δm S.δp S.b₀ S.b₁ S.v₀ S.v₁

private noncomputable def LinSegSpec.closedRat (S : LinSegSpec) : K6 :=
  closedSegRat X6 S.δm S.δp S.b₀ S.b₁ S.v₀ S.v₁

private def LinSegSpec.valid (S : LinSegSpec) (c₀ : ℕ) (w : Fin 5 → ℕ) : Prop :=
  (∑ c : Fin 6, S.δm c = ∑ c : Fin 6, S.δp c) ∧
  (S.δm ≠ S.δp) ∧
  (∀ c : Fin 6, S.δm c = 0 ∨ S.δp c = 0) ∧
  (∑ c : Fin 6, S.b₀ c = c₀) ∧
  (∀ j : Fin 5, ∑ c : Fin 6, S.v₀ j c = w j) ∧
  (∑ c : Fin 6, S.b₁ c = c₀) ∧
  (∀ j : Fin 5, ∑ c : Fin 6, S.v₁ j c = w j) ∧
  (∀ c : Fin 6, S.b₀ c + S.cLen * S.δp c = S.b₁ c + S.cLen * S.δm c) ∧
  (∀ j : Fin 5, ∀ c : Fin 6, S.v₀ j c + S.wLen j * S.δp c = S.v₁ j c + S.wLen j * S.δm c)

private instance (S : LinSegSpec) (c₀ : ℕ) (w : Fin 5 → ℕ) : Decidable (S.valid c₀ w) := by
  unfold LinSegSpec.valid
  infer_instance

private lemma LinSegSpec.end_eq {S : LinSegSpec} {c₀ : ℕ} {w : Fin 5 → ℕ}
    (hS : S.valid c₀ w) (t : Fin 5 → ℕ) (c : Fin 6) :
    coneGap S.b₀ S.v₀ t c + S.len t * S.δp c = coneGap S.b₁ S.v₁ t c + S.len t * S.δm c := by
  rcases hS with ⟨_, _, _, _, _, _, _, hb, hv⟩
  simp only [coneGap_apply, LinSegSpec.len, Nat.add_mul, Finset.sum_mul]
  have hsum : (∑ j : Fin 5, t j * S.v₀ j c) + ∑ j : Fin 5, t j * S.wLen j * S.δp c =
      (∑ j : Fin 5, t j * S.v₁ j c) + ∑ j : Fin 5, t j * S.wLen j * S.δm c := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hj := congrArg (t j * ·) (hv j c)
    simpa [Nat.mul_add, mul_assoc] using hj
  have hc := hb c
  omega

private lemma LinSegSpec.mul_le_coneGap {S : LinSegSpec} {c₀ : ℕ} {w : Fin 5 → ℕ}
    (hS : S.valid c₀ w) (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ S.len t) (c : Fin 6) :
    r * S.δm c ≤ coneGap S.b₀ S.v₀ t c := by
  have hend := S.end_eq hS t c
  rcases hS.2.2.1 c with hm | hp
  · simp [hm]
  · rw [hp, mul_zero, add_zero] at hend
    have hle : r * S.δm c ≤ S.len t * S.δm c := Nat.mul_le_mul_right _ hr
    omega

private lemma LinSegSpec.gap_zero (S : LinSegSpec) (t : Fin 5 → ℕ) :
    S.gap t 0 = coneGap S.b₀ S.v₀ t := by
  ext c
  simp [LinSegSpec.gap]

private lemma LinSegSpec.gap_end {S : LinSegSpec} {c₀ : ℕ} {w : Fin 5 → ℕ}
    (hS : S.valid c₀ w) (t : Fin 5 → ℕ) :
    S.gap t (S.len t) = coneGap S.b₁ S.v₁ t := by
  ext c
  have hend := S.end_eq hS t c
  have hle := S.mul_le_coneGap hS t le_rfl c
  simp only [LinSegSpec.gap]
  omega

private lemma LinSegSpec.gap_step {S : LinSegSpec} {c₀ : ℕ} {w : Fin 5 → ℕ}
    (hS : S.valid c₀ w) (t : Fin 5 → ℕ) {r : ℕ} (hr : r < S.len t) :
    S.gap t r + S.δp = S.gap t (r + 1) + S.δm := by
  ext c
  have hle0 := S.mul_le_coneGap hS t (Nat.le_of_lt hr) c
  have hle1 := S.mul_le_coneGap hS t hr c
  simp only [Pi.add_apply, LinSegSpec.gap, Nat.succ_mul] at hle1 ⊢
  omega

private theorem toK6_segSeries_spec_open (c₀ : ℕ) (w : Fin 5 → ℕ) (hw : ∀ j, 0 < w j)
    (S : LinSegSpec) (hS : S.valid c₀ w) :
    toK6 (segSeries (paramIdx c₀ w)
        (fun _ t ↦ S.len (fun j ↦ (t j).val))
        (fun _ t r ↦ S.gap (fun j ↦ (t j).val) r)) = S.openRat := by
  rcases hS with ⟨hδ, hne, hdisj, hb₀, hv₀, hb₁, hv₁, hb, hv⟩
  have hval : S.valid c₀ w := ⟨hδ, hne, hdisj, hb₀, hv₀, hb₁, hv₁, hb, hv⟩
  exact toK6_segSeries_param_open c₀ w hw S.len S.gap S.δm S.δp S.b₀ S.b₁ S.v₀ S.v₁
    hδ hne hb₀ hv₀ hb₁ hv₁ (fun t _ hr ↦ S.gap_step hval t hr) S.gap_zero (S.gap_end hval)

private theorem toK6_segSeries_spec_closed (c₀ : ℕ) (w : Fin 5 → ℕ) (hw : ∀ j, 0 < w j)
    (S : LinSegSpec) (hS : S.valid c₀ w) :
    toK6 (segSeries (paramIdx c₀ w)
        (fun _ t ↦ S.len (fun j ↦ (t j).val) + 1)
        (fun _ t r ↦ S.gap (fun j ↦ (t j).val) r)) = S.closedRat := by
  rcases hS with ⟨hδ, hne, hdisj, hb₀, hv₀, hb₁, hv₁, hb, hv⟩
  have hval : S.valid c₀ w := ⟨hδ, hne, hdisj, hb₀, hv₀, hb₁, hv₁, hb, hv⟩
  exact toK6_segSeries_param_closed c₀ w hw S.len S.gap S.δm S.δp S.b₀ S.b₁ S.v₀ S.v₁
    hδ hne hb₀ hv₀ hb₁ hv₁ (fun t _ hr ↦ S.gap_step hval t hr) S.gap_zero (S.gap_end hval)

private def specsLen : List LinSegSpec → (Fin 5 → ℕ) → ℕ
  | [], _ => 1
  | S :: rest, t => S.len t + specsLen rest t

private noncomputable def specsRat (bEnd : Fin 6 → ℕ) (vEnd : Fin 5 → Fin 6 → ℕ) :
    List LinSegSpec → K6
  | [] => coneRat X6 bEnd vEnd
  | S :: rest => S.openRat + specsRat bEnd vEnd rest

/-- Piece-by-piece matching of a gap function `g t s` against a list of `LinSegSpec` segments
followed by an endpoint cone `(bEnd, vEnd)`. -/
private def MatchSpecs (bEnd : Fin 6 → ℕ) (vEnd : Fin 5 → Fin 6 → ℕ) :
    List LinSegSpec → ((Fin 5 → ℕ) → ℕ → Fin 6 → ℕ) → Prop
  | [], g => ∀ t, g t 0 = coneGap bEnd vEnd t
  | S :: rest, g =>
      (∀ t, ∀ r < S.len t, g t r = S.gap t r) ∧
      MatchSpecs bEnd vEnd rest (fun t r ↦ g t (S.len t + r))

private lemma matchSpecs_cons {bE : Fin 6 → ℕ} {vE : Fin 5 → Fin 6 → ℕ}
    {S : LinSegSpec} {rest : List LinSegSpec} {g : (Fin 5 → ℕ) → ℕ → Fin 6 → ℕ}
    (h1 : ∀ t, ∀ r < S.len t, g t r = S.gap t r)
    (h2 : MatchSpecs bE vE rest (fun t r ↦ g t (S.len t + r))) :
    MatchSpecs bE vE (S :: rest) g :=
  ⟨h1, h2⟩

private theorem toK6_segSeries_of_specs (c₀ : ℕ) (w : Fin 5 → ℕ) (hw : ∀ j, 0 < w j)
    (bEnd : Fin 6 → ℕ) (vEnd : Fin 5 → Fin 6 → ℕ)
    (hbE : ∑ c : Fin 6, bEnd c = c₀) (hvE : ∀ j, ∑ c : Fin 6, vEnd j c = w j)
    (segs : List LinSegSpec) (hsegs : ∀ S ∈ segs, S.valid c₀ w)
    (g : (Fin 5 → ℕ) → ℕ → Fin 6 → ℕ)
    (hmatch : MatchSpecs bEnd vEnd segs g) :
    toK6 (segSeries (paramIdx c₀ w)
        (fun _ t ↦ specsLen segs (fun j ↦ (t j).val))
        (fun _ t s ↦ g (fun j ↦ (t j).val) s)) =
      specsRat bEnd vEnd segs := by
  induction segs generalizing g with
  | nil =>
    simp only [specsLen, specsRat, segSeries_one]
    exact toK6_gapSeries_param c₀ w hw (fun t ↦ g t 0) bEnd vEnd hbE hvE hmatch
  | cons S rest ih =>
    rcases hmatch with ⟨hhead, htail⟩
    simp only [specsLen, specsRat]
    rw [segSeries_add, map_add]
    congr 1
    · rw [segSeries_congr (paramIdx c₀ w) _ _ _ (fun _ t s ↦ S.gap (fun j ↦ (t j).val) s)
        (fun _ _ _ ↦ rfl) (fun _ t _ s hs ↦ hhead _ s hs)]
      exact toK6_segSeries_spec_open c₀ w hw S (hsegs S (List.mem_cons_self ..))
    · exact ih (fun T hT ↦ hsegs T (List.mem_cons_of_mem S hT))
        (fun t r ↦ g t (S.len t + r)) htail

private lemma gapOf5_eq_of_coords {n a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ} {g : Fin 6 → ℕ}
    (hg : gapOf5 n b0 b1 b2 b3 b4 = g)
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) :
    gapOf5 n a0 a1 a2 a3 a4 = g := by
  rw [h0, h1, h2, h3, h4, hg]

/-- Shared bijection reindexing a `(i, j, k, r)` grid family with constraint
`c₀ + 2 * i + 2 * j + 3 * k ≤ n` and height `k + 1` onto `paramIdx c₀ ![1, 2, 2, 3, 3]`. -/
private theorem segSeries_fam12_reindex (c₀ : ℕ)
    (P : ∀ n, Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)))
    (hP : ∀ n (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)),
      g ∈ P n ↔ c₀ + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val ≤ n)
    (M : ∀ n, Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → ℕ)
    (G : ∀ n (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)),
      g ∈ P n → RectChainGrid 5 n (g.2.2.val + 1) (M n g))
    (ℓ : (Fin 5 → ℕ) → ℕ) (gap : (Fin 5 → ℕ) → ℕ → Fin 6 → ℕ)
    (hℓ : ∀ n (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (r : Fin (g.2.2.val + 1)),
      c₀ + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val ≤ n →
      M n g = ℓ ![n - (c₀ + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val),
        g.1.val, g.2.1.val, r.val, g.2.2.val - r.val])
    (hgap : ∀ n (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (hg : g ∈ P n)
      (r : Fin (g.2.2.val + 1)) (s : ℕ) (hs : s < M n g),
      ((G n g hg).grid r ⟨s, hs⟩).gapTuple =
        gap ![n - (c₀ + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val),
          g.1.val, g.2.1.val, r.val, g.2.2.val - r.val] s) :
    gridFamilySeries P (fun _ g ↦ g.2.2.val + 1) M G =
      segSeries (paramIdx c₀ ![1, 2, 2, 3, 3])
        (fun _ t ↦ ℓ (fun j ↦ (t j).val))
        (fun _ t s ↦ gap (fun j ↦ (t j).val) s) := by
  rw [gridFamilySeries_eq_segSeries]
  refine segSeries_congr_bij _ _ _ _ _ _
    (fun n x _ ↦
      ![⟨n - (c₀ + 2 * x.1.1.1.val + 2 * x.1.1.2.1.val + 3 * x.1.1.2.2.val), by omega⟩,
        x.1.1.1, x.1.1.2.1,
        ⟨x.2.val, by have := x.2.isLt; have := x.1.1.2.2.isLt; omega⟩,
        ⟨x.1.1.2.2.val - x.2.val, by have := x.1.1.2.2.isLt; omega⟩])
    ?_ ?_ ?_ ?_ ?_
  · intro n x _
    have hle := (hP n x.1.1).mp x.1.2
    have hr := x.2.isLt
    rw [mem_paramIdx, Fin.sum_univ_five]
    simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    omega
  · intro n x₁ _ x₂ _ hEq
    have h1 := congrArg Fin.val (congrFun hEq 1)
    have h2 := congrArg Fin.val (congrFun hEq 2)
    have h3 := congrArg Fin.val (congrFun hEq 3)
    have h4 := congrArg Fin.val (congrFun hEq 4)
    simp only [vec5_1, vec5_2, vec5_3, vec5_4] at h1 h2 h3 h4
    have hr1 := x₁.2.isLt
    have hr2 := x₂.2.isLt
    rcases x₁ with ⟨⟨⟨i₁, j₁, k₁⟩, hg₁⟩, r₁⟩
    rcases x₂ with ⟨⟨⟨i₂, j₂, k₂⟩, hg₂⟩, r₂⟩
    dsimp only at h1 h2 h3 h4 hr1 hr2
    have hi : i₁ = i₂ := Fin.ext h1
    have hj : j₁ = j₂ := Fin.ext h2
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hi hj hk
    have hr : r₁ = r₂ := Fin.ext h3
    subst hr
    rfl
  · intro n t ht
    rw [mem_paramIdx, Fin.sum_univ_five] at ht
    simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at ht
    let g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
      (t 1, t 2, ⟨(t 3).val + (t 4).val, by omega⟩)
    have hg : g ∈ P n := (hP n g).mpr (by dsimp only [g]; omega)
    let x : Σ g : {y // y ∈ P n}, Fin (g.1.2.2.val + 1) :=
      ⟨⟨g, hg⟩, ⟨(t 3).val, by dsimp [g]; omega⟩⟩
    refine ⟨x, by simp, ?_⟩
    funext idx
    fin_cases idx <;> apply Fin.ext <;> simp [x, g]
    omega
  · intro n x _
    have hle := (hP n x.1.1).mp x.1.2
    convert hℓ n x.1.1 x.2 hle using 2
    ext j
    fin_cases j <;> rfl
  · intro n x _ s hs
    simp only [hs, ↓reduceDIte]
    convert hgap n x.1.1 x.1.2 x.2 s hs using 2
    ext j
    fin_cases j <;> rfl

/-! ### Family $C_1$: grid set, generating series, and closed rational form -/

/-- Valid parameter triples `(i, j, k)` for parallel chain family $C_1$ in $L(5, n)$. -/
def fam1GridSet (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun g ↦ 2 + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val ≤ n

/-- Membership characterization of `fam1GridSet`. -/
theorem mem_fam1GridSet {n : ℕ} {g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)} :
    g ∈ fam1GridSet n ↔ 2 + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val ≤ n := by
  simp [fam1GridSet]

/-- Rectangular chain grid attached to each valid parameter triple in `fam1GridSet n`. -/
def fam1GridOf (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (hg : g ∈ fam1GridSet n) :
    RectChainGrid 5 n (g.2.2.val + 1) (chain1Len n g.1.val g.2.1.val g.2.2.val) :=
  chain1Grid n g.1.val g.2.1.val g.2.2.val (mem_fam1GridSet.mp hg)

/-- Unfolding lemma for `fam1GridOf`. -/
theorem fam1GridOf_def (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam1GridSet n) :
    fam1GridOf n g hg = chain1Grid n g.1.val g.2.1.val g.2.2.val (mem_fam1GridSet.mp hg) := by
  rfl

/-- Formal generating series of parallel chain family $C_1$. -/
noncomputable def fam1Series : PS6 :=
  gridFamilySeries fam1GridSet (fun _ g ↦ g.2.2.val + 1)
    (fun n g ↦ chain1Len n g.1.val g.2.1.val g.2.2.val) fam1GridOf

/-- Multiplicity extraction for `fam1Series` at any element `a : YoungLattice 5 n`. -/
theorem coeff_fam1Series (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) fam1Series =
      (((fam1GridSet n).attach.filter fun g ↦ a ∈ (fam1GridOf n g.1 g.2).support).card : ℤ) :=
  coeff_gridFamilySeries fam1GridSet _ _ fam1GridOf n a

private def fam1V0 : Fin 5 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 1], ![1, 0, 1, 0, 1, 0]]

private def fam1V1 : Fin 5 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![1, 0, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0]]

private def fam1V2 : Fin 5 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 1, 0],
    ![1, 0, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0]]

private def fam1V3 : Fin 5 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0],
    ![1, 0, 0, 1, 0, 1], ![1, 0, 1, 0, 0, 1]]

private def fam1V4 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 0, 1]]

private def fam1V5 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 0, 1]]

private def fam1V6 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1], ![1, 0, 0, 1, 0, 1]]

private def fam1V7 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1], ![1, 0, 0, 1, 0, 1]]

private def fam1V8 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1], ![1, 0, 0, 1, 0, 1]]

private def fam1Specs : List LinSegSpec :=
  [ ⟨1, ![0, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0], fam1V0, fam1V1⟩,
    ⟨1, ![0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], fam1V1, fam1V2⟩,
    ⟨1, ![0, 1, 0, 0, 1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1], fam1V2, fam1V3⟩,
    ⟨1, ![1, 1, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 1], fam1V3, fam1V4⟩,
    ⟨1, ![1, 1, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1], fam1V4, fam1V5⟩,
    ⟨1, ![1, 1, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 1], fam1V5, fam1V6⟩,
    ⟨0, ![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 1], fam1V6, fam1V7⟩,
    ⟨0, ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 1], fam1V7, fam1V8⟩ ]

private lemma fam1Specs_valid : ∀ S ∈ fam1Specs, S.valid 2 ![1, 2, 2, 3, 3] := by
  decide

private def fam1RawGap (t : Fin 5 → ℕ) (s : ℕ) : Fin 6 → ℕ :=
  let n := 2 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0
  gapOf5 n (chain1Coord0 n (t 1) (t 2) (t 3 + t 4) (t 3) s)
    (chain1Coord1 n (t 1) (t 2) (t 3 + t 4) (t 3) s)
    (chain1Coord2 n (t 1) (t 2) (t 3 + t 4) (t 3) s)
    (chain1Coord3 n (t 1) (t 2) (t 3 + t 4) (t 3) s)
    (chain1Coord4 n (t 1) (t 2) (t 3 + t 4) (t 3) s)

private lemma fam1_match_aux (t : Fin 5 → ℕ) (s a0 a1 a2 a3 a4 : ℕ) (g : Fin 6 → ℕ)
    (hg : gapOf5 (2 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) a0 a1 a2 a3 a4 = g)
    (h0 : chain1Coord0 (2 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a0)
    (h1 : chain1Coord1 (2 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a1)
    (h2 : chain1Coord2 (2 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a2)
    (h3 : chain1Coord3 (2 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a3)
    (h4 : chain1Coord4 (2 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a4) :
    fam1RawGap t s = g :=
  gapOf5_eq_of_coords hg h0 h1 h2 h3 h4

private lemma fam1_seg_match_hi :
    MatchSpecs ![0, 0, 0, 1, 0, 1] fam1V8 (fam1Specs.drop 4)
      (fun t r ↦ fam1RawGap t (4 + t 0 + 4 * t 1 + t 2 + 2 * t 3 + t 4 + r)) := by
  dsimp only [MatchSpecs, fam1Specs, List.drop]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr
    refine fam1_match_aux t _ (1 + t 1 + t 3 + t 4) (1 + t 1 + t 2 + t 3 + t 4)
      (1 + t 1 + t 2 + 2 * t 3 + t 4) (1 + t 1 + t 2 + 2 * (t 3 + t 4) + r)
      (2 + t 0 + 2 * t 1 + 2 * t 2 + 3 * t 3 + 2 * t 4) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam1V4, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain1Coord0_def, chain1Coord1_def, chain1Coord2_def, chain1Coord3_def,
      chain1Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam1_match_aux t _ (1 + t 1 + t 3 + t 4) (1 + t 1 + t 2 + t 3 + t 4)
      (1 + t 1 + t 2 + 2 * t 3 + t 4 + r) (2 + t 0 + 2 * t 1 + 2 * t 2 + 2 * t 3 + 2 * t 4)
      (2 + t 0 + 2 * t 1 + 2 * t 2 + 3 * t 3 + 2 * t 4) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam1V5, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain1Coord0_def, chain1Coord1_def, chain1Coord2_def, chain1Coord3_def,
      chain1Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam1_match_aux t _ (1 + t 1 + t 3 + t 4) (1 + t 1 + t 2 + t 3 + t 4 + r)
      (2 + t 0 + 2 * t 1 + t 2 + 2 * t 3 + 2 * t 4)
      (2 + t 0 + 2 * t 1 + 2 * t 2 + 2 * t 3 + 2 * t 4)
      (2 + t 0 + 2 * t 1 + 2 * t 2 + 3 * t 3 + 2 * t 4) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam1V6, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain1Coord0_def, chain1Coord1_def, chain1Coord2_def, chain1Coord3_def,
      chain1Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam1_match_aux t _ (1 + t 1 + t 3 + t 4 + r) (1 + t 0 + t 1 + t 2 + t 3 + t 4)
      (2 + t 0 + 2 * t 1 + t 2 + 2 * t 3 + 2 * t 4)
      (2 + t 0 + 2 * t 1 + 2 * t 2 + 2 * t 3 + 2 * t 4)
      (2 + t 0 + 2 * t 1 + 2 * t 2 + 3 * t 3 + 2 * t 4) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam1V7, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain1Coord0_def, chain1Coord1_def, chain1Coord2_def, chain1Coord3_def,
      chain1Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    refine fam1_match_aux t _ (1 + t 0 + t 1 + t 3 + t 4) (1 + t 0 + t 1 + t 2 + t 3 + t 4)
      (2 + t 0 + 2 * t 1 + t 2 + 2 * t 3 + 2 * t 4)
      (2 + t 0 + 2 * t 1 + 2 * t 2 + 2 * t 3 + 2 * t 4)
      (2 + t 0 + 2 * t 1 + 2 * t 2 + 3 * t 3 + 2 * t 4) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, fam1V8, coneGap_apply, Fin.sum_univ_five,
        vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain1Coord0_def, chain1Coord1_def, chain1Coord2_def, chain1Coord3_def,
      chain1Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega

private lemma fam1_seg_match : MatchSpecs ![0, 0, 0, 1, 0, 1] fam1V8 fam1Specs fam1RawGap := by
  dsimp only [fam1Specs]
  refine matchSpecs_cons ?_ (matchSpecs_cons ?_ (matchSpecs_cons ?_ (matchSpecs_cons ?_ ?_)))
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr
    refine fam1_match_aux t r (t 3) (t 3 + t 4) (t 2 + t 3 + t 4 + r)
      (1 + t 1 + t 2 + 2 * (t 3 + t 4)) (1 + t 1 + 2 * t 2 + 2 * (t 3 + t 4)) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam1V0, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain1Coord0_def, chain1Coord1_def, chain1Coord2_def, chain1Coord3_def,
      chain1Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam1_match_aux t _ (t 3) (t 3 + t 4 + r) (1 + t 1 + t 2 + 2 * t 3 + t 4)
      (1 + t 1 + t 2 + 2 * (t 3 + t 4)) (1 + t 1 + 2 * t 2 + 2 * (t 3 + t 4)) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam1V1, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain1Coord0_def, chain1Coord1_def, chain1Coord2_def, chain1Coord3_def,
      chain1Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam1_match_aux t _ (t 3 + r) (1 + t 1 + t 2 + t 3 + t 4) (1 + t 1 + t 2 + 2 * t 3 + t 4)
      (1 + t 1 + t 2 + 2 * (t 3 + t 4)) (1 + t 1 + 2 * t 2 + 2 * (t 3 + t 4)) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam1V2, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain1Coord0_def, chain1Coord1_def, chain1Coord2_def, chain1Coord3_def,
      chain1Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam1_match_aux t _ (1 + t 1 + t 3 + t 4) (1 + t 1 + t 2 + t 3 + t 4)
      (1 + t 1 + t 2 + 2 * t 3 + t 4) (1 + t 1 + t 2 + 2 * (t 3 + t 4))
      (1 + t 1 + 2 * t 2 + 2 * (t 3 + t 4) + r) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam1V3, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain1Coord0_def, chain1Coord1_def, chain1Coord2_def, chain1Coord3_def,
      chain1Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · have hhi := fam1_seg_match_hi
    dsimp only [fam1Specs, List.drop] at hhi
    convert hhi using 1
    funext t r
    congr 1
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    omega

/-- Closed rational form of `fam1Series` in `K6`. -/
theorem toK6_fam1Series : toK6 fam1Series = fam1Rat X6 := by
  have hser : fam1Series =
      segSeries (paramIdx 2 ![1, 2, 2, 3, 3])
        (fun _ t ↦ specsLen fam1Specs (fun j ↦ (t j).val))
        (fun _ t s ↦ fam1RawGap (fun j ↦ (t j).val) s) := by
    refine segSeries_fam12_reindex 2 fam1GridSet (fun _ _ ↦ mem_fam1GridSet)
      (fun n g ↦ chain1Len n g.1.val g.2.1.val g.2.2.val) fam1GridOf
      (specsLen fam1Specs) fam1RawGap ?_ ?_
    · intro n g r hle
      have hr := r.isLt
      simp only [chain1Len_def, specsLen, LinSegSpec.len, fam1Specs, Fin.sum_univ_five,
        vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      omega
    · intro n g hg r s hs
      have hle := mem_fam1GridSet.mp hg
      have hr := r.isLt
      rw [fam1GridOf_def, chain1Grid_grid, gapTuple_eq_gapOf5,
        chain1Elem_val_zero, chain1Elem_val_one, chain1Elem_val_two,
        chain1Elem_val_three, chain1Elem_val_four]
      simp only [fam1RawGap, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      have hk : r.val + (g.2.2.val - r.val) = g.2.2.val := by omega
      have hn : 2 + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val +
          (n - (2 + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val)) = n := by omega
      rw [hk, hn]
  rw [hser, toK6_segSeries_of_specs 2 ![1, 2, 2, 3, 3] (by decide)
    ![0, 0, 0, 1, 0, 1] fam1V8 (by decide) (by decide) fam1Specs fam1Specs_valid
    fam1RawGap fam1_seg_match]
  rw [fam1Rat_def]
  simp only [specsRat, LinSegSpec.openRat, fam1Specs, fam1V0, fam1V1, fam1V2, fam1V3, fam1V4,
    fam1V5, fam1V6, fam1V7, fam1V8, add_assoc]

/-! ### Family $C_2$: grid set, generating series, and closed rational form -/

/-- Valid parameter triples `(i, j, k)` for parallel chain family $C_2$ in $L(5, n)$. -/
def fam2GridSet (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun g ↦ 3 + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val ≤ n

/-- Membership characterization of `fam2GridSet`. -/
theorem mem_fam2GridSet {n : ℕ} {g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)} :
    g ∈ fam2GridSet n ↔ 3 + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val ≤ n := by
  simp [fam2GridSet]

/-- Rectangular chain grid attached to each valid parameter triple in `fam2GridSet n`. -/
def fam2GridOf (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (hg : g ∈ fam2GridSet n) :
    RectChainGrid 5 n (g.2.2.val + 1) (chain2Len n g.1.val g.2.1.val g.2.2.val) :=
  chain2Grid n g.1.val g.2.1.val g.2.2.val (mem_fam2GridSet.mp hg)

/-- Unfolding lemma for `fam2GridOf`. -/
theorem fam2GridOf_def (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam2GridSet n) :
    fam2GridOf n g hg = chain2Grid n g.1.val g.2.1.val g.2.2.val (mem_fam2GridSet.mp hg) := by
  rfl

/-- Formal generating series of parallel chain family $C_2$. -/
noncomputable def fam2Series : PS6 :=
  gridFamilySeries fam2GridSet (fun _ g ↦ g.2.2.val + 1)
    (fun n g ↦ chain2Len n g.1.val g.2.1.val g.2.2.val) fam2GridOf

/-- Multiplicity extraction for `fam2Series` at any element `a : YoungLattice 5 n`. -/
theorem coeff_fam2Series (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) fam2Series =
      (((fam2GridSet n).attach.filter fun g ↦ a ∈ (fam2GridOf n g.1 g.2).support).card : ℤ) :=
  coeff_gridFamilySeries fam2GridSet _ _ fam2GridOf n a

private def fam2V0 : Fin 5 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 1], ![1, 0, 1, 0, 1, 0]]

private def fam2V1 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 1], ![1, 0, 1, 0, 1, 0]]

private def fam2V2 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 1, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 1], ![1, 0, 1, 0, 1, 0]]

private def fam2V3 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![1, 0, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0]]

private def fam2V4 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 1, 0],
    ![1, 0, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0]]

private def fam2V5 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0],
    ![1, 0, 0, 1, 0, 1], ![1, 0, 1, 0, 0, 1]]

private def fam2V6 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 0, 1]]

private def fam2V7 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 0, 1]]

private def fam2V8 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1], ![1, 0, 0, 1, 0, 1]]

private def fam2Specs : List LinSegSpec :=
  [ ⟨0, ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
      ![1, 1, 1, 0, 0, 0], ![1, 1, 1, 0, 0, 0], fam2V0, fam2V1⟩,
    ⟨1, ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![1, 1, 1, 0, 0, 0], ![1, 0, 2, 0, 0, 0], fam2V1, fam2V2⟩,
    ⟨2, ![1, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![1, 0, 2, 0, 0, 0], ![1, 0, 0, 2, 0, 0], fam2V2, fam2V3⟩,
    ⟨2, ![1, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![1, 0, 0, 2, 0, 0], ![1, 0, 0, 0, 2, 0], fam2V3, fam2V4⟩,
    ⟨2, ![1, 1, 0, 0, 1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![1, 0, 0, 0, 2, 0], ![1, 0, 0, 0, 0, 2], fam2V4, fam2V5⟩,
    ⟨1, ![0, 1, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 2], ![0, 1, 0, 0, 0, 2], fam2V5, fam2V6⟩,
    ⟨1, ![0, 1, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 0, 2], ![0, 0, 1, 0, 0, 2], fam2V6, fam2V7⟩,
    ⟨0, ![0, 1, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![0, 0, 1, 0, 0, 2], ![0, 0, 1, 0, 0, 2], fam2V7, fam2V8⟩ ]

private lemma fam2Specs_valid : ∀ S ∈ fam2Specs, S.valid 3 ![1, 2, 2, 3, 3] := by
  decide

private def fam2RawGap (t : Fin 5 → ℕ) (s : ℕ) : Fin 6 → ℕ :=
  let n := 3 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0
  gapOf5 n (chain2Coord0 n (t 1) (t 2) (t 3 + t 4) (t 3) s)
    (chain2Coord1 n (t 1) (t 2) (t 3 + t 4) (t 3) s)
    (chain2Coord2 n (t 1) (t 2) (t 3 + t 4) (t 3) s)
    (chain2Coord3 n (t 1) (t 2) (t 3 + t 4) (t 3) s)
    (chain2Coord4 n (t 1) (t 2) (t 3 + t 4) (t 3) s)

private lemma fam2_match_aux (t : Fin 5 → ℕ) (s a0 a1 a2 a3 a4 : ℕ) (g : Fin 6 → ℕ)
    (hg : gapOf5 (3 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) a0 a1 a2 a3 a4 = g)
    (h0 : chain2Coord0 (3 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a0)
    (h1 : chain2Coord1 (3 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a1)
    (h2 : chain2Coord2 (3 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a2)
    (h3 : chain2Coord3 (3 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a3)
    (h4 : chain2Coord4 (3 + 2 * t 1 + 2 * t 2 + 3 * (t 3 + t 4) + t 0) (t 1) (t 2)
      (t 3 + t 4) (t 3) s = a4) :
    fam2RawGap t s = g :=
  gapOf5_eq_of_coords hg h0 h1 h2 h3 h4

private lemma fam2_seg_match_hi :
    MatchSpecs ![0, 0, 1, 0, 0, 2] fam2V8 (fam2Specs.drop 4)
      (fun t r ↦ fam2RawGap t (5 + 4 * t 0 + 2 * t 1 + t 2 + t 3 + r)) := by
  dsimp only [MatchSpecs, fam2Specs, List.drop]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr
    refine fam2_match_aux t _ (t 3 + r) (2 + t 0 + t 1 + t 2 + t 3 + t 4)
      (2 + t 0 + t 1 + t 2 + 2 * t 3 + t 4) (2 + t 0 + t 1 + t 2 + 2 * (t 3 + t 4))
      (2 + t 0 + t 1 + 2 * t 2 + 2 * (t 3 + t 4)) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam2V4, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain2Coord0_def, chain2Coord1_def, chain2Coord2_def, chain2Coord3_def,
      chain2Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam2_match_aux t _ (2 + t 0 + t 1 + t 3 + t 4) (2 + t 0 + t 1 + t 2 + t 3 + t 4)
      (2 + t 0 + t 1 + t 2 + 2 * t 3 + t 4) (2 + t 0 + t 1 + t 2 + 2 * (t 3 + t 4))
      (2 + t 0 + t 1 + 2 * t 2 + 2 * (t 3 + t 4) + r) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam2V5, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain2Coord0_def, chain2Coord1_def, chain2Coord2_def, chain2Coord3_def,
      chain2Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam2_match_aux t _ (2 + t 0 + t 1 + t 3 + t 4) (2 + t 0 + t 1 + t 2 + t 3 + t 4)
      (2 + t 0 + t 1 + t 2 + 2 * t 3 + t 4) (2 + t 0 + t 1 + t 2 + 2 * (t 3 + t 4) + r)
      (3 + t 0 + 2 * t 1 + 2 * t 2 + 3 * t 3 + 2 * t 4) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam2V6, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain2Coord0_def, chain2Coord1_def, chain2Coord2_def, chain2Coord3_def,
      chain2Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam2_match_aux t _ (2 + t 0 + t 1 + t 3 + t 4) (2 + t 0 + t 1 + t 2 + t 3 + t 4)
      (2 + t 0 + t 1 + t 2 + 2 * t 3 + t 4 + r) (3 + t 0 + 2 * t 1 + 2 * t 2 + 2 * (t 3 + t 4))
      (3 + t 0 + 2 * t 1 + 2 * t 2 + 3 * t 3 + 2 * t 4) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam2V7, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain2Coord0_def, chain2Coord1_def, chain2Coord2_def, chain2Coord3_def,
      chain2Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    refine fam2_match_aux t _ (2 + t 0 + t 1 + t 3 + t 4) (2 + t 0 + t 1 + t 2 + t 3 + t 4)
      (2 + t 0 + 2 * t 1 + t 2 + 2 * t 3 + 2 * t 4)
      (3 + t 0 + 2 * t 1 + 2 * t 2 + 2 * (t 3 + t 4))
      (3 + t 0 + 2 * t 1 + 2 * t 2 + 3 * t 3 + 2 * t 4) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, fam2V8, coneGap_apply, Fin.sum_univ_five,
        vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain2Coord0_def, chain2Coord1_def, chain2Coord2_def, chain2Coord3_def,
      chain2Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega

private lemma fam2_seg_match : MatchSpecs ![0, 0, 1, 0, 0, 2] fam2V8 fam2Specs fam2RawGap := by
  dsimp only [fam2Specs]
  refine matchSpecs_cons ?_ (matchSpecs_cons ?_ (matchSpecs_cons ?_ (matchSpecs_cons ?_ ?_)))
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr
    refine fam2_match_aux t r (t 3) (t 3 + t 4) (t 2 + t 3 + t 4)
      (1 + t 1 + t 2 + 2 * (t 3 + t 4)) (2 + t 1 + 2 * t 2 + 2 * (t 3 + t 4) + r) _
      ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam2V0, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain2Coord0_def, chain2Coord1_def, chain2Coord2_def, chain2Coord3_def,
      chain2Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam2_match_aux t _ (t 3) (t 3 + t 4) (t 2 + t 3 + t 4)
      (1 + t 1 + t 2 + 2 * (t 3 + t 4) + r) (2 + t 0 + t 1 + 2 * t 2 + 2 * (t 3 + t 4)) _
      ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam2V1, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain2Coord0_def, chain2Coord1_def, chain2Coord2_def, chain2Coord3_def,
      chain2Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam2_match_aux t _ (t 3) (t 3 + t 4) (t 2 + t 3 + t 4 + r)
      (2 + t 0 + t 1 + t 2 + 2 * (t 3 + t 4)) (2 + t 0 + t 1 + 2 * t 2 + 2 * (t 3 + t 4)) _
      ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam2V2, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain2Coord0_def, chain2Coord1_def, chain2Coord2_def, chain2Coord3_def,
      chain2Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam2_match_aux t _ (t 3) (t 3 + t 4 + r) (2 + t 0 + t 1 + t 2 + 2 * t 3 + t 4)
      (2 + t 0 + t 1 + t 2 + 2 * (t 3 + t 4)) (2 + t 0 + t 1 + 2 * t 2 + 2 * (t 3 + t 4)) _
      ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam2V3, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain2Coord0_def, chain2Coord1_def, chain2Coord2_def, chain2Coord3_def,
      chain2Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · have hhi := fam2_seg_match_hi
    dsimp only [fam2Specs, List.drop] at hhi
    convert hhi using 1
    funext t r
    congr 1
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    omega

/-- Closed rational form of `fam2Series` in `K6`. -/
theorem toK6_fam2Series : toK6 fam2Series = fam2Rat X6 := by
  have hser : fam2Series =
      segSeries (paramIdx 3 ![1, 2, 2, 3, 3])
        (fun _ t ↦ specsLen fam2Specs (fun j ↦ (t j).val))
        (fun _ t s ↦ fam2RawGap (fun j ↦ (t j).val) s) := by
    refine segSeries_fam12_reindex 3 fam2GridSet (fun _ _ ↦ mem_fam2GridSet)
      (fun n g ↦ chain2Len n g.1.val g.2.1.val g.2.2.val) fam2GridOf
      (specsLen fam2Specs) fam2RawGap ?_ ?_
    · intro n g r hle
      have hr := r.isLt
      simp only [chain2Len_def, specsLen, LinSegSpec.len, fam2Specs, Fin.sum_univ_five,
        vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      omega
    · intro n g hg r s hs
      have hle := mem_fam2GridSet.mp hg
      have hr := r.isLt
      rw [fam2GridOf_def, chain2Grid_grid, gapTuple_eq_gapOf5,
        chain2Elem_val_zero, chain2Elem_val_one, chain2Elem_val_two,
        chain2Elem_val_three, chain2Elem_val_four]
      simp only [fam2RawGap, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
      have hk : r.val + (g.2.2.val - r.val) = g.2.2.val := by omega
      have hn : 3 + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val +
          (n - (3 + 2 * g.1.val + 2 * g.2.1.val + 3 * g.2.2.val)) = n := by omega
      rw [hk, hn]
  rw [hser, toK6_segSeries_of_specs 3 ![1, 2, 2, 3, 3] (by decide)
    ![0, 0, 1, 0, 0, 2] fam2V8 (by decide) (by decide) fam2Specs fam2Specs_valid
    fam2RawGap fam2_seg_match]
  rw [fam2Rat_def]
  simp only [specsRat, LinSegSpec.openRat, fam2Specs, fam2V0, fam2V1, fam2V2, fam2V3, fam2V4,
    fam2V5, fam2V6, fam2V7, fam2V8, add_assoc]

/-! ### Family $C_3$: grid set, generating series, and closed rational form -/

/-- Valid parameter tuples `(u, i, j, k)` for parallel chain family $C_3$ in $L(5, n)$. -/
def fam3GridSet (n : ℕ) : Finset (Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun g ↦
    2 * g.1.val + 1 + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val ≤ n

/-- Membership characterization of `fam3GridSet`. -/
theorem mem_fam3GridSet {n : ℕ} {g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)} :
    g ∈ fam3GridSet n ↔
      2 * g.1.val + 1 + 6 * g.2.2.1.val + 4 * g.2.2.2.val + 3 * g.2.1.val ≤ n := by
  simp [fam3GridSet]

/-- Rectangular chain grid attached to each valid parameter tuple in `fam3GridSet n`. -/
def fam3GridOf (n : ℕ) (g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam3GridSet n) :
    RectChainGrid 5 n (2 * g.2.2.2.val + g.1.val + 1)
      (chain3Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val) :=
  chain3Grid n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val (by omega) (mem_fam3GridSet.mp hg)

/-- Unfolding lemma for `fam3GridOf`. -/
theorem fam3GridOf_def (n : ℕ) (g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam3GridSet n) :
    fam3GridOf n g hg =
      chain3Grid n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val (by omega)
        (mem_fam3GridSet.mp hg) := by
  rfl

/-- Formal generating series of parallel chain family $C_3$. -/
noncomputable def fam3Series : PS6 :=
  gridFamilySeries fam3GridSet (fun _ g ↦ 2 * g.2.2.2.val + g.1.val + 1)
    (fun n g ↦ chain3Len n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val) fam3GridOf

/-- Multiplicity extraction for `fam3Series` at any element `a : YoungLattice 5 n`. -/
theorem coeff_fam3Series (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) fam3Series =
      (((fam3GridSet n).attach.filter fun g ↦ a ∈ (fam3GridOf n g.1 g.2).support).card : ℤ) :=
  coeff_gridFamilySeries fam3GridSet _ _ fam3GridOf n a

private def fam3ZigV0 : Fin 5 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 1, 0], ![2, 0, 2, 0, 0, 2],
    ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]

private def fam3V0 : Fin 5 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 1], ![2, 0, 2, 0, 0, 2],
    ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]

private def fam3V1 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 1], ![2, 0, 2, 0, 0, 2],
    ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]

private def fam3V2 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 1], ![2, 0, 2, 0, 0, 2],
    ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]

private def fam3V3 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 1], ![2, 0, 0, 2, 0, 2],
    ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]

private def fam3V4 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![2, 0, 0, 2, 0, 2],
    ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 1, 0]]

private def fam3V5 : Fin 5 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 1], ![2, 0, 0, 2, 0, 2],
    ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 1, 0]]

private def fam3ZigEvenSpec : LinSegSpec :=
  ⟨0, ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, 1],
    ![2, 0, 1, 0, 1, 0], ![2, 0, 1, 0, 1, 0], fam3ZigV0, fam3V0⟩

private def fam3ZigOddSpec : LinSegSpec :=
  ⟨0, ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, 1],
    ![2, 0, 1, 0, 0, 1], ![2, 0, 1, 0, 0, 1], fam3ZigV0, fam3V0⟩

private def fam3Specs : List LinSegSpec :=
  [ ⟨1, ![1, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], fam3V0, fam3V1⟩,
    ⟨1, ![1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], fam3V1, fam3V2⟩,
    ⟨1, ![1, 0, 2, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], fam3V2, fam3V3⟩,
    ⟨1, ![1, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], fam3V3, fam3V4⟩,
    ⟨1, ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], fam3V4, fam3V5⟩ ]

private lemma fam3ZigEvenSpec_valid : fam3ZigEvenSpec.valid 4 ![1, 3, 6, 2, 2] := by
  decide

private lemma fam3ZigOddSpec_valid : fam3ZigOddSpec.valid 4 ![1, 3, 6, 2, 2] := by
  decide

private lemma fam3Specs_valid : ∀ S ∈ fam3Specs, S.valid 1 ![1, 3, 6, 2, 2] := by
  decide

private def fam3RawGap (t : Fin 5 → ℕ) (s : ℕ) : Fin 6 → ℕ :=
  let u := (t 3 + t 4) % 2
  let k := (t 3 + t 4) / 2
  let n := 2 * u + 1 + 6 * t 2 + 4 * k + 3 * t 1 + t 0
  gapOf5 n (chain3Coord0 n u (t 1) (t 2) k (t 3) s)
    (chain3Coord1 n u (t 1) (t 2) k (t 3) s)
    (chain3Coord2 n u (t 1) (t 2) k (t 3) s)
    (chain3Coord3 n u (t 1) (t 2) k (t 3) s)
    (chain3Coord4 n u (t 1) (t 2) k (t 3) s)

private lemma fam3_match_aux (t : Fin 5 → ℕ) (s a0 a1 a2 a3 a4 : ℕ) (g : Fin 6 → ℕ)
    (hg : gapOf5 (2 * ((t 3 + t 4) % 2) + 1 + 6 * t 2 + 4 * ((t 3 + t 4) / 2) +
      3 * t 1 + t 0) a0 a1 a2 a3 a4 = g)
    (h0 : chain3Coord0 (2 * ((t 3 + t 4) % 2) + 1 + 6 * t 2 + 4 * ((t 3 + t 4) / 2) +
      3 * t 1 + t 0) ((t 3 + t 4) % 2) (t 1) (t 2) ((t 3 + t 4) / 2) (t 3) s = a0)
    (h1 : chain3Coord1 (2 * ((t 3 + t 4) % 2) + 1 + 6 * t 2 + 4 * ((t 3 + t 4) / 2) +
      3 * t 1 + t 0) ((t 3 + t 4) % 2) (t 1) (t 2) ((t 3 + t 4) / 2) (t 3) s = a1)
    (h2 : chain3Coord2 (2 * ((t 3 + t 4) % 2) + 1 + 6 * t 2 + 4 * ((t 3 + t 4) / 2) +
      3 * t 1 + t 0) ((t 3 + t 4) % 2) (t 1) (t 2) ((t 3 + t 4) / 2) (t 3) s = a2)
    (h3 : chain3Coord3 (2 * ((t 3 + t 4) % 2) + 1 + 6 * t 2 + 4 * ((t 3 + t 4) / 2) +
      3 * t 1 + t 0) ((t 3 + t 4) % 2) (t 1) (t 2) ((t 3 + t 4) / 2) (t 3) s = a3)
    (h4 : chain3Coord4 (2 * ((t 3 + t 4) % 2) + 1 + 6 * t 2 + 4 * ((t 3 + t 4) / 2) +
      3 * t 1 + t 0) ((t 3 + t 4) % 2) (t 1) (t 2) ((t 3 + t 4) / 2) (t 3) s = a4) :
    fam3RawGap t s = g :=
  gapOf5_eq_of_coords hg h0 h1 h2 h3 h4

private lemma fam3_zig_even (t : Fin 5 → ℕ) (r : ℕ) (hr : r < t 1 + 1) :
    fam3RawGap (Function.update t 1 (t 1 + 1)) (2 * r) = fam3ZigEvenSpec.gap t r := by
  refine fam3_match_aux (Function.update t 1 (t 1 + 1)) (2 * r)
    (2 * t 2 + r) (t 1 + 1 + 2 * t 2 + t 3) (t 1 + 1 + 2 * t 2 + t 3 + t 4 + r)
    (2 * (t 1 + 1) + 4 * t 2 + t 3 + t 4) (2 * (t 1 + 1) + 4 * t 2 + 2 * (t 3 + t 4)) _
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 5) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1),
      Function.update_of_ne (by decide : (4 : Fin 5) ≠ 1)]
  · apply funext_fin6 <;> simp only [gapOf5, fam3ZigEvenSpec, LinSegSpec.gap, fam3ZigV0,
      coneGap_apply, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> omega
  all_goals simp only [chain3Coord0_def, chain3Coord1_def, chain3Coord2_def, chain3Coord3_def,
    chain3Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega

private lemma fam3_zig_odd (t : Fin 5 → ℕ) (r : ℕ) (hr : r < t 1 + 1) :
    fam3RawGap (Function.update t 1 (t 1 + 1)) (2 * r + 1) = fam3ZigOddSpec.gap t r := by
  refine fam3_match_aux (Function.update t 1 (t 1 + 1)) (2 * r + 1)
    (2 * t 2 + r + 1) (t 1 + 1 + 2 * t 2 + t 3) (t 1 + 1 + 2 * t 2 + t 3 + t 4 + r)
    (2 * (t 1 + 1) + 4 * t 2 + t 3 + t 4) (2 * (t 1 + 1) + 4 * t 2 + 2 * (t 3 + t 4)) _
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 5) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1),
      Function.update_of_ne (by decide : (4 : Fin 5) ≠ 1)]
  · apply funext_fin6 <;> simp only [gapOf5, fam3ZigOddSpec, LinSegSpec.gap, fam3ZigV0,
      coneGap_apply, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> omega
  all_goals simp only [chain3Coord0_def, chain3Coord1_def, chain3Coord2_def, chain3Coord3_def,
    chain3Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega

private lemma fam3_tail_match :
    MatchSpecs ![0, 0, 0, 0, 0, 1] fam3V5 fam3Specs (fun t r ↦ fam3RawGap t (2 * t 1 + r)) := by
  dsimp only [MatchSpecs, fam3Specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr
    refine fam3_match_aux t (2 * t 1 + r) (t 1 + 2 * t 2) (t 1 + 2 * t 2 + t 3)
      (2 * t 1 + 2 * t 2 + t 3 + t 4) (2 * t 1 + 4 * t 2 + t 3 + t 4)
      (2 * t 1 + 4 * t 2 + 2 * (t 3 + t 4) + r) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam3V0, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain3Coord0_def, chain3Coord1_def, chain3Coord2_def, chain3Coord3_def,
      chain3Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam3_match_aux t _ (t 1 + 2 * t 2) (t 1 + 2 * t 2 + t 3)
      (2 * t 1 + 2 * t 2 + t 3 + t 4) (2 * t 1 + 4 * t 2 + t 3 + t 4 + r)
      (1 + t 0 + 3 * t 1 + 4 * t 2 + 2 * (t 3 + t 4)) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam3V1, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain3Coord0_def, chain3Coord1_def, chain3Coord2_def, chain3Coord3_def,
      chain3Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam3_match_aux t _ (t 1 + 2 * t 2) (t 1 + 2 * t 2 + t 3)
      (2 * t 1 + 2 * t 2 + t 3 + t 4 + r) (1 + t 0 + 2 * t 1 + 4 * t 2 + 2 * t 3 + t 4)
      (1 + t 0 + 3 * t 1 + 4 * t 2 + 2 * (t 3 + t 4)) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam3V2, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain3Coord0_def, chain3Coord1_def, chain3Coord2_def, chain3Coord3_def,
      chain3Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam3_match_aux t _ (t 1 + 2 * t 2) (t 1 + 2 * t 2 + t 3 + r)
      (1 + t 0 + 2 * t 1 + 4 * t 2 + t 3 + t 4) (1 + t 0 + 2 * t 1 + 4 * t 2 + 2 * t 3 + t 4)
      (1 + t 0 + 3 * t 1 + 4 * t 2 + 2 * (t 3 + t 4)) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam3V3, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain3Coord0_def, chain3Coord1_def, chain3Coord2_def, chain3Coord3_def,
      chain3Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t r hr
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at hr ⊢
    refine fam3_match_aux t _ (t 1 + 2 * t 2 + r) (1 + t 0 + t 1 + 2 * t 2 + t 3 + t 4)
      (1 + t 0 + 2 * t 1 + 4 * t 2 + t 3 + t 4) (1 + t 0 + 2 * t 1 + 4 * t 2 + 2 * t 3 + t 4)
      (1 + t 0 + 3 * t 1 + 4 * t 2 + 2 * (t 3 + t 4)) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, LinSegSpec.gap, fam3V4, coneGap_apply,
        Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain3Coord0_def, chain3Coord1_def, chain3Coord2_def, chain3Coord3_def,
      chain3Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega
  · intro t
    simp only [LinSegSpec.len, Fin.sum_univ_five, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    refine fam3_match_aux t _ (1 + t 0 + t 1 + 2 * t 2) (1 + t 0 + t 1 + 2 * t 2 + t 3 + t 4)
      (1 + t 0 + 2 * t 1 + 4 * t 2 + t 3 + t 4) (1 + t 0 + 2 * t 1 + 4 * t 2 + 2 * t 3 + t 4)
      (1 + t 0 + 3 * t 1 + 4 * t 2 + 2 * (t 3 + t 4)) _ ?_ ?_ ?_ ?_ ?_ ?_
    · apply funext_fin6 <;> simp only [gapOf5, fam3V5, coneGap_apply, Fin.sum_univ_five,
        vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, vec6_0, vec6_1, vec6_2,
        vec6_3, vec6_4, vec6_5] <;> omega
    all_goals simp only [chain3Coord0_def, chain3Coord1_def, chain3Coord2_def, chain3Coord3_def,
      chain3Coord4_def, Nat.add_sub_cancel_left]; split_ifs <;> omega

private theorem fam3Series_eq_param :
    fam3Series =
      segSeries (paramIdx 1 ![1, 3, 6, 2, 2])
        (fun _ t ↦ 2 * (t 1).val + specsLen fam3Specs (fun j ↦ (t j).val))
        (fun _ t s ↦ fam3RawGap (fun j ↦ (t j).val) s) := by
  rw [fam3Series, gridFamilySeries_eq_segSeries]
  refine segSeries_congr_bij _ _ _ _ _ _
    (fun n x _ ↦
      ![⟨n - (2 * x.1.1.1.val + 1 + 6 * x.1.1.2.2.1.val + 4 * x.1.1.2.2.2.val +
          3 * x.1.1.2.1.val), by omega⟩,
        x.1.1.2.1, x.1.1.2.2.1,
        ⟨x.2.val, by
          have := x.2.isLt
          have := mem_fam3GridSet.mp x.1.2
          omega⟩,
        ⟨2 * x.1.1.2.2.2.val + x.1.1.1.val - x.2.val, by
          have := mem_fam3GridSet.mp x.1.2
          omega⟩])
    ?_ ?_ ?_ ?_ ?_
  · intro n x _
    have hle := mem_fam3GridSet.mp x.1.2
    have hp := x.2.isLt
    rw [mem_paramIdx, Fin.sum_univ_five]
    simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    omega
  · intro n x₁ _ x₂ _ hEq
    have h1 := congrArg Fin.val (congrFun hEq 1)
    have h2 := congrArg Fin.val (congrFun hEq 2)
    have h3 := congrArg Fin.val (congrFun hEq 3)
    have h4 := congrArg Fin.val (congrFun hEq 4)
    simp only [vec5_1, vec5_2, vec5_3, vec5_4] at h1 h2 h3 h4
    have hp1 := x₁.2.isLt
    have hp2 := x₂.2.isLt
    rcases x₁ with ⟨⟨⟨u₁, i₁, j₁, k₁⟩, hg₁⟩, p₁⟩
    rcases x₂ with ⟨⟨⟨u₂, i₂, j₂, k₂⟩, hg₂⟩, p₂⟩
    dsimp only at h1 h2 h3 h4 hp1 hp2
    have hu1 := u₁.isLt
    have hu2 := u₂.isLt
    have hu : u₁ = u₂ := Fin.ext (by omega)
    have hi : i₁ = i₂ := Fin.ext h1
    have hj : j₁ = j₂ := Fin.ext h2
    have hk : k₁ = k₂ := Fin.ext (by omega)
    subst hu hi hj hk
    have hp : p₁ = p₂ := Fin.ext h3
    subst hp
    rfl
  · intro n t ht
    rw [mem_paramIdx, Fin.sum_univ_five] at ht
    simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] at ht
    let g : Fin 2 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
      (⟨((t 3).val + (t 4).val) % 2, Nat.mod_lt _ (by omega)⟩,
        t 1, t 2, ⟨((t 3).val + (t 4).val) / 2, by omega⟩)
    have hg : g ∈ fam3GridSet n := by
      rw [mem_fam3GridSet]
      dsimp only [g]
      omega
    let x : Σ g : {y // y ∈ fam3GridSet n}, Fin (2 * g.1.2.2.2.val + g.1.1.val + 1) :=
      ⟨⟨g, hg⟩, ⟨(t 3).val, by dsimp [g]; omega⟩⟩
    refine ⟨x, by simp, ?_⟩
    funext idx
    fin_cases idx <;> apply Fin.ext <;> simp [x, g] <;> omega
  · intro n x _
    have hle := mem_fam3GridSet.mp x.1.2
    have hp := x.2.isLt
    simp only [chain3Len_def, specsLen, LinSegSpec.len, fam3Specs, Fin.sum_univ_five,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    omega
  · intro n x _ s hs
    simp only [hs, ↓reduceDIte]
    have hle := mem_fam3GridSet.mp x.1.2
    have hp := x.2.isLt
    have hu := x.1.1.1.isLt
    rw [fam3GridOf_def, chain3Grid_grid, gapTuple_eq_gapOf5,
      chain3Elem_val_zero, chain3Elem_val_one, chain3Elem_val_two,
      chain3Elem_val_three, chain3Elem_val_four]
    simp only [fam3RawGap, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    have hmod : (x.2.val + (2 * x.1.1.2.2.2.val + x.1.1.1.val - x.2.val)) % 2 =
        x.1.1.1.val := by omega
    have hdiv : (x.2.val + (2 * x.1.1.2.2.2.val + x.1.1.1.val - x.2.val)) / 2 =
        x.1.1.2.2.2.val := by omega
    have hn : 2 * x.1.1.1.val + 1 + 6 * x.1.1.2.2.1.val + 4 * x.1.1.2.2.2.val +
        3 * x.1.1.2.1.val +
        (n - (2 * x.1.1.1.val + 1 + 6 * x.1.1.2.2.1.val + 4 * x.1.1.2.2.2.val +
          3 * x.1.1.2.1.val)) = n := by omega
    rw [hmod, hdiv, hn]

/-- Closed rational form of `fam3Series` in `K6`. -/
theorem toK6_fam3Series : toK6 fam3Series = fam3Rat X6 := by
  rw [fam3Series_eq_param, segSeries_add, map_add]
  have hzig : toK6 (segSeries (paramIdx 1 ![1, 3, 6, 2, 2])
      (fun _ t ↦ 2 * (t 1).val)
      (fun _ t s ↦ fam3RawGap (fun j ↦ (t j).val) s)) =
      fam3ZigEvenSpec.closedRat + fam3ZigOddSpec.closedRat := by
    rw [segSeries_param_shift 1 ![1, 3, 6, 2, 2] (by decide) 1
      (fun t ↦ 2 * t 1) fam3RawGap (fun t h0 ↦ by simp [h0])]
    have hw1 : (1 : ℕ) + (![1, 3, 6, 2, 2] : Fin 5 → ℕ) 1 = 4 := rfl
    rw [hw1]
    simp only [Function.update_self]
    rw [segSeries_two_mul, map_add]
    congr 1
    · rw [segSeries_congr _ _ (fun _ t ↦ fam3ZigEvenSpec.len (fun j ↦ (t j).val) + 1) _
        (fun _ t r ↦ fam3ZigEvenSpec.gap (fun j ↦ (t j).val) r)
        (fun _ t _ ↦ by
          simp only [fam3ZigEvenSpec, LinSegSpec.len, Fin.sum_univ_five,
            vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; omega)
        (fun _ t _ r hr ↦ fam3_zig_even (fun j ↦ (t j).val) r hr)]
      exact toK6_segSeries_spec_closed 4 ![1, 3, 6, 2, 2] (by decide)
        fam3ZigEvenSpec fam3ZigEvenSpec_valid
    · rw [segSeries_congr _ _ (fun _ t ↦ fam3ZigOddSpec.len (fun j ↦ (t j).val) + 1) _
        (fun _ t r ↦ fam3ZigOddSpec.gap (fun j ↦ (t j).val) r)
        (fun _ t _ ↦ by
          simp only [fam3ZigOddSpec, LinSegSpec.len, Fin.sum_univ_five,
            vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]; omega)
        (fun _ t _ r hr ↦ fam3_zig_odd (fun j ↦ (t j).val) r hr)]
      exact toK6_segSeries_spec_closed 4 ![1, 3, 6, 2, 2] (by decide)
        fam3ZigOddSpec fam3ZigOddSpec_valid
  have htail : toK6 (segSeries (paramIdx 1 ![1, 3, 6, 2, 2])
      (fun _ t ↦ specsLen fam3Specs (fun j ↦ (t j).val))
      (fun _ t r ↦ fam3RawGap (fun j ↦ (t j).val) (2 * (t 1).val + r))) =
      specsRat ![0, 0, 0, 0, 0, 1] fam3V5 fam3Specs :=
    toK6_segSeries_of_specs 1 ![1, 3, 6, 2, 2] (by decide)
      ![0, 0, 0, 0, 0, 1] fam3V5 (by decide) (by decide) fam3Specs fam3Specs_valid
      (fun t r ↦ fam3RawGap t (2 * t 1 + r)) fam3_tail_match
  rw [hzig, htail, fam3Rat_def]
  simp only [specsRat, LinSegSpec.openRat, LinSegSpec.closedRat, fam3ZigEvenSpec, fam3ZigOddSpec,
    fam3Specs, fam3ZigV0, fam3V0, fam3V1, fam3V2, fam3V3, fam3V4, fam3V5, add_assoc]

end Papers.arxiv_2212_02700
