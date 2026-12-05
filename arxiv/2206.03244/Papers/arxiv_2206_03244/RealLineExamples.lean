module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.FractalExamples

import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Nth

/-!
# Example 4.5 & Remark 4.6: Pointwise, Non-Strict Attractors on the Real Line `ℝ`

This module formalizes Example 4.5 and Remark 4.6 of Magdalena Nowak,
*Pointwise attractors which are not strict* (`arXiv:2206.03244v1`), building on
`RetractAttractors` and `FractalExamples`:

1. **Example 4.5 (`\label{ex_RR}`, disjoint unions of closed intervals and singletons in `ℝ`)**:
   - `realIntervalRetraction` and `isPointwiseAttractor_realIcc`: every nonempty closed interval
     `Set.Icc a b` (`a ≤ b`) is a continuous retract of `ℝ` and a pointwise attractor on `ℝ`.
   - `exists_ifs_real_interval_singleton_union`: gluing constant maps on `(-∞, c_0]` and
     `[d_{m-1}, +∞)`, the identity on each `[c_k, d_k]`, and `intervalQuadALR` on each gap
     `[d_k, c_{k+1}]` produces an ALR-map on `ℝ` fixing `A = ⋃ k, [c_k, d_k]` (`m ≥ 2`), so
     Theorem 4.2 (`exists_ifs_of_retract_union`) yields a finite IFS on `ℝ` for which `A` is a
     pointwise, non-strict attractor with global basin `Set.univ`.
2. **Remark 4.6 (Simplified clamping ALR-map on a single gap `[a₁, b₁]`)**:
   - `realClampALR`: continuous map clamping `(-∞, a₁]` to `a₁`, `[b₁, +∞)` to `b₁`, and acting as
     `intervalQuadALR a₁ b₁ hab` on `[a₁, b₁]`, with `fixedPoints = {a₁, b₁}`.
   - `exists_ifs_real_clamped_interval_union`: for `A` as in Example 4.5 (`m ≥ 2`), inserting
     `φ := realClampALR (d 0) (c 1)` into `W_tot := retractUnionIFS Finset.univ r W` yields a
     pointwise, non-strict attractor with global basin `Set.univ` because `φ (w x) ∈ {d 0, c 1} ⊆ A`
     for every `w ∈ W_tot` and `x : ℝ`.

## Main declarations

- `Papers.arxiv_2206_03244.realIntervalRetraction`,
  `Papers.arxiv_2206_03244.isPointwiseAttractor_realIcc`,
  `Papers.arxiv_2206_03244.exists_ifs_real_interval_singleton_union`
- `Papers.arxiv_2206_03244.realClampALR`,
  `Papers.arxiv_2206_03244.isALRMap_realClampALR`,
  `Papers.arxiv_2206_03244.fixedPoints_realClampALR`,
  `Papers.arxiv_2206_03244.exists_ifs_real_clamped_interval_union`

## Source correspondence

- `arXiv:2206.03244v1`, Section 4:
  - Example 4.5: `realIntervalRetraction`, `isPointwiseAttractor_realIcc`,
    `exists_ifs_real_interval_singleton_union`.
  - Remark 4.6: `realClampALR`, `isALRMap_realClampALR`, `fixedPoints_realClampALR`,
    `exists_ifs_real_clamped_interval_union`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2206_03244

section RealLineExamples

/-- Continuous clamping retraction `x ↦ max a (min b x)` of `ℝ` onto `Set.Icc a b` (`a ≤ b`). -/
def realIntervalRetraction (a b : ℝ) (_hab : a ≤ b) : C(ℝ, ℝ) where
  toFun x := max a (min b x)
  continuous_toFun := by fun_prop

@[simp, grind =]
lemma realIntervalRetraction_apply (a b : ℝ) (hab : a ≤ b) (x : ℝ) :
    realIntervalRetraction a b hab x = max a (min b x) :=
  rfl

lemma isContinuousRetractionOnto_realIntervalRetraction (a b : ℝ) (hab : a ≤ b) :
    IsContinuousRetractionOnto (realIntervalRetraction a b hab) (Icc a b) := by
  refine ⟨fun x ↦ ⟨le_max_left a _, max_le hab (min_le_left b x)⟩, fun x hx ↦ ?_⟩
  simp [min_eq_right hx.2, max_eq_right hx.1]

/-- Every nonempty compact real interval `Set.Icc a b` (`a ≤ b`) is a pointwise attractor of a
finite IFS on `ℝ`. -/
lemma isPointwiseAttractor_realIcc (a b : ℝ) (hab : a ≤ b) :
    let A : NonemptyCompacts ℝ := ⟨⟨Icc a b, isCompact_Icc⟩, nonempty_Icc.mpr hab⟩
    ∃ W : Finset C(ℝ, ℝ), IsPointwiseAttractor W A := by
  classical
  intro A
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hA_eq : A = ({a} : NonemptyCompacts ℝ) := by
      ext x; change x ∈ Icc a a ↔ x = a; simp
    rw [hA_eq]
    exact ⟨{ContinuousMap.const ℝ a}, isPointwiseAttractor_singleton_const a⟩
  · let r := realIntervalRetraction a b hab
    let f₀ : C(ℝ, ℝ) :=
      ⟨fun x ↦ (r x + a) / 2, ((r.continuous.add continuous_const).div_const 2)⟩
    let f₁ : C(ℝ, ℝ) :=
      ⟨fun x ↦ (r x + b) / 2, ((r.continuous.add continuous_const).div_const 2)⟩
    let W : Finset C(ℝ, ℝ) := {f₀, f₁}
    have hr_lip : ∀ x y : ℝ, |r x - r y| ≤ |x - y| := by
      intro x y
      simp only [r, realIntervalRetraction_apply]
      have hmin : |min b x - min b y| ≤ |x - y| := by
        rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
        · simp [min_eq_left hbx, min_eq_left hby]
        · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · rw [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · simp [min_eq_right hxb, min_eq_right hyb]
      rcases le_total a (min b x) with hax | hxa <;> rcases le_total a (min b y) with hay | hya
      · rw [max_eq_right hax, max_eq_right hay]; exact hmin
      · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (by linarith)]
        linarith [le_abs_self (min b x - min b y)]
      · rw [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (by linarith)]
        have h1 : min b y - min b x ≤ |min b x - min b y| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      · simp [max_eq_left hxa, max_eq_left hya]
    have hcontr : ∀ f ∈ W, ∃ q : NNReal, ContractingWith q f := by
      intro f hf
      rw [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · refine ⟨(1 / 2 : NNReal), ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩⟩
        rw [Real.dist_eq, Real.dist_eq]
        change |(r x + a) / 2 - (r y + a) / 2| ≤ ((1 / 2 : NNReal) : ℝ) * |x - y|
        rw [show (r x + a) / 2 - (r y + a) / 2 = (r x - r y) / 2 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        linarith [hr_lip x y]
      · refine ⟨(1 / 2 : NNReal), ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩⟩
        rw [Real.dist_eq, Real.dist_eq]
        change |(r x + b) / 2 - (r y + b) / 2| ≤ ((1 / 2 : NNReal) : ℝ) * |x - y|
        rw [show (r x + b) / 2 - (r y + b) / 2 = (r x - r y) / 2 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        linarith [hr_lip x y]
    have hinv : ifsSetOp W (A : Set ℝ) = (A : Set ℝ) := by
      ext x
      simp only [A]
      rw [mem_ifsSetOp_iff]
      constructor
      · rintro ⟨f, hf, y, hy, rfl⟩
        have hry : r y = y := (isContinuousRetractionOnto_realIntervalRetraction a b hab).2 y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · change (r y + a) / 2 ∈ Icc a b; rw [hry]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · change (r y + b) / 2 ∈ Icc a b; rw [hry]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · intro hx
        rcases le_or_gt x ((a + b) / 2) with hle | hgt
        · refine ⟨f₀, Finset.mem_insert_self _ _, 2 * x - a,
            ⟨by linarith [hx.1], by linarith⟩, ?_⟩
          have hry : r (2 * x - a) = 2 * x - a :=
            (isContinuousRetractionOnto_realIntervalRetraction a b hab).2 _
              ⟨by linarith [hx.1], by linarith⟩
          change (r (2 * x - a) + a) / 2 = x; rw [hry]; ring
        · refine ⟨f₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), 2 * x - b,
            ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
          have hry : r (2 * x - b) = 2 * x - b :=
            (isContinuousRetractionOnto_realIntervalRetraction a b hab).2 _
              ⟨by linarith, by linarith [hx.2]⟩
          change (r (2 * x - b) + b) / 2 = x; rw [hry]; ring
    exact ⟨W, (isStrictAttractor_of_contracting_of_ifsSetOp_eq
      (Finset.insert_nonempty _ _) hcontr hinv).1.isPointwiseAttractor⟩

private lemma sorted_intervals_d_lt_c {m : ℕ} (c d : Fin m → ℝ)
    (hcd : ∀ k : Fin m, c k ≤ d k)
    (hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, d k < c ⟨k.1 + 1, hk⟩)
    {k₁ k₂ : Fin m} (hlt : k₁.1 < k₂.1) : d k₁ < c k₂ := by
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_lt hlt
  induction k generalizing k₂ with
  | zero =>
    have hlt1 : k₁.1 + 1 < m := by have := k₂.2; omega
    have hk2 : k₂ = ⟨k₁.1 + 1, hlt1⟩ := Fin.ext (by omega)
    rw [hk2]; exact hgap k₁ hlt1
  | succ k ih =>
    have hmid : k₁.1 + k + 1 < m := by have := k₂.2; omega
    have hlt2 : k₁.1 + k + 1 + 1 < m := by have := k₂.2; omega
    have h1 := ih (k₂ := ⟨k₁.1 + k + 1, hmid⟩) (by dsimp; omega) rfl
    have h2 : c ⟨k₁.1 + k + 1, hmid⟩ ≤ d ⟨k₁.1 + k + 1, hmid⟩ := hcd _
    have h3 : d ⟨k₁.1 + k + 1, hmid⟩ < c ⟨k₁.1 + k + 1 + 1, hlt2⟩ := hgap _ hlt2
    have hk2 : k₂ = ⟨k₁.1 + k + 1 + 1, hlt2⟩ := Fin.ext (by omega)
    rw [hk2]; linarith

private lemma sorted_intervals_c_le_c {m : ℕ} (c d : Fin m → ℝ)
    (hcd : ∀ k : Fin m, c k ≤ d k)
    (hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, d k < c ⟨k.1 + 1, hk⟩)
    {k₁ k₂ : Fin m} (hle : k₁.1 ≤ k₂.1) : c k₁ ≤ c k₂ := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact le_of_eq (congrArg c (Fin.ext heq))
  · exact (hcd k₁).trans (sorted_intervals_d_lt_c c d hcd hgap hlt).le

private lemma sorted_intervals_d_le_d {m : ℕ} (c d : Fin m → ℝ)
    (hcd : ∀ k : Fin m, c k ≤ d k)
    (hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, d k < c ⟨k.1 + 1, hk⟩)
    {k₁ k₂ : Fin m} (hle : k₁.1 ≤ k₂.1) : d k₁ ≤ d k₂ := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact le_of_eq (congrArg d (Fin.ext heq))
  · exact (sorted_intervals_d_lt_c c d hcd hgap hlt).le.trans (hcd k₂)

/-- **Example 4.5**: Every finite disjoint union `A = ⋃_{k=0}^{m-1} [c_k, d_k]`
(`m ≥ 2`, `c_k ≤ d_k < c_{k+1}`) of closed intervals and singletons in `ℝ` admits a finite IFS `F`
on `ℝ` for which `A` is a pointwise attractor with global basin `Set.univ`, yet `A` is not a
strict attractor. -/
theorem exists_ifs_real_interval_singleton_union
    {m : ℕ} (hm : 2 ≤ m) (c d : Fin m → ℝ)
    (hcd : ∀ k : Fin m, c k ≤ d k)
    (hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, d k < c ⟨k.1 + 1, hk⟩) :
    let A_k : Fin m → NonemptyCompacts ℝ := fun k ↦
      ⟨⟨Icc (c k) (d k), isCompact_Icc⟩, nonempty_Icc.mpr (hcd k)⟩
    let A := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ A_k
    ∃ F : Finset C(ℝ, ℝ),
      pointwiseBasin F A = univ ∧ IsPointwiseAttractor F A ∧ ¬ IsStrictAttractor F A := by
  classical
  intro A_k A
  let k0 : Fin m := ⟨0, by omega⟩
  let klast : Fin m := ⟨m - 1, by omega⟩
  let ι : Type := Unit ⊕ Unit ⊕ Fin m ⊕ Fin (m - 1)
  let gapL : Fin (m - 1) → Fin m := fun j ↦ ⟨j.1, by omega⟩
  let gapR : Fin (m - 1) → Fin m := fun j ↦ ⟨j.1 + 1, by omega⟩
  have hgap_j : ∀ j : Fin (m - 1), d (gapL j) < c (gapR j) := fun j ↦
    hgap (gapL j) (by have := j.2; dsimp [gapL]; omega)
  let X_fam : ι → Set ℝ := fun
    | Sum.inl () => Iic (c k0)
    | Sum.inr (Sum.inl ()) => Ici (d klast)
    | Sum.inr (Sum.inr (Sum.inl k)) => Icc (c k) (d k)
    | Sum.inr (Sum.inr (Sum.inr j)) => Icc (d (gapL j)) (c (gapR j))
  let φ_fam : ∀ i : ι, X_fam i → X_fam i := fun
    | Sum.inl () => fun _ ↦ ⟨c k0, le_rfl⟩
    | Sum.inr (Sum.inl ()) => fun _ ↦ ⟨d klast, le_rfl⟩
    | Sum.inr (Sum.inr (Sum.inl _)) => id
    | Sum.inr (Sum.inr (Sum.inr j)) =>
        intervalQuadALR (d (gapL j)) (c (gapR j)) (hgap_j j)
  have hcov : (⋃ i, X_fam i) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases le_or_gt x (c k0) with hx0 | hx0
    · exact ⟨Sum.inl (), hx0⟩
    · by_cases hlast : d klast ≤ x
      · exact ⟨Sum.inr (Sum.inl ()), hlast⟩
      · push Not at hlast
        have hstep : ∀ p : ℕ, (hp : p < m) → x < d ⟨p, hp⟩ →
            ∃ i : ι, x ∈ X_fam i := by
          intro p
          induction p with
          | zero => intro hp hxp; exact ⟨Sum.inr (Sum.inr (Sum.inl k0)), ⟨hx0.le, hxp.le⟩⟩
          | succ p ih =>
            intro hp hxp
            have hp' : p < m := Nat.lt_of_succ_lt hp
            rcases lt_or_ge x (d ⟨p, hp'⟩) with hlt_p | hge_p
            · exact ih hp' hlt_p
            · rcases le_or_gt x (c ⟨p + 1, hp⟩) with hle_c | hgt_c
              · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨p, by omega⟩)), ⟨hge_p, hle_c⟩⟩
              · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨p + 1, hp⟩)), ⟨hgt_c.le, hxp.le⟩⟩
        exact hstep (m - 1) (by omega) hlast
  have hcl : ∀ i : ι, IsClosed (((↑) : ⋃ k, X_fam k → ℝ) ⁻¹' X_fam i) := by
    intro i
    rcases i with ⟨⟩ | ⟨⟩ | k | j
    · exact isClosed_Iic.preimage continuous_subtype_val
    · exact isClosed_Ici.preimage continuous_subtype_val
    · exact isClosed_Icc.preimage continuous_subtype_val
    · exact isClosed_Icc.preimage continuous_subtype_val
  have hatt : ∀ i : ι, IsAttractingMap (φ_fam i) := by
    intro i
    rcases i with ⟨⟩ | ⟨⟩ | k | j
    · refine ⟨continuous_const, fun z ↦ ⟨⟨c k0, le_rfl⟩, rfl, ?_⟩⟩
      have hev : ∀ n ≥ 1, (φ_fam (Sum.inl ()))^[n] z = ⟨c k0, le_rfl⟩ := by
        intro n hn; cases n with | zero => omega | succ k => rw [iterate_succ_apply']
      exact tendsto_atTop_of_eventually_const hev
    · refine ⟨continuous_const, fun z ↦ ⟨⟨d klast, le_rfl⟩, rfl, ?_⟩⟩
      have hev : ∀ n ≥ 1, (φ_fam (Sum.inr (Sum.inl ())))^[n] z = ⟨d klast, le_rfl⟩ := by
        intro n hn; cases n with | zero => omega | succ k => rw [iterate_succ_apply']
      exact tendsto_atTop_of_eventually_const hev
    · exact isAttractingMap_id
    · exact (isALRMap_intervalQuadALR (d (gapL j)) (c (gapR j)) (hgap_j j)).isAttractingMap
  have hfix_piece : ∀ i : ι, ∀ x (hi : x ∈ X_fam i),
      (∃ j : ι, j ≠ i ∧ x ∈ X_fam j) → (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) := by
    intro i x hi ⟨j, hji, hj⟩
    rcases i with ⟨⟩ | ⟨⟩ | k | g
    · simp only [X_fam, mem_Iic] at hi
      have hx_eq : x = c k0 := by
        rcases j with ⟨⟩ | ⟨⟩ | k₂ | g₂
        · exact False.elim (hji rfl)
        · simp only [X_fam, mem_Ici] at hj
          have : c k0 ≤ d klast :=
            (hcd k0).trans (sorted_intervals_d_le_d c d hcd hgap (by dsimp [k0, klast]; omega))
          linarith
        · simp only [X_fam, mem_Icc] at hj
          have := sorted_intervals_c_le_c c d hcd hgap (by dsimp [k0]; omega : k0.1 ≤ k₂.1)
          linarith [hj.1]
        · simp only [X_fam, mem_Icc] at hj
          have : c k0 ≤ d (gapL g₂) :=
            (hcd k0).trans (sorted_intervals_d_le_d c d hcd hgap (by dsimp [k0, gapL]; omega))
          linarith [hj.1]
      exact Subtype.ext hx_eq.symm
    · simp only [X_fam, mem_Ici] at hi
      have hx_eq : x = d klast := by
        rcases j with ⟨⟩ | ⟨⟩ | k₂ | g₂
        · simp only [X_fam, mem_Iic] at hj
          have : c k0 ≤ d klast :=
            (hcd k0).trans (sorted_intervals_d_le_d c d hcd hgap (by dsimp [k0, klast]; omega))
          linarith
        · exact False.elim (hji rfl)
        · simp only [X_fam, mem_Icc] at hj
          have := sorted_intervals_d_le_d c d hcd hgap (by dsimp [klast]; omega : k₂.1 ≤ klast.1)
          linarith [hj.2]
        · simp only [X_fam, mem_Icc] at hj
          have : c (gapR g₂) ≤ d klast :=
            (sorted_intervals_c_le_c c d hcd hgap
              (by dsimp [gapR, klast]; omega : (gapR g₂).1 ≤ klast.1)).trans (hcd klast)
          linarith [hj.2]
      exact Subtype.ext hx_eq.symm
    · rfl
    · simp only [X_fam, mem_Icc] at hi
      have hx_end : x = d (gapL g) ∨ x = c (gapR g) := by
        rcases j with ⟨⟩ | ⟨⟩ | k₂ | g₂
        · simp only [X_fam, mem_Iic] at hj
          have : c k0 ≤ d (gapL g) :=
            (hcd k0).trans (sorted_intervals_d_le_d c d hcd hgap (by dsimp [k0, gapL]; omega))
          left; linarith [hi.1]
        · simp only [X_fam, mem_Ici] at hj
          have : c (gapR g) ≤ d klast :=
            (sorted_intervals_c_le_c c d hcd hgap
              (by dsimp [gapR, klast]; omega : (gapR g).1 ≤ klast.1)).trans (hcd klast)
          right; linarith [hi.2]
        · simp only [X_fam, mem_Icc] at hj
          rcases le_or_gt k₂.1 g.1 with hle | hgt
          · have := sorted_intervals_d_le_d c d hcd hgap
              (show (k₂ : Fin m).1 ≤ (gapL g).1 from hle)
            left; linarith [hi.1, hj.2]
          · have := sorted_intervals_c_le_c c d hcd hgap
              (by dsimp [gapR]; omega : (gapR g).1 ≤ k₂.1)
            right; linarith [hi.2, hj.1]
        · simp only [X_fam, mem_Icc] at hj
          have hg_ne : g₂ ≠ g := fun h ↦ hji (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) h)
          rcases Nat.lt_trichotomy g.1 g₂.1 with hlt' | heq | hgt'
          · have := (sorted_intervals_c_le_c c d hcd hgap
              (by dsimp [gapR, gapL]; omega : (gapR g).1 ≤ (gapL g₂).1)).trans (hcd (gapL g₂))
            right; linarith [hi.2, hj.1]
          · exact False.elim (hg_ne (Fin.ext heq.symm))
          · have := (sorted_intervals_c_le_c c d hcd hgap
              (by dsimp [gapR, gapL]; omega : (gapR g₂).1 ≤ (gapL g).1)).trans (hcd (gapL g))
            left; linarith [hi.1, hj.2]
      change (⟨x, hi⟩ : Icc (d (gapL g)) (c (gapR g))) ∈
        fixedPoints (⇑(intervalQuadALR (d (gapL g)) (c (gapR g)) (hgap_j g)))
      rw [fixedPoints_intervalQuadALR]
      rcases hx_end with h1 | h2
      · left; exact Subtype.ext h1
      · right; exact Subtype.ext h2
  have hinter : ∀ i j : ι, i ≠ j → ∀ x (hi : x ∈ X_fam i) (hj : x ∈ X_fam j),
      (⟨x, hi⟩ : X_fam i) ∈ fixedPoints (φ_fam i) ∧
        (⟨x, hj⟩ : X_fam j) ∈ fixedPoints (φ_fam j) := fun i j hij x hi hj ↦
    ⟨hfix_piece i x hi ⟨j, hij.symm, hj⟩, hfix_piece j x hj ⟨i, hij, hi⟩⟩
  let g0 : Fin (m - 1) := ⟨0, by omega⟩
  let e : (⋃ i, X_fam i) ≃ₜ ℝ := (Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ ℝ)
  have halr_raw := isALRMap_gluedMap_of_finite_isClosed X_fam φ_fam hcl hatt hinter
    (i₀ := Sum.inr (Sum.inr (Sum.inr g0)))
    (isALRMap_intervalQuadALR (d (gapL g0)) (c (gapR g0)) (hgap_j g0)).hasLocalRepellor
  have halr := (isALRMap_conj_iff e).mpr halr_raw
  let φ : C(ℝ, ℝ) := ⟨e ∘ gluedMap X_fam φ_fam ∘ e.symm, halr.continuous⟩
  have hfix_φ : fixedPoints (⇑φ) = ⋃ k : Fin m, (A_k k : Set ℝ) := by
    simp only [A_k]
    change fixedPoints (e ∘ gluedMap X_fam φ_fam ∘ e.symm) = ⋃ k : Fin m, Icc (c k) (d k)
    rw [fixedPoints_conj, gluedMap_fixedPoints X_fam φ_fam hinter]
    ext x
    simp only [mem_image, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨w, hw, ⟨i, hi, hfix_i⟩, rfl⟩
      have he_w : e ⟨w, mem_iUnion.mpr hw⟩ = w := rfl
      rw [he_w]
      rcases i with ⟨⟩ | ⟨⟩ | k | g
      · have hw_eq : c k0 = w := congrArg Subtype.val hfix_i.eq
        rw [← hw_eq]; exact ⟨k0, left_mem_Icc.mpr (hcd k0)⟩
      · have hw_eq : d klast = w := congrArg Subtype.val hfix_i.eq
        rw [← hw_eq]; exact ⟨klast, right_mem_Icc.mpr (hcd klast)⟩
      · exact ⟨k, hi⟩
      · change (⟨w, hi⟩ : Icc (d (gapL g)) (c (gapR g))) ∈
          fixedPoints (⇑(intervalQuadALR (d (gapL g)) (c (gapR g)) (hgap_j g))) at hfix_i
        rw [fixedPoints_intervalQuadALR] at hfix_i
        rcases hfix_i with h1 | h2
        · have hw_eq : w = d (gapL g) := congrArg Subtype.val h1
          rw [hw_eq]; exact ⟨gapL g, right_mem_Icc.mpr (hcd _)⟩
        · have hw_eq : w = c (gapR g) := congrArg Subtype.val h2
          rw [hw_eq]; exact ⟨gapR g, left_mem_Icc.mpr (hcd _)⟩
    · rintro ⟨k, hk⟩
      have hxm : x ∈ ⋃ i, X_fam i := by rw [hcov]; exact mem_univ x
      exact ⟨x, mem_iUnion.mp hxm, ⟨Sum.inr (Sum.inr (Sum.inl k)), hk, rfl⟩, rfl⟩
  let : Nonempty (Fin m) := ⟨k0⟩
  have hfix_union : (⋃ k ∈ (Finset.univ : Finset (Fin m)), (A_k k : Set ℝ)) = fixedPoints (⇑φ) := by
    rw [hfix_φ]; simp only [Finset.mem_univ, iUnion_true]
  obtain ⟨F, _, hbasin, hpt, hnot⟩ := exists_ifs_of_retract_union φ halr
    Finset.univ_nonempty A_k hfix_union
    (fun k _ ↦ ⟨realIntervalRetraction (c k) (d k) (hcd k), by
      simp only [A_k]; exact isContinuousRetractionOnto_realIntervalRetraction (c k) (d k) (hcd k)⟩)
    (fun k _ ↦ isPointwiseAttractor_realIcc (c k) (d k) (hcd k))
  exact ⟨F, hbasin, hpt, hnot⟩

/-- **Remark 4.6**: Clamping ALR-map on `ℝ` built from `intervalQuadALR a₁ b₁ hab` on `[a₁, b₁]`,
mapping `(-∞, a₁]` constantly to `a₁` and `[b₁, +∞)` constantly to `b₁`. -/
noncomputable def realClampALR (a₁ b₁ : ℝ) (_hab : a₁ < b₁) : C(ℝ, ℝ) where
  toFun x := (max a₁ (min b₁ x) - a₁) ^ 2 / (b₁ - a₁) + a₁
  continuous_toFun := by fun_prop

@[simp, grind =]
lemma realClampALR_apply (a₁ b₁ : ℝ) (hab : a₁ < b₁) (x : ℝ) :
    realClampALR a₁ b₁ hab x = (max a₁ (min b₁ x) - a₁) ^ 2 / (b₁ - a₁) + a₁ :=
  rfl

lemma realClampALR_eq_left {a₁ b₁ : ℝ} (hab : a₁ < b₁) {x : ℝ} (hx : x ≤ a₁) :
    realClampALR a₁ b₁ hab x = a₁ := by
  simp [min_eq_right (hx.trans hab.le), max_eq_left hx]

lemma realClampALR_eq_right {a₁ b₁ : ℝ} (hab : a₁ < b₁) {x : ℝ} (hx : b₁ ≤ x) :
    realClampALR a₁ b₁ hab x = b₁ := by
  have hba : b₁ - a₁ ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [realClampALR_apply, min_eq_left hx, max_eq_right hab.le]
  rw [sq, mul_div_cancel_right₀ _ hba]; ring

lemma realClampALR_eq_of_mem_Icc {a₁ b₁ : ℝ} (hab : a₁ < b₁) {x : ℝ} (hx : x ∈ Icc a₁ b₁) :
    realClampALR a₁ b₁ hab x = (intervalQuadALR a₁ b₁ hab ⟨x, hx⟩ : ℝ) := by
  simp [min_eq_right hx.2, max_eq_right hx.1]

lemma realClampALR_mem_Icc (a₁ b₁ : ℝ) (hab : a₁ < b₁) (x : ℝ) :
    realClampALR a₁ b₁ hab x ∈ Icc a₁ b₁ := by
  let u : Icc a₁ b₁ := ⟨max a₁ (min b₁ x), ⟨le_max_left a₁ _, max_le hab.le (min_le_left b₁ x)⟩⟩
  exact (intervalQuadALR a₁ b₁ hab u).2

/-- The fixed-point set of `realClampALR a₁ b₁ hab` is `{a₁, b₁}`. -/
theorem fixedPoints_realClampALR (a₁ b₁ : ℝ) (hab : a₁ < b₁) :
    fixedPoints (⇑(realClampALR a₁ b₁ hab)) = {a₁, b₁} := by
  ext x
  simp only [mem_fixedPoints_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    have hx_Icc : x ∈ Icc a₁ b₁ := by rw [← hx]; exact realClampALR_mem_Icc a₁ b₁ hab x
    have hx' : (⟨x, hx_Icc⟩ : Icc a₁ b₁) ∈
        fixedPoints (⇑(intervalQuadALR a₁ b₁ hab)) := by
      apply Subtype.ext; rw [← realClampALR_eq_of_mem_Icc hab hx_Icc]; exact hx
    rw [fixedPoints_intervalQuadALR] at hx'
    rcases hx' with h1 | h2
    · left; exact congrArg Subtype.val h1
    · right; exact congrArg Subtype.val h2
  · rintro (rfl | rfl)
    · exact realClampALR_eq_left hab le_rfl
    · exact realClampALR_eq_right hab le_rfl

/-- `realClampALR a₁ b₁ hab` is an ALR-map on `ℝ` with local repellor `b₁`. -/
theorem isALRMap_realClampALR (a₁ b₁ : ℝ) (hab : a₁ < b₁) :
    IsALRMap (⇑(realClampALR a₁ b₁ hab)) := by
  let φ := realClampALR a₁ b₁ hab
  let ψ := intervalQuadALR a₁ b₁ hab
  have hψ_alr := isALRMap_intervalQuadALR a₁ b₁ hab
  have hstep_Icc : ∀ (n : ℕ) (u : Icc a₁ b₁), (⇑φ)^[n] (u : ℝ) = (ψ^[n] u : ℝ) := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ n ih =>
      intro u
      rw [iterate_succ_apply', ih u, iterate_succ_apply']
      exact realClampALR_eq_of_mem_Icc hab (ψ^[n] u).2
  refine ⟨⟨φ.continuous, fun x ↦ ?_⟩, ?_⟩
  · let u₀ : Icc a₁ b₁ := ⟨φ x, realClampALR_mem_Icc a₁ b₁ hab x⟩
    obtain ⟨g, hg_fix, hg_tend⟩ := hψ_alr.isAttractingMap.2 u₀
    refine ⟨(g : ℝ), ?_, ?_⟩
    · change φ (g : ℝ) = (g : ℝ)
      rw [realClampALR_eq_of_mem_Icc hab g.2]
      exact congrArg Subtype.val hg_fix.eq
    · rw [← tendsto_add_atTop_iff_nat 1]
      have heq : (fun n ↦ (⇑φ)^[n + 1] x) = fun n ↦ (ψ^[n] u₀ : ℝ) := by
        ext1 n; rw [iterate_succ_apply]; exact hstep_Icc n u₀
      rw [heq]
      exact (continuous_subtype_val.tendsto g).comp hg_tend
  · obtain ⟨u_seq, _, hu_tend, hu0_nfix, hu_step⟩ :=
      isLocalRepellor_right_intervalQuadALR a₁ b₁ hab
    refine ⟨b₁, fun n ↦ (u_seq n : ℝ), realClampALR_eq_right hab le_rfl, ?_, ?_, ?_⟩
    · exact (continuous_subtype_val.tendsto _).comp hu_tend
    · intro hfix
      have h1 : (⟨u_seq 0, (u_seq 0).2⟩ : Icc a₁ b₁) ∈ fixedPoints (⇑ψ) := by
        apply Subtype.ext; rw [← realClampALR_eq_of_mem_Icc hab (u_seq 0).2]; exact hfix
      exact hu0_nfix h1
    · intro n
      rw [realClampALR_eq_of_mem_Icc hab (u_seq (n + 1)).2]
      exact congrArg Subtype.val (hu_step n)

/-- **Remark 4.6**: For `A = ⋃_{k=0}^{m-1} [c_k, d_k]` (`m ≥ 2`) as in Example 4.5, using the
single clamping ALR-map `φ := realClampALR (d 0) (c 1)` on the first gap `[d 0, c 1]` together with
`W_tot := retractUnionIFS Finset.univ r W` yields `F := insert φ W_tot` such that `φ (w x) ∈
{d 0, c 1} ⊆ A` for every `w ∈ W_tot` and `x : ℝ`, and `A` is a pointwise, non-strict attractor
with global basin `Set.univ`. -/
theorem exists_ifs_real_clamped_interval_union
    {m : ℕ} (hm : 2 ≤ m) (c d : Fin m → ℝ)
    (hcd : ∀ k : Fin m, c k ≤ d k)
    (hgap : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, d k < c ⟨k.1 + 1, hk⟩) :
    let A_k : Fin m → NonemptyCompacts ℝ := fun k ↦
      ⟨⟨Icc (c k) (d k), isCompact_Icc⟩, nonempty_Icc.mpr (hcd k)⟩
    let A := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ A_k
    let φ := realClampALR (d ⟨0, by omega⟩) (c ⟨1, by omega⟩) (hgap ⟨0, by omega⟩ (by dsimp; omega))
    ∃ F : Finset C(ℝ, ℝ),
      φ ∈ F ∧ pointwiseBasin F A = univ ∧ IsPointwiseAttractor F A ∧ ¬ IsStrictAttractor F A := by
  classical
  intro A_k A φ
  let k0 : Fin m := ⟨0, by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  let : Nonempty (Fin m) := ⟨k0⟩
  have hgap01 : d k0 < c k1 := hgap k0 (by dsimp [k0]; omega)
  let r : Fin m → C(ℝ, ℝ) := fun k ↦ realIntervalRetraction (c k) (d k) (hcd k)
  have hr_onto : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      IsContinuousRetractionOnto (r k) (A_k k : Set ℝ) := fun k _ ↦ by
    simp only [A_k]; exact isContinuousRetractionOnto_realIntervalRetraction (c k) (d k) (hcd k)
  have hW_ex : ∀ k : Fin m, ∃ W : Finset C(ℝ, ℝ), IsPointwiseAttractor W (A_k k) := fun k ↦
    isPointwiseAttractor_realIcc (c k) (d k) (hcd k)
  let W : Fin m → Finset C(ℝ, ℝ) := fun k ↦ (hW_ex k).choose
  have hW_att : ∀ k ∈ (Finset.univ : Finset (Fin m)), IsPointwiseAttractor (W k) (A_k k) :=
    fun k _ ↦ (hW_ex k).choose_spec
  let W_tot := retractUnionIFS Finset.univ r W
  have hlem := isPointwiseAttractor_retractUnionIFS Finset.univ_nonempty r W A_k hr_onto hW_att
  have hW_ne : W_tot.Nonempty :=
    retractUnionIFS_nonempty Finset.univ_nonempty fun k _ ↦ (hW_att k (Finset.mem_univ k)).nonempty
  have hA_coe : (A : Set ℝ) = ⋃ k : Fin m, (A_k k : Set ℝ) := by
    change ((Finset.univ.sup' Finset.univ_nonempty A_k : NonemptyCompacts ℝ) : Set ℝ) = _
    rw [coe_finset_sup']
    simp only [Finset.mem_univ, iUnion_true]
  have hφ_on_A : ∀ y ∈ (A : Set ℝ), φ y ∈ ({d k0, c k1} : Set ℝ) := by
    intro y hy
    rw [hA_coe, mem_iUnion] at hy
    obtain ⟨k, hk⟩ := hy
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · have hkeq : k = k0 := Fin.ext hk0
      rw [hkeq] at hk; left; exact realClampALR_eq_left hgap01 hk.2
    · have hc_le : c k1 ≤ y :=
        (sorted_intervals_c_le_c c d hcd hgap (by dsimp [k1]; omega : k1.1 ≤ k.1)).trans hk.1
      right; exact realClampALR_eq_right hgap01 hc_le
  have hend_sub : ({d k0, c k1} : Set ℝ) ⊆ (A : Set ℝ) := by
    rintro y (rfl | rfl)
    · rw [hA_coe]; exact mem_iUnion.mpr ⟨k0, right_mem_Icc.mpr (hcd k0)⟩
    · rw [hA_coe]; exact mem_iUnion.mpr ⟨k1, left_mem_Icc.mpr (hcd k1)⟩
  have hφ_w : ∀ w ∈ W_tot, ∀ x : ℝ, φ (w x) ∈ (A : Set ℝ) := fun w hw x ↦
    hend_sub (hφ_on_A (w x) (hlem.2.2 (mem_ifsSetOp_iff.mpr ⟨w, hw, x, mem_univ x, rfl⟩)))
  let F : Finset C(ℝ, ℝ) := insert φ W_tot
  have hF_ne : F.Nonempty := Finset.insert_nonempty φ W_tot
  have hbasin : pointwiseBasin F A = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_pointwiseBasin_iff_of_nonempty hF_ne]
    rw [← tendsto_add_atTop_iff_nat 1]
    have hsub : ∀ n : ℕ,
        (ifsPointOrbit hW_ne x (n + 1) : Set ℝ) ⊆ (ifsPointOrbit hF_ne x (n + 1) : Set ℝ) ∧
        (ifsPointOrbit hF_ne x (n + 1) : Set ℝ) ⊆
          ((ifsPointOrbit hW_ne x (n + 1) ⊔ A ⊔
            ({(⇑φ)^[n + 1] x} : NonemptyCompacts ℝ) : NonemptyCompacts ℝ) : Set ℝ) := by
      intro n
      refine ⟨?_, ?_⟩
      · simp only [coe_ifsPointOrbit]
        exact ifsSetOp_iterate_mono_family (Finset.subset_insert φ W_tot) (n + 1) {x}
      · induction n with
        | zero =>
          rw [coe_ifsPointOrbit, zero_add, ifsSetOp_iterate_succ, ifsSetOp_iterate_zero,
            ifsSetOp_insert]
          simp only [NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton]
          rintro y (⟨_, rfl, rfl⟩ | hy)
          · right; rfl
          · left; left; rwa [coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_iterate_zero]
        | succ n ih =>
          rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, ifsSetOp_insert]
          rintro y (⟨z, hz, rfl⟩ | hyW)
          · have hz' := ih (by rw [coe_ifsPointOrbit]; exact hz)
            simp only [NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton, mem_union,
              mem_singleton_iff] at hz' ⊢
            rcases hz' with (hzW | hzA) | rfl
            · rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hzW
              obtain ⟨w, hw, u, _, rfl⟩ := hzW
              left; right; exact hφ_w w hw u
            · left; right; exact hend_sub (hφ_on_A z hzA)
            · right; exact (iterate_succ_apply' (⇑φ) (n + 1) x).symm
          · rw [mem_ifsSetOp_iff] at hyW
            obtain ⟨w, hw, z, _, rfl⟩ := hyW
            left; right; exact hlem.2.2 (mem_ifsSetOp_iff.mpr ⟨w, hw, z, mem_univ z, rfl⟩)
    have hW_tend : Tendsto (fun n ↦ ifsPointOrbit hW_ne x (n + 1)) atTop (𝓝 A) :=
      ((mem_pointwiseBasin_iff_of_nonempty hW_ne).mp (hlem.1 ▸ mem_univ x)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨g, hg_fix, hg_tend⟩ := (isALRMap_realClampALR _ _ hgap01).isAttractingMap.2 x
    have hgA : ({g} : NonemptyCompacts ℝ) ≤ A := by
      rw [← SetLike.coe_subset_coe, NonemptyCompacts.coe_singleton, singleton_subset_iff]
      have hg' : g ∈ ({d k0, c k1} : Set ℝ) := by
        rw [← fixedPoints_realClampALR _ _ hgap01]; exact hg_fix
      exact hend_sub hg'
    have hright_tend : Tendsto (fun n ↦
        ifsPointOrbit hW_ne x (n + 1) ⊔ A ⊔ ({(⇑φ)^[n + 1] x} : NonemptyCompacts ℝ))
        atTop (𝓝 (A ⊔ A ⊔ ({g} : NonemptyCompacts ℝ))) :=
      tendsto_sup_nonemptyCompacts
        (tendsto_sup_nonemptyCompacts hW_tend tendsto_const_nhds)
        (NonemptyCompacts.continuous_singleton.continuousAt.tendsto.comp
          (hg_tend.comp (tendsto_add_atTop_nat 1)))
    rw [sup_idem, sup_of_le_left hgA] at hright_tend
    exact tendsto_nonemptyCompacts_squeeze
      (fun n ↦ (hsub n).1) (fun n ↦ (hsub n).2) hW_tend hright_tend
  refine ⟨F, Finset.mem_insert_self φ W_tot, hbasin,
    isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin, ?_⟩
  obtain ⟨u_seq, _, hu_tend, hu0_nfix, hu_step⟩ :=
    isLocalRepellor_right_intervalQuadALR (d k0) (c k1) hgap01
  have hwit : IsWitnessingSeq (⇑φ) (c k1) (fun n ↦ (u_seq n : ℝ)) := by
    refine ⟨realClampALR_eq_right hgap01 le_rfl,
      (continuous_subtype_val.tendsto _).comp hu_tend, ?_, fun n ↦ ?_⟩
    · intro hfix
      apply hu0_nfix; apply Subtype.ext
      rw [← realClampALR_eq_of_mem_Icc hgap01 (u_seq 0).2]; exact hfix
    · dsimp only
      rw [realClampALR_eq_of_mem_Icc hgap01 (u_seq (n + 1)).2]
      exact congrArg Subtype.val (hu_step n)
  have hu0_not_A : (u_seq 0 : ℝ) ∉ A := by
    intro hu0A
    change (u_seq 0 : ℝ) ∈ (A : Set ℝ) at hu0A
    rw [hA_coe, mem_iUnion] at hu0A
    obtain ⟨k, hk⟩ := hu0A
    apply hu0_nfix; rw [fixedPoints_intervalQuadALR]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · have hkeq : k = k0 := Fin.ext hk0; rw [hkeq] at hk
      left; exact Subtype.ext (le_antisymm hk.2 (u_seq 0).2.1)
    · have hc_le : c k1 ≤ (u_seq 0 : ℝ) :=
        (sorted_intervals_c_le_c c d hcd hgap (by dsimp [k1]; omega : k1.1 ≤ k.1)).trans hk.1
      right; exact Subtype.ext (le_antisymm (u_seq 0).2.2 hc_le)
  exact not_isStrictAttractor_of_isLocalRepellor
    (Finset.mem_insert_self φ W_tot) (hend_sub (Or.inr rfl)) hwit hu0_not_A

end RealLineExamples

end Papers.arxiv_2206_03244
