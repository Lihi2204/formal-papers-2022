module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "The Hausdorff
   dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians", arXiv:2202.08592,
   https://arxiv.org/abs/2202.08592. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2202_08592.FloquetRoots
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotone Floquet Bands and Local-Maximum Band Splitting

Monotone Floquet band decomposition $\mathscr{F}(p) = \{[u, v] \mid p([u, v]) = [-2, 2],\; p
\text{ monotone on } [u, v]\}$ of discrete Schrödinger trace polynomials, interior disjointness,
exact band cardinality, union identity $\bigcup \mathscr{F}(p) = \{|p| \le 2\}$, and
local-maximum band splitting, formalized under standard Lean axioms.

## Main declarations

- `IsMonotoneBand`, `monotoneBandSet`, `mem_monotoneBandSet_iff_strict`,
  `Icc_mem_monotoneBandSet_iff`, `existsUnique_mem_of_mem_monotoneBandSet`: monotone band
  predicate, endpoint and strict-monotonicity characterization, and intermediate-value bijection.
- `four_le_mul_sub_of_mem_monotoneBandSet`, `monotoneBandSet_inter_subsingleton`,
  `finite_monotoneBandSet`, `ncard_monotoneBandSet`, `nonempty_monotoneBandSet`: mean-value
  band length lower bound, non-overlapping interiors, and exact cardinality `#\mathscr{F}(p) = k`.
- `exists_left_band_of_eval_eq_two`, `exists_right_band_of_eval_eq_two`,
  `exists_adjacent_bands_of_eval_eq_two_deriv_eq_zero`, `sUnion_monotoneBandSet`: one-sided
  band continuation, local-maximum band splitting at $p(s) = 2, p'(s) = 0$, and union identity.

## Source correspondence

Corresponds to `gtm2022.tex`:
- Section 2, lines 201–203: `sUnion_monotoneBandSet`, `monotoneBandSet_inter_subsingleton`.
- Section 3, lines 279–284 and 299–307, and Section 4, lines 411–431: `IsMonotoneBand`,
  `monotoneBandSet`, `ncard_monotoneBandSet`, `exists_left_band_of_eval_eq_two`,
  `exists_right_band_of_eval_eq_two`, `exists_adjacent_bands_of_eval_eq_two_deriv_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_08592

open Polynomial

/-! ### 4. Monotone Band Family and Local-Maximum Band Splitting -/

/-- A closed interval $I = [u, v] \subset \mathbb{R}$ is a monotone Floquet band of $p \in
\mathbb{R}[X]$ if $p$ is monotone (increasing or decreasing) on $I$ and $p(I) = [-2, 2]$. -/
def IsMonotoneBand (p : ℝ[X]) (I : Set ℝ) : Prop :=
  (∃ u v : ℝ, u ≤ v ∧ I = Set.Icc u v) ∧
    (MonotoneOn (fun t ↦ p.eval t) I ∨ AntitoneOn (fun t ↦ p.eval t) I) ∧
    (fun t ↦ p.eval t) '' I = Set.Icc (-2 : ℝ) 2

/-- Definitional equality for `IsMonotoneBand`. -/
lemma isMonotoneBand_def (p : ℝ[X]) (I : Set ℝ) :
    IsMonotoneBand p I ↔
      (∃ u v : ℝ, u ≤ v ∧ I = Set.Icc u v) ∧
        (MonotoneOn (fun t ↦ p.eval t) I ∨ AntitoneOn (fun t ↦ p.eval t) I) ∧
        (fun t ↦ p.eval t) '' I = Set.Icc (-2 : ℝ) 2 := Iff.rfl

/-- The family $\mathscr{F}(p)$ of all monotone Floquet bands $[u, v]$ of a polynomial $p$. -/
def monotoneBandSet (p : ℝ[X]) : Set (Set ℝ) :=
  {I : Set ℝ | IsMonotoneBand p I}

/-- Definitional equality for `monotoneBandSet`. -/
lemma monotoneBandSet_def (p : ℝ[X]) :
    monotoneBandSet p = {I : Set ℝ | IsMonotoneBand p I} := by rfl

/-- Membership characterization for `monotoneBandSet`. -/
@[simp, grind =] lemma mem_monotoneBandSet_iff (p : ℝ[X]) (I : Set ℝ) :
    I ∈ monotoneBandSet p ↔ IsMonotoneBand p I := Iff.rfl

private lemma strictMonoOn_of_monotoneOn_Icc_of_ne_const {p : ℝ[X]}
    (hne_const : ∃ a b : ℝ, p.eval a ≠ p.eval b) {u v : ℝ}
    (hmono : MonotoneOn (fun t ↦ p.eval t) (Set.Icc u v)) :
    StrictMonoOn (fun t ↦ p.eval t) (Set.Icc u v) := by
  intro x hx y hy hxy
  by_contra hnot
  have heq : p.eval x = p.eval y := le_antisymm (hmono hx hy hxy.le) (not_lt.mp hnot)
  let q : ℝ[X] := p - Polynomial.C (p.eval x)
  let N : ℕ := q.natDegree + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let f : Fin (N + 1) → ℝ := fun m ↦ x + (m : ℝ) / (N : ℝ) * (y - x)
  have hf_inj : Function.Injective f := fun m₁ m₂ hm ↦ by
    have hsub : ((m₁ : ℝ) - (m₂ : ℝ)) / (N : ℝ) * (y - x) = 0 := by
      dsimp only [f] at hm
      linear_combination hm
    have h1 : ((m₁ : ℝ) - (m₂ : ℝ)) / (N : ℝ) = 0 :=
      (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hxy.ne')
    have h2 : (m₁ : ℝ) - (m₂ : ℝ) = 0 := (div_eq_zero_iff.mp h1).resolve_right hN_pos.ne'
    exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp h2))
  have hf_eval : ∀ m : Fin (N + 1), q.eval (f m) = 0 := fun m ↦ by
    have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    have hdiv0 : 0 ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hdiv1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hm_le
    have hfx : x ≤ f m := by
      dsimp only [f]
      have hprod : 0 ≤ (m : ℝ) / (N : ℝ) * (y - x) := mul_nonneg hdiv0 (sub_nonneg.mpr hxy.le)
      linarith
    have hfy : f m ≤ y := by
      dsimp only [f]
      have hprod : (m : ℝ) / (N : ℝ) * (y - x) ≤ 1 * (y - x) :=
        mul_le_mul_of_nonneg_right hdiv1 (sub_nonneg.mpr hxy.le)
      linarith
    have hfm_mem : f m ∈ Set.Icc u v := ⟨hx.1.trans hfx, hfy.trans hy.2⟩
    have hpx : p.eval (f m) = p.eval x :=
      le_antisymm ((hmono hfm_mem hy hfy).trans_eq heq.symm) (hmono hx hfm_mem hfx)
    simp [q, hpx]
  have hq0 : q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hf_inj hf_eval
    (by simp [N])
  have hp_const : p = Polynomial.C (p.eval x) := sub_eq_zero.mp hq0
  obtain ⟨a, b, hab⟩ := hne_const
  exact hab (by rw [hp_const]; simp)

/-- Sharp endpoint and strict-monotonicity characterization of every band `I ∈ monotoneBandSet p`:
`I = Set.Icc u v` for unique `u < v`, `|p.eval t| < 2` on `Set.Ioo u v`, and either `p` strictly
increases from `-2` to `2` or strictly decreases from `2` to `-2` on `Set.Icc u v`. -/
theorem mem_monotoneBandSet_iff_strict {p : ℝ[X]} {I : Set ℝ} :
    I ∈ monotoneBandSet p ↔
      ∃ u v : ℝ, u < v ∧ I = Set.Icc u v ∧ (∀ t ∈ Set.Ioo u v, |p.eval t| < 2) ∧
        ((p.eval u = -2 ∧ p.eval v = 2 ∧ StrictMonoOn (fun t ↦ p.eval t) (Set.Icc u v)) ∨
          (p.eval u = 2 ∧ p.eval v = -2 ∧ StrictAntiOn (fun t ↦ p.eval t) (Set.Icc u v))) := by
  constructor
  · rintro ⟨⟨u, v, huv, rfl⟩, hmono, himg⟩
    have hm2 : (-2 : ℝ) ∈ (fun t ↦ p.eval t) '' Set.Icc u v := by rw [himg]; norm_num
    have hp2 : (2 : ℝ) ∈ (fun t ↦ p.eval t) '' Set.Icc u v := by rw [himg]; norm_num
    obtain ⟨a, ha, hpa⟩ := hm2
    obtain ⟨b, hb, hpb⟩ := hp2
    have hab_ne : a ≠ b := fun h ↦ by subst h; linarith
    have huv_lt : u < v := lt_of_le_of_ne huv fun h ↦ hab_ne (by
      subst h; rw [Set.Icc_self] at ha hb; exact ha.trans hb.symm)
    have hne_const : ∃ x y : ℝ, p.eval x ≠ p.eval y := ⟨a, b, by linarith⟩
    rcases hmono with hinc | hdec
    · have hstrict : StrictMonoOn (fun t ↦ p.eval t) (Set.Icc u v) :=
        strictMonoOn_of_monotoneOn_Icc_of_ne_const hne_const hinc
      have hu_mem : u ∈ Set.Icc u v := Set.left_mem_Icc.mpr huv
      have hv_mem : v ∈ Set.Icc u v := Set.right_mem_Icc.mpr huv
      have hpu_ge : -2 ≤ p.eval u := by
        have : p.eval u ∈ (fun t ↦ p.eval t) '' Set.Icc u v := ⟨u, hu_mem, rfl⟩
        rw [himg] at this; exact this.1
      have hpu : p.eval u = -2 := le_antisymm ((hinc hu_mem ha ha.1).trans_eq hpa) hpu_ge
      have hpv_le : p.eval v ≤ 2 := by
        have : p.eval v ∈ (fun t ↦ p.eval t) '' Set.Icc u v := ⟨v, hv_mem, rfl⟩
        rw [himg] at this; exact this.2
      have hpv : p.eval v = 2 := le_antisymm hpv_le (hpb.symm.trans_le (hinc hb hv_mem hb.2))
      refine ⟨u, v, huv_lt, rfl, fun t ht ↦ abs_lt.mpr ⟨?_, ?_⟩, Or.inl ⟨hpu, hpv, hstrict⟩⟩
      · rw [← hpu]; exact hstrict hu_mem ⟨ht.1.le, ht.2.le⟩ ht.1
      · rw [← hpv]; exact hstrict ⟨ht.1.le, ht.2.le⟩ hv_mem ht.2
    · have hmono_neg : MonotoneOn (fun t ↦ (-p).eval t) (Set.Icc u v) := fun x hx y hy hxy ↦ by
        simp only [Polynomial.eval_neg, neg_le_neg_iff]; exact hdec hx hy hxy
      have hne_neg : ∃ x y : ℝ, (-p).eval x ≠ (-p).eval y :=
        ⟨a, b, by simp only [Polynomial.eval_neg, ne_eq, neg_inj]; linarith⟩
      have hstrict_neg := strictMonoOn_of_monotoneOn_Icc_of_ne_const hne_neg hmono_neg
      have hstrict : StrictAntiOn (fun t ↦ p.eval t) (Set.Icc u v) := fun x hx y hy hxy ↦ by
        simpa only [Polynomial.eval_neg, neg_lt_neg_iff] using hstrict_neg hx hy hxy
      have hu_mem : u ∈ Set.Icc u v := Set.left_mem_Icc.mpr huv
      have hv_mem : v ∈ Set.Icc u v := Set.right_mem_Icc.mpr huv
      have hpu_le : p.eval u ≤ 2 := by
        have : p.eval u ∈ (fun t ↦ p.eval t) '' Set.Icc u v := ⟨u, hu_mem, rfl⟩
        rw [himg] at this; exact this.2
      have hpu : p.eval u = 2 := le_antisymm hpu_le (hpb.symm.trans_le (hdec hu_mem hb hb.1))
      have hpv_ge : -2 ≤ p.eval v := by
        have : p.eval v ∈ (fun t ↦ p.eval t) '' Set.Icc u v := ⟨v, hv_mem, rfl⟩
        rw [himg] at this; exact this.1
      have hpv : p.eval v = -2 := le_antisymm ((hdec ha hv_mem ha.2).trans_eq hpa) hpv_ge
      refine ⟨u, v, huv_lt, rfl, fun t ht ↦ abs_lt.mpr ⟨?_, ?_⟩, Or.inr ⟨hpu, hpv, hstrict⟩⟩
      · rw [← hpv]; exact hstrict ⟨ht.1.le, ht.2.le⟩ hv_mem ht.2
      · rw [← hpu]; exact hstrict hu_mem ⟨ht.1.le, ht.2.le⟩ ht.1
  · rintro ⟨u, v, huv_lt, rfl, _, hcases⟩
    rcases hcases with ⟨hpu, hpv, hstrict⟩ | ⟨hpu, hpv, hstrict⟩
    · refine ⟨⟨u, v, huv_lt.le, rfl⟩, Or.inl hstrict.monotoneOn, ?_⟩
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨hpu ▸ hstrict.monotoneOn (Set.left_mem_Icc.mpr huv_lt.le) ht ht.1,
          hpv ▸ hstrict.monotoneOn ht (Set.right_mem_Icc.mpr huv_lt.le) ht.2⟩
      · rw [← hpu, ← hpv]; exact intermediate_value_Icc huv_lt.le p.continuousOn
    · refine ⟨⟨u, v, huv_lt.le, rfl⟩, Or.inr hstrict.antitoneOn, ?_⟩
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨hpv ▸ hstrict.antitoneOn ht (Set.right_mem_Icc.mpr huv_lt.le) ht.2,
          hpu ▸ hstrict.antitoneOn (Set.left_mem_Icc.mpr huv_lt.le) ht ht.1⟩
      · rw [← hpv, ← hpu]; exact intermediate_value_Icc' huv_lt.le p.continuousOn

/-- Explicit characterization of `Set.Icc u v ∈ monotoneBandSet p` with unique endpoints `u < v`. -/
theorem Icc_mem_monotoneBandSet_iff {p : ℝ[X]} {u v : ℝ} :
    Set.Icc u v ∈ monotoneBandSet p ↔
      u < v ∧ ((p.eval u = -2 ∧ p.eval v = 2 ∧ StrictMonoOn (fun t ↦ p.eval t) (Set.Icc u v)) ∨
        (p.eval u = 2 ∧ p.eval v = -2 ∧ StrictAntiOn (fun t ↦ p.eval t) (Set.Icc u v))) := by
  rw [mem_monotoneBandSet_iff_strict]
  constructor
  · rintro ⟨u', v', hu'v', heq, _, hcases⟩
    have huv : u ≤ v := by
      by_contra hgt
      rw [Set.Icc_eq_empty_iff.mpr hgt] at heq
      exact (heq ▸ Set.left_mem_Icc.mpr hu'v'.le : u' ∈ (∅ : Set ℝ))
    obtain ⟨rfl, rfl⟩ := (Set.Icc_eq_Icc_iff huv).mp heq
    exact ⟨hu'v', hcases⟩
  · rintro ⟨huv, hcases⟩
    refine ⟨u, v, huv, rfl, fun t ht ↦ ?_, hcases⟩
    rcases hcases with ⟨hpu, hpv, hstrict⟩ | ⟨hpu, hpv, hstrict⟩
    · exact abs_lt.mpr ⟨hpu ▸ hstrict (Set.left_mem_Icc.mpr huv.le) ⟨ht.1.le, ht.2.le⟩ ht.1,
        hpv ▸ hstrict ⟨ht.1.le, ht.2.le⟩ (Set.right_mem_Icc.mpr huv.le) ht.2⟩
    · exact abs_lt.mpr ⟨hpv ▸ hstrict ⟨ht.1.le, ht.2.le⟩ (Set.right_mem_Icc.mpr huv.le) ht.2,
        hpu ▸ hstrict (Set.left_mem_Icc.mpr huv.le) ⟨ht.1.le, ht.2.le⟩ ht.1⟩

/-- Every band `I ∈ monotoneBandSet p` takes every target value $y \in [-2, 2]$ at a unique point
of `I`. -/
theorem existsUnique_mem_of_mem_monotoneBandSet {p : ℝ[X]} {I : Set ℝ}
    (hI : I ∈ monotoneBandSet p) {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    ∃! t : ℝ, t ∈ I ∧ p.eval t = y := by
  obtain ⟨u, v, _, rfl, _, hcases⟩ := mem_monotoneBandSet_iff_strict.mp hI
  have himg : (fun t ↦ p.eval t) '' Set.Icc u v = Set.Icc (-2 : ℝ) 2 := hI.2.2
  have hinj : Set.InjOn (fun t ↦ p.eval t) (Set.Icc u v) := by
    rcases hcases with ⟨_, _, hs⟩ | ⟨_, _, hs⟩ <;> exact hs.injOn
  obtain ⟨t, ht, hpt⟩ := himg.symm ▸ hy
  exact ⟨t, ⟨ht, hpt⟩, fun t' ⟨ht', hpt'⟩ ↦ hinj ht' ht (hpt'.trans hpt.symm)⟩

/-- Mean-value length lower bound on any monotone Floquet band: if $|p'(t)| \le B$ on $[u, v] \in
\mathscr{F}(p)$, then $4 \le B (v - u)$. -/
theorem four_le_mul_sub_of_mem_monotoneBandSet {p : ℝ[X]} {u v B : ℝ}
    (hI : Set.Icc u v ∈ monotoneBandSet p)
    (hB : ∀ t ∈ Set.Icc u v, |(Polynomial.derivative p).eval t| ≤ B) :
    4 ≤ B * (v - u) := by
  obtain ⟨huv, hcases⟩ := Icc_mem_monotoneBandSet_iff.mp hI
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (fun t ↦ p.eval t) huv p.continuousOn
    p.differentiable.differentiableOn
  rw [p.deriv] at hderiv
  have hdiff : |p.eval v - p.eval u| = 4 := by
    rcases hcases with ⟨hpu, hpv, _⟩ | ⟨hpu, hpv, _⟩ <;> rw [hpu, hpv] <;> norm_num
  have hpos : 0 < v - u := sub_pos.mpr huv
  have heq : |(Polynomial.derivative p).eval c| * (v - u) = 4 := by
    rw [hderiv, abs_div, abs_of_pos hpos, hdiff, div_mul_cancel₀ _ hpos.ne']
  nlinarith [hB c ⟨hc.1.le, hc.2.le⟩]

/-- **Non-overlapping of monotone Floquet bands**: any two distinct bands in `monotoneBandSet p`
intersect in at most a single shared endpoint. -/
theorem monotoneBandSet_inter_subsingleton {p : ℝ[X]} {I J : Set ℝ}
    (hI : I ∈ monotoneBandSet p) (hJ : J ∈ monotoneBandSet p) (hne : I ≠ J) :
    (I ∩ J).Subsingleton := by
  obtain ⟨u₁, v₁, huv₁, rfl, hint₁, hc₁⟩ := mem_monotoneBandSet_iff_strict.mp hI
  obtain ⟨u₂, v₂, huv₂, rfl, hint₂, hc₂⟩ := mem_monotoneBandSet_iff_strict.mp hJ
  have h_abs_u₁ : |p.eval u₁| = 2 := by rcases hc₁ with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp [h]
  have h_abs_v₁ : |p.eval v₁| = 2 := by rcases hc₁ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h]
  have h_abs_u₂ : |p.eval u₂| = 2 := by rcases hc₂ with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp [h]
  have h_abs_v₂ : |p.eval v₂| = 2 := by rcases hc₂ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h]
  intro x hx y hy
  by_contra hxy
  let a := max u₁ u₂
  let b := min v₁ v₂
  have hab : a < b := by
    have hax : a ≤ min x y := le_min (max_le hx.1.1 hx.2.1) (max_le hy.1.1 hy.2.1)
    have hby : max x y ≤ b := max_le (le_min hx.1.2 hx.2.2) (le_min hy.1.2 hy.2.2)
    have hlt_xy : min x y < max x y := by
      rcases lt_or_gt_of_ne hxy with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h
    exact lt_of_le_of_lt hax (lt_of_lt_of_le hlt_xy hby)
  have ha_abs : |p.eval a| = 2 := by
    rcases max_choice u₁ u₂ with h | h
    · change |p.eval (max u₁ u₂)| = 2; rw [h]; exact h_abs_u₁
    · change |p.eval (max u₁ u₂)| = 2; rw [h]; exact h_abs_u₂
  have hb_abs : |p.eval b| = 2 := by
    rcases min_choice v₁ v₂ with h | h
    · change |p.eval (min v₁ v₂)| = 2; rw [h]; exact h_abs_v₁
    · change |p.eval (min v₁ v₂)| = 2; rw [h]; exact h_abs_v₂
  have hu₁_eq_a : u₁ = a := by
    apply le_antisymm (le_max_left _ _); by_contra hlt; push Not at hlt
    linarith [hint₁ a ⟨hlt, lt_of_lt_of_le hab (min_le_left _ _)⟩]
  have hu₂_eq_a : u₂ = a := by
    apply le_antisymm (le_max_right _ _); by_contra hlt; push Not at hlt
    linarith [hint₂ a ⟨hlt, lt_of_lt_of_le hab (min_le_right _ _)⟩]
  have hv₁_eq_b : v₁ = b := by
    apply le_antisymm _ (min_le_left _ _); by_contra hlt; push Not at hlt
    linarith [hint₁ b ⟨hu₁_eq_a.trans_lt hab, hlt⟩]
  have hv₂_eq_b : v₂ = b := by
    apply le_antisymm _ (min_le_right _ _); by_contra hlt; push Not at hlt
    linarith [hint₂ b ⟨hu₂_eq_a.trans_lt hab, hlt⟩]
  exact hne (by rw [hu₁_eq_a, hu₂_eq_a, hv₁_eq_b, hv₂_eq_b])

private lemma exists_abs_eval_ge_three {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B ≤ |x| → 3 ≤ |(wordTracePoly vs).eval x| := by
  obtain ⟨r, hr⟩ := exists_prod_X_sub_C_wordTracePoly_sub_C hvs (c := 0) ⟨by norm_num, by norm_num⟩
  have hp_eq : wordTracePoly vs = ∏ i : Fin vs.length, (Polynomial.X - Polynomial.C (r i)) := by
    simpa using hr
  let B : ℝ := (∑ i : Fin vs.length, |r i|) + 3
  have hsum_nonneg : 0 ≤ ∑ i : Fin vs.length, |r i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg (r i)
  refine ⟨B, by linarith, fun x hx ↦ ?_⟩
  have hterm : ∀ i : Fin vs.length, 3 ≤ |x - r i| := fun i ↦ by
    have hri : |r i| ≤ ∑ j : Fin vs.length, |r j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (r j)) (Finset.mem_univ i)
    exact (by dsimp only [B] at hx; linarith : 3 ≤ |x| - |r i|).trans
      (abs_sub_abs_le_abs_sub x (r i))
  rw [hp_eq, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.abs_prod]
  let i₀ : Fin vs.length := ⟨0, hvs⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ |x - r i|) (Finset.mem_univ i₀)]
  have hprod_ge : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, |x - r i| :=
    Finset.one_le_prod₀ fun i _ ↦ by linarith [hterm i]
  nlinarith [hterm i₀]

private lemma exists_band_of_abs_eval_lt_two {vs : List ℝ} (hvs : 1 ≤ vs.length) {z : ℝ}
    (hz : |(wordTracePoly vs).eval z| < 2) :
    ∃ u v : ℝ, u < z ∧ z < v ∧ Set.Icc u v ∈ monotoneBandSet (wordTracePoly vs) ∧
      (∀ t ∈ Set.Ioo u v, |(wordTracePoly vs).eval t| < 2) ∧
      (∀ a : ℝ, a ≤ z → 2 ≤ |(wordTracePoly vs).eval a| → a ≤ u) ∧
      (∀ b : ℝ, z ≤ b → 2 ≤ |(wordTracePoly vs).eval b| → v ≤ b) := by
  let p := wordTracePoly vs
  obtain ⟨B, hB_pos, hB⟩ := exists_abs_eval_ge_three hvs
  let SL : Set ℝ := {x : ℝ | x ≤ z ∧ 2 ≤ |p.eval x|}
  let SR : Set ℝ := {x : ℝ | z ≤ x ∧ 2 ≤ |p.eval x|}
  let M := max B |z|
  have hSL_closed : IsClosed SL :=
    isClosed_Iic.inter (isClosed_le continuous_const (continuous_abs.comp p.continuous))
  have hSR_closed : IsClosed SR :=
    isClosed_Ici.inter (isClosed_le continuous_const (continuous_abs.comp p.continuous))
  have hM_pos : 0 < M := lt_of_lt_of_le hB_pos (le_max_left B |z|)
  have hSL_ne : SL.Nonempty := ⟨-M, by
    refine ⟨by linarith [neg_abs_le z, le_max_right B |z|], ?_⟩
    have hBM : B ≤ |-M| := by rw [abs_neg, abs_of_pos hM_pos]; exact le_max_left B |z|
    linarith [hB (-M) hBM]⟩
  have hSR_ne : SR.Nonempty := ⟨M, by
    refine ⟨(le_abs_self z).trans (le_max_right B |z|), ?_⟩
    have hBM : B ≤ |M| := by rw [abs_of_pos hM_pos]; exact le_max_left B |z|
    linarith [hB M hBM]⟩
  have hSL_bdd : BddAbove SL := ⟨z, fun _ hx ↦ hx.1⟩
  have hSR_bdd : BddBelow SR := ⟨z, fun _ hx ↦ hx.1⟩
  let u := sSup SL
  let v := sInf SR
  have hu_mem : u ∈ SL := hSL_closed.csSup_mem hSL_ne hSL_bdd
  have hv_mem : v ∈ SR := hSR_closed.csInf_mem hSR_ne hSR_bdd
  have huz : u < z := lt_of_le_of_ne hu_mem.1 fun h ↦ by
    have h2 : 2 ≤ |p.eval z| := h ▸ hu_mem.2
    linarith
  have hzv : z < v := lt_of_le_of_ne hv_mem.1 fun h ↦ by
    have h2 : 2 ≤ |p.eval z| := h.symm ▸ hv_mem.2
    linarith
  have huv : u < v := huz.trans hzv
  have hint : ∀ t ∈ Set.Ioo u v, |p.eval t| < 2 := fun t ht ↦ by
    by_contra hge; push Not at hge
    rcases le_total t z with htz | hzt
    · exact ht.1.not_ge (le_csSup hSL_bdd ⟨htz, hge⟩)
    · exact ht.2.not_ge (csInf_le hSR_bdd ⟨hzt, hge⟩)
  have hpu_abs : |p.eval u| = 2 := by
    apply le_antisymm _ hu_mem.2
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (continuous_abs.comp p.continuous).continuousAt ((|p.eval u| - 2) / 2) (by linarith)
    let x := u + min (δ / 2) ((v - u) / 2)
    have hx_mem : x ∈ Set.Ioo u v :=
      ⟨by dsimp [x]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr huv))],
       by dsimp [x]; linarith [min_le_right (δ / 2) ((v - u) / 2)]⟩
    have hx_dist : dist x u < δ := by
      rw [Real.dist_eq, show x - u = min (δ / 2) ((v - u) / 2) by dsimp [x]; ring,
        abs_of_pos (lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr huv)))]
      linarith [min_le_left (δ / 2) ((v - u) / 2)]
    have hc := hδ hx_dist
    rw [Real.dist_eq] at hc
    change |(abs ∘ fun t ↦ p.eval t) x - (abs ∘ fun t ↦ p.eval t) u| < (|p.eval u| - 2) / 2 at hc
    simp only [Function.comp_apply] at hc
    linarith [(abs_lt.mp hc).1, hint x hx_mem]
  have hpv_abs : |p.eval v| = 2 := by
    apply le_antisymm _ hv_mem.2
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (continuous_abs.comp p.continuous).continuousAt ((|p.eval v| - 2) / 2) (by linarith)
    let x := v - min (δ / 2) ((v - u) / 2)
    have hx_mem : x ∈ Set.Ioo u v :=
      ⟨by dsimp [x]; linarith [min_le_right (δ / 2) ((v - u) / 2)],
       by dsimp [x]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr huv))]⟩
    have hx_dist : dist x v < δ := by
      rw [Real.dist_eq, show x - v = -min (δ / 2) ((v - u) / 2) by dsimp [x]; ring, abs_neg,
        abs_of_pos (lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr huv)))]
      linarith [min_le_left (δ / 2) ((v - u) / 2)]
    have hc := hδ hx_dist
    rw [Real.dist_eq] at hc
    change |(abs ∘ fun t ↦ p.eval t) x - (abs ∘ fun t ↦ p.eval t) v| < (|p.eval v| - 2) / 2 at hc
    simp only [Function.comp_apply] at hc
    linarith [(abs_lt.mp hc).1, hint x hx_mem]
  have hderiv_ne : ∀ t ∈ Set.Ioo u v, (Polynomial.derivative p).eval t ≠ 0 :=
    fun t ht ↦ deriv_wordTracePoly_ne_zero_of_abs_lt_two hvs (hint t ht)
  have hband : Set.Icc u v ∈ monotoneBandSet p := by
    rw [Icc_mem_monotoneBandSet_iff]
    refine ⟨huv, ?_⟩
    rcases lt_or_gt_of_ne (hderiv_ne z ⟨huz, hzv⟩) with hd_neg | hd_pos
    · right
      have hd_all : ∀ t ∈ Set.Ioo u v, (Polynomial.derivative p).eval t < 0 := fun t ht ↦ by
        by_contra hge; push Not at hge
        have hgt : 0 < (Polynomial.derivative p).eval t := lt_of_le_of_ne hge (hderiv_ne t ht).symm
        obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_uIcc
          (Polynomial.derivative p).continuousOn (Set.mem_uIcc.mpr (Or.inl ⟨hd_neg.le, hgt.le⟩))
        exact hderiv_ne w (Set.ordConnected_Ioo.uIcc_subset ⟨huz, hzv⟩ ht hw_mem) hw0
      have hanti : StrictAntiOn (fun t ↦ p.eval t) (Set.Icc u v) :=
        strictAntiOn_of_deriv_neg (convex_Icc u v) p.continuousOn fun t ht ↦ by
          rw [interior_Icc] at ht; rw [p.deriv]; exact hd_all t ht
      have hlt_uv := hanti (Set.left_mem_Icc.mpr huv.le) (Set.right_mem_Icc.mpr huv.le) huv
      rcases eq_or_eq_neg_of_abs_eq hpu_abs with hpu | hpu <;>
        rcases eq_or_eq_neg_of_abs_eq hpv_abs with hpv | hpv
      · linarith
      · exact ⟨hpu, hpv, hanti⟩
      · linarith
      · linarith
    · left
      have hd_all : ∀ t ∈ Set.Ioo u v, 0 < (Polynomial.derivative p).eval t := fun t ht ↦ by
        by_contra hle; push Not at hle
        have hlt : (Polynomial.derivative p).eval t < 0 := lt_of_le_of_ne hle (hderiv_ne t ht)
        obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_uIcc
          (Polynomial.derivative p).continuousOn (Set.mem_uIcc.mpr (Or.inr ⟨hlt.le, hd_pos.le⟩))
        exact hderiv_ne w (Set.ordConnected_Ioo.uIcc_subset ⟨huz, hzv⟩ ht hw_mem) hw0
      have hmono : StrictMonoOn (fun t ↦ p.eval t) (Set.Icc u v) :=
        strictMonoOn_of_deriv_pos (convex_Icc u v) p.continuousOn fun t ht ↦ by
          rw [interior_Icc] at ht; rw [p.deriv]; exact hd_all t ht
      have hlt_uv := hmono (Set.left_mem_Icc.mpr huv.le) (Set.right_mem_Icc.mpr huv.le) huv
      rcases eq_or_eq_neg_of_abs_eq hpu_abs with hpu | hpu <;>
        rcases eq_or_eq_neg_of_abs_eq hpv_abs with hpv | hpv
      · linarith
      · linarith
      · exact ⟨hpu, hpv, hmono⟩
      · linarith
  exact ⟨u, v, huz, hzv, hband, hint, fun a haz ha2 ↦ le_csSup hSL_bdd ⟨haz, ha2⟩,
    fun b hzb hb2 ↦ csInf_le hSR_bdd ⟨hzb, hb2⟩⟩

private def equivFinMonotoneBandSet {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    Fin vs.length ≃ monotoneBandSet (wordTracePoly vs) := by
  let p := wordTracePoly vs
  have hex_roots := exists_prod_X_sub_C_wordTracePoly_sub_C hvs (c := 0) ⟨by norm_num, by norm_num⟩
  let r : Fin vs.length → ℝ := Classical.choose hex_roots
  have hp_eq : p = ∏ i : Fin vs.length, (Polynomial.X - Polynomial.C (r i)) := by
    simpa using Classical.choose_spec hex_roots
  have hr_eval : ∀ i : Fin vs.length, p.eval (r i) = 0 := fun i ↦ by
    rw [hp_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hr_inj : Function.Injective r := fun i₀ i₁ hij ↦ by
    by_contra hne
    let rem : ℝ[X] := ∏ j ∈ (Finset.univ.erase i₀).erase i₁, (Polynomial.X - Polynomial.C (r j))
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
    have hsplit : p = (Polynomial.X - Polynomial.C (r i₀)) *
        ((Polynomial.X - Polynomial.C (r i₀)) * rem) := by
      rw [hp_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hi₁_mem, hij]
    have hd0 : (Polynomial.derivative p).eval (r i₀) = 0 := by
      rw [hsplit, Polynomial.derivative_mul, Polynomial.derivative_mul]; simp
    exact deriv_wordTracePoly_ne_zero_of_abs_lt_two hvs
      (by simp [p, hr_eval i₀] : |(wordTracePoly vs).eval (r i₀)| < 2) hd0
  have hex_band : ∀ i : Fin vs.length, ∃ I : Set ℝ, I ∈ monotoneBandSet p ∧ r i ∈ I := fun i ↦ by
    obtain ⟨u, v, huz, hzv, hband, _, _, _⟩ :=
      exists_band_of_abs_eval_lt_two hvs (z := r i) (by simp [p, hr_eval i])
    exact ⟨Set.Icc u v, hband, ⟨huz.le, hzv.le⟩⟩
  let toBand : Fin vs.length → monotoneBandSet p := fun i ↦
    ⟨Classical.choose (hex_band i), (Classical.choose_spec (hex_band i)).1⟩
  have hmem_toBand : ∀ i : Fin vs.length, r i ∈ (toBand i : Set ℝ) :=
    fun i ↦ (Classical.choose_spec (hex_band i)).2
  have hinj : Function.Injective toBand := fun i j hij ↦ by
    have hI : (toBand i : Set ℝ) ∈ monotoneBandSet p := (toBand i).2
    have hri : r i ∈ (toBand i : Set ℝ) := hmem_toBand i
    have hrj : r j ∈ (toBand i : Set ℝ) := by rw [hij]; exact hmem_toBand j
    obtain ⟨z, _, huniq⟩ := existsUnique_mem_of_mem_monotoneBandSet hI (y := 0)
      ⟨by norm_num, by norm_num⟩
    exact hr_inj (by rw [huniq (r i) ⟨hri, hr_eval i⟩, huniq (r j) ⟨hrj, hr_eval j⟩])
  have hsurj : Function.Surjective toBand := by
    rintro ⟨J, hJ⟩
    obtain ⟨z, ⟨hzJ, hpz⟩, _⟩ :=
      existsUnique_mem_of_mem_monotoneBandSet hJ (y := 0) ⟨by norm_num, by norm_num⟩
    have hz_prod : (∏ i : Fin vs.length, (z - r i)) = 0 := by
      rw [hp_eq, Polynomial.eval_prod] at hpz; simpa using hpz
    obtain ⟨i, _, hzi⟩ := Finset.prod_eq_zero_iff.mp hz_prod
    have hri_eq : r i = z := by linarith
    refine ⟨i, Subtype.ext ?_⟩
    by_contra hne_set
    have hsub := monotoneBandSet_inter_subsingleton (toBand i).2 hJ hne_set
    obtain ⟨u₁, v₁, huv₁, heq₁, _, hc₁⟩ := mem_monotoneBandSet_iff_strict.mp (toBand i).2
    obtain ⟨u₂, v₂, huv₂, heq₂, _, hc₂⟩ := mem_monotoneBandSet_iff_strict.mp hJ
    have hri_I : r i ∈ Set.Icc u₁ v₁ := heq₁ ▸ hmem_toBand i
    have hri_J : r i ∈ Set.Icc u₂ v₂ := heq₂ ▸ (hri_eq.symm ▸ hzJ)
    have hri_ne_u₁ : u₁ < r i := lt_of_le_of_ne hri_I.1 fun h ↦ by
      subst h; rcases hc₁ with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> linarith [hr_eval i]
    have hri_ne_v₁ : r i < v₁ := lt_of_le_of_ne hri_I.2 fun h ↦ by
      subst h; rcases hc₁ with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> linarith [hr_eval i]
    have hri_ne_u₂ : u₂ < r i := lt_of_le_of_ne hri_J.1 fun h ↦ by
      subst h; rcases hc₂ with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> linarith [hr_eval i]
    have hri_ne_v₂ : r i < v₂ := lt_of_le_of_ne hri_J.2 fun h ↦ by
      subst h; rcases hc₂ with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> linarith [hr_eval i]
    let w := (r i + min v₁ v₂) / 2
    have hri_lt_w : r i < w := by dsimp [w]; linarith [lt_min hri_ne_v₁ hri_ne_v₂]
    have hw_I : w ∈ (toBand i : Set ℝ) := by
      rw [heq₁]; exact ⟨(hri_ne_u₁.trans hri_lt_w).le, by dsimp [w]; linarith [min_le_left v₁ v₂]⟩
    have hw_J : w ∈ J := by
      rw [heq₂]; exact ⟨(hri_ne_u₂.trans hri_lt_w).le, by dsimp [w]; linarith [min_le_right v₁ v₂]⟩
    exact hri_lt_w.ne (hsub ⟨hmem_toBand i, hri_eq.symm ▸ hzJ⟩ ⟨hw_I, hw_J⟩)
  exact Equiv.ofBijective toBand ⟨hinj, hsurj⟩

/-- For any nonempty potential word `vs`, `monotoneBandSet (wordTracePoly vs)` is finite. -/
theorem finite_monotoneBandSet {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    (monotoneBandSet (wordTracePoly vs)).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (Fin vs.length) (equivFinMonotoneBandSet hvs))

/-- Exact band count: `# monotoneBandSet (wordTracePoly vs) = vs.length` for `1 ≤ vs.length`. -/
theorem ncard_monotoneBandSet {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    (monotoneBandSet (wordTracePoly vs)).ncard = vs.length := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (equivFinMonotoneBandSet hvs).symm, Nat.card_fin]

/-- For any nonempty potential word `vs`, `monotoneBandSet (wordTracePoly vs)` is nonempty. -/
theorem nonempty_monotoneBandSet {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    (monotoneBandSet (wordTracePoly vs)).Nonempty :=
  (Set.ncard_pos (finite_monotoneBandSet hvs)).mp (by rw [ncard_monotoneBandSet hvs]; exact hvs)

private lemma exists_neg_gt_near_of_continuous {q : ℝ[X]} {s c : ℝ} (hc : q.eval s < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (s - δ) (s + δ), q.eval x < c := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp q.continuousAt (c - q.eval s) (by linarith)
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hdist : dist x s < δ := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc' := hδ hdist
  rw [Real.dist_eq] at hc'
  linarith [(abs_lt.mp hc').2]

private lemma exists_gt_near_of_continuous {q : ℝ[X]} {s c : ℝ} (hc : c < q.eval s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (s - δ) (s + δ), c < q.eval x := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp q.continuousAt (q.eval s - c) (by linarith)
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hdist : dist x s < δ := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc' := hδ hdist
  rw [Real.dist_eq] at hc'
  linarith [(abs_lt.mp hc').1]

/-- Left monotone band continuation from an upper band-edge root $p(s) = 2$ with $p'(s) \ge 0$. -/
theorem exists_left_band_of_eval_eq_two {vs : List ℝ} (hvs : 1 ≤ vs.length) {s : ℝ}
    (hp : (wordTracePoly vs).eval s = 2)
    (hd : 0 ≤ (Polynomial.derivative (wordTracePoly vs)).eval s) :
    ∃ u_s : ℝ, u_s < s ∧
      Set.Icc u_s s ∈ monotoneBandSet (wordTracePoly vs) ∧
      (wordTracePoly vs).eval u_s = -2 ∧
      StrictMonoOn (fun t ↦ (wordTracePoly vs).eval t) (Set.Icc u_s s) ∧
      (∀ t ∈ Set.Ioo u_s s, |(wordTracePoly vs).eval t| < 2) ∧
      (∀ a : ℝ, a < s → 2 ≤ |(wordTracePoly vs).eval a| → a ≤ u_s) ∧
      (∀ a : ℝ, a < s → ((wordTracePoly vs).eval a = 2 ∨ (wordTracePoly vs).eval a < -2) →
        a < u_s) ∧
      (∀ u' : ℝ, Set.Icc u' s ∈ monotoneBandSet (wordTracePoly vs) → u' = u_s) := by
  let p := wordTracePoly vs
  obtain ⟨δ₂, hδ₂_pos, hgt_m2⟩ := exists_gt_near_of_continuous (q := p) (s := s) (c := -2)
    (by linarith [hp])
  have hex_δ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ x ∈ Set.Ioo (s - δ₁) s, 0 < (Polynomial.derivative p).eval x := by
    rcases lt_or_eq_of_le hd with hd_pos | hd_zero
    · obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_gt_near_of_continuous
        (q := Polynomial.derivative p) (s := s) (c := 0) hd_pos
      exact ⟨δ₁, hδ₁_pos, fun x hx ↦ hδ₁ x ⟨hx.1, by linarith [hx.2]⟩⟩
    · have hd2_neg : (Polynomial.derivative (Polynomial.derivative p)).eval s < 0 :=
        second_deriv_wordTracePoly_neg hvs hd_zero.symm (by linarith [hp])
      obtain ⟨δ₁, hδ₁_pos, hd2_on⟩ := exists_neg_gt_near_of_continuous
        (q := Polynomial.derivative (Polynomial.derivative p)) (s := s) (c := 0) hd2_neg
      refine ⟨δ₁, hδ₁_pos, fun x hx ↦ ?_⟩
      have hanti_d : StrictAntiOn (fun y ↦ (Polynomial.derivative p).eval y) (Set.Icc x s) :=
        strictAntiOn_of_deriv_neg (convex_Icc x s) (Polynomial.derivative p).continuousOn
          fun y hy ↦ by
            rw [interior_Icc] at hy; rw [(Polynomial.derivative p).deriv]
            exact hd2_on y ⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩
      linarith [hanti_d (Set.left_mem_Icc.mpr hx.2.le) (Set.right_mem_Icc.mpr hx.2.le) hx.2]
  obtain ⟨δ₁, hδ₁_pos, hd_pos_on⟩ := hex_δ₁
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let z := s - δ / 2
  have hz_lt_s : z < s := by dsimp [z]; linarith
  have hmono_loc : StrictMonoOn (fun t ↦ p.eval t) (Set.Icc z s) :=
    strictMonoOn_of_deriv_pos (convex_Icc z s) p.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [p.deriv]
      exact hd_pos_on x ⟨by dsimp [z] at hx; linarith [hx.1, min_le_left δ₁ δ₂], hx.2⟩
  have hpz_abs : |p.eval z| < 2 := by
    have hlt2 : p.eval z < 2 := hp ▸ hmono_loc (Set.left_mem_Icc.mpr hz_lt_s.le)
      (Set.right_mem_Icc.mpr hz_lt_s.le) hz_lt_s
    have hgtm2 : -2 < p.eval z := hgt_m2 z ⟨by dsimp [z]; linarith [min_le_right δ₁ δ₂],
      by dsimp [z]; linarith [min_le_right δ₁ δ₂]⟩
    exact abs_lt.mpr ⟨hgtm2, hlt2⟩
  obtain ⟨u_s, v', hu_z, hz_v', hband, hint, _, hv'_le⟩ :=
    exists_band_of_abs_eval_lt_two hvs hpz_abs
  have hv'_eq_s : v' = s := by
    apply le_antisymm (hv'_le s hz_lt_s.le (by simp [hp]))
    by_contra hlt; push Not at hlt
    have hv'_abs : |p.eval v'| = 2 := by
      obtain ⟨_, hc⟩ := Icc_mem_monotoneBandSet_iff.mp hband
      rcases hc with ⟨_, h, _⟩ | ⟨_, h, _⟩
      · rw [h]; norm_num
      · rw [h]; norm_num
    have hv'_lt2 : p.eval v' < 2 :=
      hp ▸ hmono_loc ⟨hz_v'.le, hlt.le⟩ (Set.right_mem_Icc.mpr hz_lt_s.le) hlt
    have hv'_gtm2 : -2 < p.eval v' :=
      hgt_m2 v' ⟨by dsimp [z] at hz_v'; linarith [min_le_right δ₁ δ₂], by linarith⟩
    linarith [abs_lt.mpr ⟨hv'_gtm2, hv'_lt2⟩]
  have hu_lt_s : u_s < s := hu_z.trans hz_lt_s
  rw [hv'_eq_s] at hband hint
  obtain ⟨_, hcases⟩ := Icc_mem_monotoneBandSet_iff.mp hband
  have hmono_band : p.eval u_s = -2 ∧ p.eval s = 2 ∧
      StrictMonoOn (fun t ↦ p.eval t) (Set.Icc u_s s) := by
    rcases hcases with h1 | ⟨_, hps_m2, _⟩
    · exact h1
    · exfalso; change p.eval s = -2 at hps_m2; linarith
  have henc : ∀ a : ℝ, a < s → 2 ≤ |p.eval a| → a ≤ u_s := fun a has ha2 ↦ by
    by_contra hgt; push Not at hgt; linarith [hint a ⟨hgt, has⟩]
  refine ⟨u_s, hu_lt_s, hband, hmono_band.1, hmono_band.2.2, hint, henc,
    fun a has hcond ↦ ?_, fun u' hu'_band ↦ ?_⟩
  · have ha2 : 2 ≤ |p.eval a| := by
      rcases hcond with ha_eq | ha_lt
      · change (wordTracePoly vs).eval a = 2 at ha_eq; rw [show p.eval a = 2 from ha_eq]; norm_num
      · rw [abs_of_neg (by dsimp [p]; linarith)]; dsimp [p]; linarith
    refine lt_of_le_of_ne (henc a has ha2) fun heq ↦ ?_
    subst heq; rcases hcond with ha_eq | ha_lt <;> linarith [hmono_band.1]
  · by_contra hne
    obtain ⟨hu'_lt_s, _⟩ := Icc_mem_monotoneBandSet_iff.mp hu'_band
    have hsub := monotoneBandSet_inter_subsingleton hu'_band hband fun hset ↦
      hne ((Set.Icc_eq_Icc_iff hu'_lt_s.le).mp hset).1
    let w := (max u' u_s + s) / 2
    have hw_lt_s : w < s := by dsimp [w]; linarith [max_lt hu'_lt_s hu_lt_s]
    have hw_u' : u' ≤ w := by dsimp [w]; linarith [le_max_left u' u_s, max_lt hu'_lt_s hu_lt_s]
    have hw_us : u_s ≤ w := by dsimp [w]; linarith [le_max_right u' u_s, max_lt hu'_lt_s hu_lt_s]
    exact hw_lt_s.ne (hsub ⟨⟨hw_u', hw_lt_s.le⟩, ⟨hw_us, hw_lt_s.le⟩⟩
      ⟨Set.right_mem_Icc.mpr hu'_lt_s.le, Set.right_mem_Icc.mpr hu_lt_s.le⟩)

/-- Right monotone band continuation from an upper band-edge root $p(s) = 2$ with $p'(s) \le 0$. -/
theorem exists_right_band_of_eval_eq_two {vs : List ℝ} (hvs : 1 ≤ vs.length) {s : ℝ}
    (hp : (wordTracePoly vs).eval s = 2)
    (hd : (Polynomial.derivative (wordTracePoly vs)).eval s ≤ 0) :
    ∃ v_s : ℝ, s < v_s ∧
      Set.Icc s v_s ∈ monotoneBandSet (wordTracePoly vs) ∧
      (wordTracePoly vs).eval v_s = -2 ∧
      StrictAntiOn (fun t ↦ (wordTracePoly vs).eval t) (Set.Icc s v_s) ∧
      (∀ t ∈ Set.Ioo s v_s, |(wordTracePoly vs).eval t| < 2) ∧
      (∀ b : ℝ, s < b → 2 ≤ |(wordTracePoly vs).eval b| → v_s ≤ b) ∧
      (∀ b : ℝ, s < b → ((wordTracePoly vs).eval b = 2 ∨ (wordTracePoly vs).eval b < -2) →
        v_s < b) ∧
      (∀ v' : ℝ, Set.Icc s v' ∈ monotoneBandSet (wordTracePoly vs) → v' = v_s) := by
  let p := wordTracePoly vs
  obtain ⟨δ₂, hδ₂_pos, hgt_m2⟩ := exists_gt_near_of_continuous (q := p) (s := s) (c := -2)
    (by linarith [hp])
  have hex_δ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ x ∈ Set.Ioo s (s + δ₁), (Polynomial.derivative p).eval x < 0 := by
    rcases lt_or_eq_of_le hd with hd_neg | hd_zero
    · obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_neg_gt_near_of_continuous
        (q := Polynomial.derivative p) (s := s) (c := 0) hd_neg
      exact ⟨δ₁, hδ₁_pos, fun x hx ↦ hδ₁ x ⟨by linarith [hx.1], hx.2⟩⟩
    · have hd2_neg : (Polynomial.derivative (Polynomial.derivative p)).eval s < 0 :=
        second_deriv_wordTracePoly_neg hvs hd_zero (by linarith [hp])
      obtain ⟨δ₁, hδ₁_pos, hd2_on⟩ := exists_neg_gt_near_of_continuous
        (q := Polynomial.derivative (Polynomial.derivative p)) (s := s) (c := 0) hd2_neg
      refine ⟨δ₁, hδ₁_pos, fun x hx ↦ ?_⟩
      have hanti_d : StrictAntiOn (fun y ↦ (Polynomial.derivative p).eval y) (Set.Icc s x) :=
        strictAntiOn_of_deriv_neg (convex_Icc s x) (Polynomial.derivative p).continuousOn
          fun y hy ↦ by
            rw [interior_Icc] at hy; rw [(Polynomial.derivative p).deriv]
            exact hd2_on y ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
      linarith [hanti_d (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le) hx.1]
  obtain ⟨δ₁, hδ₁_pos, hd_neg_on⟩ := hex_δ₁
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let z := s + δ / 2
  have hs_lt_z : s < z := by dsimp [z]; linarith
  have hanti_loc : StrictAntiOn (fun t ↦ p.eval t) (Set.Icc s z) :=
    strictAntiOn_of_deriv_neg (convex_Icc s z) p.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [p.deriv]
      exact hd_neg_on x ⟨hx.1, by dsimp [z] at hx; linarith [hx.2, min_le_left δ₁ δ₂]⟩
  have hpz_abs : |p.eval z| < 2 := by
    have hlt2 : p.eval z < 2 := hp ▸ hanti_loc (Set.left_mem_Icc.mpr hs_lt_z.le)
      (Set.right_mem_Icc.mpr hs_lt_z.le) hs_lt_z
    have hgtm2 : -2 < p.eval z := hgt_m2 z ⟨by dsimp [z]; linarith [min_le_right δ₁ δ₂],
      by dsimp [z]; linarith [min_le_right δ₁ δ₂]⟩
    exact abs_lt.mpr ⟨hgtm2, hlt2⟩
  obtain ⟨u', v_s, hu'_z, hz_vs, hband, hint, hs_le_u', _⟩ :=
    exists_band_of_abs_eval_lt_two hvs hpz_abs
  have hu'_eq_s : u' = s := by
    apply le_antisymm _ (hs_le_u' s hs_lt_z.le (by simp [hp]))
    by_contra hgt; push Not at hgt
    have hu'_abs : |p.eval u'| = 2 := by
      obtain ⟨_, hc⟩ := Icc_mem_monotoneBandSet_iff.mp hband
      rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩
      · rw [h]; norm_num
      · rw [h]; norm_num
    have hu'_lt2 : p.eval u' < 2 :=
      hp ▸ hanti_loc (Set.left_mem_Icc.mpr hs_lt_z.le) ⟨hgt.le, hu'_z.le⟩ hgt
    have hu'_gtm2 : -2 < p.eval u' :=
      hgt_m2 u' ⟨by linarith, by dsimp [z] at hu'_z; linarith [min_le_right δ₁ δ₂]⟩
    linarith [abs_lt.mpr ⟨hu'_gtm2, hu'_lt2⟩]
  have hs_lt_vs : s < v_s := hs_lt_z.trans hz_vs
  rw [hu'_eq_s] at hband hint
  obtain ⟨_, hcases⟩ := Icc_mem_monotoneBandSet_iff.mp hband
  have hanti_band : p.eval s = 2 ∧ p.eval v_s = -2 ∧
      StrictAntiOn (fun t ↦ p.eval t) (Set.Icc s v_s) := by
    rcases hcases with ⟨hps_m2, _, _⟩ | h2
    · exfalso; change p.eval s = -2 at hps_m2; linarith
    · exact h2
  have henc : ∀ b : ℝ, s < b → 2 ≤ |p.eval b| → v_s ≤ b := fun b hsb hb2 ↦ by
    by_contra hlt; push Not at hlt; linarith [hint b ⟨hsb, hlt⟩]
  refine ⟨v_s, hs_lt_vs, hband, hanti_band.2.1, hanti_band.2.2, hint, henc,
    fun b hsb hcond ↦ ?_, fun v' hv'_band ↦ ?_⟩
  · have hb2 : 2 ≤ |p.eval b| := by
      rcases hcond with hb_eq | hb_lt
      · change (wordTracePoly vs).eval b = 2 at hb_eq; rw [show p.eval b = 2 from hb_eq]; norm_num
      · rw [abs_of_neg (by dsimp [p]; linarith)]; dsimp [p]; linarith
    refine lt_of_le_of_ne (henc b hsb hb2) fun heq ↦ ?_
    subst heq; rcases hcond with hb_eq | hb_lt <;> linarith [hanti_band.2.1]
  · by_contra hne
    obtain ⟨hs_lt_v', _⟩ := Icc_mem_monotoneBandSet_iff.mp hv'_band
    have hsub := monotoneBandSet_inter_subsingleton hv'_band hband fun hset ↦
      hne ((Set.Icc_eq_Icc_iff hs_lt_v'.le).mp hset).2
    let w := (s + min v' v_s) / 2
    have hs_lt_w : s < w := by dsimp [w]; linarith [lt_min hs_lt_v' hs_lt_vs]
    have hw_v' : w ≤ v' := by dsimp [w]; linarith [min_le_left v' v_s, lt_min hs_lt_v' hs_lt_vs]
    have hw_vs : w ≤ v_s := by dsimp [w]; linarith [min_le_right v' v_s, lt_min hs_lt_v' hs_lt_vs]
    exact hs_lt_w.ne (hsub ⟨Set.left_mem_Icc.mpr hs_lt_v'.le, Set.left_mem_Icc.mpr hs_lt_vs.le⟩
      ⟨⟨hs_lt_w.le, hw_v'⟩, ⟨hs_lt_w.le, hw_vs⟩⟩)

/-- **Local-maximum band splitting theorem**: if `1 ≤ vs.length`, `p = wordTracePoly vs`,
$p(s) = 2$, and $p'(s) = 0$, then there exist unique $u_s < s$ and $v_s > s$ forming two adjacent
monotone bands $[u_s, s], [s, v_s] \in \mathscr{F}(p)$ with $p(u_s) = p(v_s) = -2$, strict
increase on $[u_s, s]$, strict decrease on $[s, v_s]$, $|p| < 2$ on both open interiors, and
sharp enclosure against all points with $|p| \ge 2$. -/
theorem exists_adjacent_bands_of_eval_eq_two_deriv_eq_zero {vs : List ℝ} (hvs : 1 ≤ vs.length)
    {s : ℝ} (hp : (wordTracePoly vs).eval s = 2)
    (hd : (Polynomial.derivative (wordTracePoly vs)).eval s = 0) :
    ∃ u_s v_s : ℝ, u_s < s ∧ s < v_s ∧
      Set.Icc u_s s ∈ monotoneBandSet (wordTracePoly vs) ∧
      (wordTracePoly vs).eval u_s = -2 ∧
      StrictMonoOn (fun t ↦ (wordTracePoly vs).eval t) (Set.Icc u_s s) ∧
      (∀ t ∈ Set.Ioo u_s s, |(wordTracePoly vs).eval t| < 2) ∧
      Set.Icc s v_s ∈ monotoneBandSet (wordTracePoly vs) ∧
      (wordTracePoly vs).eval v_s = -2 ∧
      StrictAntiOn (fun t ↦ (wordTracePoly vs).eval t) (Set.Icc s v_s) ∧
      (∀ t ∈ Set.Ioo s v_s, |(wordTracePoly vs).eval t| < 2) ∧
      (∀ a : ℝ, a < s → 2 ≤ |(wordTracePoly vs).eval a| → a ≤ u_s) ∧
      (∀ a : ℝ, a < s → ((wordTracePoly vs).eval a = 2 ∨ (wordTracePoly vs).eval a < -2) →
        a < u_s) ∧
      (∀ b : ℝ, s < b → 2 ≤ |(wordTracePoly vs).eval b| → v_s ≤ b) ∧
      (∀ b : ℝ, s < b → ((wordTracePoly vs).eval b = 2 ∨ (wordTracePoly vs).eval b < -2) →
        v_s < b) ∧
      (∀ u' : ℝ, Set.Icc u' s ∈ monotoneBandSet (wordTracePoly vs) → u' = u_s) ∧
      (∀ v' : ℝ, Set.Icc s v' ∈ monotoneBandSet (wordTracePoly vs) → v' = v_s) := by
  obtain ⟨u_s, hu_lt, hu_band, hpu, hmono, hint_u, henc_u, henc_u_lt, huniq_u⟩ :=
    exists_left_band_of_eval_eq_two hvs hp (le_of_eq hd.symm)
  obtain ⟨v_s, hv_gt, hv_band, hpv, hanti, hint_v, henc_v, henc_v_lt, huniq_v⟩ :=
    exists_right_band_of_eval_eq_two hvs hp (le_of_eq hd)
  exact ⟨u_s, v_s, hu_lt, hv_gt, hu_band, hpu, hmono, hint_u, hv_band, hpv, hanti, hint_v,
    henc_u, henc_u_lt, henc_v, henc_v_lt, huniq_u, huniq_v⟩

/-- **Floquet band union identity**: the union of all monotone bands in
`monotoneBandSet (wordTracePoly vs)` (`1 ≤ vs.length`) equals the Floquet spectrum
$\{t \in \mathbb{R} \mid |p(t)| \le 2\}$. -/
theorem sUnion_monotoneBandSet {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    ⋃₀ monotoneBandSet (wordTracePoly vs) = {t : ℝ | |(wordTracePoly vs).eval t| ≤ 2} := by
  let p := wordTracePoly vs
  apply Set.Subset.antisymm
  · rintro t ⟨I, hI, htI⟩
    have hmem : p.eval t ∈ (fun x ↦ p.eval x) '' I := ⟨t, htI, rfl⟩
    rw [hI.2.2] at hmem; exact abs_le.mpr hmem
  · intro t ht
    change |p.eval t| ≤ 2 at ht
    rcases lt_or_eq_of_le ht with hlt | heq
    · obtain ⟨u, v, huz, hzv, hband, _, _, _⟩ := exists_band_of_abs_eval_lt_two hvs hlt
      exact ⟨Set.Icc u v, hband, ⟨huz.le, hzv.le⟩⟩
    · rcases eq_or_eq_neg_of_abs_eq heq with hp2 | hpm2
      · rcases le_total 0 ((Polynomial.derivative p).eval t) with hd | hd
        · obtain ⟨u_t, hu_lt, hband, _, _, _, _, _, _⟩ := exists_left_band_of_eval_eq_two hvs hp2 hd
          exact ⟨Set.Icc u_t t, hband, Set.right_mem_Icc.mpr hu_lt.le⟩
        · obtain ⟨v_t, hv_gt, hband, _, _, _, _, _, _⟩ :=
            exists_right_band_of_eval_eq_two hvs hp2 hd
          exact ⟨Set.Icc t v_t, hband, Set.left_mem_Icc.mpr hv_gt.le⟩
      · have hclosed : IsClosed (⋃₀ monotoneBandSet p) :=
          (finite_monotoneBandSet hvs).isClosed_sUnion fun I hI ↦ by
            obtain ⟨u, v, _, rfl⟩ := hI.1; exact isClosed_Icc
        rw [← hclosed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ₂, hδ₂_pos, hlt2⟩ := exists_neg_gt_near_of_continuous (q := p) (s := t) (c := 2)
          (by linarith [hpm2])
        rcases lt_or_ge ((Polynomial.derivative p).eval t) 0 with hd_neg | hd
        · obtain ⟨δ₁, hδ₁_pos, hd_neg_on⟩ := exists_neg_gt_near_of_continuous
            (q := Polynomial.derivative p) (s := t) (c := 0) hd_neg
          let η := min (min δ₁ δ₂) ε
          have hη : 0 < η := lt_min (lt_min hδ₁_pos hδ₂_pos) hε
          let z := t - η / 2
          have hzt : z < t := by dsimp [z]; linarith
          have hanti_p : StrictAntiOn (fun y ↦ p.eval y) (Set.Icc z t) :=
            strictAntiOn_of_deriv_neg (convex_Icc z t) p.continuousOn fun y hy ↦ by
              rw [interior_Icc] at hy; rw [p.deriv]
              have hy_l : t - δ₁ < y := by
                dsimp [z] at hy
                have hmin : η ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
                linarith [hy.1]
              have hy_r : y < t + δ₁ := by linarith [hy.2]
              exact hd_neg_on y ⟨hy_l, hy_r⟩
          have hpz_gt : -2 < p.eval z :=
            hpm2 ▸ hanti_p (Set.left_mem_Icc.mpr hzt.le) (Set.right_mem_Icc.mpr hzt.le) hzt
          have hpz_lt : p.eval z < 2 := hlt2 z ⟨by
              dsimp [z]; have hmin : η ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
              linarith,
            by dsimp [z]; linarith⟩
          obtain ⟨u, v, huz, hzv, hband, _, _, _⟩ :=
            exists_band_of_abs_eval_lt_two hvs (abs_lt.mpr ⟨hpz_gt, hpz_lt⟩)
          refine ⟨z, ⟨Set.Icc u v, hband, ⟨huz.le, hzv.le⟩⟩, ?_⟩
          rw [Real.dist_eq, show t - z = η / 2 by dsimp [z]; ring, abs_of_pos (half_pos hη)]
          linarith [min_le_right (min δ₁ δ₂) ε]
        · have hex : ∃ δ : ℝ, 0 < δ ∧
              ∀ x ∈ Set.Ioo t (t + δ), 0 < (Polynomial.derivative p).eval x := by
            rcases lt_or_eq_of_le hd with hd_pos | hd_zero
            · obtain ⟨δ₁, hδ₁_pos, hd1⟩ := exists_gt_near_of_continuous
                (q := Polynomial.derivative p) (s := t) (c := 0) hd_pos
              exact ⟨δ₁, hδ₁_pos, fun x hx ↦ hd1 x ⟨by linarith [hx.1], hx.2⟩⟩
            · have hd2_pos : 0 < (Polynomial.derivative (Polynomial.derivative p)).eval t :=
                second_deriv_wordTracePoly_pos hvs hd_zero.symm (by linarith [hpm2])
              obtain ⟨δ₁, hδ₁_pos, hd2_on⟩ := exists_gt_near_of_continuous
                (q := Polynomial.derivative (Polynomial.derivative p)) (s := t) (c := 0) hd2_pos
              refine ⟨δ₁, hδ₁_pos, fun x hx ↦ ?_⟩
              have hmono_d : StrictMonoOn (fun y ↦ (Polynomial.derivative p).eval y)
                  (Set.Icc t x) :=
                strictMonoOn_of_deriv_pos (convex_Icc t x) (Polynomial.derivative p).continuousOn
                  fun y hy ↦ by
                    rw [interior_Icc] at hy; rw [(Polynomial.derivative p).deriv]
                    exact hd2_on y ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
              linarith [hmono_d (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le)
                hx.1]
          obtain ⟨δ₁, hδ₁_pos, hd_pos⟩ := hex
          let η := min (min δ₁ δ₂) ε
          have hη : 0 < η := lt_min (lt_min hδ₁_pos hδ₂_pos) hε
          let z := t + η / 2
          have htz : t < z := by dsimp [z]; linarith
          have hmono_p : StrictMonoOn (fun y ↦ p.eval y) (Set.Icc t z) :=
            strictMonoOn_of_deriv_pos (convex_Icc t z) p.continuousOn fun y hy ↦ by
              rw [interior_Icc] at hy; rw [p.deriv]
              have hy_l : t < y := hy.1
              have hy_r : y < t + δ₁ := by
                dsimp [z] at hy
                have hmin : η ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
                linarith [hy.2]
              exact hd_pos y ⟨hy_l, hy_r⟩
          have hpz_gt : -2 < p.eval z :=
            hpm2 ▸ hmono_p (Set.left_mem_Icc.mpr htz.le) (Set.right_mem_Icc.mpr htz.le) htz
          have hpz_lt : p.eval z < 2 := hlt2 z ⟨by dsimp [z]; linarith, by
              dsimp [z]; have hmin : η ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
              linarith⟩
          obtain ⟨u, v, huz, hzv, hband, _, _, _⟩ :=
            exists_band_of_abs_eval_lt_two hvs (abs_lt.mpr ⟨hpz_gt, hpz_lt⟩)
          refine ⟨z, ⟨Set.Icc u v, hband, ⟨huz.le, hzv.le⟩⟩, ?_⟩
          rw [Real.dist_eq, show t - z = -(η / 2) by dsimp [z]; ring, abs_neg,
            abs_of_pos (half_pos hη)]
          linarith [min_le_right (min δ₁ δ₂) ε]

end Papers.arxiv_2202_08592
