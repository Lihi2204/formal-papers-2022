module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07225.Defs

import PaperLib.Dynamics.Interval.Covering
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Zorn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Basic Interval Covering Reductions and Minimal Ordered Covering Decomposition

This module formalizes the basic periodic-point reduction mechanisms and the minimal ordered
covering decomposition for continuous interval covering families on $\mathbb{R}$ from Yihan Wang's
paper (`arXiv:2205.07225v1`), under standard Lean axioms:

1. **One-interval, permutation, and endomap coverings**: fixed-point existence on a self-covering
   closed interval (`exists_fixedPt_of_Icc_subset_image`,
   `exists_periodicPt_of_isIntervalCovering_one`) and periodic-point forcing of period at most $k$
   under permutation and endomap covering transitions (`exists_periodicPt_of_perm_covering`,
   `exists_periodicPt_of_endomap_covering`).
2. **Exact subinterval pullback with endpoint matching**: Block--Coppel refinement to a subinterval
   whose image is exactly $[c, d]$ and whose endpoints map onto $\{c, d\}$
   (`exists_exact_subinterval_with_endpoints`).
3. **Overlapping self-image return and iterate subcoverings**: period at most $2$ from right or
   left self-overlap when the outer endpoint returns (`exists_periodicPt_le_two_of_right_overlap`,
   `exists_periodicPt_le_two_of_left_overlap`), and period transfer along an iterate subcovering
   (`exists_periodicPt_of_iterate_subcovering`).
4. **Minimal ordered covering decomposition**: `IsMinimalOrderedCovering` characterizes a minimal
   ordered family of $k$ pairwise disjoint non-degenerate closed intervals with sorted image
   intervals, boundary pinning, and the transition dichotomy;
   `exists_minimalOrderedCovering_or_periodicPt` either extracts a periodic point of period at most
   $k$ (via induction on smaller families) or produces a minimal ordered covering contained in the
   original union.

## Main declarations

- `Papers.arxiv_2205_07225.exists_fixedPt_of_Icc_subset_image`,
  `Papers.arxiv_2205_07225.exists_fixedPt_of_isIntervalCovering_one`,
  `Papers.arxiv_2205_07225.exists_periodicPt_of_isIntervalCovering_one`: one-interval covering
  fixed-point theorems.
- `Papers.arxiv_2205_07225.exists_periodicPt_of_perm_covering`,
  `Papers.arxiv_2205_07225.exists_periodicPt_of_endomap_covering`: permutation and endomap
  covering periodic-point theorems.
- `Papers.arxiv_2205_07225.exists_exact_subinterval_with_endpoints`: exact subinterval pullback
  with endpoint matching.
- `Papers.arxiv_2205_07225.exists_periodicPt_le_two_of_right_overlap`,
  `Papers.arxiv_2205_07225.exists_periodicPt_le_two_of_left_overlap`,
  `Papers.arxiv_2205_07225.exists_periodicPt_of_iterate_subcovering`: overlap and iterate
  subcovering reductions.
- `Papers.arxiv_2205_07225.IsMinimalOrderedCovering`,
  `Papers.arxiv_2205_07225.isMinimalOrderedCovering_def`,
  `Papers.arxiv_2205_07225.isMinimalOrderedCovering_iff`,
  `Papers.arxiv_2205_07225.exists_minimalOrderedCovering_or_periodicPt`: minimal ordered covering
  predicate and decomposition theorem.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 2, Example 2.1: `exists_fixedPt_of_Icc_subset_image`,
    `exists_fixedPt_of_isIntervalCovering_one`, `exists_periodicPt_of_isIntervalCovering_one`.
  - Section 2, Example 2.3: `exists_periodicPt_of_perm_covering`,
    `exists_periodicPt_of_endomap_covering`.
  - Section 2, Lemma 2.4: `exists_exact_subinterval_with_endpoints`.
  - Section 2, Remark 2.5: `IsMinimalOrderedCovering`,
    `exists_minimalOrderedCovering_or_periodicPt`.
  - Section 2, Example 2.6: `exists_periodicPt_le_two_of_right_overlap`,
    `exists_periodicPt_le_two_of_left_overlap`.
  - Section 2, Example 2.8: `exists_periodicPt_of_iterate_subcovering`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-! ### 1. Basic interval covering reductions -/

/-- If $a \le b$, $f$ is continuous on $[a, b]$, and $[a, b] \subseteq f([a, b])$, then $f$ admits
a fixed point $x_0 \in [a, b]$. -/
theorem exists_fixedPt_of_Icc_subset_image {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hcov : Set.Icc a b ⊆ f '' Set.Icc a b) :
    ∃ x₀ ∈ Set.Icc a b, f x₀ = x₀ := by
  have hcov' : Dynamics.IntervalCovers f a b a b := Dynamics.intervalCovers_iff.mpr ⟨hab, hab, hcov⟩
  exact hcov'.exists_isFixedPt_mem_Icc hf

/-- Every one-interval continuous covering family $(I; f)$ admits a fixed point in $I_0$. -/
theorem exists_fixedPt_of_isIntervalCovering_one {I : Fin 1 → Set ℝ} {f : ℝ → ℝ}
    (h : IsIntervalCovering I f) : ∃ x₀ ∈ I 0, f x₀ = x₀ := by
  rcases isClosedInterval_iff.mp (h.isClosedInterval 0) with ⟨a, b, hab, hI0⟩
  have hunion : (⋃ i : Fin 1, I i) = Set.Icc a b := by ext x; simp [hI0]
  obtain ⟨x₀, hx₀, hfix⟩ := exists_fixedPt_of_Icc_subset_image hab h.continuous.continuousOn
    (by simpa only [hunion] using h.subset_image)
  exact ⟨x₀, hI0 ▸ hx₀, hfix⟩

/-- Every one-interval continuous covering family $(I; f)$ admits a periodic point of period $1$
in $\bigcup_i I_i$. -/
theorem exists_periodicPt_of_isIntervalCovering_one {I : Fin 1 → Set ℝ} {f : ℝ → ℝ}
    (h : IsIntervalCovering I f) :
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ 1 ∧ f^[l] x₀ = x₀ := by
  obtain ⟨x₀, hx₀, hfix⟩ := exists_fixedPt_of_isIntervalCovering_one h
  exact ⟨x₀, Set.mem_iUnion.mpr ⟨0, hx₀⟩, 1, le_rfl, le_rfl, by simpa using hfix⟩

/-- If $k \ge 1$ closed intervals $(I_i)_{i \in \mathrm{Fin}\,k}$ satisfy $I_{\sigma(i)} \subseteq
f(I_i)$ for some permutation $\sigma$ of $\mathrm{Fin}\,k$ and continuous $f$, then every $I_{i_0}$
contains a periodic point of $f$ of period at most $k$. -/
theorem exists_periodicPt_of_perm_covering {k : ℕ} (hk : 1 ≤ k) {I : Fin k → Set ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hI : ∀ i, IsClosedInterval (I i)) (σ : Equiv.Perm (Fin k))
    (hcov : ∀ i, I (σ i) ⊆ f '' I i) (i₀ : Fin k) :
    ∃ x₀ ∈ I i₀, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  have _ : NeZero k := ⟨by omega⟩
  obtain ⟨u, v, huv, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (k + 1) ↦ (σ^[n.1]) i₀) (by simp)
  wlog hlt : u < v generalizing u v
  · exact this v u huv.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) huv.symm)
  let l : ℕ := v.1 - u.1
  have hperm_l : (σ^[l]) i₀ = i₀ := σ.injective.iterate u.1 <| by
    rw [← Function.iterate_add_apply, show u.1 + l = v.1 by omega]; exact heq.symm
  have hiter_cov : ∀ m : ℕ, I ((σ^[m]) i₀) ⊆ (f^[m]) '' I i₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ', Set.image_comp]
      exact (hcov _).trans (Set.image_mono ih)
  rcases isClosedInterval_iff.mp (hI i₀) with ⟨a, b, hab, hI₀⟩
  obtain ⟨x₀, hx₀, hfix⟩ := exists_fixedPt_of_Icc_subset_image hab (hf.iterate l).continuousOn
    (hI₀ ▸ by simpa only [hperm_l] using hiter_cov l)
  exact ⟨x₀, hI₀ ▸ hx₀, l, by omega, by omega, hfix⟩

/-- If $k \ge 1$ closed intervals $(I_i)_{i \in \mathrm{Fin}\,k}$ satisfy
$I_j \subseteq f(I_{g(j)})$ for some endomap $g : \mathrm{Fin}\,k \to \mathrm{Fin}\,k$ and
continuous $f$, then $\bigcup_i I_i$ contains a periodic point of $f$ of period at most $k$. -/
theorem exists_periodicPt_of_endomap_covering {k : ℕ} (hk : 1 ≤ k) {I : Fin k → Set ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hI : ∀ i, IsClosedInterval (I i)) (g : Fin k → Fin k)
    (hcov : ∀ j, I j ⊆ f '' I (g j)) :
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  let i0 : Fin k := ⟨0, hk⟩
  obtain ⟨u, v, huv, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (k + 1) ↦ (g^[n.1]) i0) (by simp)
  wlog hlt : u < v generalizing u v
  · exact this v u huv.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) huv.symm)
  let j₀ : Fin k := (g^[u.1]) i0; let l : ℕ := v.1 - u.1
  have hg_l : (g^[l]) j₀ = j₀ := by
    dsimp only [j₀, l]; rw [← Function.iterate_add_apply, show v.1 - u.1 + u.1 = v.1 by omega]
    exact heq.symm
  have hiter_cov : ∀ m : ℕ, I j₀ ⊆ (f^[m]) '' I ((g^[m]) j₀) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ, Set.image_comp]
      exact ih.trans (Set.image_mono (hcov _))
  rcases isClosedInterval_iff.mp (hI j₀) with ⟨a, b, hab, hIj₀⟩
  obtain ⟨x₀, hx₀, hfix⟩ := exists_fixedPt_of_Icc_subset_image hab (hf.iterate l).continuousOn
    (hIj₀ ▸ by simpa only [hg_l] using hiter_cov l)
  exact ⟨x₀, Set.mem_iUnion.mpr ⟨j₀, hIj₀ ▸ hx₀⟩, l, by omega, by omega, hfix⟩

/-- If $f$ is continuous on $[a, b]$ ($a \le b$) and $[c, d] \subseteq f([a, b])$ ($c \le d$), then
there exists a subinterval $[a', b'] \subseteq [a, b]$ with $f([a', b']) = [c, d]$ whose endpoints
map onto $\{c, d\}$. -/
theorem exists_exact_subinterval_with_endpoints {a b c d : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (Set.Icc a b))
    (hcov : Set.Icc c d ⊆ f '' Set.Icc a b) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧
      f '' Set.Icc a' b' = Set.Icc c d ∧
      ((f a' = c ∧ f b' = d) ∨ (f a' = d ∧ f b' = c)) := by
  obtain ⟨a', b', haa', ha'b', hb'b, _, himg, hend⟩ :=
    (Dynamics.intervalCovers_iff.mpr ⟨hab, hcd, hcov⟩).exists_exact_subinterval hf
  exact ⟨a', b', haa', ha'b', hb'b, himg, hend⟩

/-- If $f$ is continuous with $a < c \le b < d$, endpoints of $[a, b]$ map onto $\{c, d\}$,
and $f(d) \le b$, then $f$ admits a point $x_0 \in [a, b]$ of period at most $2$. -/
theorem exists_periodicPt_le_two_of_right_overlap {a b c d : ℝ} {f : ℝ → ℝ}
    (hac : a < c) (hcb : c ≤ b) (hbd : b < d) (hf : Continuous f)
    (hend : (f a = c ∧ f b = d) ∨ (f a = d ∧ f b = c)) (hfd : f d ≤ b) :
    ∃ x₀ ∈ Set.Icc a b, f x₀ = x₀ ∨ f^[2] x₀ = x₀ := by
  have hab : a ≤ b := hac.le.trans hcb
  rcases hend with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
  · by_cases hfix : ∃ x₀ ∈ Set.Icc a b, f x₀ = x₀
    · rcases hfix with ⟨x₀, hx₀, hfx₀⟩; exact ⟨x₀, hx₀, Or.inl hfx₀⟩
    · have hgt : ∀ x ∈ Set.Icc a b, x < f x := fun x hx ↦ by
        by_contra! hle
        obtain ⟨x₀, hx₀, hfx₀⟩ := exists_mem_Icc_isFixedPt
          (hf.continuousOn.mono (Set.Icc_subset_Icc_right hx.2)) hx.1 (hfa ▸ hac.le) hle
        exact hfix ⟨x₀, Set.Icc_subset_Icc_right hx.2 hx₀, hfx₀⟩
      have hf2_a : a ≤ f^[2] a := by
        change a ≤ f (f a); rw [hfa]; exact (hac.trans (hgt c ⟨hac.le, hcb⟩)).le
      have hf2_b : f^[2] b ≤ b := by change f (f b) ≤ b; rw [hfb]; exact hfd
      obtain ⟨x₀, hx₀, hfx₀⟩ :=
        exists_mem_Icc_isFixedPt (hf.iterate 2).continuousOn hab hf2_a hf2_b
      exact ⟨x₀, hx₀, Or.inr hfx₀⟩
  · obtain ⟨x₀, hx₀, hfx₀⟩ := exists_mem_Icc_isFixedPt hf.continuousOn hab
      (by rw [hfa]; exact (hac.le.trans hcb).trans hbd.le) (by rw [hfb]; exact hcb)
    exact ⟨x₀, hx₀, Or.inl hfx₀⟩

/-- If $f$ is continuous with $c < a \le d < b$, endpoints of $[a, b]$ map onto $\{c, d\}$,
and $a \le f(c)$, then $f$ admits a point $x_0 \in [a, b]$ of period at most $2$. -/
theorem exists_periodicPt_le_two_of_left_overlap {a b c d : ℝ} {f : ℝ → ℝ}
    (hca : c < a) (had : a ≤ d) (hdb : d < b) (hf : Continuous f)
    (hend : (f a = c ∧ f b = d) ∨ (f a = d ∧ f b = c)) (hfc : a ≤ f c) :
    ∃ x₀ ∈ Set.Icc a b, f x₀ = x₀ ∨ f^[2] x₀ = x₀ := by
  have hab : a ≤ b := had.trans hdb.le
  rcases hend with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
  · by_cases hfix : ∃ x₀ ∈ Set.Icc a b, f x₀ = x₀
    · rcases hfix with ⟨x₀, hx₀, hfx₀⟩; exact ⟨x₀, hx₀, Or.inl hfx₀⟩
    · have hlt : ∀ x ∈ Set.Icc a b, f x < x := fun x hx ↦ by
        by_contra! hle
        obtain ⟨x₀, hx₀, hfx₀⟩ := exists_mem_Icc_isFixedPt
          (hf.continuousOn.mono (Set.Icc_subset_Icc_left hx.1)) hx.2 hle (hfb ▸ hdb.le)
        exact hfix ⟨x₀, Set.Icc_subset_Icc_left hx.1 hx₀, hfx₀⟩
      have hf2_a : a ≤ f^[2] a := by change a ≤ f (f a); rw [hfa]; exact hfc
      have hf2_b : f^[2] b ≤ b := by
        change f (f b) ≤ b; rw [hfb]; exact ((hlt d ⟨had, hdb.le⟩).trans hdb).le
      obtain ⟨x₀, hx₀, hfx₀⟩ :=
        exists_mem_Icc_isFixedPt (hf.iterate 2).continuousOn hab hf2_a hf2_b
      exact ⟨x₀, hx₀, Or.inr hfx₀⟩
  · obtain ⟨x₀, hx₀, hfx₀⟩ := exists_mem_Icc_isFixedPt hf.continuousOn hab
      (by rw [hfa]; exact had) (by rw [hfb]; exact (lt_of_lt_of_le hca (had.trans hdb.le)).le)
    exact ⟨x₀, hx₀, Or.inl hfx₀⟩

/-- If a subfamily $K : \mathrm{Fin}\,m \to \mathcal{P}(\mathbb{R})$ contained in
$\bigcup_i I_i$ ($d \ge 1$, $m d \le k$) admits a periodic point of period at most $m$ under
$f^{[d]}$, then $\bigcup_i I_i$ contains a periodic point of $f$ of period at most $k$. -/
theorem exists_periodicPt_of_iterate_subcovering {k m d : ℕ} (hd : 1 ≤ d) (hmd : m * d ≤ k)
    {I : Fin k → Set ℝ} {K : Fin m → Set ℝ} {f : ℝ → ℝ}
    (hsub : ⋃ j, K j ⊆ ⋃ i, I i)
    (hm_thm : ∃ x₀ ∈ ⋃ j, K j, ∃ l, 1 ≤ l ∧ l ≤ m ∧ (f^[d])^[l] x₀ = x₀) :
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  rcases hm_thm with ⟨x₀, hx₀, l, hl1, hlm, hper⟩
  refine ⟨x₀, hsub hx₀, d * l, Nat.mul_pos hd hl1, ?_, ?_⟩
  · calc d * l ≤ d * m := Nat.mul_le_mul_left d hlm
      _ = m * d := Nat.mul_comm d m
      _ ≤ k := hmd
  · rw [Function.iterate_mul]; exact hper

/-! ### 2. Minimal ordered covering predicate -/

/-- A family of $k$ closed intervals $[a_m, b_m]$ with sorted image intervals $[c_q, d_q]$,
image permutation $\pi$, and endpoint orientations $\mathrm{ori}$ is a minimal ordered covering
under $f$ if $f$ is continuous, the intervals $[a_m, b_m]$ are non-degenerate and strictly ordered,
no proper nonempty subfamily covers itself, the image intervals $[c_q, d_q]$ are non-degenerate
and sorted with pinned outer boundaries, adjacent image intervals satisfy the contact/gap dichotomy,
and each $[a_m, b_m]$ maps exactly onto $[c_{\pi(m)}, d_{\pi(m)}]$ with endpoints matching
according to $\mathrm{ori}(m)$. -/
def IsMinimalOrderedCovering {k : ℕ} (a b c d : Fin k → ℝ)
    (π : Equiv.Perm (Fin k)) (ori : Fin k → Bool) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧
    (∀ m : Fin k, a m < b m) ∧
    (∀ ⦃m₁ m₂ : Fin k⦄, m₁ < m₂ → b m₁ < a m₂) ∧
    (∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
      ¬ (⋃ j ∈ S, Set.Icc (a j) (b j) ⊆ ⋃ i ∈ S, Set.Icc (c (π i)) (d (π i)))) ∧
    (∀ q : Fin k, c q < d q) ∧
    (∀ q : Fin (k - 1), d ⟨q.1, by omega⟩ ≤ c ⟨q.1 + 1, by omega⟩) ∧
    (∀ h0 : 0 < k, c ⟨0, h0⟩ = a ⟨0, h0⟩ ∧ d ⟨k - 1, by omega⟩ = b ⟨k - 1, by omega⟩) ∧
    (∀ q : Fin (k - 1),
      (d ⟨q.1, by omega⟩ = c ⟨q.1 + 1, by omega⟩ ∧
        ∃ m : Fin k, a m < d ⟨q.1, by omega⟩ ∧ d ⟨q.1, by omega⟩ < b m) ∨
      (d ⟨q.1, by omega⟩ < c ⟨q.1 + 1, by omega⟩ ∧
        ∃ m : Fin (k - 1),
          d ⟨q.1, by omega⟩ = b ⟨m.1, by omega⟩ ∧
          c ⟨q.1 + 1, by omega⟩ = a ⟨m.1 + 1, by omega⟩)) ∧
    (∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c (π m)) (d (π m)) ∧
      (if ori m then f (a m) = c (π m) ∧ f (b m) = d (π m)
       else f (a m) = d (π m) ∧ f (b m) = c (π m)))

/-- Definitional unfolding of `IsMinimalOrderedCovering`. -/
lemma isMinimalOrderedCovering_def {k : ℕ} (a b c d : Fin k → ℝ)
    (π : Equiv.Perm (Fin k)) (ori : Fin k → Bool) (f : ℝ → ℝ) :
    IsMinimalOrderedCovering a b c d π ori f =
      (Continuous f ∧
        (∀ m : Fin k, a m < b m) ∧
        (∀ ⦃m₁ m₂ : Fin k⦄, m₁ < m₂ → b m₁ < a m₂) ∧
        (∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
          ¬ (⋃ j ∈ S, Set.Icc (a j) (b j) ⊆ ⋃ i ∈ S, Set.Icc (c (π i)) (d (π i)))) ∧
        (∀ q : Fin k, c q < d q) ∧
        (∀ q : Fin (k - 1), d ⟨q.1, by omega⟩ ≤ c ⟨q.1 + 1, by omega⟩) ∧
        (∀ h0 : 0 < k, c ⟨0, h0⟩ = a ⟨0, h0⟩ ∧ d ⟨k - 1, by omega⟩ = b ⟨k - 1, by omega⟩) ∧
        (∀ q : Fin (k - 1),
          (d ⟨q.1, by omega⟩ = c ⟨q.1 + 1, by omega⟩ ∧
            ∃ m : Fin k, a m < d ⟨q.1, by omega⟩ ∧ d ⟨q.1, by omega⟩ < b m) ∨
          (d ⟨q.1, by omega⟩ < c ⟨q.1 + 1, by omega⟩ ∧
            ∃ m : Fin (k - 1),
              d ⟨q.1, by omega⟩ = b ⟨m.1, by omega⟩ ∧
              c ⟨q.1 + 1, by omega⟩ = a ⟨m.1 + 1, by omega⟩)) ∧
        (∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c (π m)) (d (π m)) ∧
          (if ori m then f (a m) = c (π m) ∧ f (b m) = d (π m)
           else f (a m) = d (π m) ∧ f (b m) = c (π m)))) :=
  rfl

/-- Equivalence characterization of `IsMinimalOrderedCovering`. -/
@[simp, grind =]
lemma isMinimalOrderedCovering_iff {k : ℕ} {a b c d : Fin k → ℝ}
    {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ} :
    IsMinimalOrderedCovering a b c d π ori f ↔
      Continuous f ∧
        (∀ m : Fin k, a m < b m) ∧
        (∀ ⦃m₁ m₂ : Fin k⦄, m₁ < m₂ → b m₁ < a m₂) ∧
        (∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
          ¬ (⋃ j ∈ S, Set.Icc (a j) (b j) ⊆ ⋃ i ∈ S, Set.Icc (c (π i)) (d (π i)))) ∧
        (∀ q : Fin k, c q < d q) ∧
        (∀ q : Fin (k - 1), d ⟨q.1, by omega⟩ ≤ c ⟨q.1 + 1, by omega⟩) ∧
        (∀ h0 : 0 < k, c ⟨0, h0⟩ = a ⟨0, h0⟩ ∧ d ⟨k - 1, by omega⟩ = b ⟨k - 1, by omega⟩) ∧
        (∀ q : Fin (k - 1),
          (d ⟨q.1, by omega⟩ = c ⟨q.1 + 1, by omega⟩ ∧
            ∃ m : Fin k, a m < d ⟨q.1, by omega⟩ ∧ d ⟨q.1, by omega⟩ < b m) ∨
          (d ⟨q.1, by omega⟩ < c ⟨q.1 + 1, by omega⟩ ∧
            ∃ m : Fin (k - 1),
              d ⟨q.1, by omega⟩ = b ⟨m.1, by omega⟩ ∧
              c ⟨q.1 + 1, by omega⟩ = a ⟨m.1 + 1, by omega⟩)) ∧
        (∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c (π m)) (d (π m)) ∧
          (if ori m then f (a m) = c (π m) ∧ f (b m) = d (π m)
           else f (a m) = d (π m) ∧ f (b m) = c (π m))) :=
  Iff.rfl

/-! ### 3. Minimal ordered covering decomposition -/

private lemma exists_lower_bound_of_isChain_finset {α : Type*} [Preorder α] {C : Set α}
    (hC : IsChain (· ≤ ·) C) (s : Finset α) (hs : s.Nonempty) (hsC : ∀ a ∈ s, a ∈ C) :
    ∃ m ∈ C, ∀ a ∈ s, m ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert x t _ ih =>
    have hxC : x ∈ C := hsC x (Finset.mem_insert_self x t)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · refine ⟨x, hxC, fun a ha ↦ ?_⟩
      rcases Finset.mem_singleton.mp ha with rfl
      exact le_rfl
    · obtain ⟨m, hmC, hm⟩ := ih ht (fun a ha ↦ hsC a (Finset.mem_insert_of_mem ha))
      rcases hC.total hxC hmC with hxm | hmx
      · refine ⟨x, hxC, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact le_rfl
        · exact hxm.trans (hm a hat)
      · refine ⟨m, hmC, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | hat
        · exact hmx
        · exact hm a hat

private lemma exists_minimal_isIntervalCovering {k : ℕ} {I : Fin k → Set ℝ} {f : ℝ → ℝ}
    (h : IsIntervalCovering I f) :
    ∃ J : Fin k → Set ℝ, (∀ i, J i ⊆ I i) ∧ IsIntervalCovering J f ∧
      ∀ J' : Fin k → Set ℝ, (∀ i, J' i ⊆ J i) → IsIntervalCovering J' f → J' = J := by
  classical
  let ℱ : Set (Fin k → Set ℝ) := {J | (∀ i, J i ⊆ I i) ∧ IsIntervalCovering J f}
  obtain ⟨J₀, hJ₀_le, hJ₀_mem, hJ₀_min⟩ := zorn_ge_nonempty₀ ℱ (fun C hCℱ hC J_ref hJ_ref ↦ by
    have hC_le : IsChain (· ≤ ·) C := hC.symm
    let J_inf : Fin k → Set ℝ := fun i ↦ ⋂ J ∈ C, J i
    have hJ_inf_le : ∀ J ∈ C, J_inf ≤ J := fun J hJ i ↦ Set.biInter_subset_of_mem hJ
    have hJ_inf_int : ∀ i, IsClosedInterval (J_inf i) := fun i ↦ by
      rw [isClosedInterval_iff_isCompact_convex_nonempty]
      have hcl : IsClosed (J_inf i) :=
        isClosed_biInter fun J hJ ↦ ((hCℱ hJ).2.isClosedInterval i).isClosed
      have hne_C : Nonempty C := ⟨⟨J_ref, hJ_ref⟩⟩
      let F : C → Set ℝ := fun J ↦ J.1 i
      have hdir : Directed (· ⊇ ·) F := fun J₁ J₂ ↦ by
        rcases hC_le.total J₁.2 J₂.2 with h12 | h21
        exacts [⟨J₁, Set.Subset.rfl, h12 i⟩, ⟨J₂, h21 i, Set.Subset.rfl⟩]
      have hne_F := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir
        (fun J ↦ ((hCℱ J.2).2.isClosedInterval i).nonempty)
        (fun J ↦ ((hCℱ J.2).2.isClosedInterval i).isCompact)
        (fun J ↦ ((hCℱ J.2).2.isClosedInterval i).isClosed)
      have heq_F : J_inf i = ⋂ J : C, F J := by ext x; simp [J_inf, F]
      exact ⟨((hCℱ hJ_ref).2.isClosedInterval i).isCompact.of_isClosed_subset hcl
          (hJ_inf_le J_ref hJ_ref i),
        convex_iInter fun J ↦ convex_iInter fun hJ ↦ ((hCℱ hJ).2.isClosedInterval i).convex,
        heq_F ▸ hne_F⟩
    have hJ_inf_cov : ⋃ i, J_inf i ⊆ f '' ⋃ i, J_inf i := by
      intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨i₀, hyi₀⟩
      have hne_C : Nonempty C := ⟨⟨J_ref, hJ_ref⟩⟩
      let K : C → Set ℝ := fun J ↦ (⋃ i, J.1 i) ∩ f ⁻¹' {y}
      have hdir : Directed (· ⊇ ·) K := fun J₁ J₂ ↦ by
        rcases hC_le.total J₁.2 J₂.2 with h12 | h21
        exacts [⟨J₁, Set.Subset.rfl, Set.inter_subset_inter_left _ (Set.iUnion_mono h12)⟩,
          ⟨J₂, Set.inter_subset_inter_left _ (Set.iUnion_mono h21), Set.Subset.rfl⟩]
      have hcomp_u : ∀ J : C, IsCompact (⋃ i, J.1 i) := fun J ↦
        isCompact_iUnion fun i ↦ ((hCℱ J.2).2.isClosedInterval i).isCompact
      have hcl_K : ∀ J : C, IsClosed (K J) := fun J ↦
        (hcomp_u J).isClosed.inter (isClosed_singleton.preimage h.continuous)
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir
        (fun J ↦ (hCℱ J.2).2.subset_image
          (Set.mem_iUnion.mpr ⟨i₀, Set.biInter_subset_of_mem J.2 hyi₀⟩))
        (fun J ↦ (hcomp_u J).of_isClosed_subset (hcl_K J) Set.inter_subset_left) hcl_K
      refine ⟨x, ?_, by simpa [K] using (Set.mem_iInter.mp hx ⟨J_ref, hJ_ref⟩).2⟩
      by_contra hnot
      have hmiss : ∀ i : Fin k, ∃ J_i ∈ C, x ∉ J_i i := fun i ↦ by
        by_contra! hall; exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_biInter hall⟩)
      choose J_fn hJ_fnC hJ_fnx using hmiss
      have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, Fin.pos i₀⟩, Finset.mem_univ _⟩
      obtain ⟨J_star, hJ_starC, hJ_star_le⟩ := exists_lower_bound_of_isChain_finset hC_le
        (Finset.univ.image J_fn) (huniv_ne.image J_fn)
        (fun J hJS ↦ by rcases Finset.mem_image.mp hJS with ⟨i, _, rfl⟩; exact hJ_fnC i)
      rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hx ⟨J_star, hJ_starC⟩).1 with ⟨i, hxi⟩
      exact hJ_fnx i (hJ_star_le (J_fn i) (Finset.mem_image_of_mem J_fn (Finset.mem_univ i)) i hxi)
    exact ⟨J_inf, ⟨fun i ↦ (hJ_inf_le J_ref hJ_ref i).trans ((hCℱ hJ_ref).1 i),
      isIntervalCovering_iff.mpr ⟨h.continuous, hJ_inf_int, hJ_inf_cov⟩⟩, hJ_inf_le⟩)
    I ⟨fun _ ↦ Set.Subset.rfl, h⟩
  refine ⟨J₀, hJ₀_le, hJ₀_mem.2, fun J' hsub hcov' ↦ ?_⟩
  exact funext fun i ↦ Set.Subset.antisymm (hsub i)
    (hJ₀_min ⟨fun i ↦ (hsub i).trans (hJ₀_le i), hcov'⟩ hsub i)

private lemma isClosedInterval_union_of_nonempty_inter {A B : Set ℝ}
    (hA : IsClosedInterval A) (hB : IsClosedInterval B) (hAB : (A ∩ B).Nonempty) :
    IsClosedInterval (A ∪ B) := by
  rcases isClosedInterval_iff.mp hA with ⟨a₁, b₁, _, rfl⟩
  rcases isClosedInterval_iff.mp hB with ⟨a₂, b₂, _, rfl⟩
  rcases hAB with ⟨z, hzA, hzB⟩
  rw [isClosedInterval_iff]
  refine ⟨min a₁ a₂, max b₁ b₂, le_trans (min_le_of_left_le hzA.1) (le_max_of_le_left hzA.2), ?_⟩
  ext x; constructor
  · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
    exacts [⟨min_le_of_left_le hx1, le_max_of_le_left hx2⟩,
      ⟨min_le_of_right_le hx1, le_max_of_le_right hx2⟩]
  · rintro ⟨hx_min, hx_max⟩
    rcases le_total x z with hxz | hzx
    · rcases le_total a₁ a₂ with ha12 | ha21
      · left; exact ⟨by rw [min_eq_left ha12] at hx_min; exact hx_min, hxz.trans hzA.2⟩
      · right; exact ⟨by rw [min_eq_right ha21] at hx_min; exact hx_min, hxz.trans hzB.2⟩
    · rcases le_total b₁ b₂ with hb12 | hb21
      · right; exact ⟨hzB.1.trans hzx, by rw [max_eq_right hb12] at hx_max; exact hx_max⟩
      · left; exact ⟨hzA.1.trans hzx, by rw [max_eq_left hb21] at hx_max; exact hx_max⟩

private lemma exists_periodicPt_of_subcovering_finset {k : ℕ} {I J : Fin k → Set ℝ} {f : ℝ → ℝ}
    (hJ : IsIntervalCovering J f) (hJI : ∀ i, J i ⊆ I i)
    (N : Finset (Fin k)) (hN : N.Nonempty) (hN_lt : N.card < k)
    (hNcov : ⋃ n ∈ N, J n ⊆ f '' ⋃ n ∈ N, J n)
    (ih : ∀ ⦃k' : ℕ⦄, 1 ≤ k' → k' < k →
      ∀ (K : Fin k' → Set ℝ) (g : ℝ → ℝ), IsIntervalCovering K g →
        ∃ x₀ ∈ ⋃ j, K j, ∃ l, 1 ≤ l ∧ l ≤ k' ∧ g^[l] x₀ = x₀) :
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  let e : N ≃ Fin N.card := N.equivFin
  let K : Fin N.card → Set ℝ := fun m ↦ J (e.symm m).1
  have hK_union : (⋃ m, K m) = ⋃ n ∈ N, J n := by
    ext x; simp only [Set.mem_iUnion, K]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨(e.symm m).1, (e.symm m).2, hm⟩,
      fun ⟨n, hn, hxn⟩ ↦ ⟨e ⟨n, hn⟩, by simpa using hxn⟩⟩
  have hK : IsIntervalCovering K f := isIntervalCovering_iff.mpr
    ⟨hJ.continuous, fun m ↦ hJ.isClosedInterval _, by simpa only [hK_union] using hNcov⟩
  obtain ⟨x₀, hx₀, l, hl1, hlN, hper⟩ := ih (Finset.one_le_card.mpr hN) hN_lt K f hK
  rw [hK_union] at hx₀
  rcases Set.mem_iUnion₂.mp hx₀ with ⟨n, _, hxn⟩
  exact ⟨x₀, Set.mem_iUnion.mpr ⟨n, hJI n hxn⟩, l, hl1, hlN.trans hN_lt.le, hper⟩

private lemma periodicPt_of_all_singleton {k : ℕ} (hk : 1 ≤ k) {J : Fin k → Set ℝ} {f : ℝ → ℝ}
    (hJcov : ⋃ i, J i ⊆ f '' ⋃ i, J i) (hsing : ∀ i, ∃ p : ℝ, J i = {p}) :
    ∃ x₀ ∈ ⋃ i, J i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  classical
  choose p hp using hsing
  let F : Finset ℝ := Finset.univ.image p
  have hF_set : (F : Set ℝ) = ⋃ i, J i := by ext x; simp [F, hp]
  have hF_ne : F.Nonempty := ⟨p ⟨0, hk⟩, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
  have hF_card : F.card ≤ k := Finset.card_image_le.trans_eq (Finset.card_fin k)
  have hpre : ∀ y : F, ∃ x : F, f x.1 = y.1 := fun y ↦ by
    obtain ⟨x, hxU, hfx⟩ := hJcov (hF_set ▸ Finset.mem_coe.mpr y.2)
    exact ⟨⟨x, by rw [← Finset.mem_coe, hF_set]; exact hxU⟩, hfx⟩
  choose g hg using hpre
  have hg_iter : ∀ (m : ℕ) (y : F), f^[m] (g^[m] y).1 = y.1 := by
    intro m y; induction m generalizing y with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply g m y, ih, hg]
  let y₀ : F := ⟨hF_ne.choose, hF_ne.choose_spec⟩
  obtain ⟨u, v, huv, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (F.card + 1) ↦ (g^[n.1]) y₀) (by simp)
  wlog hlt : u < v generalizing u v
  · exact this v u huv.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) huv.symm)
  let x₀ : F := (g^[u.1]) y₀
  have hgx₀ : (g^[v.1 - u.1]) x₀ = x₀ := by
    dsimp only [x₀]
    rw [← Function.iterate_add_apply, show v.1 - u.1 + u.1 = v.1 by omega]
    exact heq.symm
  exact ⟨x₀.1, hF_set ▸ x₀.2, v.1 - u.1, by omega, by omega,
    by calc f^[v.1 - u.1] x₀.1 = f^[v.1 - u.1] (g^[v.1 - u.1] x₀).1 := by rw [hgx₀]
      _ = x₀.1 := hg_iter _ x₀⟩

private lemma Icc_subset_closure_sdiff_finite {u v : ℝ} (huv : u < v) {F : Set ℝ}
    (hF : F.Finite) : Set.Icc u v ⊆ closure (Set.Icc u v \ F) := by
  intro x hx; rw [mem_closure_iff]; intro o ho hxo
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho x hxo
  have hsub_oo : ∃ s t : ℝ, s < t ∧ Set.Ioo s t ⊆ o ∩ Set.Icc u v := by
    rcases eq_or_lt_of_le hx.1 with rfl | hux
    · refine ⟨u, min v (u + ε), lt_min huv (by linarith), fun y hy ↦ ⟨hball ?_,
        ⟨hy.1.le, hy.2.le.trans (min_le_left _ _)⟩⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      have hy2 : y < u + ε := hy.2.trans_le (min_le_right _ _)
      exact ⟨by linarith [hy.1], by linarith [hy.1]⟩
    · refine ⟨max u (x - ε), x, max_lt hux (by linarith), fun y hy ↦ ⟨hball ?_,
        ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans hx.2⟩⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      have hy1 : x - ε < y := (le_max_right _ _).trans_lt hy.1
      exact ⟨by linarith [hy.2], by linarith [hy.2]⟩
  rcases hsub_oo with ⟨s, t, hst, hsub⟩
  obtain ⟨y, hy_oo, hy_notF⟩ := ((Set.Ioo_infinite hst).sdiff hF).nonempty
  exact ⟨y, (hsub hy_oo).1, (hsub hy_oo).2, hy_notF⟩

private lemma minimal_ordered_disjoint_of_no_periodic {k : ℕ} (hk : 2 ≤ k)
    {I : Fin k → Set ℝ} {f : ℝ → ℝ} (h : IsIntervalCovering I f)
    (ih : ∀ ⦃k' : ℕ⦄, 1 ≤ k' → k' < k →
      ∀ (J : Fin k' → Set ℝ) (g : ℝ → ℝ), IsIntervalCovering J g →
        ∃ x₀ ∈ ⋃ j, J j, ∃ l, 1 ≤ l ∧ l ≤ k' ∧ g^[l] x₀ = x₀) :
    (∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀) ∨
      ∃ (a b : Fin k → ℝ),
        (⋃ m, Set.Icc (a m) (b m) ⊆ ⋃ i, I i) ∧
        (∀ m : Fin k, a m < b m) ∧
        (∀ ⦃m₁ m₂ : Fin k⦄, m₁ < m₂ → b m₁ < a m₂) ∧
        IsIntervalCovering (fun m ↦ Set.Icc (a m) (b m)) f ∧
        (∀ J' : Fin k → Set ℝ, (∀ m, J' m ⊆ Set.Icc (a m) (b m)) →
          IsIntervalCovering J' f → J' = fun m ↦ Set.Icc (a m) (b m)) ∧
        (∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
          ¬ (⋃ j ∈ S, Set.Icc (a j) (b j) ⊆ f '' ⋃ i ∈ S, Set.Icc (a i) (b i))) := by
  classical
  obtain ⟨J, hJI, hJ, hJ_min⟩ := exists_minimal_isIntervalCovering h
  have hJI_union : (⋃ i, J i) ⊆ ⋃ i, I i := Set.iUnion_mono hJI
  by_cases hover : ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ (J i₁ ∩ J i₂).Nonempty
  · rcases hover with ⟨i₁, i₂, hne, hinter⟩
    let E : Finset (Fin k) := Finset.univ.erase i₂
    have hE_card : E.card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₂), Finset.card_fin]
    let e : E ≃ Fin (k - 1) := E.equivFin.trans (finCongr hE_card)
    let K : Fin (k - 1) → Set ℝ := fun p ↦
      if (e.symm p).1 = i₁ then J i₁ ∪ J i₂ else J (e.symm p).1
    have hK_union : (⋃ p, K p) = ⋃ i, J i := by
      ext x; simp only [Set.mem_iUnion, K]; constructor
      · rintro ⟨p, hxp⟩; split_ifs at hxp
        · rcases hxp with hx1 | hx2; exacts [⟨i₁, hx1⟩, ⟨i₂, hx2⟩]
        · exact ⟨(e.symm p).1, hxp⟩
      · rintro ⟨i, hxi⟩
        by_cases hi2 : i = i₂
        · refine ⟨e ⟨i₁, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩⟩, ?_⟩
          simp [hi2 ▸ hxi]
        · refine ⟨e ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_univ i⟩⟩, ?_⟩
          simp only [Equiv.symm_apply_apply]; split_ifs with hq
          · exact Or.inl (hq ▸ hxi)
          · exact hxi
    have hK_int : ∀ p, IsClosedInterval (K p) := fun p ↦ by
      dsimp only [K]; split_ifs
      · exact isClosedInterval_union_of_nonempty_inter
          (hJ.isClosedInterval i₁) (hJ.isClosedInterval i₂) hinter
      · exact hJ.isClosedInterval _
    have hK : IsIntervalCovering K f := isIntervalCovering_iff.mpr
      ⟨hJ.continuous, hK_int, by simpa only [hK_union] using hJ.subset_image⟩
    obtain ⟨x₀, hx₀, l, hl1, hl_lt, hper⟩ := ih (by omega) (by omega : k - 1 < k) K f hK
    exact Or.inl ⟨x₀, hJI_union (hK_union ▸ hx₀), l, hl1, hl_lt.trans (by omega), hper⟩
  · push Not at hover
    choose u v huv hJ_eq using fun i ↦ isClosedInterval_iff.mp (hJ.isClosedInterval i)
    by_cases hall_nd : ∀ i : Fin k, u i < v i
    · let τ : Equiv.Perm (Fin k) := Tuple.sort u
      let a : Fin k → ℝ := u ∘ τ
      let b : Fin k → ℝ := v ∘ τ
      have hab_lt : ∀ m : Fin k, a m < b m := fun m ↦ hall_nd (τ m)
      have hab_sep : ∀ ⦃m₁ m₂ : Fin k⦄, m₁ < m₂ → b m₁ < a m₂ := by
        intro m₁ m₂ hm
        have hdisj : J (τ m₁) ∩ J (τ m₂) = ∅ := hover (τ m₁) (τ m₂) (τ.injective.ne hm.ne)
        by_contra! hle
        have hinter : a m₂ ∈ J (τ m₁) ∩ J (τ m₂) :=
          ⟨hJ_eq (τ m₁) ▸ ⟨Tuple.monotone_sort u hm.le, hle⟩,
            hJ_eq (τ m₂) ▸ ⟨le_rfl, (hab_lt m₂).le⟩⟩
        rw [hdisj] at hinter; exact hinter
      have hJ_ab : ∀ m, Set.Icc (a m) (b m) = J (τ m) := fun m ↦ (hJ_eq (τ m)).symm
      have hunion_eq : (⋃ m, Set.Icc (a m) (b m)) = ⋃ i, J i := by
        ext x; simp only [Set.mem_iUnion, hJ_ab]
        exact ⟨fun ⟨m, hm⟩ ↦ ⟨τ m, hm⟩, fun ⟨i, hi⟩ ↦ ⟨τ.symm i, by simpa using hi⟩⟩
      have hcov_ab : IsIntervalCovering (fun m ↦ Set.Icc (a m) (b m)) f :=
        isIntervalCovering_iff.mpr ⟨hJ.continuous, fun m ↦ isClosedInterval_Icc (hab_lt m).le,
          by simpa only [hunion_eq] using hJ.subset_image⟩
      have hmin_ab : ∀ J' : Fin k → Set ℝ, (∀ m, J' m ⊆ Set.Icc (a m) (b m)) →
          IsIntervalCovering J' f → J' = fun m ↦ Set.Icc (a m) (b m) := by
        intro J' hsub' hcov'
        let J'' : Fin k → Set ℝ := J' ∘ τ.symm
        have hU : (⋃ i, J'' i) = ⋃ m, J' m := by
          ext x; simp only [Set.mem_iUnion, J'']
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ.symm i, hi⟩, fun ⟨m, hm⟩ ↦ ⟨τ m, by simpa using hm⟩⟩
        have heq'' := hJ_min J'' (fun i ↦ by simpa [J'', hJ_ab (τ.symm i)] using hsub' (τ.symm i))
          (isIntervalCovering_iff.mpr ⟨hcov'.continuous, fun i ↦ hcov'.isClosedInterval _,
            by simpa only [hU] using hcov'.subset_image⟩)
        funext m; simpa [J'', hJ_ab m] using congrFun heq'' (τ m)
      by_cases hsubfam : ∃ S : Finset (Fin k), S.Nonempty ∧ S ≠ Finset.univ ∧
          (⋃ j ∈ S, Set.Icc (a j) (b j) ⊆ f '' ⋃ i ∈ S, Set.Icc (a i) (b i))
      · rcases hsubfam with ⟨S, hS_ne, hS_univ, hS_cov⟩
        have hS_lt : S.card < k := by
          simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS_univ)
        obtain ⟨x₀, hx₀, l, hl1, hlk, hper⟩ :=
          exists_periodicPt_of_subcovering_finset hcov_ab (fun m ↦ (hJ_ab m).symm ▸ hJI (τ m))
            S hS_ne hS_lt hS_cov ih
        rcases Set.mem_iUnion.mp hx₀ with ⟨i, hxi⟩
        exact Or.inl ⟨x₀, Set.mem_iUnion.mpr ⟨τ i, hxi⟩, l, hl1, hlk, hper⟩
      · push Not at hsubfam
        exact Or.inr ⟨a, b, hunion_eq ▸ hJI_union, hab_lt, hab_sep, hcov_ab, hmin_ab, hsubfam⟩
    · push Not at hall_nd
      let N : Finset (Fin k) := Finset.univ.filter (fun i ↦ u i < v i)
      let S : Finset (Fin k) := Finset.univ \ N
      have hS_ne : S.Nonempty := by
        rcases hall_nd with ⟨i₀, hi₀⟩
        exact ⟨i₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, by simp [N, not_lt.mpr hi₀]⟩⟩
      have hsing_eq : ∀ s ∈ S, u s = v s := fun s hs ↦
        le_antisymm (huv s) (not_lt.mp <| by simpa [N] using (Finset.mem_sdiff.mp hs).2)
      rcases N.eq_empty_or_nonempty with hN_empty | hN_ne
      · have hsing : ∀ i : Fin k, ∃ p : ℝ, J i = {p} := fun i ↦ ⟨u i, by
          have hiS : i ∈ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hN_empty ▸ Finset.notMem_empty i⟩
          rw [hJ_eq i, hsing_eq i hiS, Set.Icc_self]⟩
        obtain ⟨x₀, hx₀, l, hl1, hlk, hper⟩ :=
          periodicPt_of_all_singleton (by omega : 1 ≤ k) hJ.subset_image hsing
        exact Or.inl ⟨x₀, hJI_union hx₀, l, hl1, hlk, hper⟩
      · have hN_lt : N.card < k := by
          rcases hS_ne with ⟨s₀, hs₀⟩
          have hss : N ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hNu ↦
            (Finset.mem_sdiff.mp hs₀).2 (hNu.symm ▸ Finset.mem_univ s₀)
          simpa using Finset.card_lt_card hss
        let F : Set ℝ := f '' ⋃ s ∈ S, J s
        have hF_fin : F.Finite :=
          (Set.Finite.biUnion S.finite_toSet fun s hs ↦ by
            rw [hJ_eq s, hsing_eq s hs, Set.Icc_self]; exact Set.finite_singleton _).image f
        have hcl_N : IsClosed (⋃ n ∈ N, f '' J n) := isClosed_biUnion_finset fun n _ ↦
          ((hJ.isClosedInterval n).isCompact.image hJ.continuous).isClosed
        have hcov_N : ⋃ n ∈ N, J n ⊆ f '' ⋃ n ∈ N, J n := by
          rw [Set.image_iUnion₂]; intro y hy
          rcases Set.mem_iUnion₂.mp hy with ⟨n, hn, hyn⟩
          refine hcl_N.closure_subset_iff.mpr (fun z hz ↦ ?_)
            (Icc_subset_closure_sdiff_finite (Finset.mem_filter.mp hn).2 hF_fin (hJ_eq n ▸ hyn))
          rcases hz with ⟨hzI, hzF⟩
          obtain ⟨x, hxU, rfl⟩ := hJ.subset_image (Set.mem_iUnion.mpr ⟨n, hJ_eq n ▸ hzI⟩)
          rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
          by_cases hiN : i ∈ N
          · exact Set.mem_iUnion₂.mpr ⟨i, hiN, x, hxi, rfl⟩
          · exact (hzF ⟨x, Set.mem_iUnion₂.mpr
              ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiN⟩, hxi⟩, rfl⟩).elim
        exact Or.inl (exists_periodicPt_of_subcovering_finset hJ hJI N hN_ne hN_lt hcov_N ih)

private lemma image_Icc_eq_Icc_of_continuous {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) : ∃ c d : ℝ, c ≤ d ∧ f '' Set.Icc a b = Set.Icc c d := by
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hf.continuousOn
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hf.continuousOn
  refine ⟨f u, f v, hmin hv, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmin hx, hmax hx⟩
  · rw [← Set.uIcc_of_le (hmin hv)]
    exact (hf.continuousOn.surjOn_uIcc hu hv)

private lemma false_of_erase_covering {k : ℕ} (hk : 2 ≤ k) (a b : Fin k → ℝ) (f : ℝ → ℝ)
    (m : Fin k)
    (hno_sub : ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
      ¬ (⋃ j ∈ S, Set.Icc (a j) (b j) ⊆ f '' ⋃ i ∈ S, Set.Icc (a i) (b i)))
    (hcov : ⋃ n ∈ Finset.univ.erase m, Set.Icc (a n) (b n) ⊆
      f '' ⋃ n ∈ Finset.univ.erase m, Set.Icc (a n) (b n)) : False := by
  let r₀ : Fin k := if hm : m.1 = 0 then ⟨1, hk⟩ else ⟨0, by omega⟩
  have hr₀ : r₀ ≠ m := by
    dsimp only [r₀]
    split_ifs with hm
    · exact fun h ↦ by simp [Fin.ext_iff, hm] at h
    · exact fun h ↦ hm (by simp [Fin.ext_iff] at h; exact h.symm)
  have hN_ne : (Finset.univ.erase m).Nonempty :=
    ⟨r₀, Finset.mem_erase.mpr ⟨hr₀, Finset.mem_univ r₀⟩⟩
  have hN_univ : Finset.univ.erase m ≠ Finset.univ := fun hNu ↦ by
    have hm : m ∈ Finset.univ.erase m := hNu.symm ▸ Finset.mem_univ m
    exact Finset.notMem_erase m Finset.univ hm
  exact hno_sub (Finset.univ.erase m) hN_ne hN_univ hcov

private lemma eq_of_subinterval_covering {k : ℕ} {a b : Fin k → ℝ} {f : ℝ → ℝ}
    (hab : ∀ i : Fin k, a i < b i) (hf : Continuous f)
    (hmin : ∀ J' : Fin k → Set ℝ, (∀ i, J' i ⊆ Set.Icc (a i) (b i)) →
      IsIntervalCovering J' f → J' = fun i ↦ Set.Icc (a i) (b i))
    (m : Fin k) {a' b' c₀ d₀ : ℝ} (haa' : a m ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b m)
    (him' : f '' Set.Icc a' b' = Set.Icc c₀ d₀)
    (hcov_rep : ∀ y ∈ ⋃ i, Set.Icc (a i) (b i),
      y ∈ Set.Icc c₀ d₀ ∨ ∃ i ≠ m, y ∈ f '' Set.Icc (a i) (b i)) : a' = a m ∧ b' = b m := by
  classical
  let J' : Fin k → Set ℝ := fun i ↦ if i = m then Set.Icc a' b' else Set.Icc (a i) (b i)
  have hJ'_sub : ∀ i, J' i ⊆ Set.Icc (a i) (b i) := fun i ↦ by
    dsimp only [J']
    split_ifs with him
    · subst him; exact Set.Icc_subset_Icc haa' hb'b
    · exact Set.Subset.rfl
  have hJ'_int : ∀ i, IsClosedInterval (J' i) := fun i ↦ by
    dsimp only [J']
    split_ifs
    · exact isClosedInterval_Icc ha'b'
    · exact isClosedInterval_Icc (hab i).le
  have hJ'_cov : ⋃ i, J' i ⊆ f '' ⋃ i, J' i := by
    intro y hy
    rcases hcov_rep y (Set.iUnion_mono hJ'_sub hy) with hy0 | ⟨i, him, x, hx, rfl⟩
    · rw [← him'] at hy0
      rcases hy0 with ⟨x, hx, rfl⟩
      exact ⟨x, Set.mem_iUnion.mpr ⟨m, by simp [J', hx]⟩, rfl⟩
    · exact ⟨x, Set.mem_iUnion.mpr ⟨i, by simp [J', him, hx]⟩, rfl⟩
  have hJ'_eq := hmin J' hJ'_sub (isIntervalCovering_iff.mpr ⟨hf, hJ'_int, hJ'_cov⟩)
  have hm_eq : Set.Icc a' b' = Set.Icc (a m) (b m) := by
    have h1 := congrFun hJ'_eq m
    simpa [J'] using h1
  have ha_mem : a m ∈ Set.Icc a' b' := hm_eq.symm ▸ Set.left_mem_Icc.mpr (hab m).le
  have hb_mem : b m ∈ Set.Icc a' b' := hm_eq.symm ▸ Set.right_mem_Icc.mpr (hab m).le
  exact ⟨le_antisymm ha_mem.1 haa', le_antisymm hb'b hb_mem.2⟩

private lemma false_of_strict_subinterval_covering {k : ℕ} {a b : Fin k → ℝ} {f : ℝ → ℝ}
    (hab : ∀ i : Fin k, a i < b i) (hf : Continuous f)
    (hmin : ∀ J' : Fin k → Set ℝ, (∀ i, J' i ⊆ Set.Icc (a i) (b i)) →
      IsIntervalCovering J' f → J' = fun i ↦ Set.Icc (a i) (b i))
    (m : Fin k) {c₀ d₀ : ℝ} (hc₀d₀ : c₀ ≤ d₀) (hsub : Set.Icc c₀ d₀ ⊆ f '' Set.Icc (a m) (b m))
    (hne : Set.Icc c₀ d₀ ≠ f '' Set.Icc (a m) (b m))
    (hcov_rep : ∀ y ∈ ⋃ i, Set.Icc (a i) (b i),
      y ∈ Set.Icc c₀ d₀ ∨ ∃ i ≠ m, y ∈ f '' Set.Icc (a i) (b i)) : False := by
  obtain ⟨a', b', haa', ha'b', hb'b, him', _⟩ :=
    exists_exact_subinterval_with_endpoints (hab m).le hc₀d₀ hf.continuousOn hsub
  obtain ⟨rfl, rfl⟩ :=
    eq_of_subinterval_covering hab hf hmin m haa' ha'b' hb'b him' hcov_rep
  exact hne him'.symm

private lemma minimal_ordered_image_bounds {k : ℕ} (hk : 2 ≤ k) {a b : Fin k → ℝ}
    {f : ℝ → ℝ} (hab_lt : ∀ m : Fin k, a m < b m)
    (hcov_ab : IsIntervalCovering (fun m ↦ Set.Icc (a m) (b m)) f)
    (hmin_ab : ∀ J' : Fin k → Set ℝ, (∀ m, J' m ⊆ Set.Icc (a m) (b m)) →
      IsIntervalCovering J' f → J' = fun m ↦ Set.Icc (a m) (b m))
    (hno_sub : ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
      ¬ (⋃ j ∈ S, Set.Icc (a j) (b j) ⊆ f '' ⋃ i ∈ S, Set.Icc (a i) (b i))) :
    ∃ c' d' : Fin k → ℝ,
      (∀ m : Fin k, c' m < d' m) ∧
      (∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c' m) (d' m)) ∧
      (∀ m : Fin k, (f (a m) = c' m ∧ f (b m) = d' m) ∨
        (f (a m) = d' m ∧ f (b m) = c' m)) ∧
      (∀ m : Fin k, c' m ∈ ⋃ r, Set.Icc (a r) (b r) ∧ d' m ∈ ⋃ r, Set.Icc (a r) (b r)) ∧
      (∀ ⦃m₁ m₂ : Fin k⦄, m₁ ≠ m₂ →
        Set.Ioo (c' m₁) (d' m₁) ∩ Set.Ioo (c' m₂) (d' m₂) = ∅) := by
  classical
  have him_ex : ∀ m : Fin k, ∃ c d : ℝ, c ≤ d ∧ f '' Set.Icc (a m) (b m) = Set.Icc c d :=
    fun m ↦ image_Icc_eq_Icc_of_continuous (hab_lt m).le hcov_ab.continuous
  choose c' d' hc'd' him using him_ex
  have hc'_lt : ∀ m : Fin k, c' m < d' m := fun m ↦ by
    by_contra! hge
    have heq : c' m = d' m := le_antisymm (hc'd' m) hge
    have hcl_N : IsClosed (⋃ n ∈ Finset.univ.erase m, f '' Set.Icc (a n) (b n)) :=
      isClosed_biUnion_finset fun _ _ ↦ (isCompact_Icc.image hcov_ab.continuous).isClosed
    refine false_of_erase_covering hk a b f m hno_sub ?_
    rw [Set.image_iUnion₂]; intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨n, _, hyn⟩
    have hy_cl : y ∈ closure (Set.Icc (a n) (b n) \ ({c' m} : Set ℝ)) :=
      Icc_subset_closure_sdiff_finite (hab_lt n) (Set.finite_singleton _) hyn
    refine hcl_N.closure_subset_iff.mpr (fun z hz ↦ ?_) hy_cl
    obtain ⟨w, hwU, rfl⟩ := hcov_ab.subset_image (Set.mem_iUnion.mpr ⟨n, hz.1⟩)
    rcases Set.mem_iUnion.mp hwU with ⟨i, hwi⟩
    by_cases him_eq : i = m
    · subst him_eq; have hfw : f w ∈ Set.Icc (c' i) (d' i) := him i ▸ Set.mem_image_of_mem f hwi
      rw [← heq, Set.Icc_self] at hfw; exact (hz.2 hfw).elim
    · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨him_eq, Finset.mem_univ i⟩, w, hwi, rfl⟩
  have hend : ∀ m : Fin k, (f (a m) = c' m ∧ f (b m) = d' m) ∨
      (f (a m) = d' m ∧ f (b m) = c' m) := fun m ↦ by
    obtain ⟨a', b', haa', ha'b', hb'b, him', hend'⟩ := exists_exact_subinterval_with_endpoints
      (hab_lt m).le (hc'_lt m).le hcov_ab.continuous.continuousOn (him m).superset
    obtain ⟨rfl, rfl⟩ := eq_of_subinterval_covering hab_lt hcov_ab.continuous hmin_ab m
      haa' ha'b' hb'b him' fun y hyU ↦ by
      obtain ⟨x, hxU, rfl⟩ := hcov_ab.subset_image hyU; rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
      by_cases hi : i = m
      · subst hi; exact Or.inl (him i ▸ Set.mem_image_of_mem f hxi)
      · exact Or.inr ⟨i, hi, x, hxi, rfl⟩
    exact hend'
  let U : Set ℝ := ⋃ r, Set.Icc (a r) (b r)
  have hU_cl : IsClosed U := (isCompact_iUnion fun _ ↦ isCompact_Icc).isClosed
  have hmemU : ∀ m : Fin k, c' m ∈ U ∧ d' m ∈ U := fun m ↦ by
    let K : Set ℝ := Set.Icc (c' m) (d' m) ∩ U
    have hK_ne : K.Nonempty := by
      by_contra hK_empty; rw [Set.not_nonempty_iff_eq_empty] at hK_empty
      refine false_of_erase_covering hk a b f m hno_sub ?_
      rw [Set.image_iUnion₂]; intro y hy
      have hyU : y ∈ U := by
        rcases Set.mem_iUnion₂.mp hy with ⟨n, _, hyn⟩; exact Set.mem_iUnion.mpr ⟨n, hyn⟩
      obtain ⟨x, hxU, rfl⟩ := hcov_ab.subset_image hyU; rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
      by_cases him_eq : i = m
      · subst him_eq; have hfx_K : f x ∈ K := ⟨him i ▸ Set.mem_image_of_mem f hxi, hyU⟩
        rw [hK_empty] at hfx_K; exact hfx_K.elim
      · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨him_eq, Finset.mem_univ i⟩, x, hxi, rfl⟩
    have hK_cl : IsClosed K := isClosed_Icc.inter hU_cl
    have hK_bddB : BddBelow K := bddBelow_Icc.mono Set.inter_subset_left
    have hK_bddA : BddAbove K := bddAbove_Icc.mono Set.inter_subset_left
    let c₀ : ℝ := sInf K; let d₀ : ℝ := sSup K
    have hc₀_mem : c₀ ∈ K := hK_cl.csInf_mem hK_ne hK_bddB
    have hd₀_mem : d₀ ∈ K := hK_cl.csSup_mem hK_ne hK_bddA
    have hc₀d₀ : c₀ ≤ d₀ := csInf_le hK_bddB hd₀_mem
    have hsub_K : Set.Icc c₀ d₀ ⊆ f '' Set.Icc (a m) (b m) :=
      (him m).symm ▸ Set.Icc_subset_Icc hc₀_mem.1.1 hd₀_mem.1.2
    have hcov_rep : ∀ y ∈ U, y ∈ Set.Icc c₀ d₀ ∨ ∃ i ≠ m, y ∈ f '' Set.Icc (a i) (b i) := by
      intro y hyU; obtain ⟨x, hxU, rfl⟩ := hcov_ab.subset_image hyU
      rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
      by_cases him_eq : i = m
      · subst him_eq; have hyK : f x ∈ K := ⟨him i ▸ Set.mem_image_of_mem f hxi, hyU⟩
        exact Or.inl ⟨csInf_le hK_bddB hyK, le_csSup hK_bddA hyK⟩
      · exact Or.inr ⟨i, him_eq, x, hxi, rfl⟩
    have hc'_eq : c' m = c₀ := by
      by_contra hne
      exact false_of_strict_subinterval_covering hab_lt hcov_ab.continuous hmin_ab m hc₀d₀ hsub_K
        (fun heq ↦ hne (le_antisymm hc₀_mem.1.1
          (heq.symm ▸ him m ▸ Set.left_mem_Icc.mpr (hc'_lt m).le).1)) hcov_rep
    have hd'_eq : d' m = d₀ := by
      by_contra hne
      exact false_of_strict_subinterval_covering hab_lt hcov_ab.continuous hmin_ab m hc₀d₀ hsub_K
        (fun heq ↦ hne (le_antisymm
          (heq.symm ▸ him m ▸ Set.right_mem_Icc.mpr (hc'_lt m).le).2 hd₀_mem.1.2)) hcov_rep
    exact ⟨hc'_eq ▸ hc₀_mem.2, hd'_eq ▸ hd₀_mem.2⟩
  have hdisj_oo : ∀ ⦃m₁ m₂ : Fin k⦄, m₁ ≠ m₂ →
      Set.Ioo (c' m₁) (d' m₁) ∩ Set.Ioo (c' m₂) (d' m₂) = ∅ := by
    intro m₁ m₂ hne; rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hz1, hz2⟩
    have hsub_cov : ∀ {p q : Fin k}, p ≠ q → c' q ≤ c' p → d' p ≤ d' q → False := by
      intro p q hpq hcp hdp; refine false_of_erase_covering hk a b f p hno_sub ?_
      rw [Set.image_iUnion₂]; intro y hy
      have hyU : y ∈ U := by
        rcases Set.mem_iUnion₂.mp hy with ⟨n, _, hyn⟩; exact Set.mem_iUnion.mpr ⟨n, hyn⟩
      obtain ⟨x, hxU, rfl⟩ := hcov_ab.subset_image hyU; rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
      by_cases hip : i = p
      · subst hip; have hfx : f x ∈ Set.Icc (c' i) (d' i) := him i ▸ Set.mem_image_of_mem f hxi
        exact Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩,
          (him q).symm ▸ ⟨hcp.trans hfx.1, hfx.2.trans hdp⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩, x, hxi, rfl⟩
    have hpart_cov : ∀ {p q : Fin k}, p ≠ q → c' p < c' q → c' q < d' p → d' p < d' q → False := by
      intro p q hpq hc_lt hmid_lt hd_lt
      refine false_of_strict_subinterval_covering hab_lt hcov_ab.continuous hmin_ab p hc_lt.le
        ((him p).symm ▸ Set.Icc_subset_Icc_right hmid_lt.le)
        (fun heq ↦ by linarith [(heq.symm ▸ him p ▸ Set.right_mem_Icc.mpr (hc'_lt p).le).2])
        fun y hyU ↦ ?_
      obtain ⟨x, hxU, rfl⟩ := hcov_ab.subset_image hyU; rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
      by_cases hip : i = p
      · subst hip; have hfx : f x ∈ Set.Icc (c' i) (d' i) := him i ▸ Set.mem_image_of_mem f hxi
        rcases le_or_gt (f x) (c' q) with hle | hgt
        · exact Or.inl ⟨hfx.1, hle⟩
        · exact Or.inr ⟨q, hpq.symm, (him q).symm ▸ ⟨hgt.le, hfx.2.trans hd_lt.le⟩⟩
      · exact Or.inr ⟨i, hip, x, hxi, rfl⟩
    rcases le_or_gt (c' m₁) (c' m₂) with hc12 | hc21
    · rcases lt_or_ge (d' m₁) (d' m₂) with hd12 | hd21
      · rcases hc12.eq_or_lt with heqc | hltc
        · exact hsub_cov hne (le_of_eq heqc.symm) hd12.le
        · exact hpart_cov hne hltc (hz2.1.trans hz1.2) hd12
      · exact hsub_cov hne.symm hc12 hd21
    · rcases le_or_gt (d' m₁) (d' m₂) with hd12 | hd21
      · exact hsub_cov hne hc21.le hd12
      · exact hpart_cov hne.symm hc21 (hz1.1.trans hz2.2) hd21
  exact ⟨c', d', hc'_lt, him, hend, hmemU, hdisj_oo⟩

private lemma build_minimalOrderedCovering {k : ℕ} {a b c' d' : Fin k → ℝ}
    {f : ℝ → ℝ} (hab_lt : ∀ m : Fin k, a m < b m)
    (hab_sep : ∀ ⦃m₁ m₂ : Fin k⦄, m₁ < m₂ → b m₁ < a m₂)
    (hcov_ab : IsIntervalCovering (fun m ↦ Set.Icc (a m) (b m)) f)
    (hmin_ab : ∀ J' : Fin k → Set ℝ, (∀ m, J' m ⊆ Set.Icc (a m) (b m)) →
      IsIntervalCovering J' f → J' = fun m ↦ Set.Icc (a m) (b m))
    (hno_sub : ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
      ¬ (⋃ j ∈ S, Set.Icc (a j) (b j) ⊆ f '' ⋃ i ∈ S, Set.Icc (a i) (b i)))
    (hc'_lt : ∀ m : Fin k, c' m < d' m)
    (him : ∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c' m) (d' m))
    (hend : ∀ m : Fin k, (f (a m) = c' m ∧ f (b m) = d' m) ∨
      (f (a m) = d' m ∧ f (b m) = c' m))
    (hmemU : ∀ m : Fin k, c' m ∈ ⋃ r, Set.Icc (a r) (b r) ∧ d' m ∈ ⋃ r, Set.Icc (a r) (b r))
    (hdisj_oo : ∀ ⦃m₁ m₂ : Fin k⦄, m₁ ≠ m₂ →
      Set.Ioo (c' m₁) (d' m₁) ∩ Set.Ioo (c' m₂) (d' m₂) = ∅) :
    ∃ (c d : Fin k → ℝ) (π : Equiv.Perm (Fin k)) (ori : Fin k → Bool),
      IsMinimalOrderedCovering a b c d π ori f := by
  classical
  let mid : Fin k → ℝ := fun m ↦ (c' m + d' m) / 2
  let σ : Equiv.Perm (Fin k) := Tuple.sort mid; let π : Equiv.Perm (Fin k) := σ.symm
  let c : Fin k → ℝ := fun q ↦ c' (σ q); let d : Fin k → ℝ := fun q ↦ d' (σ q)
  let ori : Fin k → Bool := fun m ↦ decide (f (a m) = c' m)
  have hc_lt : ∀ q : Fin k, c q < d q := fun q ↦ hc'_lt (σ q)
  have hc_pi : ∀ m : Fin k, c (π m) = c' m := fun m ↦ congrArg c' (σ.apply_symm_apply m)
  have hd_pi : ∀ m : Fin k, d (π m) = d' m := fun m ↦ congrArg d' (σ.apply_symm_apply m)
  have hd_le_c : ∀ ⦃q₁ q₂ : Fin k⦄, q₁ < q₂ → d q₁ ≤ c q₂ := by
    intro q₁ q₂ hq; by_contra! hgt
    have hmid_exp : (c q₁ + d q₁) / 2 ≤ (c q₂ + d q₂) / 2 := Tuple.monotone_sort mid hq.le
    let z : ℝ := (max (c q₁) (c q₂) + min (d q₁) (d q₂)) / 2
    have hmax_lt : max (c q₁) (c q₂) < min (d q₁) (d q₂) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hc_lt q₁, by linarith⟩, ⟨hgt, hc_lt q₂⟩⟩
    have hz1 : max (c q₁) (c q₂) < z := by dsimp only [z]; linarith
    have hz2 : z < min (d q₁) (d q₂) := by dsimp only [z]; linarith
    have hz_mem : z ∈ Set.Ioo (c q₁) (d q₁) ∩ Set.Ioo (c q₂) (d q₂) :=
      ⟨⟨(le_max_left _ _).trans_lt hz1, hz2.trans_le (min_le_left _ _)⟩,
       ⟨(le_max_right _ _).trans_lt hz1, hz2.trans_le (min_le_right _ _)⟩⟩
    rw [hdisj_oo (σ.injective.ne hq.ne)] at hz_mem; exact hz_mem
  have h_sep_le : ∀ ⦃m₁ m₂ : Fin k⦄, m₁ ≤ m₂ → a m₁ ≤ a m₂ ∧ b m₁ ≤ b m₂ := fun m₁ m₂ hm ↦ by
    rcases hm.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · have hba := hab_sep hlt; exact ⟨(hab_lt m₁).le.trans hba.le, hba.le.trans (hab_lt m₂).le⟩
  have h_cd_le : ∀ ⦃q₁ q₂ : Fin k⦄, q₁ ≤ q₂ → c q₁ ≤ c q₂ ∧ d q₁ ≤ d q₂ := fun q₁ q₂ hq ↦ by
    rcases hq.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · have hdc := hd_le_c hlt; exact ⟨(hc_lt q₁).le.trans hdc, hdc.trans (hc_lt q₂).le⟩
  let U : Set ℝ := ⋃ r, Set.Icc (a r) (b r)
  have hU_cov_cd : ∀ y ∈ U, ∃ q : Fin k, y ∈ Set.Icc (c q) (d q) := fun y hyU ↦ by
    obtain ⟨x, hxU, rfl⟩ := hcov_ab.subset_image hyU; rcases Set.mem_iUnion.mp hxU with ⟨m, hxm⟩
    exact ⟨π m, by rw [hc_pi m, hd_pi m, ← him m]; exact Set.mem_image_of_mem f hxm⟩
  have hbdry : ∀ h0 : 0 < k,
      c ⟨0, h0⟩ = a ⟨0, h0⟩ ∧ d ⟨k - 1, by omega⟩ = b ⟨k - 1, by omega⟩ := fun h0 ↦ by
    have hU_range : ∀ x ∈ U, a ⟨0, h0⟩ ≤ x ∧ x ≤ b ⟨k - 1, by omega⟩ := fun x hxU ↦ by
      rcases Set.mem_iUnion.mp hxU with ⟨r, hxr⟩
      exact ⟨(h_sep_le (Fin.le_def.mpr (Nat.zero_le r.1))).1.trans hxr.1,
        hxr.2.trans (h_sep_le (Fin.le_def.mpr (Nat.le_pred_of_lt r.isLt))).2⟩
    obtain ⟨q₀, hq₀⟩ :=
      hU_cov_cd _ (Set.mem_iUnion.mpr ⟨⟨0, h0⟩, Set.left_mem_Icc.mpr (hab_lt _).le⟩)
    obtain ⟨q₁, hq₁⟩ :=
      hU_cov_cd _ (Set.mem_iUnion.mpr ⟨⟨k - 1, by omega⟩, Set.right_mem_Icc.mpr (hab_lt _).le⟩)
    exact ⟨le_antisymm ((h_cd_le (Fin.le_def.mpr (Nat.zero_le q₀.1))).1.trans hq₀.1)
        (hU_range _ (hmemU (σ ⟨0, h0⟩)).1).1,
      le_antisymm (hU_range _ (hmemU (σ ⟨k - 1, by omega⟩)).2).2
        (hq₁.2.trans (h_cd_le (Fin.le_def.mpr (Nat.le_pred_of_lt q₁.isLt))).2)⟩
  have hgap_empty : ∀ q : Fin (k - 1),
      Set.Ioo (d ⟨q.1, by omega⟩) (c ⟨q.1 + 1, by omega⟩) ∩ U = ∅ := fun q ↦ by
    rw [Set.eq_empty_iff_forall_notMem]; rintro y ⟨hy_oo, hyU⟩
    obtain ⟨r, hyr⟩ := hU_cov_cd y hyU
    rcases le_or_gt r ⟨q.1, by omega⟩ with hrq | hqr
    · linarith [hy_oo.1, hyr.2, (h_cd_le hrq).2]
    · have hq1r : (⟨q.1 + 1, by omega⟩ : Fin k) ≤ r := Fin.le_def.mpr (Nat.succ_le_of_lt hqr)
      linarith [hy_oo.2, hyr.1, (h_cd_le hq1r).1]
  have hdich : ∀ q : Fin (k - 1),
      (d ⟨q.1, by omega⟩ = c ⟨q.1 + 1, by omega⟩ ∧
        ∃ m : Fin k, a m < d ⟨q.1, by omega⟩ ∧ d ⟨q.1, by omega⟩ < b m) ∨
      (d ⟨q.1, by omega⟩ < c ⟨q.1 + 1, by omega⟩ ∧
        ∃ m : Fin (k - 1),
          d ⟨q.1, by omega⟩ = b ⟨m.1, by omega⟩ ∧
          c ⟨q.1 + 1, by omega⟩ = a ⟨m.1 + 1, by omega⟩) := fun q ↦ by
    let q0 : Fin k := ⟨q.1, by omega⟩; let q1 : Fin k := ⟨q.1 + 1, by omega⟩
    have hq01 : q0 < q1 := by simp [Fin.lt_def, q0, q1]
    rcases eq_or_lt_of_le (hd_le_c hq01) with heq | hlt
    · refine Or.inl ⟨heq, ?_⟩
      rcases Set.mem_iUnion.mp (hmemU (σ q0)).2 with ⟨m, hdm⟩
      have hne_am : d q0 ≠ a m := fun hdam ↦ by
        rcases Set.mem_iUnion.mp (hmemU (σ q0)).1 with ⟨r, hcr⟩
        have hrm : r < m := by
          by_contra! hmr; linarith [hc_lt q0, hdam, (h_sep_le hmr).1.trans hcr.1]
        have hm0_lt : 0 < m.1 := lt_of_le_of_lt (Nat.zero_le r.1) hrm
        let m₀ : Fin k := ⟨m.1 - 1, by omega⟩
        have hcm₀ : c q0 ≤ b m₀ :=
          hcr.2.trans (h_sep_le (Fin.le_def.mpr (Nat.le_sub_one_of_lt hrm))).2
        have hm₀m : b m₀ < a m := hab_sep (by simp [Fin.lt_def, m₀]; omega)
        refine false_of_strict_subinterval_covering hab_lt hcov_ab.continuous hmin_ab (σ q0)
          hcm₀ ((him (σ q0)).symm ▸ Set.Icc_subset_Icc_right (hm₀m.le.trans hdam.ge))
          (fun hEq ↦ by
            have hd_in := hEq.symm ▸ (him (σ q0)).symm ▸ Set.right_mem_Icc.mpr (hc_lt q0).le
            linarith [hd_in.2, hm₀m, hdam])
          fun y hyU ↦ ?_
        obtain ⟨x, hxU, rfl⟩ := hcov_ab.subset_image hyU; rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
        by_cases hi : i = σ q0
        · subst hi; have hfx : f x ∈ Set.Icc (c q0) (d q0) := by
            simpa only [c, d, him] using Set.mem_image_of_mem f hxi
          rcases Set.mem_iUnion.mp hyU with ⟨s, hys⟩
          rcases lt_or_ge s m with hsm | hms
          · exact Or.inl
              ⟨hfx.1, hys.2.trans (h_sep_le (Fin.le_def.mpr (Nat.le_sub_one_of_lt hsm))).2⟩
          · have hya : f x = a m := le_antisymm (hdam ▸ hfx.2) ((h_sep_le hms).1.trans hys.1)
            refine Or.inr ⟨σ q1, σ.injective.ne hq01.ne', (him (σ q1)).symm ▸ ?_⟩
            rw [← hc_pi (σ q1), ← hd_pi (σ q1), Equiv.symm_apply_apply]
            exact ⟨(hya.trans hdam.symm).trans heq |>.ge,
              (hya.trans hdam.symm).trans heq |>.le.trans (hc_lt q1).le⟩
        · exact Or.inr ⟨i, hi, x, hxi, rfl⟩
      have hne_bm : d q0 ≠ b m := fun hdbm ↦ by
        have hcbm : c q1 = b m := heq.symm.trans hdbm
        rcases Set.mem_iUnion.mp (hmemU (σ q1)).2 with ⟨r, hdr⟩
        have hmr : m < r := by
          by_contra! hrm; linarith [hc_lt q1, hcbm, hdr.2.trans (h_sep_le hrm).2]
        have hr_lt : r.1 < k := r.isLt; have hm_lt_r : m.1 < r.1 := hmr
        let m₁ : Fin k := ⟨m.1 + 1, by omega⟩
        have hm₁d : a m₁ ≤ d q1 :=
          (h_sep_le (Fin.le_def.mpr (Nat.succ_le_of_lt hmr))).1.trans hdr.1
        have hmm₁ : b m < a m₁ := hab_sep (by simp [Fin.lt_def, m₁])
        refine false_of_strict_subinterval_covering hab_lt hcov_ab.continuous hmin_ab (σ q1)
          hm₁d ((him (σ q1)).symm ▸ Set.Icc_subset_Icc_left (hcbm.le.trans hmm₁.le))
          (fun hEq ↦ by
            have hc_in := hEq.symm ▸ (him (σ q1)).symm ▸ Set.left_mem_Icc.mpr (hc_lt q1).le
            linarith [hc_in.1, hmm₁, hcbm])
          fun y hyU ↦ ?_
        obtain ⟨x, hxU, rfl⟩ := hcov_ab.subset_image hyU; rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
        by_cases hi : i = σ q1
        · subst hi; have hfx : f x ∈ Set.Icc (c q1) (d q1) := by
            simpa only [c, d, him] using Set.mem_image_of_mem f hxi
          rcases Set.mem_iUnion.mp hyU with ⟨s, hys⟩
          rcases le_or_gt s m with hsm | hms
          · have hyb : f x = b m := le_antisymm (hys.2.trans (h_sep_le hsm).2) (hcbm ▸ hfx.1)
            refine Or.inr ⟨σ q0, σ.injective.ne hq01.ne, (him (σ q0)).symm ▸ ?_⟩
            rw [← hc_pi (σ q0), ← hd_pi (σ q0), Equiv.symm_apply_apply]
            exact ⟨(hc_lt q0).le.trans (hyb.trans hdbm.symm).ge, (hyb.trans hdbm.symm).le⟩
          · exact Or.inl ⟨(h_sep_le (Fin.le_def.mpr (Nat.succ_le_of_lt hms))).1.trans hys.1, hfx.2⟩
        · exact Or.inr ⟨i, hi, x, hxi, rfl⟩
      exact ⟨m, lt_of_le_of_ne hdm.1 hne_am.symm, lt_of_le_of_ne hdm.2 hne_bm⟩
    · refine Or.inr ⟨hlt, ?_⟩
      rcases Set.mem_iUnion.mp (hmemU (σ q0)).2 with ⟨m₁, hdm₁⟩
      rcases Set.mem_iUnion.mp (hmemU (σ q1)).1 with ⟨m₂, hcm₂⟩
      have hgap_mem : ∀ {x} {m}, x ∈ Set.Ioo (d q0) (c q1) → x ∈ Set.Icc (a m) (b m) → False :=
        fun {x} {m} h1 h2 ↦ by
          have hinter : x ∈ Set.Ioo (d q0) (c q1) ∩ U := ⟨h1, Set.mem_iUnion.mpr ⟨m, h2⟩⟩
          rw [hgap_empty q] at hinter; exact hinter
      have hd_eq : d q0 = b m₁ := by
        by_contra hne
        have hlt_min : d q0 < min (b m₁) (c q1) := lt_min (lt_of_le_of_ne hdm₁.2 hne) hlt
        exact hgap_mem (x := (d q0 + min (b m₁) (c q1)) / 2) (m := m₁)
          ⟨by linarith, by linarith [min_le_right (b m₁) (c q1)]⟩
          ⟨by linarith [hdm₁.1], by linarith [min_le_left (b m₁) (c q1)]⟩
      have hc_eq : c q1 = a m₂ := by
        by_contra hne
        have hmax_lt : max (d q0) (a m₂) < c q1 := max_lt hlt (lt_of_le_of_ne hcm₂.1 (Ne.symm hne))
        exact hgap_mem (x := (max (d q0) (a m₂) + c q1) / 2) (m := m₂)
          ⟨by linarith [le_max_left (d q0) (a m₂)], by linarith⟩
          ⟨by linarith [le_max_right (d q0) (a m₂)], by linarith [hcm₂.2]⟩
      have hm12 : m₁ < m₂ := by
        by_contra! hm21; linarith [hlt, hd_eq, hc_eq, (h_sep_le hm21).1.trans (hab_lt m₁).le]
      have hm2_succ : m₂.1 = m₁.1 + 1 := by
        by_contra hne; let mm : Fin k := ⟨m₁.1 + 1, by omega⟩
        exact hgap_mem (x := a mm) (m := mm)
          (by rw [hd_eq, hc_eq]; exact ⟨hab_sep (by simp [Fin.lt_def, mm]),
            (hab_lt mm).trans (hab_sep (by simp [Fin.lt_def, mm]; omega))⟩)
          (Set.left_mem_Icc.mpr (hab_lt mm).le)
      exact ⟨⟨m₁.1, by omega⟩, hd_eq, by rw [hc_eq]; exact congrArg a (Fin.ext hm2_succ)⟩
  have hreal : ∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c (π m)) (d (π m)) ∧
      (if ori m then f (a m) = c (π m) ∧ f (b m) = d (π m)
       else f (a m) = d (π m) ∧ f (b m) = c (π m)) := fun m ↦ by
    rw [hc_pi m, hd_pi m]; refine ⟨him m, ?_⟩
    rcases hend m with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · split_ifs with hori; exacts [⟨ha, hb⟩, (hori (by simpa [ori] using ha)).elim]
    · split_ifs with hori
      · exact ((hc'_lt m).ne' (ha.symm.trans (by simpa [ori] using hori))).elim
      · exact ⟨ha, hb⟩
  refine ⟨c, d, π, ori, isMinimalOrderedCovering_iff.mpr
    ⟨hcov_ab.continuous, hab_lt, hab_sep, ?_, hc_lt, fun q ↦ hd_le_c (by simp [Fin.lt_def]),
      hbdry, hdich, hreal⟩⟩
  intro S hS_ne hS_univ hS_cov; apply hno_sub S hS_ne hS_univ
  simpa only [Set.image_iUnion₂, him, hc_pi, hd_pi] using hS_cov

/-- **Minimal ordered covering decomposition**: for any continuous interval covering family
$(I_i)_{i \in \mathrm{Fin}\,k}$ with $k \ge 1$, assuming periodic-point existence for all strictly
smaller covering families $1 \le k' < k$, either $\bigcup_i I_i$ already contains a periodic point
of $f$ of period at most $k$, or there exists a minimal ordered covering family $(a, b, c, d, \pi,
\mathrm{ori}; f)$ contained in $\bigcup_i I_i$. -/
theorem exists_minimalOrderedCovering_or_periodicPt
    {k : ℕ} (hk : 1 ≤ k) {I : Fin k → Set ℝ} {f : ℝ → ℝ}
    (h : IsIntervalCovering I f)
    (ih : ∀ ⦃k' : ℕ⦄, 1 ≤ k' → k' < k →
      ∀ (J : Fin k' → Set ℝ) (g : ℝ → ℝ), IsIntervalCovering J g →
        ∃ x₀ ∈ ⋃ j, J j, ∃ l, 1 ≤ l ∧ l ≤ k' ∧ g^[l] x₀ = x₀) :
    (∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀) ∨
      ∃ (a b c d : Fin k → ℝ) (π : Equiv.Perm (Fin k)) (ori : Fin k → Bool),
        (⋃ m, Set.Icc (a m) (b m) ⊆ ⋃ i, I i) ∧
          IsMinimalOrderedCovering a b c d π ori f := by
  rcases eq_or_lt_of_le hk with rfl | hk1
  · exact Or.inl (exists_periodicPt_of_isIntervalCovering_one h)
  · have hk2 : 2 ≤ k := hk1
    rcases minimal_ordered_disjoint_of_no_periodic hk2 h ih with hper |
        ⟨a, b, hsub, hab_lt, hab_sep, hcov_ab, hmin_ab, hno_sub⟩
    · exact Or.inl hper
    · obtain ⟨c', d', hc'_lt, him, hend, hmemU, hdisj_oo⟩ :=
        minimal_ordered_image_bounds hk2 hab_lt hcov_ab hmin_ab hno_sub
      obtain ⟨c, d, π, ori, hmin_cov⟩ :=
        build_minimalOrderedCovering hab_lt hab_sep hcov_ab hmin_ab hno_sub
          hc'_lt him hend hmemU hdisj_oo
      exact Or.inr ⟨a, b, c, d, π, ori, hsub, hmin_cov⟩

end Papers.arxiv_2205_07225
