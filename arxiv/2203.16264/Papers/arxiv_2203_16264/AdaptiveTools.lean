module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16264.MaxVertexLabels
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Inspection Symmetry & Isolated-Swap Concentration

Helper probabilistic tools for Theorem `thm:lower_bound` (`main.tex:169-199`) of Aditya Acharya and
David M. Mount, *Optimally Tracking Labels on an Evolving Tree* (`arXiv:2203.16264`).

## Main definitions

* `AdaptiveTree`: non-repeating adaptive edge-inspection decision tree of depth `d` over a finite
  pool `E` and `m` i.i.d. uniform draws.
* `AdaptiveTree.Valid`: freshness invariant guaranteeing no edge is queried twice.
* `AdaptiveTree.hitsOn`: set of tape positions discovered by executing an `AdaptiveTree`.
* `isIsolatedIndex` / `isoIndices`: pairwise vertex-disjoint isolated swaps in a uniform edge chunk.

## Main results

* `adaptiveTree_hits_tail`: exact symmetry reduction + multiplicative Chernoff upper tail
  (`Cslib.Probability.PMF.pi_sum_ge_one_add_mul`) for any valid depth-`d` adaptive inspector.
* `isolatedSwaps_lower_tail`: bounded-differences (`HasBoundedDifferences` with step `3`) +
  McDiarmid lower tail (`Cslib.Probability.HasBoundedDifferences.pi_le_mean_sub`) for isolated
  swaps in a bounded-degree graph.
-/

public section

namespace Papers.arxiv_2203_16264

open SimpleGraph

section AdaptiveInspector

/-- Non-repeating adaptive edge-inspection decision tree of depth `d` over a finite pool `E`
and a tape of `m` i.i.d. draws `chunk : Fin m → E`. At `step e next`, the inspector queries edge
`e` (validly outside previously inspected edges `K`), observes the exact subset `H ⊆ Rem` of
remaining tape positions equal to `e`, and branches via `next H`. -/
inductive AdaptiveTree (E : Type*) (m : ℕ) : ℕ → Type _
  | done : AdaptiveTree E m 0
  | step {d : ℕ} (e : E) (next : Finset (Fin m) → AdaptiveTree E m d) : AdaptiveTree E m (d + 1)

/-- Validity predicate: every queried edge is fresh (`e ∉ K`) across all reachable branches. -/
def AdaptiveTree.Valid {E : Type*} [DecidableEq E] {m : ℕ} :
    ∀ {d : ℕ}, Finset E → Finset (Fin m) → AdaptiveTree E m d → Prop
  | 0, _, _, .done => True
  | _ + 1, K, Rem, .step e next =>
      e ∉ K ∧ ∀ H : Finset (Fin m), H ⊆ Rem → (next H).Valid (insert e K) (Rem \ H)

/-- Validity of the trivial depth-`0` adaptive tree. -/
@[simp]
theorem AdaptiveTree.valid_done {E : Type*} [DecidableEq E] {m : ℕ}
    (K : Finset E) (Rem : Finset (Fin m)) :
    (AdaptiveTree.done (E := E) (m := m)).Valid K Rem := by
  trivial

/-- Validity characterization for an internal `step` node. -/
@[simp]
theorem AdaptiveTree.valid_step_iff {E : Type*} [DecidableEq E] {m d : ℕ}
    (K : Finset E) (Rem : Finset (Fin m)) (e : E) (next : Finset (Fin m) → AdaptiveTree E m d) :
    (AdaptiveTree.step e next).Valid K Rem ↔
      e ∉ K ∧ ∀ H : Finset (Fin m), H ⊆ Rem → (next H).Valid (insert e K) (Rem \ H) := by
  rfl

/-- Set of positions within `Rem` discovered by running `t` against `chunk`. -/
def AdaptiveTree.hitsOn {E : Type*} [DecidableEq E] {m : ℕ} (chunk : Fin m → E) :
    ∀ {d : ℕ}, Finset (Fin m) → AdaptiveTree E m d → Finset (Fin m)
  | 0, _, .done => ∅
  | _ + 1, Rem, .step e next =>
      let H := Rem.filter fun i : Fin m ↦ chunk i = e
      H ∪ (next H).hitsOn chunk (Rem \ H)

/-- `hitsOn` of `done` is empty. -/
@[simp]
theorem AdaptiveTree.hitsOn_done {E : Type*} [DecidableEq E] {m : ℕ}
    (chunk : Fin m → E) (Rem : Finset (Fin m)) :
    (AdaptiveTree.done (E := E) (m := m)).hitsOn chunk Rem = ∅ := by
  rfl

/-- `hitsOn` recurrence for a `step` node. -/
@[simp]
theorem AdaptiveTree.hitsOn_step {E : Type*} [DecidableEq E] {m d : ℕ}
    (chunk : Fin m → E) (Rem : Finset (Fin m)) (e : E)
    (next : Finset (Fin m) → AdaptiveTree E m d) :
    (AdaptiveTree.step e next).hitsOn chunk Rem =
      (Rem.filter fun i : Fin m ↦ chunk i = e) ∪
        (next (Rem.filter fun i : Fin m ↦ chunk i = e)).hitsOn chunk
          (Rem \ (Rem.filter fun i : Fin m ↦ chunk i = e)) := by
  rfl

/-- Every discovered hit lies inside the queried region `Rem`. -/
theorem AdaptiveTree.hitsOn_subset {E : Type*} [DecidableEq E] {m d : ℕ}
    (chunk : Fin m → E) (Rem : Finset (Fin m)) (t : AdaptiveTree E m d) :
    t.hitsOn chunk Rem ⊆ Rem := by
  induction t generalizing Rem with
  | done => exact Finset.empty_subset _
  | step e next ih =>
    intro i hi
    simp only [hitsOn, Finset.mem_union] at hi
    rcases hi with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_sdiff.mp (ih _ _ h2)).1

/-- Relabel all edges queried by an `AdaptiveTree` along a permutation `σ : Equiv.Perm E`. -/
private def AdaptiveTree.map {E : Type*} {m : ℕ} (σ : Equiv.Perm E) :
    ∀ {d : ℕ}, AdaptiveTree E m d → AdaptiveTree E m d
  | 0, .done => .done
  | _ + 1, .step e next => .step (σ e) fun H ↦ (next H).map σ

private theorem AdaptiveTree.valid_map {E : Type*} [DecidableEq E] {m d : ℕ}
    (σ : Equiv.Perm E) {K : Finset E} {Rem : Finset (Fin m)} {t : AdaptiveTree E m d}
    (hv : t.Valid K Rem) :
    (t.map σ).Valid (K.image σ) Rem := by
  induction t generalizing K Rem with
  | done => trivial
  | step e next ih =>
    rcases hv with ⟨he, hnext⟩
    refine ⟨?_, fun H hH ↦ ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxe⟩
      exact he (σ.injective hxe ▸ hx)
    · simpa [Finset.image_insert] using ih H (hnext H hH)

private theorem AdaptiveTree.hitsOn_map {E : Type*} [DecidableEq E] {m d : ℕ}
    (σ : Equiv.Perm E) {Rem : Finset (Fin m)} {f g : Fin m → E}
    (hfg : ∀ i ∈ Rem, g i = σ (f i)) (t : AdaptiveTree E m d) :
    (t.map σ).hitsOn g Rem = t.hitsOn f Rem := by
  induction t generalizing Rem with
  | done => rfl
  | step e next ih =>
    simp only [map, hitsOn]
    have hH : (Rem.filter fun i ↦ g i = σ e) = (Rem.filter fun i ↦ f i = e) := by
      refine Finset.filter_congr fun i hi ↦ ?_
      rw [hfg i hi]
      exact ⟨fun h ↦ σ.injective h, fun h ↦ congrArg σ h⟩
    rw [hH]
    congr 1
    exact ih _ (fun i hi ↦ hfg i (Finset.mem_sdiff.mp hi).1)

/-- Functions `Fin m → E` avoiding `K` on `Rem` and agreeing with `bg` outside `Rem`. -/
private def availFuncs {E : Type*} [Fintype E] [DecidableEq E] {m : ℕ}
    (K : Finset E) (Rem : Finset (Fin m)) (bg : Fin m → E) : Finset (Fin m → E) :=
  Finset.univ.filter fun f : Fin m → E ↦
    (∀ i ∈ Rem, f i ∉ K) ∧ (∀ i, i ∉ Rem → f i = bg i)

/-- **Exact Adaptive-Tree Symmetry**: any two valid adaptive trees of the same depth `d` have the
exact same hit-count distribution over uniform draws from `availFuncs K Rem bg`. -/
private theorem card_hitsOn_eq_of_valid {E : Type*} [Fintype E] [DecidableEq E] {m d : ℕ} :
    ∀ (K : Finset E) (Rem : Finset (Fin m)) (bg : Fin m → E)
      (t₁ t₂ : AdaptiveTree E m d),
      t₁.Valid K Rem → t₂.Valid K Rem → ∀ r : ℕ,
      ((availFuncs K Rem bg).filter fun f ↦ (t₁.hitsOn f Rem).card = r).card =
        ((availFuncs K Rem bg).filter fun f ↦ (t₂.hitsOn f Rem).card = r).card := by
  induction d with
  | zero =>
    intro K Rem bg t₁ t₂ _ _ r
    cases t₁; cases t₂; rfl
  | succ d ih =>
    intro K Rem bg t₁ t₂ hv₁ hv₂ r
    cases t₁ with
    | step e₁ next₁ =>
      cases t₂ with
      | step e₂ next₂ =>
        rcases hv₁ with ⟨he₁, hnext₁⟩
        rcases hv₂ with ⟨he₂, hnext₂⟩
        have hpart (e : E) (he : e ∉ K) (next : Finset (Fin m) → AdaptiveTree E m d) :
            ((availFuncs K Rem bg).filter fun f ↦
                ((AdaptiveTree.step e next).hitsOn f Rem).card = r).card =
              ∑ H ∈ Rem.powerset,
                ((availFuncs (insert e K) (Rem \ H) (fun i ↦ if i ∈ H then e else bg i)).filter
                  fun f ↦ H.card + ((next H).hitsOn f (Rem \ H)).card = r).card := by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (f := fun f : Fin m → E ↦ Rem.filter fun i ↦ f i = e)
            (s := (availFuncs K Rem bg).filter fun f ↦
              ((AdaptiveTree.step e next).hitsOn f Rem).card = r)
            (t := Rem.powerset)
            (fun f _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _))
          rw [hfib]
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          have hHsub : H ⊆ Rem := Finset.mem_powerset.mp hH
          congr 1
          ext f
          simp only [Finset.mem_filter, availFuncs, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨⟨havoid, hbg⟩, hcard⟩, hH_eq⟩
            have hdisj : Disjoint H ((next H).hitsOn f (Rem \ H)) :=
              Finset.disjoint_left.mpr fun i hi1 hi2 ↦
                (Finset.mem_sdiff.mp (AdaptiveTree.hitsOn_subset f (Rem \ H) (next H) hi2)).2 hi1
            have hcard' : H.card + ((next H).hitsOn f (Rem \ H)).card = r := by
              have hu : ((AdaptiveTree.step e next).hitsOn f Rem) =
                  H ∪ (next H).hitsOn f (Rem \ H) := by
                simp only [AdaptiveTree.hitsOn, hH_eq]
              rwa [hu, Finset.card_union_of_disjoint hdisj] at hcard
            refine ⟨⟨?_, ?_⟩, hcard'⟩
            · intro i hi
              have hiR : i ∈ Rem := (Finset.mem_sdiff.mp hi).1
              have hiH : i ∉ H := (Finset.mem_sdiff.mp hi).2
              rw [Finset.mem_insert, not_or]
              refine ⟨fun hfe ↦ hiH ?_, havoid i hiR⟩
              rw [← hH_eq]
              exact Finset.mem_filter.mpr ⟨hiR, hfe⟩
            · intro i hi
              by_cases hiH : i ∈ H
              · simp only [hiH, ↓reduceIte]
                rw [← hH_eq] at hiH
                exact (Finset.mem_filter.mp hiH).2
              · simp only [hiH, ↓reduceIte]
                have hiR : i ∉ Rem := fun hR ↦ hi (Finset.mem_sdiff.mpr ⟨hR, hiH⟩)
                exact hbg i hiR
          · rintro ⟨⟨havoid', hbg'⟩, hcard'⟩
            have hH_eq : (Rem.filter fun i ↦ f i = e) = H := by
              ext i
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hiR, hfe⟩
                by_contra hiH
                exact havoid' i (Finset.mem_sdiff.mpr ⟨hiR, hiH⟩)
                  (hfe ▸ Finset.mem_insert_self e K)
              · intro hiH
                refine ⟨hHsub hiH, ?_⟩
                have h := hbg' i (fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hiH)
                simpa only [hiH, ↓reduceIte] using h
            have hdisj : Disjoint H ((next H).hitsOn f (Rem \ H)) :=
              Finset.disjoint_left.mpr fun i hi1 hi2 ↦
                (Finset.mem_sdiff.mp (AdaptiveTree.hitsOn_subset f (Rem \ H) (next H) hi2)).2 hi1
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hH_eq⟩
            · intro i hiR
              by_cases hiH : i ∈ H
              · have hfe : f i = e := by
                  have h := hbg' i (fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hiH)
                  simpa only [hiH, ↓reduceIte] using h
                rwa [hfe]
              · intro hiK
                exact havoid' i (Finset.mem_sdiff.mpr ⟨hiR, hiH⟩) (Finset.mem_insert_of_mem hiK)
            · intro i hiR
              have hiH : i ∉ H := fun h ↦ hiR (hHsub h)
              have hiS : i ∉ Rem \ H := fun h ↦ hiR (Finset.mem_sdiff.mp h).1
              simpa [hiH] using hbg' i hiS
            · simp only [AdaptiveTree.hitsOn, hH_eq, Finset.card_union_of_disjoint hdisj]
              exact hcard'
        rw [hpart e₁ he₁ next₁, hpart e₂ he₂ next₂]
        refine Finset.sum_congr rfl fun H hH ↦ ?_
        have hHsub : H ⊆ Rem := Finset.mem_powerset.mp hH
        by_cases hHr : H.card ≤ r
        · let σ : Equiv.Perm E := Equiv.swap e₁ e₂
          have hK_img : (insert e₁ K).image σ = insert e₂ K := by
            ext x
            simp only [Finset.mem_image, Finset.mem_insert]
            constructor
            · rintro ⟨y, hy1 | hyK, rfl⟩
              · rw [hy1]; left; exact Equiv.swap_apply_left e₁ e₂
              · right
                have hy1 : y ≠ e₁ := fun h ↦ he₁ (h ▸ hyK)
                have hy2 : y ≠ e₂ := fun h ↦ he₂ (h ▸ hyK)
                rwa [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
            · rintro (hx1 | hxK)
              · rw [hx1]; exact ⟨e₁, Or.inl rfl, Equiv.swap_apply_left e₁ e₂⟩
              · have hx1 : x ≠ e₁ := fun h ↦ he₁ (h ▸ hxK)
                have hx2 : x ≠ e₂ := fun h ↦ he₂ (h ▸ hxK)
                exact ⟨x, Or.inr hxK, Equiv.swap_apply_of_ne_of_ne hx1 hx2⟩
          let bg₁ : Fin m → E := fun i ↦ if i ∈ H then e₁ else bg i
          let bg₂ : Fin m → E := fun i ↦ if i ∈ H then e₂ else bg i
          have hbij :
              ((availFuncs (insert e₁ K) (Rem \ H) bg₁).filter
                  fun f ↦ H.card + ((next₁ H).hitsOn f (Rem \ H)).card = r).card =
                ((availFuncs (insert e₂ K) (Rem \ H) bg₂).filter
                  fun g ↦ H.card + (((next₁ H).map σ).hitsOn g (Rem \ H)).card = r).card := by
            refine Finset.card_bij
              (fun f _ i ↦ if i ∈ Rem \ H then σ (f i) else bg₂ i) ?_ ?_ ?_
            · intro f hf
              simp only [Finset.mem_filter, availFuncs, Finset.mem_univ, true_and] at hf ⊢
              rcases hf with ⟨⟨havoid, hbgf⟩, hcard⟩
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · intro i hi
                simp only [hi, ↓reduceIte]
                rw [← hK_img, Finset.mem_image]
                rintro ⟨y, hy, hye⟩
                exact havoid i hi (σ.injective hye ▸ hy)
              · intro i hi; simp only [hi, ↓reduceIte]
              · have hmap := AdaptiveTree.hitsOn_map σ (Rem := Rem \ H)
                  (f := f) (g := fun i ↦ if i ∈ Rem \ H then σ (f i) else bg₂ i)
                  (fun i hi ↦ by simp only [hi, ↓reduceIte]) (next₁ H)
                rwa [hmap]
            · intro f₁ hf₁ f₂ hf₂ heq
              have hbg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2.2
              have hbg2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2.2
              funext i
              by_cases hi : i ∈ Rem \ H
              · have h := congrFun heq i
                simp only [hi, ↓reduceIte] at h
                exact σ.injective h
              · rw [hbg1 i hi, hbg2 i hi]
            · intro g hg
              simp only [Finset.mem_filter, availFuncs, Finset.mem_univ, true_and] at hg
              rcases hg with ⟨⟨havoid, hbgg⟩, hcard⟩
              let f : Fin m → E := fun i ↦ if i ∈ Rem \ H then σ (g i) else bg₁ i
              have hσ2 : ∀ x : E, σ (σ x) = x := fun x ↦ Equiv.swap_apply_self e₁ e₂ x
              refine ⟨f, ?_, ?_⟩
              · simp only [Finset.mem_filter, availFuncs, Finset.mem_univ, true_and]
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · intro i hi
                  simp only [f, hi, ↓reduceIte]
                  intro hmem
                  have hgi : g i ∈ insert e₂ K := by
                    rw [← hK_img]
                    exact Finset.mem_image.mpr ⟨σ (g i), hmem, hσ2 (g i)⟩
                  exact havoid i hi hgi
                · intro i hi; simp only [f, hi, ↓reduceIte]
                · have hmap := AdaptiveTree.hitsOn_map σ (Rem := Rem \ H)
                    (f := f) (g := g)
                    (fun i hi ↦ by simp only [f, hi, ↓reduceIte, hσ2]) (next₁ H)
                  rwa [← hmap]
              · funext i
                by_cases hi : i ∈ Rem \ H
                · simp only [f, hi, ↓reduceIte, hσ2]
                · simp only [hi, ↓reduceIte, hbgg i hi]
          have hrew : ∀ (t : AdaptiveTree E m d),
              ((availFuncs (insert e₂ K) (Rem \ H) bg₂).filter
                  fun g ↦ H.card + (t.hitsOn g (Rem \ H)).card = r).card =
                ((availFuncs (insert e₂ K) (Rem \ H) bg₂).filter
                  fun g ↦ (t.hitsOn g (Rem \ H)).card = r - H.card).card := by
            intro t; congr 1; ext g
            simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
          have hv1' : ((next₁ H).map σ).Valid (insert e₂ K) (Rem \ H) := by
            rw [← hK_img]
            exact AdaptiveTree.valid_map σ (hnext₁ H hHsub)
          rw [hbij, hrew, hrew]
          exact ih (insert e₂ K) (Rem \ H) bg₂ ((next₁ H).map σ) (next₂ H) hv1'
            (hnext₂ H hHsub) (r - H.card)
        · have hzero (e : E) (next : Finset (Fin m) → AdaptiveTree E m d) :
              ((availFuncs (insert e K) (Rem \ H) (fun i ↦ if i ∈ H then e else bg i)).filter
                fun f ↦ H.card + ((next H).hitsOn f (Rem \ H)).card = r).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro _ _; omega
          rw [hzero e₁ next₁, hzero e₂ next₂]

/-- Non-adaptive `AdaptiveTree` inspecting a fixed list `L` of edges in order. -/
private def fixedAdaptiveTree {E : Type*} {m : ℕ} : (L : List E) → AdaptiveTree E m L.length
  | [] => .done
  | e :: rest => .step e fun _ ↦ fixedAdaptiveTree rest

private theorem fixedAdaptiveTree_valid {E : Type*} [DecidableEq E] {m : ℕ} :
    ∀ (L : List E) (K : Finset E) (Rem : Finset (Fin m)),
      L.Nodup → (∀ e ∈ L, e ∉ K) → (fixedAdaptiveTree (m := m) L).Valid K Rem
  | [], _, _, _, _ => trivial
  | e :: rest, K, Rem, hnd, hdisj => by
    rw [List.nodup_cons] at hnd
    refine ⟨hdisj e List.mem_cons_self, fun H _ ↦ ?_⟩
    exact fixedAdaptiveTree_valid rest (insert e K) (Rem \ H) hnd.2 fun x hx hxK ↦ by
      rw [Finset.mem_insert] at hxK
      rcases hxK with rfl | hxK'
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem e hx) hxK'

private theorem fixedAdaptiveTree_hitsOn {E : Type*} [DecidableEq E] {m : ℕ}
    (chunk : Fin m → E) :
    ∀ (L : List E) (Rem : Finset (Fin m)),
      (fixedAdaptiveTree (m := m) L).hitsOn chunk Rem = Rem.filter fun i ↦ chunk i ∈ L
  | [], Rem => by simp [fixedAdaptiveTree]
  | e :: rest, Rem => by
    simp only [fixedAdaptiveTree, AdaptiveTree.hitsOn, fixedAdaptiveTree_hitsOn chunk rest]
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, List.mem_cons]
    tauto

/-- **Adaptive Inspector Tail Bound**: for any valid depth-`d` adaptive inspector over `E` with
`50 * d ≤ |E|` and threshold `B ≥ m / 10`, the probability of discovering `≥ B` hits among `m`
i.i.d. uniform draws from `E` is at most `exp (-(4 / 75) * m)`. -/
theorem adaptiveTree_hits_tail {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {m d B : ℕ} (t : AdaptiveTree E m d) (hv : t.Valid ∅ Finset.univ)
    (hd : 50 * d ≤ Fintype.card E) (hB : (m : ℝ) / 10 ≤ (B : ℝ)) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → E)).toOuterMeasure
        {chunk | B ≤ (t.hitsOn chunk Finset.univ).card}).toReal ≤
      Real.exp (-(4 / 75 : ℝ) * (m : ℝ)) := by
  have hd_le : d ≤ Fintype.card E := by omega
  obtain ⟨F, _, hFcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset E))
    (by simpa using hd_le)
  let L : List E := F.toList
  have hLlen : L.length = d := by rw [Finset.length_toList, hFcard]
  have hLnd : L.Nodup := Finset.nodup_toList F
  let tFixed : AdaptiveTree E m d := hLlen ▸ fixedAdaptiveTree L
  have hvFixed : tFixed.Valid ∅ Finset.univ := by
    have h := fixedAdaptiveTree_valid (m := m) L ∅ Finset.univ hLnd
      (fun _ _ ↦ Finset.notMem_empty _)
    cases hLlen
    exact h
  have hFixed_hits (chunk : Fin m → E) :
      tFixed.hitsOn chunk Finset.univ = Finset.univ.filter fun i : Fin m ↦ chunk i ∈ F := by
    have h := fixedAdaptiveTree_hitsOn chunk L Finset.univ
    have hcast : tFixed.hitsOn chunk Finset.univ =
        (fixedAdaptiveTree (m := m) L).hitsOn chunk Finset.univ := by
      cases hLlen; rfl
    rw [hcast, h]
    refine Finset.filter_congr fun i _ ↦ Finset.mem_toList
  have hcard_eq :
      (Finset.univ.filter fun chunk : Fin m → E ↦ B ≤ (t.hitsOn chunk Finset.univ).card).card =
        (Finset.univ.filter fun chunk : Fin m → E ↦
          B ≤ (Finset.univ.filter fun i : Fin m ↦ chunk i ∈ F).card).card := by
    have hpart_t (u : AdaptiveTree E m d) :
        (Finset.univ.filter fun chunk : Fin m → E ↦ B ≤ (u.hitsOn chunk Finset.univ).card).card =
          ∑ r ∈ Finset.Icc B m,
            (Finset.univ.filter fun chunk : Fin m → E ↦
              (u.hitsOn chunk Finset.univ).card = r).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun chunk : Fin m → E ↦ (u.hitsOn chunk Finset.univ).card)
        (s := Finset.univ.filter fun chunk : Fin m → E ↦ B ≤ (u.hitsOn chunk Finset.univ).card)
        (t := Finset.Icc B m)
        (fun chunk hch ↦ by
          have hle : (u.hitsOn chunk Finset.univ).card ≤ m := by
            simpa using Finset.card_le_univ (u.hitsOn chunk Finset.univ)
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hch).2, hle⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hBr : B ≤ r := (Finset.mem_Icc.mp hr).1
      congr 1; ext chunk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hBr, h⟩⟩
    rw [hpart_t t]
    have hFixed_part :
        (Finset.univ.filter fun chunk : Fin m → E ↦
            B ≤ (Finset.univ.filter fun i : Fin m ↦ chunk i ∈ F).card).card =
          ∑ r ∈ Finset.Icc B m,
            (Finset.univ.filter fun chunk : Fin m → E ↦
              (tFixed.hitsOn chunk Finset.univ).card = r).card := by
      rw [← hpart_t tFixed]
      congr 1; ext chunk; simp [hFixed_hits]
    rw [hFixed_part]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hav : availFuncs (∅ : Finset E) (Finset.univ : Finset (Fin m))
        (fun _ ↦ Classical.arbitrary E) = Finset.univ := by
      ext f; simp [availFuncs]
    have hsym := card_hitsOn_eq_of_valid (∅ : Finset E) Finset.univ
      (fun _ ↦ Classical.arbitrary E) t tFixed hv hvFixed r
    rwa [hav] at hsym
  have hprob_eq :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → E)).toOuterMeasure
          {chunk | B ≤ (t.hitsOn chunk Finset.univ).card}).toReal =
        ((Cslib.Probability.PMF.uniformOfFintype (Fin m → E)).toOuterMeasure
          {chunk | B ≤ (Finset.univ.filter fun i : Fin m ↦ chunk i ∈ F).card}).toReal := by
    classical
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hc1 : (Finset.univ.filter fun x : Fin m → E ↦
          x ∈ {chunk | B ≤ (t.hitsOn chunk Finset.univ).card}) =
        Finset.univ.filter fun chunk : Fin m → E ↦ B ≤ (t.hitsOn chunk Finset.univ).card := by
      ext chunk; simp
    have hc2 : (Finset.univ.filter fun x : Fin m → E ↦
          x ∈ {chunk | B ≤ (Finset.univ.filter fun i : Fin m ↦ chunk i ∈ F).card}) =
        Finset.univ.filter fun chunk : Fin m → E ↦
          B ≤ (Finset.univ.filter fun i : Fin m ↦ chunk i ∈ F).card := by
      ext chunk; simp
    rw [hc1, hc2, hcard_eq]
  rw [hprob_eq]
  let score : Fin m → E → ℝ := fun _ e ↦ if e ∈ F then 1 else 0
  have hscore : ∀ (i : Fin m) (e : E),
      e ∈ (Cslib.Probability.PMF.uniformOfFintype E).support → score i e ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ e _; dsimp [score]; split_ifs <;> norm_num
  have hE_pos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmean :
      ∑ i : Fin m, ∑ e : E,
          ((Cslib.Probability.PMF.uniformOfFintype E e).toReal * score i e) ≤
        (m : ℝ) / 50 := by
    have hinner : ∑ e : E, ((Cslib.Probability.PMF.uniformOfFintype E e).toReal *
        (if e ∈ F then (1 : ℝ) else 0)) ≤ 1 / 50 := by
      have hpmf (e : E) : (Cslib.Probability.PMF.uniformOfFintype E e).toReal =
          ((Fintype.card E : ℝ))⁻¹ := by
        rw [Cslib.Probability.PMF.uniformOfFintype_apply]
        simp
      simp_rw [hpmf, ← Finset.mul_sum, Finset.sum_boole, inv_mul_eq_div]
      have hfilt : (Finset.univ.filter fun e : E ↦ e ∈ F).card = d := by
        simpa using hFcard
      rw [hfilt, div_le_div_iff₀ hE_pos (by norm_num)]
      have hdR : (50 : ℝ) * (d : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast hd
      linarith
    calc
      ∑ i : Fin m, ∑ e : E, ((Cslib.Probability.PMF.uniformOfFintype E e).toReal * score i e)
          ≤ ∑ _ : Fin m, (1 / 50 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hinner
      _ = (m : ℝ) / 50 := by simp [div_eq_mul_inv]
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
    (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype E)
    score hscore hmean (δ := 4) (by norm_num)
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at hch
  have himp : ∀ chunk : Fin m → E,
      B ≤ (Finset.univ.filter fun i : Fin m ↦ chunk i ∈ F).card →
      (1 + (4 : ℝ)) * ((m : ℝ) / 50) ≤ ∑ i : Fin m, score i (chunk i) := by
    intro chunk hle
    have hsum : ∑ i : Fin m, score i (chunk i) =
        ((Finset.univ.filter fun i : Fin m ↦ chunk i ∈ F).card : ℝ) := by
      simp [score]
    rw [hsum]
    have hleR : (B : ℝ) ≤ ((Finset.univ.filter fun i : Fin m ↦ chunk i ∈ F).card : ℝ) := by
      exact_mod_cast hle
    linarith
  have hexp : Real.exp (-((4 : ℝ) ^ 2 * ((m : ℝ) / 50) / (2 + 4))) =
      Real.exp (-(4 / 75 : ℝ) * (m : ℝ)) := by
    congr 1; ring
  exact (toOuterMeasure_uniformOfFintype_mono himp).trans (by rwa [hexp] at hch)

end AdaptiveInspector

section IsolatedSwaps

/-- Swap index `i` is *isolated* in `chunk` if no other index `j ≠ i` picks an edge sharing an
endpoint with `chunk i` (including `chunk i` itself). -/
def isIsolatedIndex {V : Type*} (T : SimpleGraph V) [Fintype T.edgeSet]
    {m : ℕ} (chunk : Fin m → T.edgeSet) (i : Fin m) : Prop :=
  ∀ j : Fin m, j ≠ i → chunk j ∉ closedEdgeNhd T (chunk i)

/-- Finset of isolated swap indices in `chunk`. -/
noncomputable def isoIndices {V : Type*} (T : SimpleGraph V)
    [Fintype T.edgeSet] {m : ℕ} (chunk : Fin m → T.edgeSet) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ isIsolatedIndex T chunk i

/-- Membership characterization of `isoIndices`. -/
theorem mem_isoIndices_iff {V : Type*} (T : SimpleGraph V)
    [Fintype T.edgeSet] {m : ℕ} (chunk : Fin m → T.edgeSet) (i : Fin m) :
    i ∈ isoIndices T chunk ↔ isIsolatedIndex T chunk i := by
  classical
  simp [isoIndices]

/-- An isolated swap index is vertex-disjoint from every other swap index in `chunk`. -/
theorem isoIndices_vertex_disjoint {V : Type*} {T : SimpleGraph V}
    [Fintype T.edgeSet] {m : ℕ} {chunk : Fin m → T.edgeSet} {i₁ i₂ : Fin m}
    (h1 : i₁ ∈ isoIndices T chunk) (hne : i₁ ≠ i₂)
    {v : V} (hv1 : v ∈ (chunk i₁).1) :
    v ∉ (chunk i₂).1 := by
  intro hv2
  have hiso := (mem_isoIndices_iff T chunk i₁).mp h1 i₂ hne.symm
  exact hiso ((mem_closedEdgeNhd_iff T (chunk i₁) (chunk i₂)).mpr ⟨v, hv1, hv2⟩)

/-- Changing a single coordinate of `chunk` changes `|isoIndices T chunk|` by at most `3`. -/
private theorem hasBoundedDifferences_isoIndices {V : Type*} (T : SimpleGraph V)
    [Fintype T.edgeSet] (m : ℕ) :
    Cslib.Probability.HasBoundedDifferences
      (fun chunk : Fin m → T.edgeSet ↦ ((isoIndices T chunk).card : ℝ)) (fun _ ↦ 3) := by
  classical
  have hloss (chunk : Fin m → T.edgeSet) (p : Fin m) (a : T.edgeSet) :
      ((isoIndices T chunk) \ (isoIndices T (Function.update chunk p a))).card ≤ 3 := by
    rcases a with ⟨as, ha⟩
    induction as using Sym2.ind with
    | _ u v =>
      let a' : T.edgeSet := ⟨s(u, v), ha⟩
      let S := isoIndices T chunk
      let Su := S.filter fun i ↦ u ∈ (chunk i).1
      let Sv := S.filter fun i ↦ v ∈ (chunk i).1
      have hsub : S \ isoIndices T (Function.update chunk p a') ⊆ ({p} ∪ Su) ∪ Sv := by
        intro i hi
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hnot : ¬isIsolatedIndex T (Function.update chunk p a') i := by
          simpa [mem_isoIndices_iff] using (Finset.mem_sdiff.mp hi).2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Su, Sv]
        by_cases hip : i = p
        · left; left; exact hip
        · have hiso := (mem_isoIndices_iff T chunk i).mp hiS
          have hhit : a' ∈ closedEdgeNhd T (chunk i) := by
            by_contra hnh
            apply hnot
            intro j hji
            rw [Function.update_of_ne hip]
            by_cases hjp : j = p
            · subst hjp; rwa [Function.update_self]
            · rw [Function.update_of_ne hjp]; exact hiso j hji
          rw [mem_closedEdgeNhd_iff] at hhit
          rcases hhit with ⟨w, hwi, hwa⟩
          rw [Sym2.mem_iff] at hwa
          rcases hwa with rfl | rfl
          · left; right; exact ⟨hiS, hwi⟩
          · right; exact ⟨hiS, hwi⟩
      have hcard_le1 (x : V) : (S.filter fun i ↦ x ∈ (chunk i).1).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
        by_contra hne
        exact isoIndices_vertex_disjoint (Finset.mem_filter.mp hi₁).1
          hne (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
      have hSu : Su.card ≤ 1 := hcard_le1 u
      have hSv : Sv.card ≤ 1 := hcard_le1 v
      calc
        (S \ isoIndices T (Function.update chunk p a')).card
            ≤ (({p} ∪ Su) ∪ Sv).card := Finset.card_le_card hsub
        _ ≤ ({p} ∪ Su).card + Sv.card := Finset.card_union_le _ _
        _ ≤ ({p} : Finset (Fin m)).card + Su.card + Sv.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 1 + 1 + 1 := by simp; omega
        _ = 3 := by norm_num
  intro chunk p a
  have h1 := hloss chunk p a
  have h2 : ((isoIndices T (Function.update chunk p a)) \ (isoIndices T chunk)).card ≤ 3 := by
    have hback : Function.update (Function.update chunk p a) p (chunk p) = chunk := by
      funext j
      by_cases hjp : j = p
      · subst hjp; simp
      · simp [Function.update_of_ne hjp]
    simpa [hback] using hloss (Function.update chunk p a) p (chunk p)
  have hsub_union : ∀ (A B : Finset (Fin m)), A ⊆ B ∪ (A \ B) := fun A B x hx ↦ by
    by_cases hxB : x ∈ B <;> simp [hx, hxB]
  have hdiff1 : (isoIndices T chunk).card ≤
      (isoIndices T (Function.update chunk p a)).card + 3 := by
    have := Finset.card_le_card (hsub_union (isoIndices T chunk)
      (isoIndices T (Function.update chunk p a)))
    have hu := Finset.card_union_le (isoIndices T (Function.update chunk p a))
      (isoIndices T chunk \ isoIndices T (Function.update chunk p a))
    omega
  have hdiff2 : (isoIndices T (Function.update chunk p a)).card ≤
      (isoIndices T chunk).card + 3 := by
    have := Finset.card_le_card (hsub_union
      (isoIndices T (Function.update chunk p a)) (isoIndices T chunk))
    have hu := Finset.card_union_le (isoIndices T chunk)
      (isoIndices T (Function.update chunk p a) \ isoIndices T chunk)
    omega
  rw [abs_le]
  have h1R : ((isoIndices T chunk).card : ℝ) ≤
      ((isoIndices T (Function.update chunk p a)).card : ℝ) + 3 := by exact_mod_cast hdiff1
  have h2R : ((isoIndices T (Function.update chunk p a)).card : ℝ) ≤
      ((isoIndices T chunk).card : ℝ) + 3 := by exact_mod_cast hdiff2
  exact ⟨by linarith, by linarith⟩

/-- Bernoulli's inequality for `0 ≤ x ≤ 1`: `1 - r * x ≤ (1 - x) ^ r`. -/
private theorem one_sub_mul_le_pow_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) :
    1 - (r : ℝ) * x ≤ (1 - x) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    push_cast
    rw [pow_succ]
    have hnn : 0 ≤ 1 - x := by linarith
    have h1 : (1 - (r : ℝ) * x) * (1 - x) ≤ (1 - x) ^ r * (1 - x) :=
      mul_le_mul_of_nonneg_right ih hnn
    have hrx : 0 ≤ (r : ℝ) * x * x := by positivity
    linarith

/-- McDiarmid exponential lower tail on the number of isolated swaps in a uniform chunk of length
`m`: whenever `10 * m * (2 * k₁ + 1) ≤ |E|`, `Pr[|isoIndices| ≤ m / 2] ≤ exp (-(8 / 225) * m)`. -/
theorem isolatedSwaps_lower_tail {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] [Fintype T.edgeSet] [Nonempty T.edgeSet]
    {k₁ m : ℕ} (hdeg : ∀ v : V, T.degree v ≤ k₁) (hm : 0 < m)
    (hsmall : 10 * m * (2 * k₁ + 1) ≤ Fintype.card T.edgeSet) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → T.edgeSet)).toOuterMeasure
        {chunk | ((isoIndices T chunk).card : ℝ) ≤ (m : ℝ) / 2}).toReal ≤
      Real.exp (-(8 / 225 : ℝ) * (m : ℝ)) := by
  classical
  let E := T.edgeSet
  let a : ℕ := Fintype.card E
  have ha_def : a = Fintype.card T.edgeSet := rfl
  have ha_pos : 0 < a := Fintype.card_pos
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  let μ : ℝ := ∑ chunk : Fin m → E,
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → E) chunk).toReal *
      ((isoIndices T chunk).card : ℝ))
  have hμ_ge : (9 / 10 : ℝ) * (m : ℝ) ≤ μ := by
    have hpmf (chunk : Fin m → E) :
        (Cslib.Probability.PMF.uniformOfFintype (Fin m → E) chunk).toReal =
          ((a : ℝ) ^ m)⁻¹ := by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply]
      simp [a, Fintype.card_fin]
    have hlin : μ = ∑ i : Fin m,
        (((Finset.univ.filter fun chunk : Fin m → E ↦
          isIsolatedIndex T chunk i).card : ℝ) / (a : ℝ) ^ m) := by
      dsimp only [μ]
      simp_rw [hpmf, ← Finset.mul_sum]
      have hswap :
          (∑ chunk : Fin m → E, ((isoIndices T chunk).card : ℝ)) =
            ∑ i : Fin m, ((Finset.univ.filter fun chunk : Fin m → E ↦
              isIsolatedIndex T chunk i).card : ℝ) := by
        simp_rw [isoIndices, Finset.card_filter, Nat.cast_sum]
        rw [Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin]
    have hterm (i : Fin m) :
        (9 / 10 : ℝ) ≤
          ((Finset.univ.filter fun chunk : Fin m → E ↦
            isIsolatedIndex T chunk i).card : ℝ) / (a : ℝ) ^ m := by
      have hfib :
          (Finset.univ.filter fun chunk : Fin m → E ↦ isIsolatedIndex T chunk i).card =
            ∑ e : E, (Finset.univ.filter fun chunk : Fin m → E ↦
              chunk i = e ∧ ∀ j : Fin m, j ≠ i → chunk j ∉ closedEdgeNhd T e).card := by
        have h := Finset.card_eq_sum_card_fiberwise
          (f := fun chunk : Fin m → E ↦ chunk i)
          (s := Finset.univ.filter fun chunk : Fin m → E ↦ isIsolatedIndex T chunk i)
          (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)
        rw [h]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        congr 1; ext chunk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun j hj ↦ by rw [← h2]; exact h1 j hj⟩,
          fun ⟨h2, h1⟩ ↦ ⟨fun j hj ↦ by rw [h2]; exact h1 j hj, h2⟩⟩
      have hfiber_ge (e : E) :
          (a - (2 * k₁ + 1)) ^ (m - 1) ≤
            (Finset.univ.filter fun chunk : Fin m → E ↦
              chunk i = e ∧ ∀ j : Fin m, j ≠ i → chunk j ∉ closedEdgeNhd T e).card := by
        let Good : Finset E := Finset.univ \ closedEdgeNhd T e
        have hGood_card : a - (2 * k₁ + 1) ≤ Good.card := by
          have h1 := card_closedEdgeNhd_le hdeg e
          have h2 : Good.card = a - (closedEdgeNhd T e).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          omega
        let Rest : Type _ := {j : Fin m // j ≠ i}
        have hRest_card : Fintype.card Rest = m - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        have hbij :
            (Finset.univ.filter fun chunk : Fin m → E ↦
              chunk i = e ∧ ∀ j : Fin m, j ≠ i → chunk j ∉ closedEdgeNhd T e).card =
              Fintype.card (Rest → Good) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun chunk hch j ↦ ⟨chunk j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hch).2.2 j.1 j.2⟩⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro c₁ hc₁ c₂ hc₂ heq
            funext j
            by_cases hji : j = i
            · rw [hji, (Finset.mem_filter.mp hc₁).2.1, (Finset.mem_filter.mp hc₂).2.1]
            · exact congrArg Subtype.val (congrFun heq ⟨j, hji⟩)
          · intro g _
            refine ⟨fun j ↦ if h : j = i then e else (g ⟨j, h⟩).1, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
              intro j hji
              simp only [hji, ↓reduceDIte]
              exact (Finset.mem_sdiff.mp (g ⟨j, hji⟩).2).2
            · funext ⟨j, hji⟩
              apply Subtype.ext
              simp [hji]
        rw [hbij, Fintype.card_fun, hRest_card, Fintype.card_coe]
        exact Nat.pow_le_pow_left hGood_card (m - 1)
      have hsum_ge : a * (a - (2 * k₁ + 1)) ^ (m - 1) ≤
          (Finset.univ.filter fun chunk : Fin m → E ↦ isIsolatedIndex T chunk i).card := by
        rw [hfib]
        calc
          a * (a - (2 * k₁ + 1)) ^ (m - 1)
              = ∑ _ : E, (a - (2 * k₁ + 1)) ^ (m - 1) := by simp [a]
          _ ≤ ∑ e : E, (Finset.univ.filter fun chunk : Fin m → E ↦
                chunk i = e ∧ ∀ j : Fin m, j ≠ i → chunk j ∉ closedEdgeNhd T e).card :=
              Finset.sum_le_sum fun e _ ↦ hfiber_ge e
      have hgeR :
          ((a : ℝ) * (((a - (2 * k₁ + 1) : ℕ) : ℝ) ^ (m - 1))) / (a : ℝ) ^ m ≤
            ((Finset.univ.filter fun chunk : Fin m → E ↦
              isIsolatedIndex T chunk i).card : ℝ) / (a : ℝ) ^ m := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hsum_ge
      have h2k_le : 2 * k₁ + 1 ≤ a := by
        have h1 : 1 * (2 * k₁ + 1) ≤ 10 * m * (2 * k₁ + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hpow_eq :
          ((a : ℝ) * (((a - (2 * k₁ + 1) : ℕ) : ℝ) ^ (m - 1))) / (a : ℝ) ^ m =
            (1 - ((2 * k₁ + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (m - 1) := by
        have hsub : ((a - (2 * k₁ + 1) : ℕ) : ℝ) = (a : ℝ) - ((2 * k₁ + 1 : ℕ) : ℝ) :=
          Nat.cast_sub h2k_le
        have ham : (a : ℝ) ^ m = (a : ℝ) * (a : ℝ) ^ (m - 1) := by
          cases m with
          | zero => omega
          | succ m' => simp [pow_succ']
        rw [hsub, ham, mul_div_mul_left _ _ haR.ne', ← div_pow, sub_div, div_self haR.ne']
      have hbern :
          1 - ((m - 1 : ℕ) : ℝ) * (((2 * k₁ + 1 : ℕ) : ℝ) / (a : ℝ)) ≤
            (1 - ((2 * k₁ + 1 : ℕ) : ℝ) / (a : ℝ)) ^ (m - 1) := by
        refine one_sub_mul_le_pow_real (by positivity) ?_ (m - 1)
        rw [div_le_one haR]
        exact_mod_cast h2k_le
      have h910 : (9 / 10 : ℝ) ≤ 1 - ((m - 1 : ℕ) : ℝ) * (((2 * k₁ + 1 : ℕ) : ℝ) / (a : ℝ)) := by
        have h1 : ((m - 1 : ℕ) : ℝ) * ((2 * k₁ + 1 : ℕ) : ℝ) ≤ (a : ℝ) / 10 := by
          have hnat : 10 * ((m - 1) * (2 * k₁ + 1)) ≤ a := by
            have : (m - 1) * (2 * k₁ + 1) ≤ m * (2 * k₁ + 1) :=
              Nat.mul_le_mul_right _ (Nat.sub_le m 1)
            nlinarith
          have hR : (10 : ℝ) * (((m - 1 : ℕ) : ℝ) * ((2 * k₁ + 1 : ℕ) : ℝ)) ≤ (a : ℝ) := by
            exact_mod_cast hnat
          linarith
        have h2 : ((m - 1 : ℕ) : ℝ) * (((2 * k₁ + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ 1 / 10 := by
          rw [← mul_div_assoc, div_le_iff₀ haR]
          linarith
        linarith
      linarith
    calc
      (9 / 10 : ℝ) * (m : ℝ) = ∑ _ : Fin m, (9 / 10 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : Fin m, (((Finset.univ.filter fun chunk : Fin m → E ↦
            isIsolatedIndex T chunk i).card : ℝ) / (a : ℝ) ^ m) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  have hmc := (hasBoundedDifferences_isoIndices T m).pi_le_mean_sub
    (fun _ : Fin m ↦ Cslib.Probability.PMF.uniformOfFintype E)
    (ε := (2 / 5 : ℝ) * (m : ℝ)) (by positivity)
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at hmc
  have himp : ∀ chunk : Fin m → E,
      ((isoIndices T chunk).card : ℝ) ≤ (m : ℝ) / 2 →
      ((isoIndices T chunk).card : ℝ) ≤ μ - (2 / 5 : ℝ) * (m : ℝ) := by
    intro chunk hle; linarith
  have hexp :
      Real.exp (-2 * ((2 / 5 : ℝ) * (m : ℝ)) ^ 2 / ∑ _ : Fin m, (3 : ℝ) ^ 2) =
        Real.exp (-(8 / 225 : ℝ) * (m : ℝ)) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    field_simp [hm_ne]
    ring
  exact (toOuterMeasure_uniformOfFintype_mono himp).trans (by rwa [hexp] at hmc)

end IsolatedSwaps

end Papers.arxiv_2203_16264

end
