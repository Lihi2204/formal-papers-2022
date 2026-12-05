module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Separating the Online and
   Offline DP-Chromatic Numbers", arXiv:2205.07157, https://arxiv.org/abs/2205.07157, DOI:
   https://doi.org/10.37236/11548. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_07157.Gadget

/-!
# Online Lower Bound for the Main Graph $G_t$

Establishes the lower bound $\chi_{\mathrm{P}}(G_t) > k(t)$ (Peter Bradshaw, *Separating the
Online and Offline DP-Chromatic Numbers*) and its consequence $\chi_{\mathrm{DPP}}(G_t) > k(t)$
under standard Lean axioms:

1. **Lister move sets (`listerMoveSet`)**: on stage `s` (corresponding to global vertex `y_s`) and
   round `i`, Lister reveals a color above `.inr y_s` and above every clique vertex
   `.inl (τ, .inl u)` in `W` whose copy index `τ` satisfies `τ y_s = i`.
2. **Inner round induction**: while `.inr y_s` remains uncolored, its token count drops to `0` by
   round `kVal t`, contradicting paintability; as soon as Painter colors `.inr y_s` on round `i`,
   every adjacent `.inl (τ, .inl u)` is excluded from the independent response, advancing to
   stage `s + 1` with `τ y_s = i` fixed.
3. **Outer stage induction and gadget pullback**: after `kVal t - 2 * t` stages, the fixed tuple
   `τStar` yields an uncolored copy of $H_t$ with remaining token counts `hSizes t v + t - 1`,
   contradicting `not_isPaintable_hGraph`.

## Main declarations

* `not_isPaintable_mainGraph`
* `kVal_lt_paintNumber_mainGraph`
* `kVal_lt_dpPaintNumber_mainGraph`

## Source correspondence

Formalized from `arXiv:2205.07157` (`DP_DPP_9-19.tex`):
*  (`DP_DPP_9-19.tex:195-225`) — `not_isPaintable_mainGraph`,
  `kVal_lt_paintNumber_mainGraph`, `kVal_lt_dpPaintNumber_mainGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07157

open SimpleGraph

/-! ### 1. Lister Move Sets and Independence Exclusions -/

section ListerMoves

/-- The vertex subset revealed by Lister on a turn targeting global vertex `y` and coordinate
value `i`: consists of `.inr y` together with every active clique vertex `.inl (τ, .inl u) ∈ W`
satisfying `τ y = i`. -/
private def listerMoveSet (t : ℕ) (W : Set (MainVertex t))
    (y : Fin (kVal t - 2 * t)) (i : Fin (kVal t)) : Set (MainVertex t) :=
  {.inr y} ∪
    {w : MainVertex t |
      w ∈ W ∧ ∃ (τ : CopyTuple t) (u : GadgetU t (kVal t)),
        τ y = i ∧ w = .inl (τ, .inl u)}

private lemma inr_mem_listerMoveSet (t : ℕ) (W : Set (MainVertex t))
    (y : Fin (kVal t - 2 * t)) (i : Fin (kVal t)) :
    (.inr y : MainVertex t) ∈ listerMoveSet t W y i :=
  Or.inl rfl

private lemma listerMoveSet_subset {t : ℕ} {W : Set (MainVertex t)}
    {y : Fin (kVal t - 2 * t)} (hyW : (.inr y : MainVertex t) ∈ W) (i : Fin (kVal t)) :
    listerMoveSet t W y i ⊆ W := by
  rintro w (rfl | ⟨hwW, _⟩)
  · exact hyW
  · exact hwW

private lemma inl_mem_listerMoveSet {t : ℕ} {W : Set (MainVertex t)}
    {y : Fin (kVal t - 2 * t)} {i : Fin (kVal t)} {τ : CopyTuple t} {u : GadgetU t (kVal t)}
    (hw : (.inl (τ, .inl u) : MainVertex t) ∈ W) (hτ : τ y = i) :
    (.inl (τ, .inl u) : MainVertex t) ∈ listerMoveSet t W y i :=
  Or.inr ⟨hw, τ, u, hτ, rfl⟩

private lemma not_mem_listerMoveSet_inr_of_ne {t : ℕ} {W : Set (MainVertex t)}
    {y y' : Fin (kVal t - 2 * t)} (hne : y' ≠ y) (i : Fin (kVal t)) :
    (.inr y' : MainVertex t) ∉ listerMoveSet t W y i := by
  rintro (h | ⟨_, τ, u, _, h⟩)
  · exact hne (Sum.inr.inj h)
  · exact Sum.inl_ne_inr h.symm

private lemma not_mem_listerMoveSet_inl_inr {t : ℕ} {W : Set (MainVertex t)}
    {y : Fin (kVal t - 2 * t)} (i : Fin (kVal t)) (τ : CopyTuple t) (x : GadgetX t) :
    (.inl (τ, .inr x) : MainVertex t) ∉ listerMoveSet t W y i := by
  rintro (h | ⟨_, τ', u, _, h⟩)
  · exact Sum.inl_ne_inr h
  · exact Sum.inl_ne_inr (Prod.mk.inj (Sum.inl.inj h)).2.symm

private lemma not_mem_listerMoveSet_inl_of_ne {t : ℕ} {W : Set (MainVertex t)}
    {y : Fin (kVal t - 2 * t)} {i : Fin (kVal t)} {τ : CopyTuple t} (hτ : τ y ≠ i)
    (v : GadgetVertex t (kVal t)) :
    (.inl (τ, v) : MainVertex t) ∉ listerMoveSet t W y i := by
  rintro (h | ⟨_, τ', u, hτ', h⟩)
  · exact Sum.inl_ne_inr h
  · have hpair := Prod.mk.inj (Sum.inl.inj h)
    exact hτ (hpair.1 ▸ hτ')

private lemma not_mem_indep_inl_inl {t : ℕ} {I : Set (MainVertex t)}
    (hI : (mainGraph t).IsIndepSet I) {y : Fin (kVal t - 2 * t)}
    (hyI : (.inr y : MainVertex t) ∈ I) (τ : CopyTuple t) (u : GadgetU t (kVal t)) :
    (.inl (τ, .inl u) : MainVertex t) ∉ I := by
  intro huI
  have hadj : (mainGraph t).Adj (.inr y) (.inl (τ, .inl u)) :=
    (mainGraph_adj_inr_inl_inl t y τ u).mpr trivial
  exact hI hyI huI Sum.inr_ne_inl hadj

end ListerMoves

/-! ### 2. Inner Round Induction and Outer Stage Induction -/

section StageInduction

private lemma fin_ne_of_succ_le {n s : ℕ} {hs : s < n} {y : Fin n}
    (hy : s + 1 ≤ y.val) : y ≠ ⟨s, hs⟩ := by
  intro heq
  have hval : y.val = s := congrArg Fin.val heq
  omega

private lemma fin_ne_of_lt {n s : ℕ} {hs : s < n} {r : Fin n}
    (hr : r.val < s) : r ≠ ⟨s, hs⟩ := by
  intro heq
  have hval : r.val = s := congrArg Fin.val heq
  omega

private lemma not_isPaintable_mainGraph_round {t : ℕ} (s : ℕ)
    (hs : s < kVal t - 2 * t) (π : CopyTuple t)
    (hNext : ∀ (W' : Set (MainVertex t)) (f' : MainVertex t → ℕ) (π' : CopyTuple t),
      (∀ y : Fin (kVal t - 2 * t), s + 1 ≤ y.val → (.inr y : MainVertex t) ∈ W') →
      (∀ y : Fin (kVal t - 2 * t), s + 1 ≤ y.val → f' (.inr y) = kVal t) →
      (∀ τ : CopyTuple t, (∀ r : Fin (kVal t - 2 * t), r.val < s + 1 → τ r = π' r) →
        ∀ v : GadgetVertex t (kVal t), (.inl (τ, v) : MainVertex t) ∈ W') →
      (∀ τ : CopyTuple t, (∀ r : Fin (kVal t - 2 * t), r.val < s + 1 → τ r = π' r) →
        ∀ u : GadgetU t (kVal t), f' (.inl (τ, .inl u)) = kVal t - (s + 1)) →
      (∀ τ : CopyTuple t, (∀ r : Fin (kVal t - 2 * t), r.val < s + 1 → τ r = π' r) →
        ∀ x : GadgetX t, f' (.inl (τ, .inr x)) = kVal t) →
      ¬ ((mainGraph t).induce W').IsPaintable (fun v : W' ↦ f' v.1)) :
    ∀ (rem m : ℕ) (W : Set (MainVertex t)) (f : MainVertex t → ℕ),
      m + rem = kVal t →
      (.inr (⟨s, hs⟩ : Fin (kVal t - 2 * t)) : MainVertex t) ∈ W →
      f (.inr (⟨s, hs⟩ : Fin (kVal t - 2 * t))) = kVal t - m →
      (∀ y : Fin (kVal t - 2 * t), s + 1 ≤ y.val → (.inr y : MainVertex t) ∈ W) →
      (∀ y : Fin (kVal t - 2 * t), s + 1 ≤ y.val → f (.inr y) = kVal t) →
      (∀ τ : CopyTuple t, (∀ r : Fin (kVal t - 2 * t), r.val < s → τ r = π r) →
        m ≤ (τ ⟨s, hs⟩).val →
        ∀ v : GadgetVertex t (kVal t), (.inl (τ, v) : MainVertex t) ∈ W) →
      (∀ τ : CopyTuple t, (∀ r : Fin (kVal t - 2 * t), r.val < s → τ r = π r) →
        m ≤ (τ ⟨s, hs⟩).val →
        ∀ u : GadgetU t (kVal t), f (.inl (τ, .inl u)) = kVal t - s) →
      (∀ τ : CopyTuple t, (∀ r : Fin (kVal t - 2 * t), r.val < s → τ r = π r) →
        m ≤ (τ ⟨s, hs⟩).val →
        ∀ x : GadgetX t, f (.inl (τ, .inr x)) = kVal t) →
      ¬ ((mainGraph t).induce W).IsPaintable (fun v : W ↦ f v.1) := by
  let y_s : Fin (kVal t - 2 * t) := ⟨s, hs⟩
  intro rem
  induction rem with
  | zero =>
    intro m W f hm hys_mem hys_tok _ _ _ _ _ hp
    have hpos : 1 ≤ f (.inr y_s) := hp.one_le ⟨.inr y_s, hys_mem⟩
    rw [hys_tok] at hpos
    omega
  | succ rem' ih =>
    intro m W f hm hys_mem hys_tok h_inr_mem h_inr_tok h_inl_mem h_inl_u h_inl_x
    have hm_lt : m < kVal t := by omega
    let i_m : Fin (kVal t) := ⟨m, hm_lt⟩
    let U : Set (MainVertex t) := listerMoveSet t W y_s i_m
    have hUW : U ⊆ W := listerMoveSet_subset hys_mem i_m
    have hU_ne : U.Nonempty := ⟨.inr y_s, inr_mem_listerMoveSet t W y_s i_m⟩
    refine not_isPaintable_induce_of_exists_move U hUW hU_ne fun I hIU hI_indep ↦ ?_
    by_cases hys_I : (.inr y_s : MainVertex t) ∈ I
    · let π' : CopyTuple t := fun r ↦ if r = y_s then i_m else π r
      have extract_prefix : ∀ {τ : CopyTuple t},
          (∀ r : Fin (kVal t - 2 * t), r.val < s + 1 → τ r = π' r) →
          (∀ r : Fin (kVal t - 2 * t), r.val < s → τ r = π r) ∧ τ y_s = i_m := by
        intro τ hτ'
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · have hne : r ≠ y_s := fin_ne_of_lt hr
          simpa [π', hne] using hτ' r (Nat.lt_succ_of_lt hr)
        · simpa [π'] using hτ' y_s (Nat.lt_succ_self s)
      refine hNext (W \ I) (paintNextTokens U f) π' ?_ ?_ ?_ ?_ ?_
      · intro y hy
        exact ⟨h_inr_mem y hy, fun hyI ↦
          not_mem_listerMoveSet_inr_of_ne (fin_ne_of_succ_le hy) i_m (hIU hyI)⟩
      · intro y hy
        rw [paintNextTokens_of_not_mem
            (not_mem_listerMoveSet_inr_of_ne (fin_ne_of_succ_le hy) i_m),
          h_inr_tok y hy]
      · intro τ hτ' v
        obtain ⟨hτ, hτ_ys⟩ := extract_prefix hτ'
        have hτ_ge : m ≤ (τ y_s).val := by rw [hτ_ys]
        refine ⟨h_inl_mem τ hτ hτ_ge v, ?_⟩
        cases v with
        | inl u => exact not_mem_indep_inl_inl hI_indep hys_I τ u
        | inr x => exact fun hxI ↦ not_mem_listerMoveSet_inl_inr i_m τ x (hIU hxI)
      · intro τ hτ' u
        obtain ⟨hτ, hτ_ys⟩ := extract_prefix hτ'
        have hτ_ge : m ≤ (τ y_s).val := by rw [hτ_ys]
        have huW : (.inl (τ, .inl u) : MainVertex t) ∈ W := h_inl_mem τ hτ hτ_ge (.inl u)
        have huU : (.inl (τ, .inl u) : MainVertex t) ∈ U :=
          inl_mem_listerMoveSet huW hτ_ys
        rw [paintNextTokens_of_mem huU, h_inl_u τ hτ hτ_ge u]
        rfl
      · intro τ hτ' x
        obtain ⟨hτ, hτ_ys⟩ := extract_prefix hτ'
        have hτ_ge : m ≤ (τ y_s).val := by rw [hτ_ys]
        rw [paintNextTokens_of_not_mem (not_mem_listerMoveSet_inl_inr i_m τ x),
          h_inl_x τ hτ hτ_ge x]
    · refine ih (m + 1) (W \ I) (paintNextTokens U f) (by omega)
        ⟨hys_mem, hys_I⟩ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [paintNextTokens_of_mem (inr_mem_listerMoveSet t W y_s i_m), hys_tok]
        omega
      · intro y hy
        exact ⟨h_inr_mem y hy, fun hyI ↦
          not_mem_listerMoveSet_inr_of_ne (fin_ne_of_succ_le hy) i_m (hIU hyI)⟩
      · intro y hy
        rw [paintNextTokens_of_not_mem
            (not_mem_listerMoveSet_inr_of_ne (fin_ne_of_succ_le hy) i_m),
          h_inr_tok y hy]
      · intro τ hτ hτ_ge v
        have hτ_ge' : m ≤ (τ y_s).val := Nat.le_of_succ_le hτ_ge
        have hτ_ne : τ y_s ≠ i_m := fin_ne_of_succ_le hτ_ge
        exact ⟨h_inl_mem τ hτ hτ_ge' v, fun hvI ↦
          not_mem_listerMoveSet_inl_of_ne hτ_ne v (hIU hvI)⟩
      · intro τ hτ hτ_ge u
        have hτ_ge' : m ≤ (τ y_s).val := Nat.le_of_succ_le hτ_ge
        have hτ_ne : τ y_s ≠ i_m := fin_ne_of_succ_le hτ_ge
        rw [paintNextTokens_of_not_mem (not_mem_listerMoveSet_inl_of_ne hτ_ne (.inl u)),
          h_inl_u τ hτ hτ_ge' u]
      · intro τ hτ hτ_ge x
        have hτ_ge' : m ≤ (τ y_s).val := Nat.le_of_succ_le hτ_ge
        have hτ_ne : τ y_s ≠ i_m := fin_ne_of_succ_le hτ_ge
        rw [paintNextTokens_of_not_mem (not_mem_listerMoveSet_inl_of_ne hτ_ne (.inr x)),
          h_inl_x τ hτ hτ_ge' x]

private lemma not_isPaintable_mainGraph_stage {t : ℕ} (ht : 1 ≤ t) :
    ∀ (rem s : ℕ) (W : Set (MainVertex t)) (f : MainVertex t → ℕ) (π : CopyTuple t),
      s + rem = kVal t - 2 * t →
      (∀ y : Fin (kVal t - 2 * t), s ≤ y.val → (.inr y : MainVertex t) ∈ W) →
      (∀ y : Fin (kVal t - 2 * t), s ≤ y.val → f (.inr y) = kVal t) →
      (∀ τ : CopyTuple t, (∀ r : Fin (kVal t - 2 * t), r.val < s → τ r = π r) →
        ∀ v : GadgetVertex t (kVal t), (.inl (τ, v) : MainVertex t) ∈ W) →
      (∀ τ : CopyTuple t, (∀ r : Fin (kVal t - 2 * t), r.val < s → τ r = π r) →
        ∀ u : GadgetU t (kVal t), f (.inl (τ, .inl u)) = kVal t - s) →
      (∀ τ : CopyTuple t, (∀ r : Fin (kVal t - 2 * t), r.val < s → τ r = π r) →
        ∀ x : GadgetX t, f (.inl (τ, .inr x)) = kVal t) →
      ¬ ((mainGraph t).induce W).IsPaintable (fun v : W ↦ f v.1) := by
  intro rem
  induction rem with
  | zero =>
    intro s W f π hs _ _ h_inl_mem h_inl_u h_inl_x hp
    have hs_eq : s = kVal t - 2 * t := by omega
    have hπ : ∀ r : Fin (kVal t - 2 * t), r.val < s → π r = π r := fun _ _ ↦ rfl
    have hW : ∀ v : GadgetVertex t (kVal t), (.inl (π, v) : MainVertex t) ∈ W :=
      h_inl_mem π hπ
    let emb : hGraph t ↪g (mainGraph t).induce W :=
      { toFun := fun v ↦ ⟨copyEmbedding t π v, by rw [copyEmbedding_apply]; exact hW v⟩
        inj' := fun _ _ h ↦ (copyEmbedding t π).inj' (Subtype.ext_iff.mp h)
        map_rel_iff' := (copyEmbedding t π).map_rel_iff }
    have hp_h : (hGraph t).IsPaintable ((fun w : W ↦ f w.1) ∘ emb) :=
      emb.isPaintable_comp hp
    have htok : ((fun w : W ↦ f w.1) ∘ emb) = fun v ↦ hSizes t v + t - 1 := by
      funext v
      change f (copyEmbedding t π v) = hSizes t v + t - 1
      rw [copyEmbedding_apply]
      cases v with
      | inl u =>
        rw [h_inl_u π hπ u, hs_eq, hSizes_add_sub_one_inl]
        have hlt := two_mul_lt_kVal t
        omega
      | inr x =>
        rw [h_inl_x π hπ x, hSizes_add_sub_one_inr t]
    rw [htok] at hp_h
    exact not_isPaintable_hGraph ht hp_h
  | succ rem' ih =>
    intro s W f π hs h_inr_mem h_inr_tok h_inl_mem h_inl_u h_inl_x
    have hs_lt : s < kVal t - 2 * t := by omega
    let y_s : Fin (kVal t - 2 * t) := ⟨s, hs_lt⟩
    refine not_isPaintable_mainGraph_round s hs_lt π
      (fun W' f' π' ↦ ih (s + 1) W' f' π' (by omega))
      (kVal t) 0 W f (zero_add (kVal t))
      (h_inr_mem y_s le_rfl)
      (by rw [h_inr_tok y_s le_rfl, Nat.sub_zero])
      (fun y hy ↦ h_inr_mem y (by omega))
      (fun y hy ↦ h_inr_tok y (by omega))
      (fun τ hτ _ v ↦ h_inl_mem τ hτ v)
      (fun τ hτ _ u ↦ h_inl_u τ hτ u)
      (fun τ hτ _ x ↦ h_inl_x τ hτ x)

end StageInduction

/-! ### 3. Non-Paintability and Lower Bounds for $G_t$ -/

section MainResults

/-- Lower bound on online list-colorability: for `1 ≤ t`, the main graph `mainGraph t` is not
uniformly `kVal t`-paintable. -/
theorem not_isPaintable_mainGraph {t : ℕ} (ht : 1 ≤ t) :
    ¬ (mainGraph t).IsPaintable (fun _ ↦ kVal t) := by
  intro hp
  have h1 := isPaintable_induce_univ_iff.mpr hp
  exact not_isPaintable_mainGraph_stage ht (kVal t - 2 * t) 0 Set.univ (fun _ ↦ kVal t)
    (fun _ ↦ ⟨0, kVal_pos t⟩) (zero_add _)
    (fun _ _ ↦ trivial)
    (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ trivial)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ rfl)
    h1

/-- For `1 ≤ t`, the paint number of `mainGraph t` strictly exceeds `kVal t`. -/
theorem kVal_lt_paintNumber_mainGraph {t : ℕ} (ht : 1 ≤ t) :
    kVal t < (mainGraph t).paintNumber :=
  ((mainGraph t).lt_paintNumber_iff (kVal t)).mpr (not_isPaintable_mainGraph ht)

/-- For `1 ≤ t`, the online DP-paint number of `mainGraph t` strictly exceeds `kVal t`. -/
theorem kVal_lt_dpPaintNumber_mainGraph {t : ℕ} (ht : 1 ≤ t) :
    kVal t < (mainGraph t).dpPaintNumber :=
  (kVal_lt_paintNumber_mainGraph ht).trans_le (mainGraph t).paintNumber_le_dpPaintNumber

end MainResults

end Papers.arxiv_2205_07157
