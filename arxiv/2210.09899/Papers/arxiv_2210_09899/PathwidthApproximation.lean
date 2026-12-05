module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.PathwidthDP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.GetD

/-!
# Completeness and Polynomial-Time Complexity of `approxPathDecomp`

This module proves completeness (`isValidBagsBool_approxPathDecomp`,
`approxPathDecomp_isPathDecomposition`) via the caterpillar component dichotomy and deterministic
multi-tape Turing-machine polynomial-time computability (`computableInPolyTime_approxPathDecomp`)
for the slicewise pathwidth approximation algorithm defined in `PathwidthDP.lean`.
-/

public section

namespace Papers.arxiv_2210_09899

open scoped List

open Cslib.Complexity Turing.MultiTapeTM

/-- Step-1 refinement lemma: any finite path decomposition `B : Fin ℓ → Finset ℕ` of `G[W]` with
bags of cardinality at most `m` can be refined into a path decomposition `B' : Fin ℓ' → Finset ℕ`
starting at `B' 0 = ∅` with all bags of cardinality at most `m` and `|B' (s + 1) \ B' s| ≤ 1`. -/
theorem exists_stepOne_pathDecomp (G : Graph) (W : Set ℕ) {ℓ m : ℕ}
    (B : Fin ℓ → Finset ℕ) (hℓ : 1 ≤ ℓ) (hsize : ∀ s, (B s).card ≤ m)
    (hcov : ∀ u ∈ W, ∃ s, u ∈ B s)
    (hedge : ∀ u ∈ W, ∀ v ∈ W, G.toSimpleGraph.Adj u v → ∃ s, u ∈ B s ∧ v ∈ B s)
    (hint : ∀ a b c : Fin ℓ, a ≤ b → b ≤ c → B a ∩ B c ⊆ B b) :
    ∃ (L : List (Finset ℕ)) (hne : L ≠ []),
      L[0]'(List.length_pos_of_ne_nil hne) = ∅ ∧
      (∀ F ∈ L, F.card ≤ m) ∧
      (∀ u ∈ W, ∃ F ∈ L, u ∈ F) ∧
      (∀ u ∈ W, ∀ v ∈ W, G.toSimpleGraph.Adj u v → ∃ F ∈ L, u ∈ F ∧ v ∈ F) ∧
      (∀ (a b c : ℕ) (ha : a < L.length) (hb : b < L.length) (hc : c < L.length),
        a ≤ b → b ≤ c → L[a] ∩ L[c] ⊆ L[b]) ∧
      (∀ (s : ℕ) (hs : s + 1 < L.length), (L[s + 1] \ L[s]).card ≤ 1) := by
  classical
  -- Helper: monotonically grow `A` to `C` (`A ⊆ C`, `C.card ≤ m`) one element at a time.
  have hgrow : ∀ (A C : Finset ℕ), A ⊆ C → C.card ≤ m →
      ∃ (g : List (Finset ℕ)) (hgne : g ≠ []),
        g[0]'(List.length_pos_of_ne_nil hgne) = A ∧
        g.getLast hgne = C ∧
        (∀ F ∈ g, A ⊆ F ∧ F ⊆ C ∧ F.card ≤ m) ∧
        (∀ (i j : ℕ) (hi : i < g.length) (hj : j < g.length), i ≤ j → g[i] ⊆ g[j]) ∧
        (∀ (s : ℕ) (hs : s + 1 < g.length), (g[s + 1] \ g[s]).card ≤ 1) := by
    intro A C hAC hCm
    suffices h : ∀ (d : ℕ) (A : Finset ℕ), A ⊆ C → (C \ A).card = d →
        ∃ (g : List (Finset ℕ)) (hgne : g ≠ []),
          g[0]'(List.length_pos_of_ne_nil hgne) = A ∧
          g.getLast hgne = C ∧
          (∀ F ∈ g, A ⊆ F ∧ F ⊆ C ∧ F.card ≤ m) ∧
          (∀ (i j : ℕ) (hi : i < g.length) (hj : j < g.length), i ≤ j → g[i] ⊆ g[j]) ∧
          (∀ (s : ℕ) (hs : s + 1 < g.length), (g[s + 1] \ g[s]).card ≤ 1) from
      h (C \ A).card A hAC rfl
    intro d; induction d with
    | zero =>
      intro A hAC hd
      have hCA : C ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
      have rfl_AC : A = C := Finset.Subset.antisymm hAC hCA
      subst rfl_AC
      exact ⟨[A], List.cons_ne_nil _ _, rfl, rfl,
        fun F hF ↦ by
          rw [List.mem_singleton.mp hF]; exact ⟨fun _ h ↦ h, fun _ h ↦ h, hCm⟩,
        fun i j hi hj _ ↦ by
          simp only [List.length_singleton, Nat.lt_one_iff] at hi hj
          subst hi; subst hj; exact fun _ h ↦ h,
        fun s hs ↦ by simp at hs⟩
    | succ d ih =>
      intro A hAC hd
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (C \ A).card by omega)
      have ⟨hxC, hxA⟩ := Finset.mem_sdiff.mp hx
      let A' := insert x A
      have hA'C : A' ⊆ C := Finset.insert_subset hxC hAC
      have hdiff : C \ A' = (C \ A).erase x := by ext y; simp [A']; tauto
      obtain ⟨g, hgne, hg0, hglast, hgmem, hgmono, hgstep⟩ :=
        ih A' hA'C (by rw [hdiff, Finset.card_erase_of_mem hx, hd]; rfl)
      refine ⟨A :: g, List.cons_ne_nil _ _, rfl,
        by rw [List.getLast_cons hgne]; exact hglast,
        fun F hF ↦ ?_, fun i j hi hj hij ↦ ?_, fun s hs ↦ ?_⟩
      · rcases List.mem_cons.mp hF with rfl | hFg
        · exact ⟨fun _ h ↦ h, hAC, (Finset.card_le_card hAC).trans hCm⟩
        · obtain ⟨h1, h2, h3⟩ := hgmem F hFg
          exact ⟨(Finset.subset_insert x A).trans h1, h2, h3⟩
      · cases i with
        | zero =>
          cases j with
          | zero => exact fun _ h ↦ h
          | succ j =>
            have hj' : j < g.length := by simpa using hj
            exact (Finset.subset_insert x A).trans (hgmem g[j] (List.getElem_mem hj')).1
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact hgmono i j (by simpa using hi) (by simpa using hj) (by omega)
      · cases s with
        | zero =>
          change (g[0]'(List.length_pos_of_ne_nil hgne) \ A).card ≤ 1
          rw [hg0]
          have : insert x A \ A = {x} := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun hy ↦ ⟨Or.inl hy, hy ▸ hxA⟩⟩
          simp [A', this]
        | succ s => exact hgstep s (by simpa using hs)
  -- Build by strengthened prefix induction tracking `∀ F ∈ L, F.card ≤ m ∧ ∃ s < k, F ⊆ B s`.
  have hpref' : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ ℓ),
      ∃ (L : List (Finset ℕ)) (hne : L ≠ []),
        L[0]'(List.length_pos_of_ne_nil hne) = ∅ ∧
        L.getLast hne = B ⟨k - 1, by omega⟩ ∧
        (∀ F ∈ L, F.card ≤ m ∧ ∃ s : Fin ℓ, s.val < k ∧ F ⊆ B s) ∧
        (∀ s : Fin ℓ, s.val < k → B s ∈ L) ∧
        (∀ (a b c : ℕ) (ha : a < L.length) (hb : b < L.length) (hc : c < L.length),
          a ≤ b → b ≤ c → L[a] ∩ L[c] ⊆ L[b]) ∧
        (∀ (s : ℕ) (hs : s + 1 < L.length), (L[s + 1] \ L[s]).card ≤ 1) := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · obtain ⟨g, hgne, hg0, hgl, hgmem, hgmono, hgst⟩ :=
          hgrow ∅ (B ⟨0, hℓ⟩) (Finset.empty_subset _) (hsize _)
        refine ⟨g, hgne, hg0, hgl,
          fun F hF ↦ ⟨(hgmem F hF).2.2, ⟨0, hℓ⟩, Nat.zero_lt_one, (hgmem F hF).2.1⟩,
          fun s hs ↦ by
            have hs0 : s = ⟨0, hℓ⟩ := Fin.ext (Nat.lt_one_iff.mp hs)
            rw [hs0, ← hgl]; exact List.getLast_mem hgne,
          fun a b _ ha hb _ hab _ _ hu ↦ hgmono a b ha hb hab (Finset.mem_inter.mp hu).1, hgst⟩
      · obtain ⟨L₀, hne₀, h0₀, hlast₀, hsz₀, hmem₀, hint₀, hst₀⟩ := ih hkpos (by omega)
        let prev := B ⟨k - 1, by omega⟩
        let cur := B ⟨k, hk⟩
        obtain ⟨g, hgne, hg0, hgl, hgmem, hgmono, hgst⟩ :=
          hgrow (prev ∩ cur) cur Finset.inter_subset_right (hsize _)
        have hlast_idx : L₀[L₀.length -
          1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne₀) Nat.one_pos) = prev := by
          rw [← List.getLast_eq_getElem hne₀]; exact hlast₀
        refine ⟨L₀ ++ g, by simp [hne₀],
          by rw [List.getElem_append_left (List.length_pos_of_ne_nil hne₀)]; exact h0₀,
          by rw [List.getLast_append_of_ne_nil _ hgne]; exact hgl,
          fun F hF ↦ (List.mem_append.mp hF).elim
            (fun h ↦ let ⟨hc, s, hs, hsub⟩ := hsz₀ F h; ⟨hc, s, by omega, hsub⟩)
            (fun h ↦ ⟨(hgmem F h).2.2, ⟨k, hk⟩, Nat.lt_succ_self k, (hgmem F h).2.1⟩),
          fun s hs ↦ (Nat.lt_succ_iff_lt_or_eq.mp hs).elim
            (fun hlt ↦ List.mem_append_left _ (hmem₀ s hlt))
            (fun heq ↦ by
              have hs' : s = ⟨k, hk⟩ := Fin.ext heq
              have hgl' : g.getLast hgne = B ⟨k, hk⟩ := hgl
              rw [hs', ← hgl']; exact List.mem_append_right _ (List.getLast_mem hgne)),
          fun a b c ha hb hc hab hbc u hu ↦ ?_,
          fun s hs ↦ ?_⟩
        · obtain ⟨hua, huc⟩ := Finset.mem_inter.mp hu
          simp only [List.length_append] at ha hb hc
          by_cases hcL : c < L₀.length
          · rw [List.getElem_append_left (by omega)] at hua
            rw [List.getElem_append_left hcL] at huc
            rw [List.getElem_append_left (by omega)]
            exact hint₀ a b c (by omega) (by omega) hcL hab hbc (Finset.mem_inter.mpr ⟨hua, huc⟩)
          · rw [List.getElem_append_right (by omega)] at huc
            have hucur : u ∈ cur := (hgmem _ (List.getElem_mem _)).2.1 huc
            by_cases haL : a < L₀.length
            · rw [List.getElem_append_left haL] at hua
              obtain ⟨_, sa, hsa, hsub_a⟩ := hsz₀ L₀[a] (List.getElem_mem haL)
              have huprev : u ∈ prev := hint sa ⟨k - 1, by omega⟩ ⟨k, hk⟩
                (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
                (Finset.mem_inter.mpr ⟨hsub_a hua, hucur⟩)
              by_cases hbL : b < L₀.length
              · rw [List.getElem_append_left hbL]
                exact hint₀ a b (L₀.length - 1) haL hbL (by omega) hab (by omega)
                  (Finset.mem_inter.mpr ⟨hua, hlast_idx.symm ▸ huprev⟩)
              · rw [List.getElem_append_right (by omega)]
                exact (hgmem _ (List.getElem_mem _)).1 (Finset.mem_inter.mpr ⟨huprev, hucur⟩)
            · rw [List.getElem_append_right (by omega)] at hua ⊢
              exact hgmono (a - L₀.length) (b - L₀.length) (by omega) (by omega) (by omega) hua
        · simp only [List.length_append] at hs
          by_cases h1 : s + 1 < L₀.length
          · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
            exact hst₀ s h1
          by_cases h2 : s < L₀.length
          · have hA : (L₀ ++ g)[s] = prev := by
              rw [List.getElem_append_left h2]
              simpa [show s = L₀.length - 1 by omega] using hlast_idx
            have hB : (L₀ ++ g)[s + 1] = prev ∩ cur := by
              rw [List.getElem_append_right (by omega)]
              simpa [show s + 1 - L₀.length = 0 by omega] using hg0
            rw [hA, hB]
            have : (prev ∩ cur) \ prev = ∅ := by ext y; simp; tauto
            simp [this]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hidx : s + 1 - L₀.length = s - L₀.length + 1 := by omega
            simp only [hidx]
            exact hgst (s - L₀.length) (by omega)
  obtain ⟨L, hne, h0, _, hsz, hmem, hintL, hst⟩ := hpref' ℓ hℓ le_rfl
  exact ⟨L, hne, h0, fun F hF ↦ (hsz F hF).1,
    fun u hu ↦ let ⟨s, hs⟩ := hcov u hu; ⟨B s, hmem s s.isLt, hs⟩,
    fun u hu v hv ha ↦ let ⟨s, h1, h2⟩ := hedge u hu v hv ha; ⟨B s, hmem s s.isLt, h1, h2⟩,
    hintL, hst⟩

/-- `pwTableStep` preserves `PWTableSound`. -/
theorem pwTableStep_sound (p : ℕ) (recSolve : Graph → List (List ℕ)) (G : Graph)
    {T : List ((List ℕ × List ℕ) × List (List ℕ))} (hT : PWTableSound p G T) (sz : ℕ) :
    PWTableSound p G (pwTableStep p recSolve G T sz) := by
  intro entry hentry
  rcases List.mem_append.mp hentry with hold | hnew
  · exact hT entry hold
  · obtain ⟨sk, hskm, rfl⟩ := List.mem_map.mp hnew
    obtain ⟨hsk_sl, hsome⟩ := List.mem_filter.mp hskm
    have hsk_st : sk ∈ pwStates p G := (List.mem_filter.mp hsk_sl).1
    obtain ⟨bags, hbags⟩ := Option.isSome_iff_exists.mp hsome
    have hs := solvePWState_sound p recSolve G hT hsk_st hbags
    simpa [hbags] using And.intro hsk_st hs

/-- `buildPWTable` is unconditionally sound. -/
theorem buildPWTable_sound (p : ℕ) (recSolve : Graph → List (List ℕ)) (G : Graph) :
    PWTableSound p G (buildPWTable p recSolve G) := by
  have hfold : ∀ (l : List ℕ) (T : List ((List ℕ × List ℕ) × List (List ℕ))),
      PWTableSound p G T → PWTableSound p G (l.foldl (pwTableStep p recSolve G) T) := by
    intro l; induction l with
    | nil => exact fun _ h ↦ h
    | cons a l ih => exact fun T h ↦ ih _ (pwTableStep_sound p recSolve G h a)
  exact hfold _ [] (by intro _ h; simp at h)

private def HasBagSizeLe (G : Graph) (m : ℕ) (W : Set ℕ) : Prop :=
  ∃ (ℓ : ℕ) (B : Fin ℓ → Finset ℕ), 1 ≤ ℓ ∧ (∀ s, (B s).card ≤ m) ∧
    (∀ u ∈ W, ∃ s, u ∈ B s) ∧
    (∀ u ∈ W, ∀ v ∈ W, G.toSimpleGraph.Adj u v → ∃ s, u ∈ B s ∧ v ∈ B s) ∧
    (∀ a b c : Fin ℓ, a ≤ b → b ≤ c → B a ∩ B c ⊆ B b)

private lemma hasBagSizeLe_mono_set {G : Graph} {m : ℕ} {W₁ W₂ : Set ℕ} (h : W₁ ⊆ W₂)
    (hW₂ : HasBagSizeLe G m W₂) : HasBagSizeLe G m W₁ := by
  obtain ⟨ℓ, B, hℓ, hsz, hcov, hedge, hint⟩ := hW₂
  exact ⟨ℓ, B, hℓ, hsz, fun u hu ↦ hcov u (h hu),
    fun u hu v hv ha ↦ hedge u (h hu) v (h hv) ha, hint⟩

private lemma hasBagSizeLe_of_hasPathwidthLe {G : Graph} {p : ℕ}
    (hpw : G.induced.HasPathwidthLe p) :
    HasBagSizeLe G (p + 1) {v | v ∈ G.vertices} := by
  classical
  obtain ⟨ℓ, X, hPD, hsz⟩ := hpw
  let B (s : Fin ℓ) : Finset ℕ := (Set.toFinite (X s)).toFinset.image Subtype.val
  refine ⟨ℓ, B, hPD.one_le, fun s ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ha ↦ ?_,
    fun a b c hab hbc u hu ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have : (X s).ncard = (Set.toFinite (X s)).toFinset.card := by
      rw [← Set.ncard_coe_finset]; simp
    have := hsz s; omega
  · obtain ⟨s, hs⟩ := hPD.exists_mem_of_vertex ⟨u, hu⟩
    exact ⟨s, Finset.mem_image.mpr ⟨⟨u, hu⟩, by simpa using hs, rfl⟩⟩
  · obtain ⟨s, h1, h2⟩ := hPD.exists_bag_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) ha
    exact ⟨s, Finset.mem_image.mpr ⟨⟨u, hu⟩, by simpa using h1, rfl⟩,
      Finset.mem_image.mpr ⟨⟨v, hv⟩, by simpa using h2, rfl⟩⟩
  · obtain ⟨ha', hc'⟩ := Finset.mem_inter.mp hu
    obtain ⟨xa, hxa, hxa_eq⟩ := Finset.mem_image.mp ha'
    obtain ⟨xc, hxc, hxc_eq⟩ := Finset.mem_image.mp hc'
    subst hxa_eq
    have rfl_x : xc = xa := Subtype.ext hxc_eq
    rw [rfl_x] at hxc
    simp only [Set.Finite.mem_toFinset] at hxa hxc
    exact Finset.mem_image.mpr ⟨xa, by simpa using hPD.inter_subset_of_le hab hbc ⟨hxa, hxc⟩, rfl⟩

private lemma hasPathwidthLe_subgraphOn_of_hasBagSizeLe {G : Graph} {p : ℕ} {dom : List ℕ}
    (h : HasBagSizeLe G (p + 1) {u | u ∈ dom}) :
    (subgraphOn G dom).induced.HasPathwidthLe p := by
  classical
  obtain ⟨ℓ, B, hℓ, hsz, hcov, hedge, hint⟩ := h
  let X (s : Fin ℓ) : Set {u // u ∈ (subgraphOn G dom).vertices} := {x | x.val ∈ B s}
  refine ⟨ℓ, X, ⟨hℓ, ?_, ?_, ?_⟩, fun s ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Set.mem_ofPred_eq]
    exact hcov x.val x.2
  · intro x y ha; exact hedge x.val x.2 y.val y.2 ha
  · intro a b c hab hbc x ⟨h1, h2⟩; exact hint a b c hab hbc (Finset.mem_inter.mpr ⟨h1, h2⟩)
  · refine ⟨Set.toFinite _, ?_⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    calc (Subtype.val '' X s).ncard
        ≤ (B s : Set ℕ).ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨x, hx, rfl⟩; exact hx) (Set.toFinite _)
      _ = (B s).card := Set.ncard_coe_finset _
      _ ≤ p + 1 := hsz s

/-- **Caterpillar Component Dichotomy**: in a step-1 bag sequence `L` for `G` of bag size `≤ p + 2`,
if `K` is a connected component of `G[Kv_parent]` with `v ∈ K ∩ L[t']`, `K \ {v}` disjoint from
`L[0..t']`, and `K₁ ≠ K₂` are two distinct connected components of `G[K \ {v}]`, then at least one
of `K₁, K₂` has `HasBagSizeLe G (p + 1)`. -/
private lemma caterpillar_dichotomy {G : Graph} {p : ℕ} {L : List (Finset ℕ)}
    (hLne : L ≠ []) (hsz : ∀ F ∈ L, F.card ≤ p + 2)
    (hcov : ∀ u ∈ G.vertices, ∃ F ∈ L, u ∈ F)
    (hedge : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v →
      ∃ F ∈ L, u ∈ F ∧ v ∈ F)
    (hint : ∀ (a b c : ℕ) (ha : a < L.length) (hb : b < L.length) (hc : c < L.length),
      a ≤ b → b ≤ c → L[a] ∩ L[c] ⊆ L[b])
    {t' : ℕ} (ht' : t' < L.length) {K : List ℕ} (hK_V : ∀ u ∈ K, u ∈ G.vertices)
    (hK_conn : ∀ (u w : ℕ) (hu : u ∈ K) (hw : w ∈ K),
      (G.toSimpleGraph.induce {x | x ∈ K}).Reachable ⟨u, hu⟩ ⟨w, hw⟩)
    {v : ℕ} (hvK : v ∈ K) (hvt' : v ∈ L[t'])
    (hafter : ∀ u ∈ K, u ≠ v → ∀ (s : ℕ) (hs : s < L.length), s ≤ t' → u ∉ L[s])
    {K₁ K₂ : List ℕ} (hK₁ : K₁ ∈ componentsOf G (K.filter fun u ↦ u != v))
    (hK₂ : K₂ ∈ componentsOf G (K.filter fun u ↦ u != v)) (hK_nd : K.Nodup) (hne : K₁ ≠ K₂)
    (hnb₁ : ¬ HasBagSizeLe G (p + 1) {u | u ∈ K₁}) :
    HasBagSizeLe G (p + 1) {u | u ∈ K₂} := by
  classical
  by_contra hnb₂
  have hcKv := componentsOf_spec G (hK_nd.filter fun u ↦ u != v)
  have hfull_bag {Ka : List ℕ} (hKa : Ka ∈ componentsOf G (K.filter fun u ↦ u != v))
      (hnb : ¬ HasBagSizeLe G (p + 1) {u | u ∈ Ka}) :
      ∃ (sa : ℕ) (hsa : sa < L.length), t' < sa ∧ L[sa] ⊆ Ka.toFinset ∧ (L[sa]).Nonempty := by
    have hKa_K : ∀ u ∈ Ka, u ∈ K ∧ u ≠ v := fun u hu ↦ by
      simpa using (hcKv.1 Ka hKa).2.1.subset hu
    have hex : ∃ (sa : ℕ) (hsa : sa < L.length), p + 2 ≤ (L[sa].filter (· ∈ Ka)).card := by
      by_contra hall
      push Not at hall
      have hLpos := List.length_pos_of_ne_nil hLne
      refine hnb ⟨L.length, fun s ↦ L[s.val].filter (· ∈ Ka), by omega,
        fun s ↦ Nat.le_of_lt_succ (hall s.val s.isLt),
        fun u hu ↦ ?_, fun u hu w hw ha ↦ ?_,
        fun a b c hab hbc u hu ↦ ?_⟩
      · obtain ⟨F, hFm, huF⟩ := hcov u (hK_V u (hKa_K u hu).1)
        obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hFm
        exact ⟨⟨s, hs⟩, Finset.mem_filter.mpr ⟨huF, hu⟩⟩
      · obtain ⟨F, hFm, huF, hwF⟩ := hedge u (hK_V u (hKa_K u hu).1) w (hK_V w (hKa_K w hw).1) ha
        obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hFm
        exact ⟨⟨s, hs⟩, Finset.mem_filter.mpr ⟨huF, hu⟩, Finset.mem_filter.mpr ⟨hwF, hw⟩⟩
      · obtain ⟨ha', hc'⟩ := Finset.mem_inter.mp hu
        obtain ⟨h1, huKa⟩ := Finset.mem_filter.mp ha'
        obtain ⟨h2, _⟩ := Finset.mem_filter.mp hc'
        exact Finset.mem_filter.mpr
          ⟨hint a.val b.val c.val a.isLt b.isLt c.isLt hab hbc (Finset.mem_inter.mpr ⟨h1, h2⟩),
            huKa⟩
    obtain ⟨sa, hsa, hcard⟩ := hex
    have hsub_L : L[sa].filter (· ∈ Ka) ⊆ L[sa] := Finset.filter_subset _ _
    have hL_le : L[sa].card ≤ p + 2 := hsz L[sa] (List.getElem_mem hsa)
    have heq_f : L[sa].filter (· ∈ Ka) = L[sa] :=
      Finset.eq_of_subset_of_card_le hsub_L (by omega)
    have hsub_Ka : L[sa] ⊆ Ka.toFinset := fun u hu ↦ by
      rw [← heq_f] at hu; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < L[sa].card by rw [← heq_f]; omega)
    have hu₀Ka := List.mem_toFinset.mp (hsub_Ka hu₀)
    have hgt : t' < sa := lt_of_not_ge fun hle ↦
      hafter u₀ (hKa_K u₀ hu₀Ka).1 (hKa_K u₀ hu₀Ka).2 sa hsa hle hu₀
    exact ⟨sa, hsa, hgt, hsub_Ka, ⟨u₀, hu₀⟩⟩
  obtain ⟨s₁, hs₁, hts₁, hsub₁, hne₁⟩ := hfull_bag hK₁ hnb₁
  obtain ⟨s₂, hs₂, hts₂, hsub₂, hne₂⟩ := hfull_bag hK₂ hnb₂
  have hdisj12 : ∀ u ∈ K₁, u ∉ K₂ := hcKv.2.2.1 K₁ hK₁ K₂ hK₂ hne
  -- Symmetric separator contradiction whenever `t' < sa < sb` with `L[sa] ⊆ Ka` and `L[sb] ⊆ Kb`!
  have hsep_contra {Ka Kb : List ℕ} (hKa : Ka ∈ componentsOf G (K.filter fun u ↦ u != v))
      (hKb : Kb ∈ componentsOf G (K.filter fun u ↦ u != v)) (hne_ab : Ka ≠ Kb)
      {sa sb : ℕ} (hsa : sa < L.length) (hsb : sb < L.length) (htsa : t' < sa) (hsab : sa < sb)
      (hsuba : L[sa] ⊆ Ka.toFinset) (hsubb : L[sb] ⊆ Kb.toFinset) (hneb : L[sb].Nonempty) :
      False := by
    obtain ⟨wb, hwb_sb⟩ := hneb
    have hwb_Kb : wb ∈ Kb := List.mem_toFinset.mp (hsubb hwb_sb)
    have hKb_kv : ∀ u ∈ Kb, u ∈ K ∧ u ≠ v := fun u hu ↦ by
      simpa using (hcKv.1 Kb hKb).2.1.subset hu
    -- Walk in `G[K]` from `v` to `wb ∈ Kb`: take the first vertex entering `Kb`, its predecessor
    -- must be `v`, giving `u₂ ∈ Kb` with `G.Adj v u₂`!
    obtain ⟨p_walk⟩ := hK_conn v wb hvK (hKb_kv wb hwb_Kb).1
    have hedge_v : ∃ u₂ ∈ Kb, G.toSimpleGraph.Adj v u₂ := by
      have hwalk : ∀ {x y : {z // z ∈ K}}, x.val ∉ Kb → y.val ∈ Kb →
          (G.toSimpleGraph.induce {z | z ∈ K}).Walk x y → ∃ u₂ ∈ Kb, G.toSimpleGraph.Adj v u₂ := by
        intro x y hx hy q; induction q with
        | nil => exact absurd hy hx
        | @cons x z y hxz q ih =>
          by_cases hz : z.val ∈ Kb
          · by_cases hxv : x.val = v
            · exact ⟨z.val, hz, hxv ▸ hxz⟩
            · exact absurd (hcKv.2.2.2.1 Kb hKb z.val hz x.val
                (List.mem_filter.mpr ⟨x.2, by simp [hxv]⟩) hxz.symm) hx
          · exact ih hz hy
      exact hwalk (fun hvKb ↦ (hKb_kv v hvKb).2 rfl) hwb_Kb p_walk
    obtain ⟨u₂, hu₂_Kb, hvu₂⟩ := hedge_v
    obtain ⟨F, hFm, hvF, hu₂F⟩ := hedge v (hK_V v hvK) u₂ (hK_V u₂ (hKb_kv u₂ hu₂_Kb).1) hvu₂
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hFm
    have hcsa : c < sa := lt_of_not_ge fun hge ↦ by
      have hv_sa : v ∈ L[sa] :=
        hint t' sa c ht' hsa hc htsa.le hge (Finset.mem_inter.mpr ⟨hvt', hvF⟩)
      have hv_Ka : v ∈ Ka := List.mem_toFinset.mp (hsuba hv_sa)
      have : v ∈ K.filter (fun u ↦ u != v) := (hcKv.1 Ka hKa).2.1.subset hv_Ka
      simp at this
    -- Walk in `G[Kv]` from `u₂` (in `L[c]`, `c < sa`) to `wb` (in `L[sb]`, `sb > sa`) stays in `Kb`
    -- and must hit `L[sa]`, contradicting `L[sa] ⊆ Ka` and `Ka ∩ Kb = ∅`!
    obtain ⟨hu₂_kv, hwb_kv, ⟨q_walk⟩⟩ := hcKv.2.2.2.2.1 Kb hKb u₂ hu₂_Kb wb hwb_Kb
    have hcross : ∀ {x y : {z // z ∈ K.filter fun u ↦ u != v}},
        x.val ∈ Kb → (∃ i < sa, ∃ hi : i < L.length, x.val ∈ L[i]) →
        (G.toSimpleGraph.induce {z | z ∈ K.filter fun u ↦ u != v}).Walk x y →
        (∃ j < sa, ∃ hj : j < L.length, y.val ∈ L[j]) := by
      intro x y hxKb hex q; induction q with
      | nil => exact hex
      | @cons x z y hxz q ih =>
        obtain ⟨i, hisa, hi, hxi⟩ := hex
        have hzKb : z.val ∈ Kb := hcKv.2.2.2.1 Kb hKb x.val hxKb z.val z.2 hxz
        obtain ⟨E, hEm, hxE, hzE⟩ := hedge x.val (hK_V x.val (List.mem_filter.mp x.2).1)
          z.val (hK_V z.val (List.mem_filter.mp z.2).1) hxz
        obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hEm
        have hesa : e < sa := lt_of_not_ge fun hge ↦ by
          have hx_sa : x.val ∈ L[sa] :=
            hint i sa e hi hsa he hisa.le hge (Finset.mem_inter.mpr ⟨hxi, hxE⟩)
          exact hcKv.2.2.1 Ka hKa Kb hKb hne_ab x.val (List.mem_toFinset.mp (hsuba hx_sa)) hxKb
        exact ih hzKb ⟨e, hesa, he, hzE⟩
    obtain ⟨j, hjsa, hj, hwb_j⟩ := hcross hu₂_Kb ⟨c, hcsa, hc, hu₂F⟩ q_walk
    have hwb_sa : wb ∈ L[sa] :=
      hint j sa sb hj hsa hsb hjsa.le hsab.le (Finset.mem_inter.mpr ⟨hwb_j, hwb_sb⟩)
    exact hcKv.2.2.1 Ka hKa Kb hKb hne_ab wb (List.mem_toFinset.mp (hsuba hwb_sa)) hwb_Kb
  have hs_ne : s₁ ≠ s₂ := fun heq ↦ by
    subst heq; obtain ⟨x, hx⟩ := hne₁
    exact hdisj12 x (List.mem_toFinset.mp (hsub₁ hx)) (List.mem_toFinset.mp (hsub₂ hx))
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · exact hsep_contra hK₁ hK₂ hne hs₁ hs₂ hts₁ hlt hsub₁ hsub₂ hne₂
  · exact hsep_contra hK₂ hK₁ hne.symm hs₂ hs₁ hts₂ hgt hsub₂ hsub₁ hne₁

/-- **Main correctness theorem of `approxPathDecomp`**: for every `p : ℕ` and every encoded
graph `G` with `G.induced.HasPathwidthLe p` (equivalently `G.induced.pathwidth ≤ p`),
`approxPathDecomp p G` passes `isValidBagsBool G (approxBagBound p) G.distinctVertices`. -/
theorem isValidBagsBool_approxPathDecomp (p : ℕ) :
    ∀ (G : Graph), G.induced.HasPathwidthLe p →
      isValidBagsBool G (approxBagBound p) G.distinctVertices (approxPathDecomp p G) = true := by
  induction p with
  | zero =>
    intro G hpw
    obtain ⟨ℓ, B, hℓ, hsz, _, hedge, _⟩ := hasBagSizeLe_of_hasPathwidthLe hpw
    have hno_edge : ∀ u ∈ G.distinctVertices, ∀ v ∈ G.distinctVertices,
        ¬ G.toSimpleGraph.Adj u v := fun u hu v hv hadj ↦ by
      obtain ⟨s, hus, hvs⟩ := hedge u (Graph.mem_distinctVertices.mp hu)
        v (Graph.mem_distinctVertices.mp hv) hadj
      exact hadj.ne (Finset.card_le_one.mp (hsz s) u hus v hvs)
    change isValidBagsBool G 1 G.distinctVertices
      (if G.distinctVertices.isEmpty then [[]] else G.distinctVertices.map fun v ↦ [v]) = true
    by_cases hem : G.distinctVertices.isEmpty = true
    · rw [ite_eq_left hem, isValidBagsBool_eq_true_iff, List.isEmpty_iff.mp hem]
      simp
    · rw [ite_eq_right hem, isValidBagsBool_eq_true_iff]
      have hne : G.distinctVertices ≠ [] := fun h ↦ by simp [h] at hem
      refine ⟨by simp [hne], fun A hA ↦ ?_, fun u hu ↦ ⟨[u], List.mem_map_of_mem hu, by simp⟩,
        fun u hu v hv ha ↦ absurd ha (hno_edge u hu v hv),
        fun u _ a b c ha hb hc hab hbc hua huc ↦ ?_⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hA; simp [hv]
      · simp only [List.length_map, List.getElem_map, List.mem_singleton] at ha hb hc hua huc ⊢
        have hac : a = c := G.nodup_distinctVertices.getElem_inj_iff.mp (hua.symm.trans huc)
        have hab' : a = b := by omega
        subst hab'; exact hua
  | succ p ih =>
    intro G hpw
    let V := G.distinctVertices
    have hVnd : V.Nodup := G.nodup_distinctVertices
    have hrec_ok {Ka : List ℕ} (hKa_pw : HasBagSizeLe G (p + 1) {u | u ∈ Ka}) :
        isValidBagsBool G (approxBagBound p) Ka
          (approxPathDecomp p (subgraphOn G Ka)) = true := by
      have hih := ih (subgraphOn G Ka) (hasPathwidthLe_subgraphOn_of_hasBagSizeLe hKa_pw)
      obtain ⟨hne, hlen, hcov, hedge, hint⟩ :=
        (isValidBagsBool_eq_true_iff (subgraphOn G Ka) (approxBagBound p) _ _).mp hih
      have hmem_dv (u : ℕ) : u ∈ (subgraphOn G Ka).distinctVertices ↔ u ∈ Ka :=
        Graph.mem_distinctVertices
      rw [isValidBagsBool_eq_true_iff]
      exact ⟨hne, fun B hB ↦ ⟨(hlen B hB).1, fun u hu ↦ (hmem_dv u).mp ((hlen B hB).2 u hu)⟩,
        fun u hu ↦ hcov u ((hmem_dv u).mpr hu),
        fun u hu v hv ha ↦ hedge u ((hmem_dv u).mpr hu) v ((hmem_dv v).mpr hv) ha,
        fun u hu ↦ hint u ((hmem_dv u).mpr hu)⟩
    change isValidBagsBool G (approxBagBound (p + 1)) V
      (if V.isEmpty then [[]]
       else
         let T := buildPWTable p (approxPathDecomp p) G
         let raw := (componentsOf G V).flatMap fun K ↦ (pwLookup T ([], K)).getD [K]
         if raw.isEmpty then [[]] else raw) = true
    by_cases hem : V.isEmpty = true
    · rw [ite_eq_left hem, isValidBagsBool_eq_true_iff, List.isEmpty_iff.mp hem]
      refine ⟨by simp, fun B hB ↦ ?_, by simp, by simp, by simp⟩
      simp only [List.mem_singleton] at hB; subst hB; simp
    rw [ite_eq_right hem]
    -- Refine `G`'s width-`≤ p + 1` decomposition to a step-1 decomposition `L` with `L[0] = ∅`!
    obtain ⟨ℓ₀, B₀, hℓ₀, hsz₀, hcov₀, hedge₀, hint₀⟩ := hasBagSizeLe_of_hasPathwidthLe hpw
    obtain ⟨L, hLne, hL0, hLsz, hLcov, hLedge, hLint, hLstep⟩ :=
      exists_stepOne_pathDecomp G {v | v ∈ G.vertices} B₀ hℓ₀ hsz₀ hcov₀ hedge₀ hint₀
    -- Define realizable DP states `(S, K) ∈ pwStates p G` at some `t < L.length`.
    let Realizable (S K : List ℕ) : Prop :=
      (S, K) ∈ pwStates p G ∧
      ∃ (t : ℕ) (ht : t < L.length),
        (∀ x ∈ S, x ∈ L[t]) ∧
        (∀ u ∈ K, ∀ (s : ℕ) (hs : s < L.length), s ≤ t → u ∉ L[s])
    -- Prove by induction on `n ≤ V.length + 1` that after `n` steps of `buildPWTable`, every
    -- realizable `(S, K)` with `K.length < n` has `(pwLookup T (S, K)).isSome = true`!
    have htable_mono {T : List ((List ℕ × List ℕ) × List (List ℕ))} {sk : List ℕ × List ℕ}
        (hlk : (pwLookup T sk).isSome = true) (added : List ((List ℕ × List ℕ) × List (List ℕ))) :
        (pwLookup (T ++ added) sk).isSome = true := by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hlk
      obtain ⟨e, hfe, rfl⟩ := Option.map_eq_some_iff.mp hb
      change (Option.map Prod.snd ((T ++ added).find? _)).isSome = true
      simp [List.find?_append, hfe]
    have hdp : ∀ (n : ℕ), n ≤ V.length + 1 →
        ∀ S K, Realizable S K → K.length < n →
          (pwLookup ((List.range n).foldl (pwTableStep p (approxPathDecomp p) G) [])
            (S, K)).isSome = true := by
      intro n; induction n with
      | zero => intro _ _ _ _ h; omega
      | succ n ihn =>
        intro hn S K hreal hKlt
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set Tn := (List.range n).foldl (pwTableStep p (approxPathDecomp p) G) []
        rcases Nat.lt_succ_iff_lt_or_eq.mp hKlt with hlt | hlen_eq
        · exact htable_mono (ihn (by omega) S K hreal hlt) _
        -- `K.length = n`: prove `(solvePWState p (approxPathDecomp p) G Tn S K).isSome = true`!
        suffices hsol : (solvePWState p (approxPathDecomp p) G Tn S K).isSome = true by
          by_cases halready : (pwLookup Tn (S, K)).isSome = true
          · exact htable_mono halready _
          change (Option.map Prod.snd ((Tn ++ _).find? _)).isSome = true
          simp only [List.find?_append]
          cases hf1 : Tn.find? (fun e ↦ decide (e.1 = (S, K))) with
          | some _ => simp
          | none =>
            have hmem_add : ((S, K), (solvePWState p (approxPathDecomp p) G Tn S K).getD []) ∈
                (((pwStates p G).filter fun sk ↦ sk.2.length == n).filter
                  fun sk ↦ (solvePWState p (approxPathDecomp p) G Tn sk.1 sk.2).isSome).map
                  fun sk ↦ (sk, (solvePWState p (approxPathDecomp p) G Tn sk.1 sk.2).getD []) :=
              List.mem_map.mpr ⟨(S, K), List.mem_filter.mpr
                ⟨List.mem_filter.mpr ⟨hreal.1, beq_iff_eq.mpr hlen_eq⟩, hsol⟩, rfl⟩
            have hne_find : (((((pwStates p G).filter fun sk ↦ sk.2.length == n).filter
                fun sk ↦ (solvePWState p (approxPathDecomp p) G Tn sk.1 sk.2).isSome).map
                fun sk ↦ (sk, (solvePWState p (approxPathDecomp p) G Tn sk.1 sk.2).getD [])).find?
                fun e ↦ decide (e.1 = (S, K))).isSome = true := by
              rw [Option.isSome_iff_ne_none]
              intro hnone
              have hmiss := List.find?_eq_none.mp hnone _ hmem_add
              simp at hmiss
            simpa using hne_find
        obtain ⟨hsk_st, t, ht, hS_Lt, hK_after⟩ := hreal
        obtain ⟨S₁, hSm, hKm⟩ := List.mem_flatMap.mp hsk_st
        obtain ⟨K₁, hKm', hpair⟩ := List.mem_map.mp hKm
        obtain ⟨hSS, hKK⟩ := Prod.mk.inj hpair
        rw [hSS] at hSm hKm'; rw [hKK] at hKm'
        obtain ⟨hS_sub, _⟩ := (mem_subsetsLe_iff (p + 2) V S).mp hSm
        have hc_rest := componentsOf_spec G (hVnd.filter fun u ↦ !S.elem u)
        obtain ⟨hK_ne, hK_sub_r, hK_nd⟩ := hc_rest.1 K hKm'
        have hK_V : ∀ u ∈ K, u ∈ G.vertices := fun u hu ↦
          Graph.mem_distinctVertices.mp ((hK_sub_r.trans List.filter_sublist).subset hu)
        by_cases hbase :
            isValidBagsBool G (approxBagBound p) K (approxPathDecomp p (subgraphOn G K)) = true
        · exact solvePWState_isSome_of_valid hbase
        rw [solvePWState_of_not_valid hbase]
        -- `K` is nonempty; find the FIRST index `t' < L.length` where `L[t']` meets `K`!
        classical
        have hex_meet : ∃ s : ℕ, ∃ hs : s < L.length, ∃ u ∈ K, u ∈ L[s] := by
          obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ hK_ne
          obtain ⟨F, hFm, huF⟩ := hLcov u₀ (hK_V u₀ hu₀)
          obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hFm
          exact ⟨s, hs, u₀, hu₀, huF⟩
        let t' := Nat.find hex_meet
        obtain ⟨ht', v, hvK, hvt'⟩ := Nat.find_spec hex_meet
        have hmin_t' : ∀ s < t', ∀ (hs : s < L.length), ∀ u ∈ K, u ∉ L[s] := fun s hst hs u hu h ↦
          Nat.find_min hex_meet hst ⟨hs, u, hu, h⟩
        have htt' : t < t' := lt_of_not_ge fun hle ↦ hK_after v hvK t' ht' hle hvt'
        -- Uniqueness of `v`: since `L[t' - 1]` misses `K` and `|L[t'] \ L[t' - 1]| ≤ 1`,
        -- `L[t'] ∩ K = {v}`!
        have hv_uniq : ∀ u ∈ K, u ∈ L[t'] → u = v := fun u huK hut' ↦ by
          have h1 : u ∈ L[t'] \ L[t' - 1]'(by omega) :=
            Finset.mem_sdiff.mpr ⟨hut', hmin_t' (t' - 1) (by omega) (by omega) u huK⟩
          have h2 : v ∈ L[t'] \ L[t' - 1]'(by omega) :=
            Finset.mem_sdiff.mpr ⟨hvt', hmin_t' (t' - 1) (by omega) (by omega) v hvK⟩
          exact Finset.card_le_one.mp
            (by simpa [show t' - 1 + 1 = t' by omega] using hLstep (t' - 1) (by omega)) u h1 v h2
        have hKv_after : ∀ u ∈ K, u ≠ v → ∀ (s : ℕ) (hs : s < L.length), s ≤ t' → u ∉ L[s] :=
          fun u huK huv s hs hst hus ↦ (Nat.lt_or_eq_of_le hst).elim
            (fun hlt ↦ hmin_t' s hlt hs u huK hus)
            (fun heq ↦ huv (hv_uniq u huK (heq ▸ hus)))
        let S₀ := S.filter fun x ↦ decide (x ∈ L[t'])
        have hS₀_len : S₀.length ≤ p + 1 := by
          have hS₀_nd : S₀.Nodup := (hS_sub.nodup hVnd).filter _
          rw [← List.toFinset_card_of_nodup hS₀_nd]
          have hsub_erase : S₀.toFinset ⊆ L[t'].erase v := fun x hx ↦ by
            have ⟨hxS, hxt'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
            have hxv : x ≠ v := fun heq ↦ by
              have := List.mem_filter.mp (hK_sub_r.subset (heq ▸ hvK)); simp [hxS] at this
            exact Finset.mem_erase.mpr ⟨hxv, of_decide_eq_true hxt'⟩
          have hce : (L[t'].erase v).card = L[t'].card - 1 := Finset.card_erase_of_mem hvt'
          have hpos : 1 ≤ L[t'].card := Finset.one_le_card.mpr ⟨v, hvt'⟩
          have hcl := hLsz L[t'] (List.getElem_mem ht')
          have hcs := Finset.card_le_card hsub_erase
          omega
        have hcand_in : (v, S₀) ∈ K.flatMap (fun w ↦ (subsetsLe (p + 1) S).map fun A ↦ (w, A)) :=
          List.mem_flatMap.mpr ⟨v, hvK, List.mem_map.mpr
            ⟨S₀, (mem_subsetsLe_iff (p + 1) S S₀).mpr ⟨List.filter_sublist, hS₀_len⟩, rfl⟩⟩
        -- Show `tryCand (v, S₀)` returns `some _`!
        have hdrop_ok :
            ((S.filter fun x ↦ !S₀.elem x).all fun x ↦ K.all fun u ↦ !G.adjBool x u) = true := by
          rw [List.all_eq_true]
          intro x hx
          obtain ⟨hxS, hxnot⟩ := List.mem_filter.mp hx
          rw [List.all_eq_true]
          intro u huK
          rw [Bool.not_eq_true', Graph.adjBool_eq_false_iff]
          intro hadj
          have hxt' : x ∉ L[t'] := fun h ↦ by
            have hx0 : x ∈ S₀ := List.mem_filter.mpr ⟨hxS, decide_eq_true h⟩
            have hxe : S₀.elem x = true := by simp [hx0]
            rw [hxe] at hxnot; cases hxnot
          obtain ⟨F, hFm, hxF, huF⟩ :=
            hLedge x (Graph.mem_distinctVertices.mp (hS_sub.subset hxS)) u (hK_V u huK) hadj
          obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hFm
          have hct' : t' ≤ c := le_of_not_gt fun hlt ↦ hmin_t' c hlt hc u huK huF
          exact hxt' (hLint t t' c ht ht' hc htt'.le hct'
            (Finset.mem_inter.mpr ⟨hS_Lt x hxS, hxF⟩))
        let S' := V.filter fun u ↦ S₀.elem u || (u == v)
        have hS'_Lt : ∀ x ∈ S', x ∈ L[t'] := fun x hx ↦ by
          have hm := (List.mem_filter.mp hx).2
          simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq, S₀,
            List.mem_filter] at hm
          exact hm.elim And.right fun h ↦ h ▸ hvt'
        have hS'_in_sub : S' ∈ subsetsLe (p + 2) V := by
          refine (mem_subsetsLe_iff (p + 2) V S').mpr ⟨List.filter_sublist, ?_⟩
          rw [← List.toFinset_card_of_nodup (hVnd.filter _)]
          exact (Finset.card_le_card fun x hx ↦ hS'_Lt x (List.mem_toFinset.mp hx)).trans
            (hLsz L[t'] (List.getElem_mem ht'))
        let Kv := K.filter fun u ↦ u != v
        let subComps := componentsOf G Kv
        let isSmall (Ka : List ℕ) : Bool :=
          isValidBagsBool G (approxBagBound p) Ka (approxPathDecomp p (subgraphOn G Ka))
        let big := subComps.filter fun Ka ↦ !isSmall Ka
        -- `K` is connected in `G[K]`.
        have hK_conn : ∀ (u w : ℕ) (hu : u ∈ K) (hw : w ∈ K),
            (G.toSimpleGraph.induce {x | x ∈ K}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
          intro u w hu hw
          obtain ⟨hur, hwr, ⟨q⟩⟩ := hc_rest.2.2.2.2.1 K hKm' u hu w hw
          have hstay : ∀ {a b : {x // x ∈ V.filter fun y ↦ !S.elem y}},
              (ha : a.val ∈ K) →
              (G.toSimpleGraph.induce {x | x ∈ V.filter fun y ↦ !S.elem y}).Walk a b →
              ∃ hb : b.val ∈ K, (G.toSimpleGraph.induce {x | x ∈ K}).Reachable ⟨a.val, ha⟩ ⟨b.val,
                hb⟩ := by
            intro a b ha p₀; induction p₀ with
            | nil => exact ⟨ha, .refl _⟩
            | @cons a c b hac p₀ ihp =>
              have hcK : c.val ∈ K := hc_rest.2.2.2.1 K hKm' a.val ha c.val c.2 hac
              obtain ⟨hbK, hr⟩ := ihp hcK
              have hac' : (G.toSimpleGraph.induce {x | x ∈ K}).Adj ⟨a.val, ha⟩ ⟨c.val, hcK⟩ := hac
              exact ⟨hbK, hac'.reachable.trans hr⟩
          exact (hstay hu q).2
        -- By `caterpillar_dichotomy`, `big.length ≤ 1`!
        have hbig_le1 : big.length ≤ 1 := by
          have hbig_nd : big.Nodup := (nodup_componentsOf G (hK_nd.filter _)).filter _
          by_contra hgt
          have h2 : 2 ≤ big.length := by omega
          let K₁ := big[0]'(by omega)
          let K₂ := big[1]'(by omega)
          have hne12 : K₁ ≠ K₂ := fun heq ↦
            absurd (hbig_nd.getElem_inj_iff.mp heq) (by omega)
          have ⟨hK₁_sc, hK₁_ns⟩ :=
            List.mem_filter.mp (List.getElem_mem (show 0 < big.length by omega))
          have ⟨hK₂_sc, hK₂_ns⟩ :=
            List.mem_filter.mp (List.getElem_mem (show 1 < big.length by omega))
          have hnb₁ : ¬ HasBagSizeLe G (p + 1) {u | u ∈ K₁} := fun h ↦ by
            have hs1 : isSmall K₁ = true := hrec_ok h
            rw [hs1] at hK₁_ns; cases hK₁_ns
          have hb₂ := caterpillar_dichotomy hLne hLsz hLcov hLedge hLint ht' hK_V hK_conn hvK hvt'
            hKv_after hK₁_sc hK₂_sc hK_nd hne12 hnb₁
          have hs2 : isSmall K₂ = true := hrec_ok hb₂
          rw [hs2] at hK₂_ns; cases hK₂_ns
        -- Also every `Kstar ∈ subComps` is a component of `G[V \ S']` with `Kstar.length < n`!
        have hsub_real {Kstar : List ℕ} (hKsc : Kstar ∈ subComps) :
            Realizable S' Kstar ∧ Kstar.length < n := by
          have hcKv := componentsOf_spec G (hK_nd.filter fun u ↦ u != v)
          obtain ⟨hKs_ne, hKs_sub, hKs_nd⟩ := hcKv.1 Kstar hKsc
          have hKs_len : Kstar.length < n := by
            have hlt : Kv.length < K.length :=
              List.length_filter_lt_length_iff_exists.mpr ⟨v, hvK, by simp⟩
            exact hKs_sub.length_le.trans_lt (hlen_eq ▸ hlt)
          -- Show `Kstar ∈ componentsOf G (V.filter fun u ↦ !S'.elem u)` (exact same list since
          -- both are sublists of nodup `V` with the exact same element set!).
          let rest' := V.filter fun u ↦ !S'.elem u
          have hcr' := componentsOf_spec G (hVnd.filter fun u ↦ !S'.elem u)
          obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ hKs_ne
          have hKs_in_r' : {x | x ∈ Kstar} ⊆ {x | x ∈ rest'} := fun x hx ↦ by
            have ⟨hxK, hxv⟩ := List.mem_filter.mp (hKs_sub.subset hx)
            simp only [bne_iff_ne] at hxv
            refine List.mem_filter.mpr ⟨(hK_sub_r.trans List.filter_sublist).subset hxK, ?_⟩
            rw [Bool.not_eq_true']
            by_contra hxe
            have hxm : x ∈ S' := by simpa using hxe
            have hm := (List.mem_filter.mp hxm).2
            simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at hm
            rcases hm with hx0 | rfl
            · have hxS := (List.mem_filter.mp hx0).1
              have := List.mem_filter.mp (hK_sub_r.subset hxK); simp [hxS] at this
            · exact hxv rfl
          have hKs_closed : ∀ x ∈ Kstar, ∀ y ∈ rest', G.toSimpleGraph.Adj x y → y ∈ Kstar := by
            intro x hx y hy hxy
            have ⟨hxK, _⟩ := List.mem_filter.mp (hKs_sub.subset hx)
            have ⟨hyV, hynS'_b⟩ := List.mem_filter.mp hy
            have hynS' : y ∉ S' := fun hm ↦ by simp [hm] at hynS'_b
            have hynS : y ∉ S := fun hyS ↦ by
              by_cases hy0 : y ∈ S₀
              · exact hynS' (List.mem_filter.mpr ⟨hyV, by simp [hy0]⟩)
              · have hyf : y ∈ S.filter fun w ↦ !S₀.elem w :=
                  List.mem_filter.mpr ⟨hyS, by simp [hy0]⟩
                have hd1 := List.all_eq_true.mp hdrop_ok y hyf
                have hd2 := List.all_eq_true.mp hd1 x hxK
                have hbf : G.adjBool y x = false := by rwa [Bool.not_eq_true'] at hd2
                exact ((G.adjBool_eq_false_iff y x).mp hbf) hxy.symm
            have hyK : y ∈ K := hc_rest.2.2.2.1 K hKm' x hxK y
              (List.mem_filter.mpr ⟨hyV, by simp [hynS]⟩) hxy
            have hyv : y ≠ v := fun heq ↦ hynS' (List.mem_filter.mpr ⟨hyV, by simp [heq]⟩)
            exact hcKv.2.2.2.1 Kstar hKsc x hx y (List.mem_filter.mpr ⟨hyK, by simp [hyv]⟩) hxy
          have hKs_conn : ∀ (x y : ℕ) (hx : x ∈ Kstar) (hy : y ∈ Kstar),
              (G.toSimpleGraph.induce {z | z ∈ Kstar}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
            intro x y hx hy
            obtain ⟨_, _, ⟨q⟩⟩ := hcKv.2.2.2.2.1 Kstar hKsc x hx y hy
            have hst : ∀ {a b : {z // z ∈ Kv}}, (ha : a.val ∈ Kstar) →
                (G.toSimpleGraph.induce {z | z ∈ Kv}).Walk a b →
                ∃ hb : b.val ∈ Kstar,
                  (G.toSimpleGraph.induce {z | z ∈ Kstar}).Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
              intro a b ha p₀; induction p₀ with
              | nil => exact ⟨ha, .refl _⟩
              | @cons a c b hac p₀ ihp =>
                have hcK := hcKv.2.2.2.1 Kstar hKsc a.val ha c.val c.2 hac
                obtain ⟨hbK, hr⟩ := ihp hcK
                have hac' : (G.toSimpleGraph.induce {z | z ∈ Kstar}).Adj
                  ⟨a.val, ha⟩ ⟨c.val, hcK⟩ := hac
                exact ⟨hbK, hac'.reachable.trans hr⟩
            exact (hst hx q).2
          obtain ⟨K', hK'_in, hset_eq⟩ :=
            hcr'.2.2.2.2.2 {x | x ∈ Kstar} ⟨u₀, hu₀⟩ hKs_in_r' hKs_closed hKs_conn
          have hsub_eq : ∀ {l a b : List ℕ}, l.Nodup → a <+ l → b <+ l →
              (∀ x, x ∈ a ↔ x ∈ b) → a = b := by
            intro l a b hl ha hb hiff
            induction l generalizing a b with
            | nil => rw [List.sublist_nil.mp ha, List.sublist_nil.mp hb]
            | cons d ds ihd =>
              obtain ⟨hd_not, hds_nd⟩ := List.nodup_cons.mp hl
              cases ha with
              | cons _ ha' =>
                cases hb with
                | cons _ hb' => exact ihd hds_nd ha' hb' hiff
                | cons_cons _ hb' =>
                  exact absurd ((hiff d).mpr List.mem_cons_self) fun hd ↦ hd_not (ha'.subset hd)
              | cons_cons _ ha' =>
                cases hb with
                | cons _ hb' =>
                  exact absurd ((hiff d).mp List.mem_cons_self) fun hd ↦ hd_not (hb'.subset hd)
                | cons_cons _ hb' =>
                  refine congrArg (d :: ·) (ihd hds_nd ha' hb' fun x ↦ ?_)
                  by_cases heq : x = d
                  · subst heq
                    exact ⟨fun h ↦ absurd (ha'.subset h) hd_not,
                      fun h ↦ absurd (hb'.subset h) hd_not⟩
                  · simpa [heq] using hiff x
          have hKstar_eq : K' = Kstar := hsub_eq hVnd
            ((hcr'.1 K' hK'_in).2.1.trans List.filter_sublist)
            ((hKs_sub.trans List.filter_sublist).trans (hK_sub_r.trans List.filter_sublist))
            (fun x ↦ Set.ext_iff.mp hset_eq x)
          subst hKstar_eq
          refine ⟨⟨List.mem_flatMap.mpr ⟨S', hS'_in_sub, List.mem_map.mpr ⟨K', hK'_in, rfl⟩⟩,
            t', ht', hS'_Lt, fun u hu ↦ ?_⟩, hKs_len⟩
          have ⟨huK, huv⟩ := List.mem_filter.mp (hKs_sub.subset hu)
          exact hKv_after u huK (bne_iff_ne.mp huv)
        let dom := V.filter fun u ↦ S.elem u || K.elem u
        let pref := [S ++ [v]] ++ (subComps.filter isSmall).flatMap fun Ka ↦
          (approxPathDecomp p (subgraphOn G Ka)).map fun B ↦ S' ++ B
        have hcand_some :
            (if !((S.filter fun x ↦ !S₀.elem x).all fun x ↦ K.all fun u ↦ !G.adjBool x u)
             then none
             else if big.isEmpty then some (dedupBags dom pref)
             else if big.length == 1 then
               match pwLookup Tn (S', big.headD []) with
               | some E => some (dedupBags dom (pref ++ E))
               | none => none
             else none).isSome = true := by
          simp only [hdrop_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases hbl : big.length with _ | ⟨_ | _⟩
          · have he : big.isEmpty = true := by simp [List.eq_nil_of_length_eq_zero hbl]
            simp [he]
          · obtain ⟨Kstar, hbeq⟩ := List.length_eq_one_iff.mp hbl
            have hKm_big : Kstar ∈ big := by rw [hbeq]; exact List.mem_singleton.mpr rfl
            have hKsc : Kstar ∈ subComps := (List.mem_filter.mp hKm_big).1
            obtain ⟨hr_Ks, hlt_Ks⟩ := hsub_real hKsc
            have hlk := ihn (by omega) S' Kstar hr_Ks hlt_Ks
            obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hlk
            rw [hbeq]
            change (if ([Kstar] : List (List ℕ)).isEmpty then _
              else if ([Kstar] : List (List ℕ)).length == 1 then
                match pwLookup Tn (S', Kstar) with
                | some E => some (dedupBags dom (pref ++ E))
                | none => none
              else none).isSome = true
            rw [hE]; rfl
          · omega
        -- Therefore `cands.find?` returns `some c` with `(tryCand c).isSome = true`!
        let tryC (cand : ℕ × List ℕ) : Option (List (List ℕ)) :=
          if !((S.filter fun x ↦ !cand.2.elem x).all fun x ↦ K.all fun u ↦ !G.adjBool x u)
          then none
          else
            let S1 := V.filter fun u ↦ cand.2.elem u || (u == cand.1)
            let sc := componentsOf G (K.filter fun u ↦ u != cand.1)
            let bg := sc.filter fun Ka ↦ !isSmall Ka
            let pf := [S ++ [cand.1]] ++ (sc.filter isSmall).flatMap fun Ka ↦
              (approxPathDecomp p (subgraphOn G Ka)).map fun B ↦ S1 ++ B
            if bg.isEmpty then some (dedupBags dom pf)
            else if bg.length == 1 then
              match pwLookup Tn (S1, bg.headD []) with
              | some E => some (dedupBags dom (pf ++ E))
              | none => none
            else none
        let cands := K.flatMap fun w ↦ (subsetsLe (p + 1) S).map fun A ↦ (w, A)
        change (match cands.find? (fun c ↦ (tryC c).isSome) with
          | some c => tryC c | none => none).isSome = true
        cases hf : cands.find? (fun c ↦ (tryC c).isSome) with
        | some c => exact List.find?_some (p := fun c ↦ (tryC c).isSome) hf
        | none =>
          have hmiss := List.find?_eq_none.mp hf (v, S₀) hcand_in
          have hcs : (tryC (v, S₀)).isSome = true := hcand_some
          rw [hcs] at hmiss; simp at hmiss
    -- Apply `hdp (V.length + 1) le_rfl` to every connected component `K ∈ componentsOf G V` with `S
    -- = []`!
    set T := buildPWTable p (approxPathDecomp p) G
    have hT_sound := buildPWTable_sound p (approxPathDecomp p) G
    have hcV := componentsOf_spec G hVnd
    let top := componentsOf G V
    have htop_nd : top.Nodup := nodup_componentsOf G hVnd
    have htop_solved : ∀ K ∈ top,
        ∃ bags, pwLookup T ([], K) = some bags ∧
          isValidBagsBool G (approxBagBound (p + 1)) K bags = true := by
      intro K hK
      obtain ⟨_, hK_sub, hK_nd⟩ := hcV.1 K hK
      have hnil_sub : ([] : List ℕ) ∈ subsetsLe (p + 2) V :=
        (mem_subsetsLe_iff (p + 2) V []).mpr ⟨List.nil_sublist V, Nat.zero_le _⟩
      have hfilt_nil : (V.filter fun u ↦ !([] : List ℕ).elem u) = V := by simp
      have hreal : Realizable [] K :=
        ⟨List.mem_flatMap.mpr ⟨[], hnil_sub, List.mem_map.mpr ⟨K, by simpa [hfilt_nil] using hK,
          rfl⟩⟩,
          0, List.length_pos_of_ne_nil hLne, by simp,
          fun u _ s _ hs ↦ by cases s with | zero => simp [hL0] | succ _ => omega⟩
      have hsome := hdp (V.length + 1) le_rfl [] K hreal (Nat.lt_succ_of_le hK_sub.length_le)
      obtain ⟨bags, hbags⟩ := Option.isSome_iff_exists.mp hsome
      refine ⟨bags, hbags, ?_⟩
      obtain ⟨entry, hfe, rfl⟩ := pwLookup_eq_some_iff.mp hbags
      have hent : entry.1 = ([], K) := by simpa using List.find?_some hfe
      have hs := (hT_sound entry (List.mem_of_find?_eq_some hfe)).2.1
      have hdom_K : (V.filter fun u ↦ ([] : List ℕ).elem u || K.elem u) = K := by
        simp only [List.elem_nil, Bool.false_or]
        have : ∀ (l k : List ℕ), l.Nodup → k <+ l → (l.filter fun u ↦ k.elem u) = k := by
          intro l k hl hk; induction hk with
          | slnil => rfl
          | @cons k' l' a hsub ihl =>
            obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
            have hna : a ∉ k' := fun h ↦ ha (hsub.subset h)
            have hfa : ¬ (k'.elem a = true) := by simp [hna]
            rw [List.filter_cons, ite_eq_right hfa]
            exact ihl hl'
          | @cons_cons k' l' a hsub ihl =>
            obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
            have hta : (a :: k').elem a = true := by
              rw [List.elem_eq_mem, decide_eq_true_eq]; exact List.mem_cons_self
            rw [List.filter_cons, ite_eq_left hta]
            congr 1
            suffices hfl : (l'.filter fun u ↦ (a :: k').elem u) = l'.filter (fun u ↦ k'.elem u) by
              rw [hfl, ihl hl']
            refine List.filter_congr fun x hx ↦ ?_
            have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
            rw [Bool.eq_iff_iff, List.elem_eq_mem, List.elem_eq_mem,
              decide_eq_true_eq, decide_eq_true_eq]
            simp [hxa]
        exact this V K hVnd hK_sub
      have hdom_eq : (G.distinctVertices.filter fun u ↦
          entry.1.1.elem u || entry.1.2.elem u) = K := by
        rw [show entry.1.1 = [] from congrArg Prod.fst hent,
          show entry.1.2 = K from congrArg Prod.snd hent]
        exact hdom_K
      rwa [hdom_eq] at hs
    let seg (K : List ℕ) : List (List ℕ) := (pwLookup T ([], K)).getD [K]
    have hseg_val {K : List ℕ} (hK : K ∈ top) :
        isValidBagsBool G (approxBagBound (p + 1)) K (seg K) = true := by
      obtain ⟨bags, hbags, hv⟩ := htop_solved K hK
      simpa [seg, hbags] using hv
    have hraw_ne : top.flatMap seg ≠ [] := by
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil V fun h ↦ by simp [h] at hem
      obtain ⟨K, hK, huK⟩ := hcV.2.1 u₀ hu₀
      obtain ⟨B, hBm, _⟩ := ((isValidBagsBool_eq_true_iff _ _ _ _).mp (hseg_val hK)).2.2.1 u₀ huK
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨K, hK, hBm⟩)
    have hraw_emp : (top.flatMap seg).isEmpty = false := List.isEmpty_eq_false_iff.mpr hraw_ne
    change isValidBagsBool G (approxBagBound (p + 1)) V
      (if (top.flatMap seg).isEmpty then [[]] else top.flatMap seg) = true
    simp only [hraw_emp, Bool.false_eq_true, ↓reduceIte]
    rw [isValidBagsBool_eq_true_iff]
    refine ⟨hraw_ne, fun B hB ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ha ↦ ?_,
      fun u _ a b c ha hb hc hab hbc hua huc ↦
        flatMap_interval_of_disjoint htop_nd hcV.2.2.1 seg
          (fun K hK B hBs x hx ↦
            (((isValidBagsBool_eq_true_iff _ _ _ _).mp (hseg_val hK)).2.1 B hBs).2 x hx)
          (fun K hK x hx ↦
            ((isValidBagsBool_eq_true_iff _ _ _ _).mp (hseg_val hK)).2.2.2.2 x hx)
          ha hb hc hab hbc hua huc⟩
    · obtain ⟨K, hK, hBs⟩ := List.mem_flatMap.mp hB
      obtain ⟨hbl, hbs⟩ := ((isValidBagsBool_eq_true_iff _ _ _ _).mp (hseg_val hK)).2.1 B hBs
      exact ⟨hbl, fun u hu ↦ (hcV.1 K hK).2.1.subset (hbs u hu)⟩
    · obtain ⟨K, hK, huK⟩ := hcV.2.1 u hu
      obtain ⟨B, hBm, huB⟩ := ((isValidBagsBool_eq_true_iff _ _ _ _).mp (hseg_val hK)).2.2.1 u huK
      exact ⟨B, List.mem_flatMap.mpr ⟨K, hK, hBm⟩, huB⟩
    · obtain ⟨K, hK, huK⟩ := hcV.2.1 u hu
      have hvK := hcV.2.2.2.1 K hK u huK v hv ha
      obtain ⟨B, hBm, huB, hvB⟩ :=
        ((isValidBagsBool_eq_true_iff _ _ _ _).mp (hseg_val hK)).2.2.2.1 u huK v hvK ha
      exact ⟨B, List.mem_flatMap.mpr ⟨K, hK, hBm⟩, huB, hvB⟩

/-- Extracted `IsPathDecomposition` of `G.induced` with bags of size `≤ approxBagBound p` whenever
`G.induced.pathwidth ≤ p`. -/
theorem approxPathDecomp_isPathDecomposition {G : Graph} {p : ℕ} (hpw : G.induced.pathwidth ≤ p) :
    let bags := approxPathDecomp p G
    let X : Fin bags.length → Set {v // v ∈ G.vertices} := fun i ↦ {v | v.val ∈ bags[i.val]}
    G.induced.IsPathDecomposition X ∧ ∀ i : Fin bags.length, (X i).ncard ≤ approxBagBound p :=
  isPathDecomposition_of_isValidBagsBool
    (isValidBagsBool_approxPathDecomp p G (_root_.SimpleGraph.pathwidth_le_iff.mp hpw))

/-! ### Polynomial-time computability of `approxPathDecomp p` for every fixed `p` -/

section PolyTime

open ComputableInPolyTime

/-- `List.elem` on computed lists and elements is polynomial-time computable. -/
private theorem listElem' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    [BEq α] [LawfulBEq α] {list : γ → List α} {value : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hvalue : ComputableInPolyTime value encIn encA) :
    ComputableInPolyTime (fun x ↦ (list x).elem (value x)) encIn encBool := by
  have heq : (fun x ↦ (list x).elem (value x)) = (fun x ↦ (list x).contains (value x)) := by
    funext x; rw [Bool.eq_iff_iff, List.elem_eq_mem, decide_eq_true_eq, List.contains_iff_mem]
  rw [heq]; exact contains hlist hvalue


private theorem computableInPolyTime_intervalOkBool :
    ComputableInPolyTime intervalOkBool (encList encBool) encBool := by
  have hstep : ComputableInPolyTime (fun q : ℕ × Bool ↦ intervalStep q.1 q.2)
      (encPair encUnary encBool) encUnary := by
    have h1 := fst encUnary encBool
    have h2 := snd encUnary encBool
    exact h2.ite' ((bool_or.comp ((unary_beq h1 (const 2)).prod
      (unary_beq h1 (const 3)))).ite' (const 3) (const 1))
      ((unary_beq h1 (const 1)).ite' (const 2) h1)
  have hfold : ComputableInPolyTime (fun bs : List Bool ↦ bs.foldl intervalStep 0)
      (encList encBool) encUnary := by
    refine foldl' id' (const 0) hstep (.const 3) fun bs i _ ↦ ?_
    simp only [encUnary_apply, List.length_replicate]
    have hle : ∀ (l : List Bool) (st : ℕ), st ≤ 3 → l.foldl intervalStep st ≤ 3 := by
      intro l; induction l with
      | nil => intro _ h; exact h
      | cons b l ih => intro st h; exact ih _ (intervalStep_le_three' h b)
    exact hle _ 0 (by omega)
  exact bool_not.comp (unary_beq hfold (const 3))

/-- `isValidBagsBool G bound dom bags` is polynomial-time computable for every fixed `bound : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_isValidBagsBool (bound : ℕ) :
    ComputableInPolyTime
      (fun x : (Graph × List ℕ) × List (List ℕ) ↦ isValidBagsBool x.1.1 bound x.1.2 x.2)
      (encPair (encPair encGraph (encList encNat)) encBags) encBool := by
  have hbags := snd (encPair encGraph (encList encNat)) encBags
  have hdom := (snd encGraph (encList encNat)).comp
    (fst (encPair encGraph (encList encNat)) encBags)
  have hc1 := bool_not.comp ((listIsEmpty' (encList encNat)).comp hbags)
  have hc2 := allWithInput
    (test := fun x B ↦ decide (B.length ≤ bound) && B.all fun u ↦ x.1.2.elem u) hbags <| bool_and'
    (unary_le' ((length_list encNat).comp (snd _ _)) (const bound))
    (allWithInput (snd _ _) (listElem' (hdom.comp ((fst _ _).comp (fst _ _))) (snd _ _)))
  have hc3 := allWithInput (test := fun x u ↦ x.2.any fun B ↦ B.elem u) hdom <|
    anyWithInput (test := fun p B ↦ B.elem p.2) (hbags.comp (fst _ _))
      (listElem' (snd _ _) ((snd _ _).comp (fst _ _)))
  have hc4 := allWithInput
    (test := fun x u ↦ x.1.2.all fun v ↦
      !x.1.1.adjBool u v || x.2.any fun B ↦ B.elem u && B.elem v) hdom <|
    allWithInput
      (test := fun p v ↦ !p.1.1.1.adjBool p.2 v || p.1.2.any fun B ↦ B.elem p.2 && B.elem v)
      (hdom.comp (fst _ _)) <|
    bool_or.comp
      ((bool_not.comp (Graph.computableInPolyTime_adjBool_comp
        (((fst _ _).comp (fst _ _)).comp ((fst _ _).comp (fst _ _)))
        ((snd _ _).comp (fst _ _)) (snd _ _))).prod
       (anyWithInput (test := fun q B ↦ B.elem q.1.2 && B.elem q.2)
         (hbags.comp ((fst _ _).comp (fst _ _)))
         (bool_and'
           (listElem' (snd _ _) (((snd _ _).comp (fst _ _)).comp (fst _ _)))
           (listElem' (snd _ _) ((snd _ _).comp (fst _ _))))))
  have hc5 := allWithInput (test := fun x u ↦ intervalOkBool (x.2.map fun B ↦ B.elem u)) hdom
    (show ComputableInPolyTime (fun p : ((Graph × List ℕ) × List (List ℕ)) × ℕ ↦
        intervalOkBool (p.1.2.map fun B ↦ B.elem p.2)) _ encBool from
      computableInPolyTime_intervalOkBool.comp
        (mapWithInput (f := fun p B ↦ B.elem p.2) (hbags.comp (fst _ _))
          (listElem' (snd _ _) ((snd _ _).comp (fst _ _)))))
  exact bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5

/-- `dedupBags dom bags` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_dedupBags :
    ComputableInPolyTime (fun x : List ℕ × List (List ℕ) ↦ dedupBags x.1 x.2)
      (encPair (encList encNat) encBags) encBags := by
  have hcbags : ComputableInPolyTime
      (fun x : List ℕ × List (List ℕ) ↦ x.2.map fun B ↦ x.1.filter (fun u ↦ B.elem u))
      (encPair (encList encNat) encBags) encBags :=
    mapWithInput (snd _ _)
      (filterWithInput ((fst _ _).comp (fst _ _)) (listElem' ((snd _ _).comp (fst _ _)) (snd _ _)))
  have hstep : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ ↦ dedupStep q.1 q.2)
      (encPair encBags (encList encNat)) encBags := by
    have hacc := fst encBags (encList encNat)
    have hB := snd encBags (encList encNat)
    have hprev := listHeadDWithInput ((listReverse (encList encNat)).comp hacc) (const [])
    have hcond := allWithInput
      (test := fun q u ↦ (q.1.reverse.headD []).elem u) hB
      (listElem' (hprev.comp (fst _ _)) (snd _ _))
    exact ((listIsEmpty' (encList encNat)).comp hacc).ite'
      (cons' hB (const []))
      (hcond.ite' hacc (listAppend' hacc (cons' hB (const []))))
  refine foldl' hcbags (const []) hstep hcbags.polyBounded_length fun x i _ ↦ ?_
  have hsub : ∀ (l acc : List (List ℕ)), l.foldl dedupStep acc <+ acc ++ l := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons B l ih =>
      intro acc
      refine (ih (dedupStep acc B)).trans ?_
      have hd : dedupStep acc B <+ acc ++ [B] := by
        change (if acc.isEmpty then [B] else if B.all _ then acc else acc ++ [B]) <+ acc ++ [B]
        split_ifs with h1
        · rw [List.isEmpty_iff.mp h1]; simp
        · exact List.sublist_append_left acc [B]
        · exact List.Sublist.refl _
      simpa [List.append_assoc] using hd.append (List.Sublist.refl l)
  exact (length_encList_sublist (encList encNat) (by simpa using hsub _ [])).trans
    (length_encList_take_le (encList encNat) _ i)

/-- `subgraphOn G dom` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_subgraphOn :
    ComputableInPolyTime (fun x : Graph × List ℕ ↦ subgraphOn x.1 x.2)
      (encPair encGraph (encList encNat)) encGraph := by
  change ComputableInPolyTime (fun x : Graph × List ℕ ↦ Graph.mk x.2 x.1.edges) _ _
  fun_prop

/-- `compOf G dom v` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_compOf :
    ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ ↦ compOf x.1.1 x.1.2 x.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  have hpar : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ ↦ x.1)
      (encPair (encPair encGraph (encList encNat)) encNat)
      (encPair encGraph (encList encNat)) := fst _ _
  have hdom : ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ ↦ x.1.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    (snd _ _).comp hpar
  have hstep : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × List ℕ ↦ bfsStep q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
    refine filterWithInput ((snd _ _).comp (fst _ _)) ?_
    exact bool_or.comp
      ((listElem' ((snd _ _).comp (fst _ _)) (snd _ _)).prod
       (anyWithInput ((snd _ _).comp (fst _ _))
         (Graph.computableInPolyTime_adjBool_comp
           (((fst _ _).comp (fst _ _)).comp ((fst _ _).comp (fst _ _))) (snd _ _)
           ((snd _ _).comp (fst _ _)))))
  exact iterateWith (step := fun par cur ↦ bfsStep par.1 par.2 cur)
    hpar ((length_list encNat).comp hdom)
    (filterWithInput (test := fun x u ↦ u == x.2) hdom
      (beq (snd _ _) ((snd _ _).comp (fst _ _))))
    hstep hdom.polyBounded_length fun x i _ ↦ length_encList_sublist encNat
      (iterate_bfsStep_sublist' x.1.1 x.1.2 (x.1.2.filter fun u ↦ u == x.2) List.filter_sublist i)

/-- `componentsOf G dom` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_componentsOf :
    ComputableInPolyTime (fun x : Graph × List ℕ ↦ componentsOf x.1 x.2)
      (encPair encGraph (encList encNat)) encBags := by
  have hcomp : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ ↦ compOf p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    computableInPolyTime_compOf
  exact mapWithInput
    (filterWithInput (snd _ _) (beq (listHeadDWithInput hcomp (const 0)) (snd _ _)))
    hcomp

/-- `subsetsLe m` is polynomial-time computable for every fixed `m : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_subsetsLe (m : ℕ) :
    ComputableInPolyTime (subsetsLe m) (encList encNat) encBags := by
  induction m with
  | zero => exact const [[]]
  | succ m ih =>
    refine listAppend' (const [[]])
      (flatMapWithInput (range.comp (length_list encNat)) ?_)
    have hdrop := listDropWithInput (fst (encList encNat) encUnary)
      (unary_add' (snd (encList encNat) encUnary) (const 1))
    have hx := listGetDWithInput (fst (encList encNat) encUnary)
      (snd (encList encNat) encUnary) 0
    exact mapWithInput (ih.comp hdrop)
      (cons' (hx.comp (fst _ _)) (snd _ _))

/-- `pwStates p` is polynomial-time computable for every fixed `p : ℕ`. -/
theorem computableInPolyTime_pwStates (p : ℕ) :
    ComputableInPolyTime (pwStates p) encGraph (encList encPWState) := by
  have hV := Graph.computableInPolyTime_distinctVertices
  refine flatMapWithInput ((computableInPolyTime_subsetsLe (p + 2)).comp hV) ?_
  have hrest : ComputableInPolyTime
      (fun q : Graph × List ℕ ↦ q.1.distinctVertices.filter fun u ↦ !q.2.elem u)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    filterWithInput (hV.comp (fst _ _))
      (bool_not.comp (listElem' ((snd _ _).comp (fst _ _)) (snd _ _)))
  have hcs := computableInPolyTime_componentsOf.comp ((fst _ _).prod hrest)
  exact mapWithInput hcs (((snd _ _).comp (fst _ _)).prod (snd _ _))

/-- `pwLookup` is polynomial-time computable. -/
theorem computableInPolyTime_pwLookup :
    ComputableInPolyTime (fun q : List ((List ℕ × List ℕ) × List (List ℕ)) × (List ℕ × List ℕ) ↦
        pwLookup q.1 q.2)
      (encPair encPWTable encPWState) (encOption encBags) := by
  have hpred : ComputableInPolyTime
      (fun r : (List ((List ℕ × List ℕ) × List (List ℕ)) × (List ℕ × List ℕ)) ×
          ((List ℕ × List ℕ) × List (List ℕ)) ↦ decide (r.2.1 = r.1.2))
      (encPair (encPair encPWTable encPWState) (encPair encPWState encBags)) encBool := by
    convert beq ((fst encPWState encBags).comp (snd _ _))
      ((snd encPWTable encPWState).comp (fst _ _)) using 1
    funext r
    change decide (r.2.1 = r.1.2) = (r.2.1 == r.1.2)
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
  have hfind := findWithInput (test := fun q entry ↦ decide (entry.1 = q.2))
    (fst encPWTable encPWState) hpred
  have hres := (optionIsSome hfind).ite'
    ((optionSome encBags).comp ((snd encPWState encBags).comp
      (optionGetDWithInput hfind (const (([], []), [])))))
    (const none)
  exact hres.of_enc_eq fun q ↦ congrArg (encOption encBags) <| by
    change ((q.1.find? fun entry ↦ decide (entry.1 = q.2)).map Prod.snd) = _
    simp only [Function.comp_apply]
    cases q.1.find? (fun entry ↦ decide (entry.1 = q.2)) <;> rfl

/-- `solvePWState p recSolve` is polynomial-time whenever `recSolve` is polynomial-time. -/
theorem computableInPolyTime_solvePWState (p : ℕ) {recSolve : Graph → List (List ℕ)}
    (hrec : ComputableInPolyTime recSolve encGraph encBags) :
    ComputableInPolyTime
      (fun x : (Graph × List ((List ℕ × List ℕ) × List (List ℕ))) × (List ℕ × List ℕ) ↦
        solvePWState p recSolve x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encGraph encPWTable) encPWState) (encOption encBags) := by
  let In := (Graph × List ((List ℕ × List ℕ) × List (List ℕ))) × (List ℕ × List ℕ)
  let encIn : In ↪ List Bool := encPair (encPair encGraph encPWTable) encPWState
  have hG : ComputableInPolyTime (fun x : In ↦ x.1.1) encIn encGraph := (fst _ _).comp (fst _ _)
  have hT : ComputableInPolyTime (fun x : In ↦ x.1.2) encIn encPWTable := (snd _ _).comp (fst _ _)
  have hS : ComputableInPolyTime (fun x : In ↦ x.2.1) encIn (encList encNat) :=
    (fst _ _).comp (snd _ _)
  have hK : ComputableInPolyTime (fun x : In ↦ x.2.2) encIn (encList encNat) :=
    (snd _ _).comp (snd _ _)
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hdom : ComputableInPolyTime
      (fun x : In ↦ x.1.1.distinctVertices.filter fun u ↦ x.2.1.elem u || x.2.2.elem u)
      encIn (encList encNat) :=
    filterWithInput hV (bool_or.comp
      ((listElem' (hS.comp (fst _ _)) (snd _ _)).prod
       (listElem' (hK.comp (fst _ _)) (snd _ _))))
  have hb0 := hrec.comp (computableInPolyTime_subgraphOn.comp (hG.prod hK))
  have hbase_cond := (computableInPolyTime_isValidBagsBool (approxBagBound p)).comp
    ((hG.prod hK).prod hb0)
  have hbase_res := (optionSome encBags).comp (computableInPolyTime_dedupBags.comp
    (hdom.prod (mapWithInput (f := fun x B ↦ x.2.1 ++ B) hb0
      (listAppend' (hS.comp (fst _ _)) (snd _ _)))))
  let encCand := encPair encNat (encList encNat)
  have hcands : ComputableInPolyTime
      (fun x : In ↦ x.2.2.flatMap fun v ↦ (subsetsLe (p + 1) x.2.1).map fun S₀ ↦ (v, S₀))
      encIn (encList encCand) :=
    flatMapWithInput hK <| mapWithInput
      ((computableInPolyTime_subsetsLe (p + 1)).comp (hS.comp (fst _ _)))
      (((snd _ _).comp (fst _ _)).prod (snd _ _))
  -- Polynomial-time certificate for `tryCand (x, c)`.
  let encXC := encPair encIn encCand
  have hxG := hG.comp (fst encIn encCand)
  have hxT := hT.comp (fst encIn encCand)
  have hxS := hS.comp (fst encIn encCand)
  have hxK := hK.comp (fst encIn encCand)
  have hxV := hV.comp (fst encIn encCand)
  have hxdom := hdom.comp (fst encIn encCand)
  have hcv : ComputableInPolyTime (fun q : In × (ℕ × List ℕ) ↦ q.2.1) encXC encNat :=
    (fst _ _).comp (snd _ _)
  have hcS₀ : ComputableInPolyTime (fun q : In × (ℕ × List ℕ) ↦ q.2.2) encXC (encList encNat) :=
    (snd _ _).comp (snd _ _)
  have hdropped : ComputableInPolyTime
      (fun q : In × (ℕ × List ℕ) ↦ q.1.2.1.filter fun x ↦ !q.2.2.elem x)
      encXC (encList encNat) :=
    filterWithInput hxS (bool_not.comp
      (listElem' (hcS₀.comp (fst _ _)) (snd _ _)))
  have hdrop_bad := bool_not.comp <|
    allWithInput (test := fun q x ↦ q.1.2.2.all fun u ↦ !q.1.1.1.adjBool x u) hdropped <|
    allWithInput (test := fun p u ↦ !p.1.1.1.1.adjBool p.2 u) (hxK.comp (fst _ _))
      (show ComputableInPolyTime
          (fun p : ((In × (ℕ × List ℕ)) × ℕ) × ℕ ↦ !p.1.1.1.1.1.adjBool p.1.2 p.2) _ encBool from
        bool_not.comp <| Graph.computableInPolyTime_adjBool_comp
          (hxG.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) (snd _ _))
  have hS' : ComputableInPolyTime
      (fun q : In × (ℕ × List ℕ) ↦
        q.1.1.1.distinctVertices.filter fun u ↦ q.2.2.elem u || (u == q.2.1))
      encXC (encList encNat) :=
    filterWithInput hxV <| bool_or.comp
      ((listElem' (hcS₀.comp (fst _ _)) (snd _ _)).prod
       (beq (snd encXC encNat) (hcv.comp (fst encXC encNat))))
  have hKv : ComputableInPolyTime
      (fun q : In × (ℕ × List ℕ) ↦ q.1.2.2.filter fun u ↦ u != q.2.1)
      encXC (encList encNat) :=
    filterWithInput hxK <| bool_not.comp (beq (snd encXC encNat) (hcv.comp (fst encXC encNat)))
  have hsubC := computableInPolyTime_componentsOf.comp (hxG.prod hKv)
  have hisSmall : ComputableInPolyTime
      (fun r : (In × (ℕ × List ℕ)) × List ℕ ↦
        isValidBagsBool r.1.1.1.1 (approxBagBound p) r.2
          (recSolve (subgraphOn r.1.1.1.1 r.2)))
      (encPair encXC (encList encNat)) encBool := by
    have hrG := hxG.comp (fst encXC (encList encNat))
    have hrKa := snd encXC (encList encNat)
    have hrB := hrec.comp (computableInPolyTime_subgraphOn.comp (hrG.prod hrKa))
    exact (computableInPolyTime_isValidBagsBool (approxBagBound p)).comp ((hrG.prod hrKa).prod hrB)
  have hsmall := filterWithInput
    (test := fun q Ka ↦ isValidBagsBool q.1.1.1 (approxBagBound p) Ka
      (recSolve (subgraphOn q.1.1.1 Ka))) hsubC hisSmall
  have hbig := filterWithInput
    (test := fun q Ka ↦ !isValidBagsBool q.1.1.1 (approxBagBound p) Ka
      (recSolve (subgraphOn q.1.1.1 Ka))) hsubC (bool_not.comp hisSmall)
  have hpref : ComputableInPolyTime
      (fun q : In × (ℕ × List ℕ) ↦
        [q.1.2.1 ++ [q.2.1]] ++
          (componentsOf q.1.1.1 (q.1.2.2.filter fun u ↦ u != q.2.1) |>.filter fun Ka ↦
            isValidBagsBool q.1.1.1 (approxBagBound p) Ka
              (recSolve (subgraphOn q.1.1.1 Ka))).flatMap fun Ka ↦
            (recSolve (subgraphOn q.1.1.1 Ka)).map fun B ↦
              (q.1.1.1.distinctVertices.filter fun u ↦ q.2.2.elem u || (u == q.2.1)) ++ B)
      encXC encBags := by
    have hhead := cons' (listAppend' hxS (cons' hcv (const []))) (const [])
    have hfl := flatMapWithInput
      (f := fun q Ka ↦ (recSolve (subgraphOn q.1.1.1 Ka)).map fun B ↦
        (q.1.1.1.distinctVertices.filter fun u ↦ q.2.2.elem u || (u == q.2.1)) ++ B)
      hsmall <| mapWithInput
        (f := fun r B ↦
          (r.1.1.1.1.distinctVertices.filter fun u ↦ r.1.2.2.elem u || (u == r.1.2.1)) ++ B)
        (hrec.comp (computableInPolyTime_subgraphOn.comp
          ((hxG.comp (fst _ _)).prod (snd _ _))))
        (listAppend' (hS'.comp ((fst _ _).comp (fst _ _))) (snd _ _))
    exact listAppend' hhead hfl
  have hlk : ComputableInPolyTime
      (fun q : In × (ℕ × List ℕ) ↦
        pwLookup q.1.1.2
          (q.1.1.1.distinctVertices.filter fun u ↦ q.2.2.elem u || (u == q.2.1),
           (componentsOf q.1.1.1 (q.1.2.2.filter fun u ↦ u != q.2.1) |>.filter fun Ka ↦
             !isValidBagsBool q.1.1.1 (approxBagBound p) Ka
               (recSolve (subgraphOn q.1.1.1 Ka))).headD []))
      encXC (encOption encBags) :=
    computableInPolyTime_pwLookup.comp
      (hxT.prod (hS'.prod (listHeadDWithInput hbig (const []))))
  have hcase1 : ComputableInPolyTime
      (fun q : In × (ℕ × List ℕ) ↦
        match pwLookup q.1.1.2
          (q.1.1.1.distinctVertices.filter fun u ↦ q.2.2.elem u || (u == q.2.1),
           (componentsOf q.1.1.1 (q.1.2.2.filter fun u ↦ u != q.2.1) |>.filter fun Ka ↦
             !isValidBagsBool q.1.1.1 (approxBagBound p) Ka
               (recSolve (subgraphOn q.1.1.1 Ka))).headD []) with
        | some E => some (dedupBags
            (q.1.1.1.distinctVertices.filter fun u ↦ q.1.2.1.elem u || q.1.2.2.elem u)
            (([q.1.2.1 ++ [q.2.1]] ++
              (componentsOf q.1.1.1 (q.1.2.2.filter fun u ↦ u != q.2.1) |>.filter fun Ka ↦
                isValidBagsBool q.1.1.1 (approxBagBound p) Ka
                  (recSolve (subgraphOn q.1.1.1 Ka))).flatMap fun Ka ↦
                (recSolve (subgraphOn q.1.1.1 Ka)).map fun B ↦
                  (q.1.1.1.distinctVertices.filter fun u ↦ q.2.2.elem u || (u == q.2.1)) ++ B)
              ++ E))
        | none => none)
      encXC (encOption encBags) := by
    convert (optionIsSome hlk).ite'
      ((optionSome encBags).comp (computableInPolyTime_dedupBags.comp
        (hxdom.prod (listAppend' hpref (optionGetDWithInput hlk (const []))))))
      (const none) using 1
    funext q
    dsimp only [Function.comp_apply]
    cases pwLookup q.1.1.2 _ <;> simp
  let tryFn (x : In) (c : ℕ × List ℕ) : Option (List (List ℕ)) :=
    if !((x.2.1.filter fun w ↦ !c.2.elem w).all fun w ↦
      x.2.2.all fun u ↦ !x.1.1.adjBool w u) then none
    else
      let S' := x.1.1.distinctVertices.filter fun u ↦ c.2.elem u || (u == c.1)
      let subComps := componentsOf x.1.1 (x.2.2.filter fun u ↦ u != c.1)
      let isSmall (Ka : List ℕ) :=
        isValidBagsBool x.1.1 (approxBagBound p) Ka (recSolve (subgraphOn x.1.1 Ka))
      let big := subComps.filter fun Ka ↦ !isSmall Ka
      let prefixBags := [x.2.1 ++ [c.1]] ++ (subComps.filter isSmall).flatMap fun Ka ↦
        (recSolve (subgraphOn x.1.1 Ka)).map fun B ↦ S' ++ B
      if big.isEmpty then
        some (dedupBags (x.1.1.distinctVertices.filter fun u ↦ x.2.1.elem u || x.2.2.elem u)
          prefixBags)
      else if big.length == 1 then
        match pwLookup x.1.2 (S', big.headD []) with
        | some E => some (dedupBags
            (x.1.1.distinctVertices.filter fun u ↦ x.2.1.elem u || x.2.2.elem u)
            (prefixBags ++ E))
        | none => none
      else none
  have htry : ComputableInPolyTime (fun q : In × (ℕ × List ℕ) ↦ tryFn q.1 q.2)
      encXC (encOption encBags) := by
    convert hdrop_bad.ite' (const none)
      (((listIsEmpty' (encList encNat)).comp hbig).ite'
        ((optionSome encBags).comp (computableInPolyTime_dedupBags.comp (hxdom.prod hpref)))
        ((unary_beq ((length_list (encList encNat)).comp hbig) (const 1)).ite'
          hcase1 (const none))) using 1
    funext q; rfl
  have hfound := findWithInput (test := fun x c ↦ (tryFn x c).isSome) hcands (optionIsSome htry)
  convert hbase_cond.ite' hbase_res
    ((optionIsSome hfound).ite'
      (htry.comp (id'.prod (optionGetDWithInput hfound (const (0, [])))))
      (const none)) using 1
  funext x
  let cs := x.2.2.flatMap fun v ↦ (subsetsLe (p + 1) x.2.1).map fun S₀ ↦ (v, S₀)
  change (if isValidBagsBool x.1.1 (approxBagBound p) x.2.2
      (recSolve (subgraphOn x.1.1 x.2.2)) then
      some (dedupBags (x.1.1.distinctVertices.filter fun u ↦ x.2.1.elem u || x.2.2.elem u)
        ((recSolve (subgraphOn x.1.1 x.2.2)).map fun B ↦ x.2.1 ++ B))
    else match cs.find? (fun c ↦ (tryFn x c).isSome) with
      | some c => tryFn x c | none => none) =
    (if isValidBagsBool x.1.1 (approxBagBound p) x.2.2
      (recSolve (subgraphOn x.1.1 x.2.2)) then
      some (dedupBags (x.1.1.distinctVertices.filter fun u ↦ x.2.1.elem u || x.2.2.elem u)
        ((recSolve (subgraphOn x.1.1 x.2.2)).map fun B ↦ x.2.1 ++ B))
    else if (cs.find? (fun c ↦ (tryFn x c).isSome)).isSome then
      tryFn x ((cs.find? (fun c ↦ (tryFn x c).isSome)).getD (0, []))
    else none)
  split_ifs with hb
  · rfl
  · cases h : cs.find? (fun c ↦ (tryFn x c).isSome)
    · exfalso; simp [h] at *
    · rfl
  · cases h : cs.find? (fun c ↦ (tryFn x c).isSome)
    · rfl
    · exfalso; simp [h] at *

/-- **Main complexity theorem of `approxPathDecomp`**: for every fixed `p : ℕ`,
`approxPathDecomp p` is computable in deterministic polynomial time on multi-tape Turing machines
under `encGraph` and `encBags`. -/
theorem computableInPolyTime_approxPathDecomp (p : ℕ) :
    ComputableInPolyTime (approxPathDecomp p) encGraph encBags := by
  induction p with
  | zero =>
    have hV := Graph.computableInPolyTime_distinctVertices
    exact ((listIsEmpty' encNat).comp hV).ite' (const [[]])
      (mapWithInput hV (cons' (snd _ _) (const [])))
  | succ p ih =>
    have hV := Graph.computableInPolyTime_distinctVertices
    have hstates := computableInPolyTime_pwStates p
    have hsol := computableInPolyTime_solvePWState p ih
    have hstep : ComputableInPolyTime
        (fun q : (Graph × List ((List ℕ × List ℕ) × List (List ℕ))) × ℕ ↦
          pwTableStep p (approxPathDecomp p) q.1.1 q.1.2 q.2)
        (encPair (encPair encGraph encPWTable) encUnary) encPWTable := by
      let encQ := encPair (encPair encGraph encPWTable) encUnary
      have hqG : ComputableInPolyTime (fun q ↦ q.1.1) encQ encGraph :=
        (fst encGraph encPWTable).comp (fst _ encUnary)
      have hqT : ComputableInPolyTime (fun q ↦ q.1.2) encQ encPWTable :=
        (snd encGraph encPWTable).comp (fst _ encUnary)
      have hqsz : ComputableInPolyTime (fun q ↦ q.2) encQ encUnary :=
        snd (encPair encGraph encPWTable) encUnary
      have hslice := filterWithInput (test := fun q sk ↦ sk.2.length == q.2) (hstates.comp hqG)
        (unary_beq ((length_list encNat).comp ((snd (encList encNat) (encList encNat)).comp
          (snd _ _))) (hqsz.comp (fst _ _)))
      have hcall : ComputableInPolyTime
          (fun r ↦ solvePWState p (approxPathDecomp p) r.1.1.1 r.1.1.2 r.2.1 r.2.2)
          (encPair encQ encPWState) (encOption encBags) :=
        hsol.comp (((hqG.comp (fst _ _)).prod (hqT.comp (fst _ _))).prod (snd _ _))
      have hadded := mapWithInput
        (f := fun r sk ↦ (sk, (solvePWState p (approxPathDecomp p) r.1.1 r.1.2 sk.1 sk.2).getD []))
        (filterWithInput
          (test := fun r sk ↦ (solvePWState p (approxPathDecomp p) r.1.1 r.1.2 sk.1 sk.2).isSome)
          hslice (optionIsSome hcall))
        ((snd _ _).prod (optionGetDWithInput hcall (const [])))
      exact listAppend' hqT hadded
    -- Bound the encoded size of every intermediate table `T` during `buildPWTable`!
    have htable : ComputableInPolyTime (buildPWTable p (approxPathDecomp p))
        encGraph encPWTable := by
      have hlist := range.comp (unary_add' ((length_list encNat).comp hV) (const 1))
      -- Bound each single added entry `((S, K), bags)` by `(V.length + 4) * (2 * |enc V| + 4)`,
      -- and each step adds at most `(pwStates p G).length` entries!
      let entryBound (G : Graph) : ℕ :=
        (G.distinctVertices.length + 4) * (4 * (encList encNat G.distinctVertices).length + 8)
      let totalBound (G : Graph) : ℕ :=
        (G.distinctVertices.length + 2) * ((pwStates p G).length + 1) * (2 * entryBound G + 4)
      have hB_poly : PolyBounded (fun G ↦ (encGraph G).length) totalBound := by
        have h1 := ((length_list encNat).comp hV).polyBounded
        have h2 := hV.polyBounded_length
        have h3 := ((length_list encPWState).comp hstates).polyBounded
        dsimp [totalBound, entryBound]
        exact (((h1.add (.const 2)).mul (h3.add (.const 1))).mul
          (((PolyBounded.const 2).mul ((h1.add (.const 4)).mul
            (((PolyBounded.const 4).mul h2).add (.const 8)))).add (.const 4)))
      refine foldlWith id' hlist (const []) hstep hB_poly fun G i hi ↦ ?_
      have hlen_entry {e : (List ℕ × List ℕ) × List (List ℕ)}
          (hsk : e.1 ∈ pwStates p G)
          (hsub : ∀ A ∈ e.2, A <+ G.distinctVertices)
          (hbl : e.2.length ≤ G.distinctVertices.length + 1) :
          (encPair encPWState encBags e).length ≤ entryBound G := by
        obtain ⟨_, hSm, hKm⟩ := List.mem_flatMap.mp hsk
        obtain ⟨_, hKm', hpair⟩ := List.mem_map.mp hKm
        have hS_sub : e.1.1 <+ G.distinctVertices := by
          have := (mem_subsetsLe_iff (p + 2) _ _).mp hSm
          simpa [← (Prod.mk.inj hpair).1] using this.1
        have hK_sub : e.1.2 <+ G.distinctVertices := by
          have hc := componentsOf_spec G (G.nodup_distinctVertices.filter fun u ↦ !e.1.1.elem u)
          have hKm'' : e.1.2 ∈
              componentsOf G (G.distinctVertices.filter fun u ↦ !e.1.1.elem u) := by
            simpa [← (Prod.mk.inj hpair).1, ← (Prod.mk.inj hpair).2] using hKm'
          exact (hc.1 _ hKm'').2.1.trans List.filter_sublist
        have hS_enc := length_encList_sublist encNat hS_sub
        have hK_enc := length_encList_sublist encNat hK_sub
        have hb_le :=
          (length_encBags_le e.2 (encList encNat G.distinctVertices).length
            fun A hA ↦ length_encList_sublist encNat (hsub A hA)).trans
            (Nat.mul_le_mul_right _ hbl)
        simp only [length_encPair]
        dsimp [entryBound]
        nlinarith
      have hfold_inv : ∀ (l : List ℕ),
          let Tl := l.foldl (pwTableStep p (approxPathDecomp p) G) []
          PWTableSound p G Tl ∧
          Tl.length ≤ l.length * (pwStates p G).length := by
        intro l; induction l using List.reverseRecOn with
        | nil => exact ⟨by intro _ h; simp at h, by simp⟩
        | append_singleton ls sz ihl =>
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨pwTableStep_sound p _ G ihl.1 sz, ?_⟩
          change (List.foldl _ [] ls ++ List.map _ _).length ≤ _
          simp only [List.length_append, List.length_map, List.length_singleton]
          let sl := (pwStates p G).filter fun sk ↦ sk.2.length == sz
          let fl := sl.filter fun sk ↦
            (solvePWState p (approxPathDecomp p) G (ls.foldl (pwTableStep p (approxPathDecomp p) G)
              []) sk.1 sk.2).isSome
          have hadd_le : fl.length ≤ (pwStates p G).length :=
            (List.length_filter_le _ sl).trans (List.length_filter_le _ (pwStates p G))
          nlinarith [ihl.2]
      set Ti := ((List.range (G.distinctVertices.length + 1)).take i).foldl
        (pwTableStep p (approxPathDecomp p) G) []
      obtain ⟨hTi_snd, hTi_len⟩ :=
        hfold_inv ((List.range (G.distinctVertices.length + 1)).take i)
      have htake_len : ((List.range (G.distinctVertices.length + 1)).take i).length ≤
          G.distinctVertices.length + 1 := by simp
      have hTi_enc := length_encPWTable_le Ti (entryBound G) fun e he ↦ by
        have hs := hTi_snd e he
        exact hlen_entry hs.1 (fun A hA ↦ (hs.2.2.1 A hA).trans List.filter_sublist)
          (hs.2.2.2.2.trans (Nat.add_le_add_right (List.length_filter_le _ _) 1))
      have hTi_cnt : Ti.length ≤ (G.distinctVertices.length + 1) * (pwStates p G).length :=
        hTi_len.trans (Nat.mul_le_mul_right _ htake_len)
      dsimp [totalBound]
      calc (encPWTable Ti).length
          ≤ Ti.length * (2 * entryBound G + 2) := hTi_enc
        _ ≤ ((G.distinctVertices.length + 1) * (pwStates p G).length) * (2 * entryBound G + 4) :=
            Nat.mul_le_mul hTi_cnt (by omega)
        _ ≤ ((G.distinctVertices.length + 2) * ((pwStates p G).length + 1)) *
              (2 * entryBound G + 4) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have htop := computableInPolyTime_componentsOf.comp (id'.prod hV)
    have hraw := flatMapWithInput
      (f := fun G K ↦ (pwLookup (buildPWTable p (approxPathDecomp p) G) ([], K)).getD [K])
      htop <| optionGetDWithInput
      (computableInPolyTime_pwLookup.comp
        ((htable.comp (fst _ _)).prod ((const []).prod (snd _ _))))
      (cons' (snd _ _) (const []))
    convert ((listIsEmpty' encNat).comp hV).ite' (const [[]])
      (((listIsEmpty' (encList encNat)).comp hraw).ite' (const [[]]) hraw) using 1
    funext x; rfl

end PolyTime

end Papers.arxiv_2210_09899
