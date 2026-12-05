module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs
public import Papers.arxiv_2208_06689.Separation
import Papers.arxiv_2208_06689.GreedyAlg
import Papers.arxiv_2208_06689.GreedyConstructionState
import Papers.arxiv_2208_06689.GreedyConstructionInv

/-!
# Non-Greedy LCLs, Computable vs. Continuous Classification (`thm:ciffgreedy`, `th:maincomp`)

This module proves the forest-construction Proposition for non-greedy LCLs: whenever `P` is not
greedy, there is a computable acyclic `Δ`-regular graph `T` admitting no computable `P`-coloring.
Combining this with `GreedyAlg` and `Separation` yields the complete characterization
`InCOMPUTABLE P ↔ IsGreedy hΔ P` (`thm:ciffgreedy`) and the main computable theorem
`main_theorem_computable` (`th:maincomp`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06689

open Set

/-! ### Monotonicity, Growth, and Frozen Slice -/

private abbrev GCStateExt (st st' : GCState) (tail : Prop) : Prop :=
  (∀ v (hv : v < st.vEdges.length) (hv' : v < st'.vEdges.length),
    st'.vEdges[v]'hv' = st.vEdges[v]'hv) ∧
  (∀ e (he : e < st.eFirst.length) (he' : e < st'.eFirst.length),
    st'.eFirst[e]'he' = st.eFirst[e]'he) ∧
  (∀ p ∈ st.eSecond, p ∈ st'.eSecond) ∧ tail

private lemma gcAddJoinedVertices_mono (Δ : ℕ) (st : GCState) (gss : List (List ℕ)) :
    let st' := gcAddJoinedVertices Δ st gss
    st'.vEdges.length = st.vEdges.length + gss.length ∧
    st.eFirst.length ≤ st'.eFirst.length ∧
    st'.slices = st.slices ∧
    GCStateExt st st' (∀ p ∈ st'.eSecond, p ∉ st.eSecond → st.vEdges.length ≤ p.2) := by
  induction gss generalizing st with
  | nil =>
    rw [gcAddJoinedVertices_nil]
    exact ⟨by simp, le_rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ h ↦ h,
      fun _ h1 h2 ↦ False.elim (h2 h1)⟩
  | cons gs gss ih =>
    dsimp only
    rw [gcAddJoinedVertices_cons]
    have h1 := gcAddJoinedVertex_def Δ st gs
    obtain ⟨hv, he, hsl, hve, hee, hsub, hnew⟩ := ih (gcAddJoinedVertex Δ st gs)
    have hv1 : (gcAddJoinedVertex Δ st gs).vEdges.length = st.vEdges.length + 1 := by simp [h1]
    have he1 : st.eFirst.length ≤ (gcAddJoinedVertex Δ st gs).eFirst.length := by simp [h1]
    refine ⟨by simp [hv, hv1]; omega, le_trans he1 he, by rw [hsl, h1],
      fun v hvl hvl' ↦ by rw [hve v (by omega) hvl']; simp [h1, List.getElem_append_left hvl],
      fun e hel hel' ↦ by rw [hee e (by omega) hel']; simp [h1, List.getElem_append_left hel],
      fun p hp ↦ hsub p (by simp [h1, hp]), fun p hp hnot ↦ ?_⟩
    by_cases hp1 : p ∈ (gcAddJoinedVertex Δ st gs).eSecond
    · simp only [h1, List.mem_append, List.mem_map] at hp1
      rcases hp1 with ⟨_, _, rfl⟩ | h'
      · exact le_rfl
      · exact False.elim (hnot h')
    · have := hnew p hp hp1; omega

private lemma gcAddJoinedVertices_eFirst_nil (Δ : ℕ) (st : GCState) (gss : List (List ℕ))
    (hnil : ∀ gs ∈ gss, gs = []) :
    (gcAddJoinedVertices Δ st gss).eFirst.length = st.eFirst.length + gss.length * Δ := by
  induction gss generalizing st with
  | nil => rw [gcAddJoinedVertices_nil]; simp
  | cons gs gss ih =>
    rw [gcAddJoinedVertices_cons, ih _ (fun g hg ↦ hnil g (by simp [hg]))]
    have h0 : gs = [] := hnil gs (by simp)
    have hel : (gcAddJoinedVertex Δ st gs).eFirst.length = st.eFirst.length + Δ := by
      rw [gcAddJoinedVertex_def]; simp [h0]
    simp only [hel, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private lemma gcStep_mono (Δ q : ℕ) (badTab : ℕ → List ℕ) (n : ℕ) :
    let st := gcRun Δ q badTab n
    let st' := gcRun Δ q badTab (n + 1)
    st.vEdges.length ≤ st'.vEdges.length ∧
    st.eFirst.length ≤ st'.eFirst.length ∧
    GCStateExt st st'
      ((∀ p ∈ st'.eSecond, p ∉ st.eSecond → st.vEdges.length ≤ p.2) ∧
       (∀ t' ≠ (Nat.unpair n).1, gcLookupSlice st' t' = gcLookupSlice st t')) := by
  dsimp only
  rw [gcRun_succ, gcStep_def]
  set st := gcRun Δ q badTab n
  dsimp only
  by_cases hs0 : (Nat.unpair n).2 = 0
  · simp only [hs0, beq_self_eq_true, ↓reduceIte]
    obtain ⟨hv, he, hsl, hve, hee, hsub, hnew⟩ := gcAddJoinedVertices_mono Δ st _
    exact ⟨by omega, he, hve, hee, hsub, hnew, fun t' ht' ↦ by
      rw [gcLookupSlice_cons, beq_false_of_ne ht'.symm]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [gcLookupSlice_def, gcLookupSlice_def, hsl]⟩
  · simp only [beq_false_of_ne hs0, Bool.false_eq_true, ↓reduceIte]
    cases gcLookupSlice st (Nat.unpair n).1 with
    | none =>
      exact ⟨le_rfl, le_rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ h ↦ h,
        fun _ h1 h2 ↦ False.elim (h2 h1), fun _ _ ↦ rfl⟩
    | some sl =>
      dsimp only
      by_cases htrig : gcInterestingTrigger q st (Nat.unpair n).1 ((Nat.unpair n).2 - 1) sl = true
      · simp only [htrig, ↓reduceIte, gcInterestingUpdate_def]
        obtain ⟨hv, he, hsl, hve, hee, hsub, hnew⟩ := gcAddJoinedVertices_mono Δ st _
        exact ⟨by omega, he, hve, hee, hsub, hnew, fun t' ht' ↦ by
          rw [gcLookupSlice_cons, beq_false_of_ne ht'.symm]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [gcLookupSlice_def, gcLookupSlice_def, hsl]⟩
      · have htf : gcInterestingTrigger q st (Nat.unpair n).1 ((Nat.unpair n).2 - 1) sl = false :=
          Bool.eq_false_iff.mpr htrig
        simp only [htf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, le_rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ h ↦ h,
          fun _ h1 h2 ↦ False.elim (h2 h1), fun _ _ ↦ trivial⟩

private lemma gcRun_mono (Δ q : ℕ) (badTab : ℕ → List ℕ) {n m : ℕ} (hnm : n ≤ m) :
    let st := gcRun Δ q badTab n
    let st' := gcRun Δ q badTab m
    st.vEdges.length ≤ st'.vEdges.length ∧
    st.eFirst.length ≤ st'.eFirst.length ∧
    GCStateExt st st'
      (∀ v < st.vEdges.length, gcOwner Δ q badTab m v = gcOwner Δ q badTab n v) := by
  induction hnm with
  | refl =>
    exact ⟨le_rfl, le_rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ h ↦ h, fun _ _ ↦ rfl⟩
  | @step k hnk ih =>
    obtain ⟨hv1, he1, hve1, hee1, hsub1, hown1⟩ := ih
    obtain ⟨hv2, he2, hve2, hee2, hsub2, _, _⟩ := gcStep_mono Δ q badTab k
    exact ⟨le_trans hv1 hv2, le_trans he1 he2,
      fun v hv hv' ↦ (hve2 v (lt_of_lt_of_le hv hv1) hv').trans (hve1 v hv _),
      fun e he he' ↦ (hee2 e (lt_of_lt_of_le he he1) he').trans (hee1 e he _),
      fun p hp ↦ hsub2 p (hsub1 p hp),
      fun v hv ↦ by
        rw [gcOwner_succ, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (lt_of_lt_of_le hv hv1)))]
        exact hown1 v hv⟩

private lemma nat_pair_zero_succ (k : ℕ) : Nat.pair k 0 + 1 ≤ Nat.pair (k + 1) 0 := by
  simp only [Nat.pair, Nat.not_lt_zero, ↓reduceIte]; nlinarith

private lemma gcRun_grow {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q) (badTab : ℕ → List ℕ) (k : ℕ) :
    k < (gcRun Δ q badTab (Nat.pair k 0 + 1)).vEdges.length ∧
    k < (gcRun Δ q badTab (Nat.pair k 0 + 1)).eFirst.length := by
  have hstep_init : ∀ m : ℕ,
      (gcRun Δ q badTab (Nat.pair m 0)).vEdges.length + 1 ≤
        (gcRun Δ q badTab (Nat.pair m 0 + 1)).vEdges.length ∧
      (gcRun Δ q badTab (Nat.pair m 0)).eFirst.length + 1 ≤
        (gcRun Δ q badTab (Nat.pair m 0 + 1)).eFirst.length := fun m ↦ by
    rw [gcRun_succ, gcStep_def]
    simp only [Nat.unpair_pair, beq_self_eq_true, ↓reduceIte]
    have hN0 : 1 ≤ ((Δ + 1) * q) ^ q := Nat.one_le_pow _ _ (by positivity)
    have hv := (gcAddJoinedVertices_mono Δ (gcRun Δ q badTab (Nat.pair m 0))
      ((List.range (((Δ + 1) * q) ^ q)).map fun _ ↦ [])).1
    have he := gcAddJoinedVertices_eFirst_nil Δ (gcRun Δ q badTab (Nat.pair m 0))
      ((List.range (((Δ + 1) * q) ^ q)).map fun _ ↦ [])
      (fun g hg ↦ by rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl)
    simp only [List.length_map, List.length_range] at hv he
    have hmul : 1 ≤ ((Δ + 1) * q) ^ q * Δ :=
      le_trans (by omega : 1 ≤ 1 * 2) (Nat.mul_le_mul hN0 hΔ)
    exact ⟨by omega, by omega⟩
  induction k with
  | zero => have := hstep_init 0; omega
  | succ k ih =>
    have hm := gcRun_mono Δ q badTab (nat_pair_zero_succ k)
    have hs := hstep_init (k + 1)
    omega

private lemma gcRun_lt_at_succ_pair {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q) (badTab : ℕ → List ℕ)
    (k : ℕ) :
    k < (gcRun Δ q badTab (Nat.pair (k + 1) 0)).vEdges.length ∧
    k < (gcRun Δ q badTab (Nat.pair (k + 1) 0)).eFirst.length := by
  have hm := gcRun_mono Δ q badTab (nat_pair_zero_succ k)
  have hg := gcRun_grow hΔ hq badTab k
  exact ⟨lt_of_lt_of_le hg.1 hm.1, lt_of_lt_of_le hg.2 hm.2.1⟩

private lemma gcRun_frozen_slice {Δ q : ℕ} (hq : 1 ≤ q) {badTab : ℕ → List ℕ}
    (hbad : BadTabValid Δ q badTab) (t : ℕ) :
    ∃ n₀ ≥ Nat.pair t 0 + 1, ∃ sl₀ : GCSliceData,
      gcLookupSlice (gcRun Δ q badTab n₀) t = some sl₀ ∧
      (∀ k ≥ n₀, gcLookupSlice (gcRun Δ q badTab k) t = some sl₀) ∧
      (∀ k ≥ n₀, (Nat.unpair k).1 = t →
        gcInterestingTrigger q (gcRun Δ q badTab k) t ((Nat.unpair k).2 - 1) sl₀ = false) ∧
      (∀ k ≥ n₀, ∀ e (he : e < (gcRun Δ q badTab n₀).eFirst.length),
        gcOwner Δ q badTab n₀ ((gcRun Δ q badTab n₀).eFirst[e]'he) = t →
        gcIsVirtual (gcRun Δ q badTab n₀) e = true →
        gcIsVirtual (gcRun Δ q badTab k) e = true) := by
  let rank : ℕ → ℕ := fun n ↦
    match gcLookupSlice (gcRun Δ q badTab n) t with | none => 0 | some sl => sl.sPrime.length + 1
  have hinit : ∃ sl1, gcLookupSlice (gcRun Δ q badTab (Nat.pair t 0 + 1)) t = some sl1 := by
    rw [gcRun_succ, gcStep_def]
    simp only [Nat.unpair_pair, beq_self_eq_true, ↓reduceIte]
    rw [gcLookupSlice_cons]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  have hrank_le : ∀ n, rank n ≤ q + 1 := fun n ↦ by
    dsimp only [rank]
    cases h : gcLookupSlice (gcRun Δ q badTab n) t with
    | none => simp only; omega
    | some sl => have := ((gcRun_inv hq hbad n).slice_inv t sl h).sPrime_len; simp only; omega
  have hrank_step : ∀ n ≥ Nat.pair t 0 + 1, rank n ≤ rank (n + 1) ∧
      (rank (n + 1) = rank n → gcLookupSlice (gcRun Δ q badTab (n + 1)) t =
        gcLookupSlice (gcRun Δ q badTab n) t) ∧
      (rank (n + 1) = rank n → (Nat.unpair n).1 = t →
        gcRun Δ q badTab (n + 1) = gcRun Δ q badTab n ∧
        ∀ sl, gcLookupSlice (gcRun Δ q badTab n) t = some sl →
          gcInterestingTrigger q (gcRun Δ q badTab n) t ((Nat.unpair n).2 - 1) sl = false) := by
    intro n hn
    by_cases ht : (Nat.unpair n).1 = t
    · have hs0 : (Nat.unpair n).2 ≠ 0 := fun h0 ↦ by
        have : Nat.pair t 0 = n := by rw [← ht, ← h0, Nat.pair_unpair]
        omega
      have hst : gcRun Δ q badTab (n + 1) =
          match gcLookupSlice (gcRun Δ q badTab n) t with
          | none => gcRun Δ q badTab n
          | some sl =>
            if gcInterestingTrigger q (gcRun Δ q badTab n) t ((Nat.unpair n).2 - 1) sl then
              gcInterestingUpdate Δ q badTab (gcRun Δ q badTab n) t ((Nat.unpair n).2 - 1) sl
            else gcRun Δ q badTab n := by
        rw [gcRun_succ, gcStep_def]
        simp only [ht, beq_false_of_ne hs0, Bool.false_eq_true, ↓reduceIte]; rfl
      cases hlook : gcLookupSlice (gcRun Δ q badTab n) t with
      | none =>
        have heq : gcRun Δ q badTab (n + 1) = gcRun Δ q badTab n := by rw [hst, hlook]
        exact ⟨by simp [rank, heq], fun _ ↦ (congrArg (gcLookupSlice · t) heq).trans hlook,
          fun _ _ ↦ ⟨heq, fun _ h ↦ by cases h⟩⟩
      | some sl =>
        by_cases htrig :
            gcInterestingTrigger q (gcRun Δ q badTab n) t ((Nat.unpair n).2 - 1) sl = true
        · have heq : gcRun Δ q badTab (n + 1) =
              gcInterestingUpdate Δ q badTab (gcRun Δ q badTab n) t ((Nat.unpair n).2 - 1) sl := by
            rw [hst, hlook]; simp [htrig]
          have hlook' : ∃ sl', gcLookupSlice (gcRun Δ q badTab (n + 1)) t = some sl' ∧
              sl'.sPrime = gcBestColor q ((gcRun Δ q badTab n, t, (Nat.unpair n).2 - 1), sl) ::
                sl.sPrime := by
            rw [heq, gcInterestingUpdate_def, gcLookupSlice_cons]; simp
          obtain ⟨sl', hlook', hsP'⟩ := hlook'
          have hr : rank (n + 1) = rank n + 1 := by simp [rank, hlook, hlook', hsP']
          exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega⟩
        · have heq : gcRun Δ q badTab (n + 1) = gcRun Δ q badTab n := by
            rw [hst, hlook]; simp [htrig]
          exact ⟨by simp [rank, heq], fun _ ↦ (congrArg (gcLookupSlice · t) heq).trans hlook,
            fun _ _ ↦ ⟨heq, fun sl' h ↦ by cases h; exact Bool.eq_false_iff.mpr htrig⟩⟩
    · have hlook' := (gcStep_mono Δ q badTab n).2.2.2.2.2.2 t (Ne.symm ht)
      exact ⟨by simp [rank, hlook'], fun _ ↦ hlook', fun _ h ↦ False.elim (ht h)⟩
  have hrank_mono : ∀ {a b}, Nat.pair t 0 + 1 ≤ a → a ≤ b → rank a ≤ rank b := by
    intro a b ha hab
    induction hab with
    | refl => exact le_rfl
    | @step k hak ih => exact le_trans ih (hrank_step k (le_trans ha hak)).1
  have hmax : ∀ d n, Nat.pair t 0 + 1 ≤ n → q + 1 - rank n ≤ d →
      ∃ n₀ ≥ n, ∀ k ≥ n₀, rank k = rank n₀ := by
    intro d
    induction d with
    | zero =>
      intro n hn hd
      refine ⟨n, le_rfl, fun k hk ↦ ?_⟩
      have h1 := hrank_mono hn hk
      have h2 := hrank_le k; have h3 := hrank_le n; omega
    | succ d ih =>
      intro n hn hd
      by_cases hall : ∀ k ≥ n, rank k = rank n
      · exact ⟨n, le_rfl, hall⟩
      · push Not at hall
        rcases hall with ⟨k, hk, hne⟩
        have hlt : rank n < rank k := lt_of_le_of_ne (hrank_mono hn hk) (Ne.symm hne)
        have hle_k := hrank_le k
        obtain ⟨n₀, hn₀, hconst⟩ := ih k (le_trans hn hk) (by omega)
        exact ⟨n₀, le_trans hk hn₀, hconst⟩
  obtain ⟨n₀, hn₀, hconst⟩ := hmax (q + 1) (Nat.pair t 0 + 1) le_rfl (by omega)
  have hlook_const : ∀ k ≥ n₀,
      gcLookupSlice (gcRun Δ q badTab k) t = gcLookupSlice (gcRun Δ q badTab n₀) t := by
    intro k hk
    induction hk with
    | refl => rfl
    | @step m hm ih =>
      have hm' : n₀ ≤ m := hm
      have hr : rank (m + 1) = rank m := by
        rw [hconst (m + 1) (by omega), hconst m hm']
      rw [(hrank_step m (le_trans hn₀ hm')).2.1 hr, ih]
  obtain ⟨sl1, hsl1⟩ := hinit
  have hpos : 1 ≤ rank n₀ := by
    have h1 := hrank_mono le_rfl hn₀
    have : rank (Nat.pair t 0 + 1) = sl1.sPrime.length + 1 := by simp [rank, hsl1]
    omega
  cases hsl0 : gcLookupSlice (gcRun Δ q badTab n₀) t with
  | none => simp [rank, hsl0] at hpos
  | some sl₀ =>
    refine ⟨n₀, hn₀, sl₀, hsl0, fun k hk ↦ by rw [hlook_const k hk, hsl0], fun k hk ht ↦ ?_,
      fun k hk e he hown hvirt ↦ ?_⟩
    · have hr : rank (k + 1) = rank k := by rw [hconst (k + 1) (by omega), hconst k hk]
      exact ((hrank_step k (le_trans hn₀ hk)).2.2 hr ht).2 sl₀ (by rw [hlook_const k hk, hsl0])
    · induction hk with
      | refl => exact hvirt
      | @step m hm ih =>
        have hm' : n₀ ≤ m := hm
        by_cases ht : (Nat.unpair m).1 = t
        · have hr : rank (m + 1) = rank m := by rw [hconst (m + 1) (by omega), hconst m hm']
          rw [((hrank_step m (le_trans hn₀ hm')).2.2 hr ht).1]; exact ih
        · rw [gcIsVirtual_eq_true_iff]
          intro w hw
          by_cases hw_old : (e, w) ∈ (gcRun Δ q badTab m).eSecond
          · exact (gcIsVirtual_eq_true_iff _ e).mp ih w hw_old
          · have hw_ge := (gcStep_mono Δ q badTab m).2.2.2.2.2.1 (e, w) hw hw_old
            have hinv' := (gcRun_inv hq hbad (m + 1)).core
            have hmo := gcRun_mono Δ q badTab (show n₀ ≤ m + 1 by omega)
            have he' : e < (gcRun Δ q badTab (m + 1)).eFirst.length := lt_of_lt_of_le he hmo.2.1
            have hfe : (gcRun Δ q badTab (m + 1)).eFirst[e]'he' =
                (gcRun Δ q badTab n₀).eFirst[e]'he := hmo.2.2.2.1 e he he'
            have hown_e : gcOwner Δ q badTab (m + 1)
                ((gcRun Δ q badTab (m + 1)).eFirst[e]'he') = t := by
              rw [hfe, hmo.2.2.2.2.2 _ ((gcRun_inv hq hbad n₀).core.eFirst_lt e he), hown]
            have hown_w : gcOwner Δ q badTab (m + 1) w = (Nat.unpair m).1 := by
              rw [gcOwner_succ, ite_eq_right_iff.mpr (fun h ↦ by omega)]
            have hsame := hinv'.eSecond_same_owner (e, w) hw
            exact ht (hown_w.symm.trans (hsame.symm.trans hown_e))

/-! ### Computable Limit Forest `T` and Acyclicity -/

private lemma nodup_map_fst_eq {L : List (ℕ × ℕ)} (hnd : (L.map Prod.fst).Nodup)
    {e v₁ v₂ : ℕ} (h1 : (e, v₁) ∈ L) (h2 : (e, v₂) ∈ L) : v₁ = v₂ := by
  induction L with
  | nil => simp at h1
  | cons p L ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h1eq | h1' <;> rcases List.mem_cons.mp h2 with h2eq | h2'
    · exact congrArg Prod.snd (h1eq.trans h2eq.symm)
    · cases h1eq; exact False.elim (hnd.1 (List.mem_map.mpr ⟨(e, v₂), h2', rfl⟩))
    · cases h2eq; exact False.elim (hnd.1 (List.mem_map.mpr ⟨(e, v₁), h1', rfl⟩))
    · exact ih hnd.2 h1' h2'

private lemma gcLimit_inc_iff_stage {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q) (badTab : ℕ → List ℕ)
    {v n e : ℕ} (hv : v < (gcRun Δ q badTab n).vEdges.length) :
    e ∈ ((gcRun Δ q badTab (Nat.pair (v + 1) 0)).vEdges[v]?).getD [] ↔
      e ∈ (gcRun Δ q badTab n).vEdges[v]'hv := by
  have hv0 := (gcRun_lt_at_succ_pair hΔ hq badTab v).1
  simp only [hv0, getElem?_pos, Option.getD_some]
  rcases le_total n (Nat.pair (v + 1) 0) with hle | hle
  · rw [(gcRun_mono Δ q badTab hle).2.2.1 v hv hv0]
  · rw [(gcRun_mono Δ q badTab hle).2.2.1 v hv0 hv]

private lemma gcLimit_endpoints_eq {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q) {badTab : ℕ → List ℕ}
    (hbad : BadTabValid Δ q badTab) (e : {e : ℕ // e ∈ Set.univ}) :
    let N := Nat.pair (e.1 + 1) 0
    let v₁ := (gcRun Δ q badTab N).eFirst[e.1]'(gcRun_lt_at_succ_pair hΔ hq badTab e.1).2
    let S : Set {x : ℕ // x ∈ Set.univ} :=
      {v | e.1 ∈ ((gcRun Δ q badTab (Nat.pair (v.1 + 1) 0)).vEdges[v.1]?).getD []}
    S = {⟨v₁, trivial⟩} ∨ ∃ v₂ ≠ v₁, S = {⟨v₁, trivial⟩, ⟨v₂, trivial⟩} := by
  intro N v₁ S
  have he0 := (gcRun_lt_at_succ_pair hΔ hq badTab e.1).2
  have hv1_inc : e.1 ∈ ((gcRun Δ q badTab (Nat.pair (v₁ + 1) 0)).vEdges[v₁]?).getD [] := by
    have hv1_lt := (gcRun_inv hq hbad N).core.eFirst_lt e.1 he0
    exact (gcLimit_inc_iff_stage hΔ hq badTab hv1_lt).mpr
      ((gcRun_inv hq hbad N).core.eFirst_inc e.1 he0)
  by_cases h2 : ∃ v₂, v₂ ≠ v₁ ∧
      e.1 ∈ ((gcRun Δ q badTab (Nat.pair (v₂ + 1) 0)).vEdges[v₂]?).getD []
  · rcases h2 with ⟨v₂, hne, hv₂⟩
    refine Or.inr ⟨v₂, hne, ?_⟩
    ext ⟨v, _⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · intro hv
      let M := max N (max (Nat.pair (v + 1) 0) (Nat.pair (v₂ + 1) 0))
      have hM_N : N ≤ M := le_max_left _ _
      have hM_v : Nat.pair (v + 1) 0 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hM_2 : Nat.pair (v₂ + 1) 0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      have hinvM := (gcRun_inv hq hbad M).core
      have heM := lt_of_lt_of_le he0 (gcRun_mono Δ q badTab hM_N).2.1
      have hvM := lt_of_lt_of_le (gcRun_lt_at_succ_pair hΔ hq badTab v).1
        (gcRun_mono Δ q badTab hM_v).1
      have hv2M := lt_of_lt_of_le (gcRun_lt_at_succ_pair hΔ hq badTab v₂).1
        (gcRun_mono Δ q badTab hM_2).1
      have hfeM : (gcRun Δ q badTab M).eFirst[e.1]'heM = v₁ :=
        (gcRun_mono Δ q badTab hM_N).2.2.2.1 e.1 he0 heM
      rcases (hinvM.inc_iff v hvM e.1 heM).mp
          ((gcLimit_inc_iff_stage hΔ hq badTab hvM).mp hv) with h1 | hsec1
      · exact Or.inl (h1.symm.trans hfeM)
      · rcases (hinvM.inc_iff v₂ hv2M e.1 heM).mp
            ((gcLimit_inc_iff_stage hΔ hq badTab hv2M).mp hv₂) with h1' | hsec2
        · exact False.elim (hne (h1'.symm.trans hfeM))
        · exact Or.inr (nodup_map_fst_eq hinvM.eSecond_fst_nodup hsec1 hsec2)
    · rintro (rfl | rfl)
      · exact hv1_inc
      · exact hv₂
  · left
    ext ⟨v, _⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff]
    exact ⟨fun hv ↦ by by_contra hne; exact h2 ⟨v, hne, hv⟩, fun hv ↦ hv ▸ hv1_inc⟩

private def gcLimitGraph {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q) (badTab : ℕ → List ℕ)
    (hbad : BadTabValid Δ q badTab) (hprim : Primrec badTab) : ComputableRegGraph Δ where
  V := Set.univ
  E := Set.univ
  graph :=
    { halfEdges :=
        {p | p.2.1 ∈ ((gcRun Δ q badTab (Nat.pair (p.1.1 + 1) 0)).vEdges[p.1.1]?).getD []}
      incidentEdges_finite := fun v ↦ by
        have hv0 := (gcRun_lt_at_succ_pair hΔ hq badTab v.1).1
        refine ((gcRun Δ q badTab (Nat.pair (v.1 + 1) 0)).vEdges[v.1]'hv0).toFinset.finite_toSet
          |>.preimage Subtype.val_injective.injOn |>.subset fun e he ↦ ?_
        simpa only [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset, hv0, getElem?_pos,
          Option.getD_some, Set.mem_ofPred_eq] using he
      incidentEdges_ncard := fun v ↦ by
        have hv0 := (gcRun_lt_at_succ_pair hΔ hq badTab v.1).1
        have hinv := (gcRun_inv hq hbad (Nat.pair (v.1 + 1) 0)).core
        let L := (gcRun Δ q badTab (Nat.pair (v.1 + 1) 0)).vEdges[v.1]'hv0
        have himg : Subtype.val ''
            {e : {e : ℕ // e ∈ Set.univ} |
              e.1 ∈ ((gcRun Δ q badTab (Nat.pair (v.1 + 1) 0)).vEdges[v.1]?).getD []} =
            (L.toFinset : Set ℕ) := by
          ext e; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_univ,
            exists_true_left, exists_eq_right, Finset.mem_coe, List.mem_toFinset, hv0, getElem?_pos,
            Option.getD_some, L]
        simp only [mem_ofPred_eq]
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup (hinv.vEdges_nodup v.1 hv0), hinv.vEdges_len v.1 hv0]
      endpoints_finite := fun e ↦ by
        rcases gcLimit_endpoints_eq hΔ hq hbad e with h | ⟨_, _, h⟩ <;>
          exact Set.toFinite _ |> fun hf ↦ by simp only [mem_ofPred_eq]; exact h.symm ▸ hf
      endpoints_ncard := fun e ↦ by
        simp only [mem_ofPred_eq]
        rcases gcLimit_endpoints_eq hΔ hq hbad e with h | ⟨_, hne, h⟩
        · left; rw [h, Set.ncard_singleton]
        · right; rw [h, Set.ncard_pair (fun heq ↦ hne (congrArg Subtype.val heq).symm)]
      unique_edge := fun x y hxy e₁ he₁ e₂ he₂ ↦ by
        apply Subtype.ext
        let M := max (Nat.pair (x.1 + 1) 0) (Nat.pair (y.1 + 1) 0)
        have hinvM := (gcRun_inv hq hbad M).core
        have hMx : Nat.pair (x.1 + 1) 0 ≤ M := le_max_left _ _
        have hMy : Nat.pair (y.1 + 1) 0 ≤ M := le_max_right _ _
        have hxM := lt_of_lt_of_le (gcRun_lt_at_succ_pair hΔ hq badTab x.1).1
          (gcRun_mono Δ q badTab hMx).1
        have hyM := lt_of_lt_of_le (gcRun_lt_at_succ_pair hΔ hq badTab y.1).1
          (gcRun_mono Δ q badTab hMy).1
        have h1x := (gcLimit_inc_iff_stage hΔ hq badTab hxM).mp he₁.1
        have h1y := (gcLimit_inc_iff_stage hΔ hq badTab hyM).mp he₁.2
        have h2x := (gcLimit_inc_iff_stage hΔ hq badTab hxM).mp he₂.1
        have h2y := (gcLimit_inc_iff_stage hΔ hq badTab hyM).mp he₂.2
        have he1M := hinvM.vEdges_lt x.1 hxM e₁.1 h1x
        have he2M := hinvM.vEdges_lt x.1 hxM e₂.1 h2x
        have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        rcases (hinvM.inc_iff x.1 hxM e₁.1 he1M).mp h1x with h1f | h1s <;>
          rcases (hinvM.inc_iff y.1 hyM e₁.1 he1M).mp h1y with h1f' | h1s' <;>
          rcases (hinvM.inc_iff x.1 hxM e₂.1 he2M).mp h2x with h2f | h2s <;>
          rcases (hinvM.inc_iff y.1 hyM e₂.1 he2M).mp h2y with h2f' | h2s'
        all_goals try exact False.elim (hne (h1f.symm.trans h1f'))
        all_goals try exact False.elim (hne (h2f.symm.trans h2f'))
        all_goals try exact False.elim (hne (nodup_map_fst_eq hinvM.eSecond_fst_nodup h1s h1s'))
        all_goals try exact False.elim (hne (nodup_map_fst_eq hinvM.eSecond_fst_nodup h2s h2s'))
        · exact congrArg Prod.fst (hinvM.eSecond_unique_pair _ h1s' _ h2s' rfl (h1f.trans h2f.symm))
        · have h1 := hinvM.eSecond_gt _ h1s'; have h2 := hinvM.eSecond_gt _ h2s
          dsimp only at h1 h2; omega
        · have h1 := hinvM.eSecond_gt _ h1s; have h2 := hinvM.eSecond_gt _ h2s'
          dsimp only at h1 h2; omega
        · exact congrArg Prod.fst
            (hinvM.eSecond_unique_pair _ h1s _ h2s rfl (h1f'.trans h2f'.symm)) }
  V_computable := (computablePred_iff_computable_decide (p := (· ∈ Set.univ))).mpr
    (Computable.const true)
  E_computable := (computablePred_iff_computable_decide (p := (· ∈ Set.univ))).mpr
    (Computable.const true)
  inc_computable := by
    have hv : Primrec (fun p : ℕ × ℕ ↦
        ((gcRun Δ q badTab (Nat.pair (p.1 + 1) 0)).vEdges[p.1]?).getD []) :=
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp
          ((primrec_gcRun_vEdges Δ q hprim).comp
            (Primrec₂.natPair.comp (Primrec.succ.comp Primrec.fst) (Primrec.const 0)))
          Primrec.fst)
        (Primrec.const []) (Primrec.to₂ Primrec.snd)).of_eq fun p ↦ by
          cases (gcRun Δ q badTab (Nat.pair (p.1 + 1) 0)).vEdges[p.1]? <;> rfl
    have hstep0 : Primrec (fun q : (ℕ × ℕ) × (Bool × ℕ) ↦ q.2.1 || decide (q.2.2 = q.1.2)) :=
      (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const true)
        (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.snd.comp Primrec.fst))).of_eq fun ⟨_, acc, a⟩ ↦ by cases acc <;> rfl
    have hstep : Primrec₂ (fun (p : ℕ × ℕ) (s : Bool × ℕ) ↦ s.1 || decide (s.2 = p.2)) :=
      Primrec.to₂ hstep0
    have hfold : Primrec (fun p : ℕ × ℕ ↦
        (((gcRun Δ q badTab (Nat.pair (p.1 + 1) 0)).vEdges[p.1]?).getD []).foldl
          (fun acc a ↦ acc || decide (a = p.2)) false) :=
      Primrec.list_foldl hv (Primrec.const false) hstep
    have hdec : Primrec (fun p : ℕ × ℕ ↦
        decide (p.2 ∈ ((gcRun Δ q badTab (Nat.pair (p.1 + 1) 0)).vEdges[p.1]?).getD [])) :=
      hfold.of_eq fun p ↦ by
        have hgen : ∀ (L : List ℕ) (acc : Bool),
            L.foldl (fun b a ↦ b || decide (a = p.2)) acc = (acc || decide (p.2 ∈ L)) := by
          intro L; induction L with
          | nil => intro acc; simp
          | cons a L ih => intro acc; simp [ih, Bool.or_assoc, eq_comm]
        simpa using hgen _ false
    refine (computablePred_iff_computable_decide.mpr hdec.to_comp).of_eq fun _ ↦ ?_
    simp only [Set.mem_univ, exists_true_left, RegGraph.inc_def, mem_ofPred_eq]

private lemma gcLimitGraph_acyclic {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q) (badTab : ℕ → List ℕ)
    (hbad : BadTabValid Δ q badTab) (hprim : Primrec badTab) :
    (gcLimitGraph hΔ hq badTab hbad hprim).graph.IsAcyclic := by
  rw [RegGraph.isAcyclic_iff]
  intro v c hc
  let N := c.support.foldl (fun a (b : {x : ℕ // x ∈ Set.univ}) ↦ max a b.1) 0
  let M := Nat.pair (N + 1) 0
  have hle_N : ∀ u ∈ c.support, u.1 ≤ N := by
    have hgen : ∀ (L : List {x : ℕ // x ∈ Set.univ}) (acc : ℕ),
        acc ≤ L.foldl (fun a b ↦ max a b.1) acc ∧
        ∀ u ∈ L, u.1 ≤ L.foldl (fun a b ↦ max a b.1) acc := by
      intro L; induction L with
      | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
      | cons a L ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc a.1)
        exact ⟨le_trans (le_max_left _ _) h1, fun u hu ↦ by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact le_trans (le_max_right _ _) h1
          · exact h2 u hu'⟩
    exact (hgen c.support 0).2
  have hadj_lift : ∀ {u w}, u ∈ c.support → w ∈ c.support →
      (gcLimitGraph hΔ hq badTab hbad hprim).graph.toSimpleGraph.Adj u w →
      (gcSimpleGraph (gcRun Δ q badTab M)).Adj u.1 w.1 := by
    intro u w hu hw hadj
    obtain ⟨hne, e, heu, hew⟩ := (RegGraph.toSimpleGraph_adj _).mp hadj
    have hinvM := (gcRun_inv hq hbad M).core
    have hpair_le : ∀ a ≤ N, Nat.pair (a + 1) 0 ≤ M := fun a ha ↦ by
      simp only [M, Nat.pair, Nat.not_lt_zero, ↓reduceIte]; nlinarith
    have huM := lt_of_lt_of_le (gcRun_lt_at_succ_pair hΔ hq badTab u.1).1
      (gcRun_mono Δ q badTab (hpair_le u.1 (hle_N u hu))).1
    have hwM := lt_of_lt_of_le (gcRun_lt_at_succ_pair hΔ hq badTab w.1).1
      (gcRun_mono Δ q badTab (hpair_le w.1 (hle_N w hw))).1
    have heu' := (gcLimit_inc_iff_stage hΔ hq badTab huM).mp heu
    have hew' := (gcLimit_inc_iff_stage hΔ hq badTab hwM).mp hew
    have heM := hinvM.vEdges_lt u.1 huM e.1 heu'
    have hne' : u.1 ≠ w.1 := fun h ↦ hne (Subtype.ext h)
    refine (gcSimpleGraph_adj_iff _).mpr ⟨hne', e.1, heM, ?_⟩
    rcases (hinvM.inc_iff u.1 huM e.1 heM).mp heu' with h1 | h1 <;>
      rcases (hinvM.inc_iff w.1 hwM e.1 heM).mp hew' with h2 | h2
    · exact False.elim (hne' (h1.symm.trans h2))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact False.elim (hne' (nodup_map_fst_eq hinvM.eSecond_fst_nodup h1 h2))
  let G_sub : SimpleGraph {x : ℕ // x ∈ Set.univ} :=
    (gcSimpleGraph (gcRun Δ q badTab M)).comap Subtype.val
  have hedge : ∀ e ∈ c.edges, e ∈ G_sub.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      have hmem_u : u ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c he
      have hmem_w : w ∈ c.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges c he
      exact hadj_lift hmem_u hmem_w (SimpleGraph.Walk.adj_of_mem_edges c he)
  have hcyc_sub : (c.transfer G_sub hedge).IsCycle := hc.transfer hedge
  have hcyc_nat : ((c.transfer G_sub hedge).map
      (SimpleGraph.Hom.comap Subtype.val (gcSimpleGraph (gcRun Δ q badTab M)))).IsCycle :=
    hcyc_sub.map Subtype.val_injective
  exact (gcRun_inv hq hbad M).core.acyclic _ hcyc_nat


/-! ### Diagonalization Against Computable Colorings and Main Theorems -/

private lemma exists_badTab_of_not_isGreedy {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*}
    (P : LCL Δ Λ) (hnot : ¬ IsGreedy hΔ P) {q : ℕ} (eΛ : Λ ≃ Fin q) :
    ∃ badTab : ℕ → List ℕ,
      BadTabValid Δ q badTab ∧ Primrec badTab ∧
      ∀ (L : List ℕ), (∀ a ∈ L, a < q) →
        ∀ (hk : (badTab (subsetCode q L)).length ≤ Δ),
          ¬ ∃ c : (regStar hΔ (badTab (subsetCode q L)).length hk).HalfEdge → Λ,
            (∀ i : Fin (badTab (subsetCode q L)).length,
              (eΛ (c (regStarLeafHalfEdge hΔ _ hk i))).val =
                (badTab (subsetCode q L))[i.val]'i.isLt) ∧
            P.IsColoring (regStar hΔ (badTab (subsetCode q L)).length hk) c ∧
            ∀ (e : RegStarEdge Δ (badTab (subsetCode q L)).length)
              (he : (regStar hΔ _ hk).inc none e),
              (regStar hΔ _ hk).IsVirtualEdge e → (eΛ (c ⟨(none, e), he⟩)).val ∈ L := by
  classical
  let sOf : ℕ → Set Λ := fun code ↦
    {σ : Λ | ∃ L : List ℕ, subsetCode q L = code ∧ (eΛ σ).val ∈ L}
  have hnotS : ∀ code : ℕ, ∃ (k : ℕ) (hk : k ≤ Δ) (pre : Fin k → Λ),
      (∀ i : Fin k, pre i ∈ sOf code) ∧
      ∀ c : (regStar hΔ k hk).HalfEdge → Λ,
        (∀ i : Fin k, c (regStarLeafHalfEdge hΔ k hk i) = pre i) →
        P.IsColoring (regStar hΔ k hk) c →
        ∃ (e : RegStarEdge Δ k) (he : (regStar hΔ k hk).inc none e),
          (regStar hΔ k hk).IsVirtualEdge e ∧ c ⟨(none, e), he⟩ ∉ sOf code := by
    intro code
    have hng : ¬ IsGreedySet hΔ P (sOf code) :=
      fun hg ↦ hnot ((isGreedy_iff hΔ P).mpr ⟨sOf code, hg⟩)
    rw [isGreedySet_iff] at hng
    push Not at hng
    exact hng
  choose kOf hkOf preOf hpreMem hpreBad using hnotS
  let badTab : ℕ → List ℕ := fun code ↦
    if code < 2 ^ q then (List.finRange (kOf code)).map fun i ↦ (eΛ (preOf code i)).val else []
  have hsOf_iff : ∀ (L : List ℕ) (σ : Λ), σ ∈ sOf (subsetCode q L) ↔ (eΛ σ).val ∈ L := by
    intro L σ
    constructor
    · rintro ⟨L', hcode, hmem⟩
      exact (subsetCode_eq_iff.mp hcode (eΛ σ).val (eΛ σ).isLt).mp hmem
    · intro hmem
      exact ⟨L, rfl, hmem⟩
  refine ⟨badTab, ?_, ?_, ?_⟩
  · rw [badTabValid_iff]
    intro L _
    have hlt : subsetCode q L < 2 ^ q := subsetCode_lt q L
    simp only [badTab, hlt, ↓reduceIte, List.length_map, List.length_finRange, List.mem_map,
      List.mem_finRange, true_and]
    refine ⟨hkOf (subsetCode q L), ?_⟩
    rintro c ⟨i, rfl⟩
    exact (hsOf_iff L (preOf (subsetCode q L) i)).mp (hpreMem (subsetCode q L) i)
  · refine primrec_of_finite_support badTab (2 ^ q) fun x hx ↦ ?_
    simp [badTab, Nat.not_lt.mpr hx]
  · intro L _ hk
    have hlt : subsetCode q L < 2 ^ q := subsetCode_lt q L
    have hbad_eq : badTab (subsetCode q L) =
        (List.finRange (kOf (subsetCode q L))).map fun i ↦
          (eΛ (preOf (subsetCode q L) i)).val := by
      simp [badTab, hlt]
    have hlen : (badTab (subsetCode q L)).length = kOf (subsetCode q L) := by
      simp [hbad_eq]
    have haux : ∀ (k : ℕ) (hk' : k ≤ Δ) (hkeq : k = kOf (subsetCode q L))
        (hkl : k = (badTab (subsetCode q L)).length),
        ¬ ∃ c : (regStar hΔ k hk').HalfEdge → Λ,
          (∀ i : Fin k, (eΛ (c (regStarLeafHalfEdge hΔ k hk' i))).val =
            (badTab (subsetCode q L))[i.val]'(hkl ▸ i.isLt)) ∧
          P.IsColoring (regStar hΔ k hk') c ∧
          ∀ (e : RegStarEdge Δ k) (he : (regStar hΔ k hk').inc none e),
            (regStar hΔ k hk').IsVirtualEdge e → (eΛ (c ⟨(none, e), he⟩)).val ∈ L := by
      rintro _ hk' rfl hkl ⟨c, hleaf, hcP, hvirt⟩
      have hleaf' : ∀ i : Fin (kOf (subsetCode q L)),
          c (regStarLeafHalfEdge hΔ (kOf (subsetCode q L)) hk' i) = preOf (subsetCode q L) i := by
        intro i
        have hi := hleaf i
        have hget : (badTab (subsetCode q L))[i.val]'(hkl ▸ i.isLt) =
            (eΛ (preOf (subsetCode q L) i)).val := by
          simp [hbad_eq]
        rw [hget] at hi
        exact eΛ.injective (Fin.ext hi)
      obtain ⟨e, he, hve, hnotmem⟩ := hpreBad (subsetCode q L) c hleaf' hcP
      exact hnotmem ((hsOf_iff L _).mpr (hvirt e he hve))
    exact haux (badTab (subsetCode q L)).length hk hlen rfl

private lemma exists_code_of_isComputableColoring {Δ : ℕ} (G : ComputableRegGraph Δ)
    {Λ : Type*} {q : ℕ} (eΛ : Λ ≃ Fin q)
    {c : G.graph.HalfEdge → Λ} (hc : IsComputableColoring G c) :
    ∃ t : ℕ, ∀ (v e : ℕ) (hv : v ∈ G.V) (he : e ∈ G.E) (hinc : G.graph.inc ⟨v, hv⟩ ⟨e, he⟩),
      (Denumerable.ofNat Nat.Partrec.Code t).eval (Nat.pair v e) =
        Part.some (eΛ (c ⟨(⟨v, hv⟩, ⟨e, he⟩), hinc⟩)).val := by
  classical
  let d : Fin q → ℕ × ℕ → Bool := fun i p ↦
    decide (∃ (hv : p.1 ∈ G.V) (he : p.2 ∈ G.E) (hinc : G.graph.inc ⟨p.1, hv⟩ ⟨p.2, he⟩),
      c ⟨(⟨p.1, hv⟩, ⟨p.2, he⟩), hinc⟩ = eΛ.symm i)
  have hd : ∀ i : Fin q, Computable (d i) := fun i ↦
    (computablePred_iff_computable_decide.mp ((isComputableColoring_iff G c).mp hc (eΛ.symm i)))
  have hfold_comp : ∀ L : List (Fin q),
      Computable (fun m : ℕ ↦
        L.foldr (fun i acc ↦ if d i (Nat.unpair m) then i.val else acc) 0) := by
    intro L
    induction L with
    | nil => exact Computable.const 0
    | cons i L ih =>
      exact (Computable.cond ((hd i).comp Primrec.unpair.to_comp) (Computable.const i.val) ih).of_eq
        fun m ↦ by cases h : d i (Nat.unpair m) <;> simp [h]
  let f : ℕ → ℕ := fun m ↦
    (List.finRange q).foldr (fun i acc ↦ if d i (Nat.unpair m) then i.val else acc) 0
  have hf_comp : Computable f := hfold_comp (List.finRange q)
  have hf_eq : ∀ (v e : ℕ) (hv : v ∈ G.V) (he : e ∈ G.E) (hinc : G.graph.inc ⟨v, hv⟩ ⟨e, he⟩),
      f (Nat.pair v e) = (eΛ (c ⟨(⟨v, hv⟩, ⟨e, he⟩), hinc⟩)).val := by
    intro v e hv he hinc
    set i₀ : Fin q := eΛ (c ⟨(⟨v, hv⟩, ⟨e, he⟩), hinc⟩)
    have hdi : ∀ j : Fin q, d j (v, e) = true ↔ j = i₀ := by
      intro j
      simp only [d, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, _, hcej⟩
        simpa [i₀] using (congrArg eΛ hcej).symm
      · rintro rfl
        exact ⟨hv, he, hinc, by simp [i₀]⟩
    have hgen : ∀ L : List (Fin q), i₀ ∈ L →
        L.foldr (fun i acc ↦ if d i (v, e) then i.val else acc) 0 = i₀.val := by
      intro L hmem
      induction L with
      | nil => simp at hmem
      | cons j L ih =>
        simp only [List.foldr_cons]
        by_cases hj : j = i₀
        · subst hj; simp [(hdi i₀).mpr rfl]
        · have hfalse : d j (v, e) = false := Bool.eq_false_iff.mpr fun h ↦ hj ((hdi j).mp h)
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          exact ih ((List.mem_cons.mp hmem).resolve_left (Ne.symm hj))
    simpa only [f, Nat.unpair_pair] using hgen (List.finRange q) (List.mem_finRange i₀)
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp (Computable.partrec hf_comp)
  refine ⟨Encodable.encode code, fun v e hv he hinc ↦ ?_⟩
  rw [Denumerable.ofNat_encode, hcode]
  simp [hf_eq v e hv he hinc]

private lemma star_coloring_of_limit_coloring {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q)
    {Λ : Type*} (P : LCL Δ Λ) (eΛ : Λ ≃ Fin q)
    (badTab : ℕ → List ℕ) (hbad : BadTabValid Δ q badTab) (hprim : Primrec badTab)
    {c : (gcLimitGraph hΔ hq badTab hbad hprim).graph.HalfEdge → Λ}
    (hcP : P.IsColoring (gcLimitGraph hΔ hq badTab hbad hprim).graph c)
    {t n₀ : ℕ} {sl₀ : GCSliceData}
    (hcode : ∀ (v e : ℕ)
      (hinc : (gcLimitGraph hΔ hq badTab hbad hprim).graph.inc ⟨v, trivial⟩ ⟨e, trivial⟩),
      (Denumerable.ofNat Nat.Partrec.Code t).eval (Nat.pair v e) =
        Part.some (eΛ (c ⟨(⟨v, trivial⟩, ⟨e, trivial⟩), hinc⟩)).val)
    (hlook₀ : gcLookupSlice (gcRun Δ q badTab n₀) t = some sl₀)
    (hsp_ne : sl₀.sPrime ≠ [])
    {x : ℕ} (hx_mem : x ∈ sl₀.xs)
    (hvirt_in : ∀ (hx : x < (gcRun Δ q badTab n₀).vEdges.length) (e : ℕ)
      (he : e ∈ (gcRun Δ q badTab n₀).vEdges[x]'hx),
      gcIsVirtual (gcRun Δ q badTab n₀) e = true →
      (eΛ (c ⟨(⟨x, trivial⟩, ⟨e, trivial⟩),
        (gcLimit_inc_iff_stage hΔ hq badTab hx).mpr he⟩)).val ∈ sl₀.sPrime) :
    let αs := badTab (subsetCode q sl₀.sPrime)
    let hk : αs.length ≤ Δ :=
      ((badTabValid_iff Δ q badTab).mp hbad sl₀.sPrime
        ((gcRun_inv hq hbad n₀).slice_inv t sl₀ hlook₀).sPrime_lt).1
    ∃ cStar : (regStar hΔ αs.length hk).HalfEdge → Λ,
      (∀ i : Fin αs.length,
        (eΛ (cStar (regStarLeafHalfEdge hΔ αs.length hk i))).val = αs[i.val]'i.isLt) ∧
      P.IsColoring (regStar hΔ αs.length hk) cStar ∧
      ∀ (e : RegStarEdge Δ αs.length) (he : (regStar hΔ αs.length hk).inc none e),
        (regStar hΔ αs.length hk).IsVirtualEdge e →
          (eΛ (cStar ⟨(none, e), he⟩)).val ∈ sl₀.sPrime := by
  classical
  set st₀ := gcRun Δ q badTab n₀
  have hinv₀ := gcRun_inv hq hbad n₀
  have hsl₀ := hinv₀.slice_inv t sl₀ hlook₀
  set αs := badTab (subsetCode q sl₀.sPrime)
  set k := αs.length
  have hk : k ≤ Δ := ((badTabValid_iff Δ q badTab).mp hbad sl₀.sPrime hsl₀.sPrime_lt).1
  obtain ⟨hx, _, hxs_ne⟩ := hsl₀.xs_star x hx_mem
  obtain ⟨hpart1, hpart2⟩ := hxs_ne hsp_ne
  set Lx := st₀.vEdges[x]'hx
  have hLx_len : Lx.length = Δ := hinv₀.core.vEdges_len x hx
  have hLx_nodup : Lx.Nodup := hinv₀.core.vEdges_nodup x hx
  let g : Fin k → ℕ := fun i ↦ Lx[i.val]'(by omega)
  have hg_lt : ∀ i : Fin k, g i < st₀.eFirst.length := fun i ↦
    hinv₀.core.vEdges_lt x hx (g i) (List.getElem_mem _)
  let z : Fin k → ℕ := fun i ↦ st₀.eFirst[g i]'(hg_lt i)
  have hz_lt : ∀ i : Fin k, z i < st₀.vEdges.length := fun i ↦
    hinv₀.core.eFirst_lt (g i) (hg_lt i)
  have hg_sec : ∀ i : Fin k, (g i, x) ∈ st₀.eSecond := fun i ↦ by
    obtain ⟨hje, _, hsec, _⟩ := hpart1 i.val i.isLt
    exact hsec
  have hg_eval : ∀ i : Fin k,
      (Denumerable.ofNat Nat.Partrec.Code t).eval (Nat.pair (z i) (g i)) =
        Part.some (αs[i.val]'i.isLt) := fun i ↦ by
    obtain ⟨_, _, _, hev⟩ := hpart1 i.val i.isLt
    exact hev
  have hz_ne_x : ∀ i : Fin k, z i ≠ x := fun i ↦
    ne_of_lt (hinv₀.core.eSecond_gt (g i, x) (hg_sec i))
  have hg_inc_z : ∀ i : Fin k, g i ∈ st₀.vEdges[z i]'(hz_lt i) := fun i ↦
    hinv₀.core.eFirst_inc (g i) (hg_lt i)
  let Lz : Fin k → List ℕ := fun i ↦ g i :: (st₀.vEdges[z i]'(hz_lt i)).erase (g i)
  have hLz_perm : ∀ i : Fin k, (Lz i).Perm (st₀.vEdges[z i]'(hz_lt i)) := fun i ↦
    (List.perm_cons_erase (hg_inc_z i)).symm
  have hLz_len : ∀ i : Fin k, (Lz i).length = Δ := fun i ↦
    (hLz_perm i).length_eq.trans (hinv₀.core.vEdges_len (z i) (hz_lt i))
  have hLz_nodup : ∀ i : Fin k, (Lz i).Nodup := fun i ↦
    (hLz_perm i).nodup_iff.mpr (hinv₀.core.vEdges_nodup (z i) (hz_lt i))
  let vertOf : Option (Fin k) → ℕ := fun v ↦ match v with | none => x | some i => z i
  let edgeOf : Option (Fin k) → Fin Δ → ℕ := fun v p ↦
    match v with
    | none => Lx[p.val]'(by omega)
    | some i => (Lz i)[p.val]'(by rw [hLz_len i]; exact p.isLt)
  have hedge_inc : ∀ (v : Option (Fin k)) (p : Fin Δ),
      (gcLimitGraph hΔ hq badTab hbad hprim).graph.inc
        ⟨vertOf v, trivial⟩ ⟨edgeOf v p, trivial⟩ := by
    intro v p
    cases v with
    | none =>
      exact (gcLimit_inc_iff_stage hΔ hq badTab hx).mpr (List.getElem_mem _)
    | some i =>
      exact (gcLimit_inc_iff_stage hΔ hq badTab (hz_lt i)).mpr
        ((hLz_perm i).mem_iff.mp (List.getElem_mem _))
  have hedge_inj : ∀ v : Option (Fin k),
      Function.Injective
        (fun p : Fin Δ ↦ (⟨edgeOf v p, trivial⟩ : {e : ℕ // e ∈ Set.univ})) := by
    intro v p₁ p₂ h
    have hv := congrArg Subtype.val h
    dsimp only [edgeOf] at hv
    cases v with
    | none =>
      exact Fin.ext ((List.Nodup.getElem_inj_iff hLx_nodup).mp hv)
    | some i =>
      exact Fin.ext ((List.Nodup.getElem_inj_iff (hLz_nodup i)).mp hv)
  let portOf : (regStar hΔ k hk).HalfEdge → Fin Δ := fun h ↦
    Classical.choose ((regStar_inc hΔ k hk h.1.1 h.1.2).mp h.2)
  have hportOf_spec : ∀ h : (regStar hΔ k hk).HalfEdge,
      regStarPortEdge h.1.1 (portOf h) = h.1.2 := fun h ↦
    Classical.choose_spec ((regStar_inc hΔ k hk h.1.1 h.1.2).mp h.2)
  have hportOf_eq : ∀ (v : Option (Fin k)) (p : Fin Δ)
      (hinc : (regStar hΔ k hk).inc v (regStarPortEdge v p)),
      portOf ⟨(v, regStarPortEdge v p), hinc⟩ = p := fun v p hinc ↦
    regStarPortEdge_injective v (hportOf_spec ⟨(v, regStarPortEdge v p), hinc⟩)
  let cStar : (regStar hΔ k hk).HalfEdge → Λ := fun h ↦
    c ⟨(⟨vertOf h.1.1, trivial⟩, ⟨edgeOf h.1.1 (portOf h), trivial⟩), hedge_inc h.1.1 (portOf h)⟩
  have hcStar_port : ∀ (v : Option (Fin k)) (p : Fin Δ)
      (hinc : (regStar hΔ k hk).inc v (regStarPortEdge v p)),
      cStar ⟨(v, regStarPortEdge v p), hinc⟩ =
        c ⟨(⟨vertOf v, trivial⟩, ⟨edgeOf v p, trivial⟩), hedge_inc v p⟩ := by
    intro v p hinc
    dsimp only [cStar]
    have hp := hportOf_eq v p hinc
    congr 1; apply Subtype.ext; dsimp only; rw [hp]
  have hcStar_leaf : ∀ i : Fin k,
      cStar (regStarLeafHalfEdge hΔ k hk i) =
        c ⟨(⟨z i, trivial⟩, ⟨g i, trivial⟩), hedge_inc (some i) ⟨0, by omega⟩⟩ := by
    intro i
    have hport0 : regStarPortEdge (Δ := Δ) (k := k) (some i) ⟨0, by omega⟩ = Sum.inl i := by
      simp [regStarPortEdge_def]
    have hhe : regStarLeafHalfEdge hΔ k hk i =
        ⟨(some i, regStarPortEdge (some i) ⟨0, by omega⟩), regStar_inc_port hΔ k hk _ _⟩ := by
      apply Subtype.ext
      exact (regStarLeafHalfEdge_val hΔ k hk i).trans (Prod.ext rfl hport0.symm)
    rw [hhe]
    exact hcStar_port (some i) ⟨0, by omega⟩ (regStar_inc_port hΔ k hk _ _)
  refine ⟨cStar, ?_, ?_, ?_⟩
  · intro i
    rw [hcStar_leaf i]
    have h1 := hcode (z i) (g i) (hedge_inc (some i) ⟨0, by omega⟩)
    have h2 := hg_eval i
    rw [h1] at h2
    exact Part.some_inj.mp h2
  · rw [LCL.isColoring_iff]
    refine ⟨fun v ↦ ?_, fun e u v hu hv huv ↦ ?_⟩
    · rw [vertexColors_regStar]
      have hmap : ((Finset.univ : Finset (Fin Δ)).val.map fun p : Fin Δ ↦
            cStar ⟨(v, regStarPortEdge v p), regStar_inc_port hΔ k hk v p⟩) =
          (Finset.univ : Finset (Fin Δ)).val.map fun p : Fin Δ ↦
            c ⟨(⟨vertOf v, trivial⟩, ⟨edgeOf v p, trivial⟩), hedge_inc v p⟩ := by
        congr 1; funext p; exact hcStar_port v p _
      rw [hmap, ← LCL.vertexColors_eq_map_of_bij (gcLimitGraph hΔ hq badTab hbad hprim).graph c
        ⟨vertOf v, trivial⟩ (fun p : Fin Δ ↦ ⟨edgeOf v p, trivial⟩) (hedge_inc v) (hedge_inj v)
        (Fintype.card_fin Δ)]
      exact ((LCL.isColoring_iff P _ c).mp hcP).1 ⟨vertOf v, trivial⟩
    · have he_true : (regStar hΔ k hk).IsTrueEdge e :=
        (RegGraph.isTrueEdge_iff_exists_ne _).mpr ⟨u, v, huv, hu, hv⟩
      obtain ⟨i, rfl⟩ := (regStar_isTrueEdge_iff hΔ k hk e).mp he_true
      have hport_none : regStarPortEdge (Δ := Δ) (k := k) none ⟨i.val, by omega⟩ = Sum.inl i := by
        simp [regStarPortEdge_def, i.isLt]
      have hport_some : regStarPortEdge (Δ := Δ) (k := k) (some i) ⟨0, by omega⟩ = Sum.inl i := by
        simp [regStarPortEdge_def]
      have hnone_c : ∀ hinc : (regStar hΔ k hk).inc none (Sum.inl i),
          cStar ⟨(none, Sum.inl i), hinc⟩ =
            c ⟨(⟨x, trivial⟩, ⟨g i, trivial⟩), hedge_inc none ⟨i.val, by omega⟩⟩ := by
        intro hinc
        have hhe : (⟨(none, Sum.inl i), hinc⟩ : (regStar hΔ k hk).HalfEdge) =
            ⟨(none, regStarPortEdge none ⟨i.val, by omega⟩), regStar_inc_port hΔ k hk _ _⟩ := by
          apply Subtype.ext; exact Prod.ext rfl hport_none.symm
        rw [hhe]
        exact hcStar_port none ⟨i.val, by omega⟩ (regStar_inc_port hΔ k hk _ _)
      have hsome_c : ∀ hinc : (regStar hΔ k hk).inc (some i) (Sum.inl i),
          cStar ⟨(some i, Sum.inl i), hinc⟩ =
            c ⟨(⟨z i, trivial⟩, ⟨g i, trivial⟩), hedge_inc (some i) ⟨0, by omega⟩⟩ := by
        intro hinc
        have hhe : (⟨(some i, Sum.inl i), hinc⟩ : (regStar hΔ k hk).HalfEdge) =
            ⟨(some i, regStarPortEdge (some i) ⟨0, by omega⟩), regStar_inc_port hΔ k hk _ _⟩ := by
          apply Subtype.ext; exact Prod.ext rfl hport_some.symm
        rw [hhe]
        exact hcStar_port (some i) ⟨0, by omega⟩ (regStar_inc_port hΔ k hk _ _)
      have hE_xz := ((LCL.isColoring_iff P _ c).mp hcP).2 ⟨g i, trivial⟩
        ⟨x, trivial⟩ ⟨z i, trivial⟩
        (hedge_inc none ⟨i.val, by omega⟩) (hedge_inc (some i) ⟨0, by omega⟩)
        (fun h ↦ hz_ne_x i (congrArg Subtype.val h).symm)
      rcases (regStar_inc_inl hΔ k hk u i).mp hu with rfl | rfl <;>
        rcases (regStar_inc_inl hΔ k hk v i).mp hv with rfl | rfl
      · exact False.elim (huv rfl)
      · rw [hnone_c hu, hsome_c hv]; exact hE_xz
      · rw [hsome_c hu, hnone_c hv, Multiset.pair_comm]; exact hE_xz
      · exact False.elim (huv rfl)
  · intro e he hve
    set p : Fin Δ := portOf ⟨(none, e), he⟩
    have hep : regStarPortEdge (Δ := Δ) (k := k) none p = e := hportOf_spec ⟨(none, e), he⟩
    have hge : k ≤ p.val := by
      by_contra hlt
      push Not at hlt
      have he_inl : e = Sum.inl ⟨p.val, hlt⟩ := by
        rw [← hep]; simp [regStarPortEdge_def, hlt]
      have htrue : (regStar hΔ k hk).IsTrueEdge e :=
        (regStar_isTrueEdge_iff hΔ k hk e).mpr ⟨⟨p.val, hlt⟩, he_inl⟩
      exact (RegGraph.isVirtualEdge_iff_not_isTrueEdge _).mp hve htrue
    have hvirt_e : gcIsVirtual st₀ (Lx[p.val]'(by omega)) = true :=
      hpart2 p.val (by omega) hge
    have hhe : (⟨(none, e), he⟩ : (regStar hΔ k hk).HalfEdge) =
        ⟨(none, regStarPortEdge none p), regStar_inc_port hΔ k hk none p⟩ := by
      apply Subtype.ext; exact Prod.ext rfl hep.symm
    have hval_eq : cStar ⟨(none, e), he⟩ =
        c ⟨(⟨x, trivial⟩, ⟨Lx[p.val]'(by omega), trivial⟩), hedge_inc none p⟩ := by
      rw [hhe]
      exact hcStar_port none p (regStar_inc_port hΔ k hk none p)
    rw [hval_eq]
    exact hvirt_in hx (Lx[p.val]'(by omega)) (List.getElem_mem _) hvirt_e

/-- Contrapositive direction of Theorem `thm:ciffgreedy`: if an LCL `P` on `Δ`-regular graphs
(`Δ ≥ 2`) is not greedy, then there exists a computable acyclic `Δ`-regular graph `G` admitting no
computable `P`-coloring. -/
theorem exists_computable_acyclic_no_coloring_of_not_isGreedy {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {Λ : Type*} [Finite Λ] (P : LCL Δ Λ) (hnot : ¬ IsGreedy hΔ P) :
    ∃ G : ComputableRegGraph Δ, G.graph.IsAcyclic ∧
      ¬ ∃ c : G.graph.HalfEdge → Λ, IsComputableColoring G c ∧ P.IsColoring G.graph c := by
  classical
  have : Fintype Λ := Fintype.ofFinite Λ
  by_cases hcard : Fintype.card Λ = 0
  · have hemp : IsEmpty Λ := Fintype.card_eq_zero_iff.mp hcard
    have hbad0 : BadTabValid Δ 1 (fun _ ↦ []) :=
      (badTabValid_iff Δ 1 _).mpr fun _ _ ↦ ⟨by simp, fun _ h ↦ by simp at h⟩
    refine ⟨gcLimitGraph hΔ (le_refl 1) (fun _ ↦ []) hbad0 (Primrec.const []),
      gcLimitGraph_acyclic hΔ (le_refl 1) (fun _ ↦ []) hbad0 (Primrec.const []), ?_⟩
    rintro ⟨c, _, _⟩
    have hne : ((gcLimitGraph hΔ (le_refl 1) (fun _ ↦ []) hbad0
        (Primrec.const [])).graph.incidentEdges ⟨0, trivial⟩).Nonempty :=
      Finset.card_pos.mp (by rw [RegGraph.card_incidentEdges]; omega)
    obtain ⟨e, he⟩ := hne
    exact hemp.false (c ⟨(⟨0, trivial⟩, e), (RegGraph.mem_incidentEdges _).mp he⟩)
  · set q := Fintype.card Λ
    have hq : 1 ≤ q := by omega
    let eΛ : Λ ≃ Fin q := Fintype.equivFin Λ
    obtain ⟨badTab, hbad, hprim, hobst⟩ := exists_badTab_of_not_isGreedy hΔ P hnot eΛ
    let G := gcLimitGraph hΔ hq badTab hbad hprim
    refine ⟨G, gcLimitGraph_acyclic hΔ hq badTab hbad hprim, ?_⟩
    rintro ⟨c, hc_comp, hcP⟩
    obtain ⟨t, ht_code⟩ := exists_code_of_isComputableColoring G eΛ hc_comp
    obtain ⟨n₀, hn₀, sl₀, hlook₀, _, hno_trig, hvirt_stay⟩ := gcRun_frozen_slice hq hbad t
    set st₀ := gcRun Δ q badTab n₀
    have hinv₀ := gcRun_inv hq hbad n₀
    have hsl₀ := hinv₀.slice_inv t sl₀ hlook₀
    have hex_x : ∃ x ∈ sl₀.xs, ∀ (hx : x < st₀.vEdges.length) (e : ℕ)
        (he : e ∈ st₀.vEdges[x]'hx), gcIsVirtual st₀ e = true →
        (eΛ (c ⟨(⟨x, trivial⟩, ⟨e, trivial⟩),
          (gcLimit_inc_iff_stage hΔ hq badTab hx).mpr he⟩)).val ∈ sl₀.sPrime := by
      by_contra hno_x
      push Not at hno_x
      have hex_step : ∀ x ∈ sl₀.xs, ∃ (e m : ℕ),
          (∃ hx : x < st₀.vEdges.length, e ∈ st₀.vEdges[x]'hx) ∧
          gcIsVirtual st₀ e = true ∧
          ∃ col < q, col ∉ sl₀.sPrime ∧
            (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x e) = some col := by
        intro x hx_mem
        obtain ⟨hx, e, he_mem, hvirt, hcol_not⟩ := hno_x x hx_mem
        have hinc : G.graph.inc ⟨x, trivial⟩ ⟨e, trivial⟩ :=
          (gcLimit_inc_iff_stage hΔ hq badTab hx).mpr he_mem
        set col := (eΛ (c ⟨(⟨x, trivial⟩, ⟨e, trivial⟩), hinc⟩)).val
        have hev : (Denumerable.ofNat Nat.Partrec.Code t).eval (Nat.pair x e) = Part.some col :=
          ht_code x e trivial trivial hinc
        obtain ⟨m, hm⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.eq_some_iff.mp hev)
        exact ⟨e, m, ⟨hx, he_mem⟩, hvirt, col, (eΛ _).isLt, hcol_not, hm⟩
      have hbound : ∃ M : ℕ, ∀ x ∈ sl₀.xs, ∃ e : ℕ,
          (∃ hx : x < st₀.vEdges.length, e ∈ st₀.vEdges[x]'hx) ∧
          gcIsVirtual st₀ e = true ∧
          ∃ col < q, col ∉ sl₀.sPrime ∧
            (Denumerable.ofNat Nat.Partrec.Code t).evaln M (Nat.pair x e) = some col := by
        have hgen : ∀ L : List ℕ, (∀ x ∈ L, ∃ (e m : ℕ),
            (∃ hx : x < st₀.vEdges.length, e ∈ st₀.vEdges[x]'hx) ∧
            gcIsVirtual st₀ e = true ∧
            ∃ col < q, col ∉ sl₀.sPrime ∧
              (Denumerable.ofNat Nat.Partrec.Code t).evaln m (Nat.pair x e) = some col) →
            ∃ M : ℕ, ∀ x ∈ L, ∃ e : ℕ,
              (∃ hx : x < st₀.vEdges.length, e ∈ st₀.vEdges[x]'hx) ∧
              gcIsVirtual st₀ e = true ∧
              ∃ col < q, col ∉ sl₀.sPrime ∧
                (Denumerable.ofNat Nat.Partrec.Code t).evaln M (Nat.pair x e) = some col := by
          intro L
          induction L with
          | nil => intro _; exact ⟨0, fun _ h ↦ by simp at h⟩
          | cons a L ih =>
            intro hL
            obtain ⟨e, m, hex, hv, col, hcq, hcn, hm⟩ := hL a (by simp)
            obtain ⟨M, hM⟩ := ih (fun x hx ↦ hL x (by simp [hx]))
            refine ⟨max m M, fun x hx ↦ ?_⟩
            rcases List.mem_cons.mp hx with rfl | hxL
            · exact ⟨e, hex, hv, col, hcq, hcn, Nat.Partrec.Code.evaln_mono (le_max_left m M) hm⟩
            · obtain ⟨e', hex', hv', col', hcq', hcn', hm'⟩ := hM x hxL
              exact ⟨e', hex', hv', col', hcq', hcn',
                Nat.Partrec.Code.evaln_mono (le_max_right m M) hm'⟩
        exact hgen sl₀.xs hex_step
      obtain ⟨M, hM⟩ := hbound
      let s := max n₀ M + 1
      let k := Nat.pair t s
      have hk_ge : n₀ ≤ k := le_trans (by omega : n₀ ≤ s) (Nat.right_le_pair t s)
      have htrig_false := hno_trig k hk_ge (by simp [k])
      have htrig_true : gcInterestingTrigger q (gcRun Δ q badTab k) t ((Nat.unpair k).2 - 1) sl₀ =
          true := by
        rw [gcInterestingTrigger_def, List.all_eq_true]
        intro x hx_mem
        obtain ⟨e, ⟨hx, he_mem⟩, hvirt0, col, hcq, hcn, hevalM⟩ := hM x hx_mem
        have hmo := gcRun_mono Δ q badTab hk_ge
        have hxk : x < (gcRun Δ q badTab k).vEdges.length := lt_of_lt_of_le hx hmo.1
        have he_k : e ∈ ((gcRun Δ q badTab k).vEdges[x]?).getD [] := by
          simp only [hxk, getElem?_pos, Option.getD_some, hmo.2.2.1 x hx hxk]
          exact he_mem
        have he_lt0 : e < st₀.eFirst.length := hinv₀.core.vEdges_lt x hx e he_mem
        have hfe0 : st₀.eFirst[e]'he_lt0 = x := by
          rcases (hinv₀.core.inc_iff x hx e he_lt0).mp he_mem with hfe | hsec
          · exact hfe
          · exact False.elim ((gcIsVirtual_eq_true_iff st₀ e).mp hvirt0 x hsec)
        have hown_e : gcOwner Δ q badTab n₀ (st₀.eFirst[e]'he_lt0) = t := by
          rw [hfe0]; exact (hsl₀.xs_lt x hx_mem).2
        have hvirt_k : gcIsVirtual (gcRun Δ q badTab k) e = true :=
          hvirt_stay k hk_ge e he_lt0 hown_e hvirt0
        have hm_le : M ≤ (Nat.unpair k).2 - 1 := by simp [k, s]
        exact gcFindFreshVirt_isSome_of_exists he_k hvirt_k
          (Nat.Partrec.Code.evaln_mono hm_le hevalM) hcq hcn
      rw [htrig_true] at htrig_false
      exact Bool.noConfusion htrig_false
    obtain ⟨x, hx_mem, hx_virt⟩ := hex_x
    by_cases hsp : sl₀.sPrime = []
    · obtain ⟨hx, hnil, _⟩ := hsl₀.xs_star x hx_mem
      have hlen_x : (st₀.vEdges[x]'hx).length = Δ := hinv₀.core.vEdges_len x hx
      have h0 : 0 < (st₀.vEdges[x]'hx).length := by omega
      have he0 := List.getElem_mem h0
      have hin := hx_virt hx _ he0 (hnil hsp _ he0)
      rw [hsp] at hin
      simp at hin
    · obtain ⟨cStar, hleaf, hcStarP, hvirtStar⟩ :=
        star_coloring_of_limit_coloring hΔ hq P eΛ badTab hbad hprim hcP
          (fun v e hinc ↦ ht_code v e trivial trivial hinc) hlook₀ hsp hx_mem hx_virt
      exact hobst sl₀.sPrime hsl₀.sPrime_lt
        ((badTabValid_iff Δ q badTab).mp hbad sl₀.sPrime hsl₀.sPrime_lt).1
        ⟨cStar, hleaf, hcStarP, hvirtStar⟩

/-- Theorem `thm:ciffgreedy`: an LCL `P` on `Δ`-regular graphs (`Δ ≥ 2`) belongs to `COMPUTABLE`
if and only if `P` is greedy. -/
theorem inCOMPUTABLE_iff_isGreedy {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ] (P : LCL Δ Λ) :
    InCOMPUTABLE P ↔ IsGreedy hΔ P :=
  ⟨fun hcomp ↦ by
    by_contra hnot
    obtain ⟨G, hacyc, hno⟩ := exists_computable_acyclic_no_coloring_of_not_isGreedy hΔ P hnot
    exact hno ((inCOMPUTABLE_iff P).mp hcomp G hacyc),
   inCOMPUTABLE_of_isGreedy hΔ⟩

/-- Every LCL in `COMPUTABLE` belongs to `CONTINUOUS` (`th:maincomp`, inclusion). -/
theorem inCOMPUTABLE_imp_inCONTINUOUS {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ]
    {P : LCL Δ Λ} (h : InCOMPUTABLE P) : InCONTINUOUS P :=
  inCONTINUOUS_of_isGreedy hΔ ((inCOMPUTABLE_iff_isGreedy hΔ P).mp h)

/-- For every `Δ ≥ 2`, the homomorphism LCL `homLCL Δ (sepGraph Δ)` does not belong to
`COMPUTABLE`. -/
theorem not_inCOMPUTABLE_homLCL_sepGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ InCOMPUTABLE (homLCL Δ (sepGraph Δ)) :=
  fun h ↦ not_isGreedy_homLCL_sepGraph hΔ ((inCOMPUTABLE_iff_isGreedy hΔ _).mp h)

/-- Strict inclusion `COMPUTABLE ⊊ CONTINUOUS` (`th:maincomp`, separation). -/
theorem exists_inCONTINUOUS_not_inCOMPUTABLE {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (P : LCL Δ Λ), InCONTINUOUS P ∧ ¬ InCOMPUTABLE P :=
  ⟨Fin (Δ + 3), inferInstance, homLCL Δ (sepGraph Δ),
    inCONTINUOUS_homLCL_sepGraph hΔ, not_inCOMPUTABLE_homLCL_sepGraph hΔ⟩

/-- Theorem `th:maincomp` (Main Computable Theorem): `COMPUTABLE ⊊ CONTINUOUS`, and every LCL in
`COMPUTABLE` admits both continuous and computable solutions on all (not necessarily acyclic)
continuous and computable `Δ`-regular graphs. -/
theorem main_theorem_computable {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (∀ {Λ : Type} [Fintype Λ] (P : LCL Δ Λ), InCOMPUTABLE P → InCONTINUOUS P) ∧
    (∃ (Λ : Type) (_ : Fintype Λ) (P : LCL Δ Λ), InCONTINUOUS P ∧ ¬ InCOMPUTABLE P) ∧
    (∀ {Λ : Type} [Fintype Λ] (P : LCL Δ Λ), InCOMPUTABLE P →
      (∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (G : SimpleGraph X)
        (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ G), G.IsContinuousGraph →
        ∃ c : RegGraph.DirectedEdge G → Λ,
          IsContinuousColoring G c ∧ P.IsSimpleGraphColoring G hreg c) ∧
      (∀ G : ComputableRegGraph Δ,
        ∃ c : G.graph.HalfEdge → Λ, IsComputableColoring G c ∧ P.IsColoring G.graph c)) :=
  ⟨fun _ h ↦ inCOMPUTABLE_imp_inCONTINUOUS hΔ h,
   exists_inCONTINUOUS_not_inCOMPUTABLE hΔ,
   fun P h ↦
     have hg : IsGreedy hΔ P := (inCOMPUTABLE_iff_isGreedy hΔ P).mp h
     ⟨fun _ _ _ G hreg hcts ↦ exists_continuous_coloring_of_isGreedy hΔ hg G hreg hcts,
      fun G ↦ exists_computable_coloring_of_isGreedy hΔ hg G⟩⟩

end Papers.arxiv_2208_06689
