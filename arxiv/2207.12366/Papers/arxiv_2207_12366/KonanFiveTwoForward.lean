module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.OverpartitionBridge
public import Papers.arxiv_2207_12366.BivariateSeries
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovichDefs
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovichCode
public import Papers.arxiv_2207_12366.KonanFiveTwoDefs
public import Papers.arxiv_2207_12366.KonanFiveTwoPeel

/-!
# Forward `codeToKonanList` & `mergeTier` Block Properties for Konan's `(5, 2)` Identity

Forward chain, positivity, length/weight conservation, and `mergeTier` block-separation invariants
of `codeToKonanList` for Section 5 (`lines 441–456`) of Isaac Konan, *The arithmetical
combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_12366

/-! ### Splitting Zeros and Forward `codeToKonanList` Properties -/

/-- Splitting a non-decreasing gap list `ds` at `0` yields `zeros ++ dsPos`, where every element of
`zeros` is `0` and every element of `dsPos` is at least `1` and non-decreasing. -/
theorem takeWhile_zero_props :
    ∀ ds : List ℕ, ds.Pairwise (· ≤ ·) →
      ds.takeWhile (· == 0) ++ ds.dropWhile (· == 0) = ds ∧
        (∀ z ∈ ds.takeWhile (· == 0), z = 0) ∧
        (ds.dropWhile (· == 0)).Pairwise (· ≤ ·) ∧
        (∀ d ∈ ds.dropWhile (· == 0), 1 ≤ d)
  | [], _ => by simp
  | d :: ds', hds => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hds
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨h1, h2, h3, h4⟩ := takeWhile_zero_props ds' htail
      refine ⟨by simp [List.takeWhile, List.dropWhile, h1], fun z hz ↦ ?_,
        by simp [List.dropWhile, h3], fun d hd ↦ h4 d (by simpa [List.dropWhile] using hd)⟩
      simp only [List.takeWhile, BEq.rfl, List.mem_cons] at hz
      exact hz.elim id (h2 z)
    · have hbeq : (d == 0) = false := beq_false_of_ne hd0
      refine ⟨by simp [List.takeWhile, List.dropWhile, hbeq],
        by simp [List.takeWhile, hbeq], by simp [List.dropWhile, hbeq, hds], fun x hx ↦ ?_⟩
      simp only [List.dropWhile, hbeq, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · omega
      · have := hhead x hx'; omega

/-- Every atom produced by `zeros.flatMap blockOf` on all-zero lists is `(0, 4)` or `(0, 2)`. -/
theorem mem_zeros_flatMap_blockOf :
    ∀ zeros : List ℕ, (∀ z ∈ zeros, z = 0) →
      ∀ a ∈ zeros.flatMap blockOf,
        a = (0, ⟨4, by decide⟩) ∨ a = (0, ⟨2, by decide⟩)
  | [], _, a, ha => by simp at ha
  | z :: zs, hz, a, ha => by
    have hz0 := hz z List.mem_cons_self
    rw [List.flatMap_cons, List.mem_append] at ha
    rcases ha with ha1 | ha2
    · rw [hz0, blockOf_def] at ha1
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, List.mem_cons, List.not_mem_nil,
        or_false] at ha1
      exact ha1
    · exact mem_zeros_flatMap_blockOf zs (fun u hu ↦ hz u (List.mem_cons_of_mem z hu)) a ha2

/-- Length and weight of `zeros.flatMap blockOf` on an all-zero list `zeros`. -/
theorem len_wt_zeros_flatMap_blockOf :
    ∀ zeros : List ℕ, (∀ z ∈ zeros, z = 0) →
      (zeros.flatMap blockOf).length = 2 * zeros.length ∧
        msWt (zeros.flatMap blockOf) = 0
  | [], _ => by simp [msWt_nil]
  | z :: zs, hz => by
    have hz0 := hz z List.mem_cons_self
    have ih := len_wt_zeros_flatMap_blockOf zs fun u hu ↦ hz u (List.mem_cons_of_mem z hu)
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_cons, List.length_append, hz0, blockOf_length, ih.1, List.length_cons]
      omega
    · rw [List.flatMap_cons, msWt_append, hz0, msWt_blockOf, ih.2]

private theorem isChain_zeros_append (zeros : List ℕ) (hz : ∀ z ∈ zeros, z = 0)
    (tail : List (ℕ × Fin 10)) (htail : tail.IsChain konanMsStep)
    (h2 : ∀ h ∈ tail.head?, msStep (0, ⟨2, by decide⟩) h) :
    (zeros.flatMap blockOf ++ tail).IsChain konanMsStep := by
  induction zeros with
  | nil => simpa using htail
  | cons z zs ih =>
    have hz0 := hz z List.mem_cons_self
    have ih' := ih fun u hu ↦ hz u (List.mem_cons_of_mem z hu)
    rw [List.flatMap_cons, hz0, blockOf_def]
    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, List.cons_append, List.nil_append,
      List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · rw [konanMsStep_def]; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · cases hrem : zs.flatMap blockOf ++ tail with
      | nil => simp
      | cons h t =>
        rw [List.isChain_cons_cons]
        refine ⟨?_, hrem ▸ ih'⟩
        cases zs with
        | nil =>
          simp only [List.flatMap_nil, List.nil_append] at hrem
          rw [hrem, List.head?_cons] at h2
          exact konanMsStep_of_msStep (h2 h rfl)
        | cons z' zs' =>
          have hz' := hz z' (List.mem_cons_of_mem z List.mem_cons_self)
          rw [List.flatMap_cons, hz', blockOf_def] at hrem
          simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, List.cons_append] at hrem
          obtain rfl := (List.cons.inj hrem).1
          refine konanMsStep_of_msStep ?_
          rw [msStep_def]
          refine Or.inr ⟨rfl, ?_⟩
          simp [aabIsPrimary_def]

/-- Every element of `mergeTier ms ds` comes from `ms` or from `blockOf d` for some `d ∈ ds`. -/
theorem mem_mergeTier :
    ∀ {ms : List (ℕ × Fin 10)} {ds : List ℕ} {a : ℕ × Fin 10},
      a ∈ mergeTier ms ds → a ∈ ms ∨ ∃ d ∈ ds, a ∈ blockOf d
  | [], ds, a, ha => by
    rw [mergeTier_nil_left, List.mem_flatMap] at ha
    exact Or.inr ha
  | a :: ms', [], x, hx => by
    rw [mergeTier_nil_right] at hx
    exact Or.inl hx
  | a :: ms', d :: ds', x, hx => by
    rw [mergeTier_cons_cons] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl List.mem_cons_self
      · rcases mem_mergeTier hx' with hm | ⟨d', hd', hb⟩
        · exact Or.inl (List.mem_cons_of_mem a hm)
        · exact Or.inr ⟨d', hd', hb⟩
    · rcases List.mem_append.mp hx with hx1 | hx2
      · exact Or.inr ⟨d, List.mem_cons_self, hx1⟩
      · rcases mem_mergeTier hx2 with hm | ⟨d', hd', hb⟩
        · exact Or.inl hm
        · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', hb⟩
termination_by ms ds => ms.length + ds.length

/-- Stepping `msStep (0, 3) a` implies `msStep (0, 2) a`. -/
theorem msStep_02_of_msStep_03 {a : ℕ × Fin 10}
    (h : msStep (0, ⟨3, by decide⟩) a) : msStep (0, ⟨2, by decide⟩) a := by
  rw [msStep_def] at h ⊢
  rcases h with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h1, ?_⟩
    have hp3 : aabIsPrimary (⟨3, by decide⟩ : Fin 10) = true := by decide
    have hnp2 : aabIsPrimary (⟨2, by decide⟩ : Fin 10) = false := by decide
    simp only [hp3, ↓reduceIte, Fin.le_def] at h2
    simp only [hnp2, Bool.false_eq_true, ↓reduceIte, Fin.lt_def]
    omega

private theorem msStep_02_of_mergeTier {msTail : List (ℕ × Fin 10)} {dsPos : List ℕ}
    (hms : ((0, ⟨3, by decide⟩) :: msTail).Pairwise msStep)
    (hdpos : ∀ d ∈ dsPos, 1 ≤ d) :
    ∀ a ∈ mergeTier msTail dsPos, msStep (0, ⟨2, by decide⟩) a := by
  intro a ha
  rcases mem_mergeTier ha with hm | ⟨d, hd, hb⟩
  · exact msStep_02_of_msStep_03 ((List.pairwise_cons.mp hms).1 a hm)
  · have hd1 := hdpos d hd
    rw [blockOf_def] at hb
    split_ifs at hb with hmod
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact Or.inl (by dsimp; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact Or.inl (by dsimp; omega)
      · rw [msStep_def]
        by_cases h0 : d / 2 = 0
        · refine Or.inr ⟨h0.symm, ?_⟩
          simp [aabIsPrimary_def]
        · exact Or.inl (by dsimp; omega)

/-- If the zero-prefix of a non-decreasing list `ds` is non-empty, `0 ∈ ds`. -/
theorem exists_zero_of_takeWhile_ne {ds : List ℕ} (hds : ds.Pairwise (· ≤ ·))
    (hz : ds.takeWhile (· == 0) ≠ []) : 0 ∈ ds := by
  obtain ⟨hsp, hz0, _, _⟩ := takeWhile_zero_props ds hds
  cases htw : ds.takeWhile (· == 0) with
  | nil => exact absurd htw hz
  | cons z _ =>
    have hzm : z ∈ ds.takeWhile (· == 0) := htw ▸ List.mem_cons_self
    rw [← hsp, List.mem_append]; exact Or.inl ((hz0 z hzm) ▸ hzm)

/-- `codeToKonanList` sends every valid AAB code `IsAABCode n` to a `konanMsStep`-chain. -/
theorem codeToKonanList_isChain {n : ℕ} {ms : List (ℕ × Fin 10)} {ds : List ℕ}
    (hc : IsAABCode n (ms, ds)) : (codeToKonanList (ms, ds)).IsChain konanMsStep := by
  obtain ⟨hms, _, hds, hdpos, _⟩ := (isAABCode_def n (ms, ds)).mp hc
  obtain ⟨_, hz0, hdpos_pw, hdpos_ge⟩ := takeWhile_zero_props ds hds
  rw [codeToKonanList_def]
  by_cases hz : ds.takeWhile (· == 0) = []
  · rw [ite_eq_left hz]
    exact mergeTier_isChain_konanMsStep ms (ds.dropWhile (· == 0)) hms hdpos_pw
  · rw [ite_eq_right hz]
    have hms3 : ms.head? = some (0, ⟨3, by decide⟩) := by
      by_contra hne; exact absurd (hdpos hne 0 (exists_zero_of_takeWhile_ne hds hz)) (by decide)
    cases ms with
    | nil => simp at hms3
    | cons a msTail =>
      simp only [List.head?_cons, Option.some.injEq] at hms3; subst hms3
      have hmt := mergeTier_isChain_konanMsStep msTail (ds.dropWhile (· == 0))
        (List.pairwise_cons.mp hms).2 hdpos_pw
      have hza := isChain_zeros_append (ds.takeWhile (· == 0)) hz0
        (mergeTier msTail (ds.dropWhile (· == 0))) hmt
        (fun h hh ↦ msStep_02_of_mergeTier hms hdpos_ge h (List.mem_of_mem_head? hh))
      cases hzb : ds.takeWhile (· == 0) with
      | nil => exact absurd hzb hz
      | cons z zs =>
        have hz' := hz0 z (hzb ▸ List.mem_cons_self)
        dsimp only
        rw [List.flatMap_cons, hz', blockOf_def]
        simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, List.cons_append, List.nil_append,
          List.isChain_cons_cons]
        refine ⟨konanMsStep_of_msStep ?_, ?_⟩
        · rw [msStep_def]; refine Or.inr ⟨rfl, ?_⟩
          simp [aabIsPrimary_def]
        · simpa [hzb, hz', blockOf_def] using hza

private theorem ms_small_col_ge_one' {ms : List (ℕ × Fin 10)} (hpw : ms.Pairwise msStep)
    (hhead : match ms.head? with | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True) :
    ∀ a ∈ ms, (a.2.1 = 0 ∨ a.2.1 = 1 ∨ a.2.1 = 2) → 1 ≤ a.1 := by
  cases ms with
  | nil => simp
  | cons h t =>
    intro a ha hsm
    rcases List.mem_cons.mp ha with rfl | ha'
    · by_contra h0; have ha0 : a.1 = 0 := by omega
      have hp := hhead ha0
      rcases a with ⟨_, ⟨at', hat'⟩⟩; dsimp only at hsm hp
      interval_cases at' <;> simp at hsm <;> simp [aabIsPrimary_def] at hp
    · have hha := (List.pairwise_cons.mp hpw).1 a ha'
      rw [msStep_def] at hha
      rcases hha with hlt | ⟨_, h2⟩
      · omega
      · by_contra h0; have hh0 : h.1 = 0 := by omega
        have hp := hhead hh0
        simp only [hp, ↓reduceIte] at h2
        have hle : h.2.1 ≤ a.2.1 := h2
        have ha3 : a.2.1 < 3 := by rcases hsm with hsm | hsm | hsm <;> omega
        have hh3 : 3 ≤ h.2.1 := by
          rcases h with ⟨_, ⟨ht, hht⟩⟩; dsimp only at hp ⊢
          interval_cases ht <;> simp [aabIsPrimary_def] at hp <;> decide
        omega

private theorem mem_codeToKonanList {ms : List (ℕ × Fin 10)} {ds : List ℕ} {a : ℕ × Fin 10}
    (ha : a ∈ codeToKonanList (ms, ds)) :
    a ∈ ms ∨ (a ∈ (ds.takeWhile (· == 0)).flatMap blockOf) ∨
      ∃ d ∈ ds.dropWhile (· == 0), a ∈ blockOf d := by
  rw [codeToKonanList_def] at ha
  dsimp only at ha
  split_ifs at ha
  · exact (mem_mergeTier ha).elim Or.inl (Or.inr ∘ Or.inr)
  · cases ms with
    | nil =>
      rcases List.mem_append.mp ha with h1 | h2
      · exact Or.inr (Or.inl h1)
      · rcases mem_mergeTier h2 with hm | hd
        · simp at hm
        · exact Or.inr (Or.inr hd)
    | cons x msTail =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact Or.inl List.mem_cons_self
      · rcases List.mem_append.mp ha' with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact (mem_mergeTier h2).elim (fun hm ↦ Or.inl (List.mem_cons_of_mem x hm))
            (Or.inr ∘ Or.inr)

/-- Colors `0` and `1` in `codeToKonanList (ms, ds)` always have `m`-coordinate at least `1`. -/
theorem codeToKonanList_small_col_ge_one {n : ℕ} {ms : List (ℕ × Fin 10)} {ds : List ℕ}
    (hc : IsAABCode n (ms, ds)) :
    ∀ a ∈ codeToKonanList (ms, ds), (a.2.1 = 0 ∨ a.2.1 = 1) → 1 ≤ a.1 := by
  obtain ⟨hms, hhead, hds, _, _⟩ := (isAABCode_def n (ms, ds)).mp hc
  obtain ⟨_, hz0, _, hdpos_ge⟩ := takeWhile_zero_props ds hds
  intro a ha h01
  rcases mem_codeToKonanList ha with hm | hz | ⟨d, hd, hb⟩
  · exact ms_small_col_ge_one' hms hhead a hm (h01.elim Or.inl (Or.inr ∘ Or.inl))
  · rcases mem_zeros_flatMap_blockOf _ hz0 a hz with rfl | rfl <;> simp at h01
  · have hd1 := hdpos_ge d hd
    rw [blockOf_def] at hb
    split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    · rcases hb with rfl | rfl <;> simp at h01
    · rcases hb with rfl | rfl
      · dsimp only; omega
      · simp at h01

/-- Whenever the head atom of `codeToKonanList (ms, ds)` has `m = 0`, its color is primary. -/
theorem codeToKonanList_head {n : ℕ} {ms : List (ℕ × Fin 10)} {ds : List ℕ}
    (hc : IsAABCode n (ms, ds)) :
    match (codeToKonanList (ms, ds)).head? with
    | some a => a.1 = 0 → aabIsPrimary a.2 = true
    | none => True := by
  obtain ⟨_, hhead, hds, hdpos, _⟩ := (isAABCode_def n (ms, ds)).mp hc
  obtain ⟨_, _, _, hdpos_ge⟩ := takeWhile_zero_props ds hds
  have hbh1 : ∀ d, 1 ≤ d → (blockHead d).1 = 0 → aabIsPrimary (blockHead d).2 = true := by
    intro d hd1 h0; rw [blockHead_def] at h0 ⊢
    by_cases hm : d % 2 = 0
    · simp only [hm, ↓reduceIte] at h0; omega
    · simp only [hm, ↓reduceIte] at h0; omega
  rw [codeToKonanList_def]
  dsimp only
  by_cases hz : ds.takeWhile (· == 0) = []
  · rw [ite_eq_left hz]
    cases ms with
    | nil =>
      cases hdp : ds.dropWhile (· == 0) with
      | nil => simp
      | cons d ds' =>
        rw [mergeTier_nil_left, List.flatMap_cons, blockOf_eq_cons]
        exact hbh1 d (hdpos_ge d (hdp ▸ List.mem_cons_self))
    | cons a ms' =>
      cases hdp : ds.dropWhile (· == 0) with
      | nil => simpa [mergeTier_nil_right] using hhead
      | cons d ds' =>
        rw [mergeTier_cons_cons]; split_ifs
        · simpa using hhead
        · rw [blockOf_eq_cons]; exact hbh1 d (hdpos_ge d (hdp ▸ List.mem_cons_self))
  · rw [ite_eq_right hz]
    have hms3 : ms.head? = some (0, ⟨3, by decide⟩) := by
      by_contra hne; exact absurd (hdpos hne 0 (exists_zero_of_takeWhile_ne hds hz)) (by decide)
    cases ms with
    | nil => simp at hms3
    | cons a ms' =>
      simp only [List.head?_cons, Option.some.injEq] at hms3; subst hms3; intro _; decide

/-- Every element of `konanMsToKt off km` satisfies the level lower bound (`1` if primary, `2` if
secondary) whenever `off ≥ 1` and `km`'s head satisfies primary-at-zero when `off = 1`. -/
theorem konanMsToKt_valid (off : ℕ) (hoff : 1 ≤ off) :
    ∀ km : List (ℕ × Fin 10),
      (off = 1 → match km.head? with
        | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True) →
      ∀ u ∈ konanMsToKt off km, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1
  | [], _, _, hu => by simp at hu
  | a :: t, hhead, u, hu => by
    rw [konanMsToKt_cons] at hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · dsimp only; split_ifs with hp
      · omega
      · by_cases hoff1 : off = 1
        · have ha0 : a.1 ≠ 0 := fun h0 ↦ by have := hhead hoff1 h0; simp [hp] at this
          omega
        · omega
    · exact konanMsToKt_valid (off + 1) (by omega) t (fun h ↦ absurd h (by omega)) u hu'

/-- `codeToKonanList` preserves `pairLen` and `pairWt` on every valid AAB code. -/
theorem codeToKonanList_len_wt {n : ℕ} {ms : List (ℕ × Fin 10)} {ds : List ℕ}
    (hc : IsAABCode n (ms, ds)) :
    (codeToKonanList (ms, ds)).length = pairLen (ms, ds) ∧
      msWt (codeToKonanList (ms, ds)) = pairWt (ms, ds) := by
  obtain ⟨_, _, hds, hdpos, _⟩ := (isAABCode_def n (ms, ds)).mp hc
  obtain ⟨hsp, hz0, _, _⟩ := takeWhile_zero_props ds hds
  have ⟨hlz, hwz⟩ := len_wt_zeros_flatMap_blockOf (ds.takeWhile (· == 0)) hz0
  have hz_sum : (ds.takeWhile (· == 0)).sum = 0 := List.sum_eq_zero_iff.mpr hz0
  have hlen_ds : ds.length = (ds.takeWhile (· == 0)).length + (ds.dropWhile (· == 0)).length := by
    rw [← List.length_append, hsp]
  have hsum_ds : ds.sum = (ds.dropWhile (· == 0)).sum := by
    calc ds.sum = (ds.takeWhile (· == 0) ++ ds.dropWhile (· == 0)).sum := congrArg List.sum hsp.symm
      _ = (ds.takeWhile (· == 0)).sum + (ds.dropWhile (· == 0)).sum := List.sum_append
      _ = (ds.dropWhile (· == 0)).sum := by rw [hz_sum, zero_add]
  rw [codeToKonanList_def, pairLen_def, dsLen_def, pairWt_def, dsWt_def]
  dsimp only
  by_cases hz : ds.takeWhile (· == 0) = []
  · rw [ite_eq_left hz]
    have hdp : ds.dropWhile (· == 0) = ds := by simpa [hz] using hsp
    rw [hdp, mergeTier_length, msWt_mergeTier]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hz]
    have hms3 : ms.head? = some (0, ⟨3, by decide⟩) := by
      by_contra hne; exact absurd (hdpos hne 0 (exists_zero_of_takeWhile_ne hds hz)) (by decide)
    cases ms with
    | nil => simp at hms3
    | cons a msTail =>
      simp only [List.length_cons, List.length_append, hlz, mergeTier_length, msWt_cons,
        msWt_append, hwz, zero_add, msWt_mergeTier, hlen_ds, hsum_ds]
      exact ⟨by ring, by ring⟩

/-! ### `mergeTier` Block Membership & Zero-Block Separation -/

private theorem not_msStep_blockOf (d : ℕ) : ¬ msStep (blockHead d) (blockTail d) := by
  rw [blockHead_def, blockTail_def]
  by_cases hmod : d % 2 = 0
  · simp only [hmod, ↓reduceIte, msStep_def]
    rintro (hlt | ⟨_, hcol⟩)
    · omega
    · have hnp : aabIsPrimary (⟨4, by decide⟩ : Fin 10) = false := by decide
      simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
      exact absurd hcol (by decide)
  · simp only [hmod, ↓reduceIte, msStep_def]
    rintro (hlt | ⟨_, _⟩) <;> omega

private theorem eq_of_blockOf_eq {d₁ d₂ : ℕ}
    (h0 : blockHead d₁ = blockHead d₂) (h1 : blockTail d₁ = blockTail d₂) : d₁ = d₂ := by
  have hbo : blockOf d₁ = blockOf d₂ := by rw [blockOf_eq_cons, blockOf_eq_cons, h0, h1]
  have hwt := congrArg msWt hbo
  rw [msWt_blockOf, msWt_blockOf] at hwt; omega

/-- First element of `blockOf d` has color `0` or `4`. -/
theorem blockHead_colors (d : ℕ) : (blockHead d).2.1 = 0 ∨ (blockHead d).2.1 = 4 := by
  rw [blockHead_def]; split_ifs <;> simp

private theorem blockTail_colors (d : ℕ) : (blockTail d).2.1 = 2 ∨ (blockTail d).2.1 = 7 := by
  rw [blockTail_def]; split_ifs <;> simp

private theorem mergeTier_block_mem_ds_aux :
    ∀ n : ℕ, ∀ (ms : List (ℕ × Fin 10)) (ds : List ℕ) (j d : ℕ),
      ms.length + ds.length ≤ n → ms.Pairwise msStep →
      ∀ hj : j + 1 < (mergeTier ms ds).length,
      (mergeTier ms ds)[j]'(by omega) = blockHead d →
      (mergeTier ms ds)[j + 1]'hj = blockTail d → d ∈ ds
  | 0, ms, ds, _, _, hn, _, hj, _, _ => by cases ms <;> cases ds <;> simp at hn hj
  | n + 1, [], [], _, _, _, _, hj, _, _ => by simp at hj
  | n + 1, [], d' :: ds', j, d, hn, _, hj, h0, h1 => by
    simp only [mergeTier_nil_left, List.flatMap_cons, blockOf_eq_cons] at h0 h1 hj
    rcases j with _ | _ | j'
    · simp only [List.cons_append, List.nil_append, List.getElem_cons_zero,
        List.getElem_cons_succ] at h0 h1
      exact eq_of_blockOf_eq h0 h1 ▸ List.mem_cons_self
    · simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
        List.getElem_cons_zero] at h0
      exfalso
      rcases blockTail_colors d' with hc | hc <;> rcases blockHead_colors d with hc' | hc' <;>
        rw [h0] at hc <;> omega
    · simp only [List.cons_append, List.nil_append, List.length_cons,
        List.getElem_cons_succ] at h0 h1 hj
      simp only [← mergeTier_nil_left] at h0 h1 hj
      exact List.mem_cons_of_mem d' (mergeTier_block_mem_ds_aux n [] ds' j' d
        (by simp only [List.length_nil, List.length_cons] at hn ⊢; omega) .nil
        (by omega) h0 h1)
  | n + 1, _ :: _, [], j, d, _, hms, hj, h0, h1 => by
    simp only [mergeTier_nil_right] at h0 h1 hj
    have hst := List.pairwise_iff_getElem.mp hms j (j + 1) (by omega) hj (by omega)
    rw [h0, h1] at hst; exact absurd hst (not_msStep_blockOf d)
  | n + 1, a :: ms', d' :: ds', j, d, hn, hms, hj, h0, h1 => by
    simp only [mergeTier_cons_cons] at h0 h1 hj
    split_ifs at h0 h1 hj
    · rcases j with _ | j'
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 hj; exfalso
        cases ms' with
        | nil =>
          simp only [mergeTier_nil_left, List.flatMap_cons, blockOf_eq_cons, List.cons_append,
            List.nil_append, List.getElem_cons_zero] at h1
          rcases blockHead_colors d' with hc | hc <;> rcases blockTail_colors d with hc' | hc' <;>
            rw [h1] at hc <;> omega
        | cons b ms'' =>
          simp only [mergeTier_cons_cons] at h1; split_ifs at h1
          · simp only [List.getElem_cons_zero] at h1
            have hab := (List.pairwise_cons.mp hms).1 b List.mem_cons_self
            rw [h0, h1] at hab; exact not_msStep_blockOf d hab
          · simp only [blockOf_eq_cons, List.cons_append, List.nil_append,
              List.getElem_cons_zero] at h1
            rcases blockHead_colors d' with hc | hc <;> rcases blockTail_colors d with hc' | hc' <;>
              rw [h1] at hc <;> omega
      · simp only [List.length_cons, List.getElem_cons_succ] at h0 h1 hj
        exact mergeTier_block_mem_ds_aux n ms' (d' :: ds') j' d
          (by simp only [List.length_cons] at hn ⊢; omega)
          (List.pairwise_cons.mp hms).2 (by omega) h0 h1
    · simp only [blockOf_eq_cons] at h0 h1 hj
      rcases j with _ | _ | j'
      · simp only [List.cons_append, List.nil_append, List.getElem_cons_zero,
          List.getElem_cons_succ] at h0 h1
        exact eq_of_blockOf_eq h0 h1 ▸ List.mem_cons_self
      · simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
          List.getElem_cons_zero] at h0
        exfalso
        rcases blockTail_colors d' with hc | hc <;> rcases blockHead_colors d with hc' | hc' <;>
          rw [h0] at hc <;> omega
      · simp only [List.cons_append, List.nil_append, List.length_cons,
          List.getElem_cons_succ] at h0 h1 hj
        exact List.mem_cons_of_mem d' (mergeTier_block_mem_ds_aux n (a :: ms') ds' j' d
          (by simp only [List.length_cons] at hn ⊢; omega) hms (by omega) h0 h1)

/-- Any atom in `mergeTier ms ds` with color `3`, `8`, or `9` occurring before an adjacent
`blockHead d, blockTail d` pair has strictly smaller tier rank than `dsRank d`. -/
theorem mergeTier_block_rank_aux :
    ∀ n : ℕ, ∀ (ms : List (ℕ × Fin 10)) (ds : List ℕ) (j₁ j₂ d : ℕ),
      ms.length + ds.length ≤ n → ms.Pairwise msStep → ds.Pairwise (· ≤ ·) →
      ∀ hlt : j₁ < j₂, ∀ hj₂ : j₂ + 1 < (mergeTier ms ds).length,
      ((mergeTier ms ds)[j₁]'(by omega)).2.1 = 3 ∨
        ((mergeTier ms ds)[j₁]'(by omega)).2.1 = 8 ∨
        ((mergeTier ms ds)[j₁]'(by omega)).2.1 = 9 →
      (mergeTier ms ds)[j₂]'(by omega) = blockHead d →
      (mergeTier ms ds)[j₂ + 1]'hj₂ = blockTail d →
      atomRank ((mergeTier ms ds)[j₁]'(by omega)) < dsRank d
  | 0, ms, ds, _, _, _, hn, _, _, _, hj₂, _, _, _ => by cases ms <;> cases ds <;> simp at hn hj₂
  | _ + 1, [], ds, j₁, _, _, _, _, _, hlt, hj₂, hcol, _, _ => by
    exfalso
    rcases mem_mergeTier (List.getElem_mem (by omega : j₁ < (mergeTier [] ds).length)) with
      hm | ⟨d', _, hb⟩
    · simp at hm
    · rw [blockOf_eq_cons] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with heq | heq
      · rcases blockHead_colors d' with hc | hc <;> rw [heq] at hcol <;> omega
      · rcases blockTail_colors d' with hc | hc <;> rw [heq] at hcol <;> omega
  | _ + 1, _, [], _, j₂, d, _, hms, _, hlt, hj₂, _, h0, h1 => by
    exfalso
    simp only [mergeTier_nil_right] at h0 h1 hj₂
    have hst := List.pairwise_iff_getElem.mp hms j₂ (j₂ + 1) (by omega) hj₂ (by omega)
    rw [h0, h1] at hst; exact absurd hst (not_msStep_blockOf d)
  | n + 1, x :: ms', d' :: ds', j₁, j₂, d, hn, hms, hds, hlt, hj₂, hcol, h0, h1 => by
    simp only [mergeTier_cons_cons] at h0 h1 hj₂ hcol ⊢
    split_ifs at h0 h1 hj₂ hcol ⊢ with hrank
    · cases j₂ with
      | zero => omega
      | succ k₂ =>
        cases j₁ with
        | zero =>
          simp only [List.length_cons, List.getElem_cons_succ, List.getElem_cons_zero]
            at h0 h1 hj₂ ⊢
          have hmem := mergeTier_block_mem_ds_aux _ ms' (d' :: ds') k₂ d le_rfl
            (List.pairwise_cons.mp hms).2 (by omega) h0 h1
          have hdle : d' ≤ d := (List.mem_cons.mp hmem).elim (· ▸ le_rfl)
            (fun h ↦ (List.pairwise_cons.mp hds).1 d h)
          exact lt_of_lt_of_le hrank (by rw [dsRank_def, dsRank_def]; omega)
        | succ k₁ =>
          simp only [List.length_cons, List.getElem_cons_succ] at h0 h1 hj₂ hcol ⊢
          exact mergeTier_block_rank_aux n ms' (d' :: ds') k₁ k₂ d
            (by simp only [List.length_cons] at hn ⊢; omega)
            (List.pairwise_cons.mp hms).2 hds (by omega) (by omega) hcol h0 h1
    · simp only [blockOf_eq_cons] at h0 h1 hj₂ hcol ⊢
      rcases j₁ with _ | _ | k₁
      · exfalso; simp only [List.cons_append, List.nil_append, List.getElem_cons_zero] at hcol
        rcases blockHead_colors d' with hc | hc <;> omega
      · exfalso; simp only [List.cons_append, List.nil_append, List.getElem_cons_succ,
          List.getElem_cons_zero] at hcol
        rcases blockTail_colors d' with hc | hc <;> omega
      · rcases j₂ with _ | _ | k₂
        · omega
        · omega
        · simp only [List.cons_append, List.nil_append, List.length_cons,
            List.getElem_cons_succ] at h0 h1 hj₂ hcol ⊢
          exact mergeTier_block_rank_aux n (x :: ms') ds' k₁ k₂ d
            (by simp only [List.length_cons] at hn ⊢; omega)
            hms (List.pairwise_cons.mp hds).2 (by omega) (by omega) hcol h0 h1

/-- Adjacent pairs `((0, 4), (0, 2))` never appear inside `mergeTier ms dsPos` when all gaps in
`dsPos` are at least `1`. -/
theorem not_zero42_in_mergeTier_aux :
    ∀ n : ℕ, ∀ (ms : List (ℕ × Fin 10)) (ds : List ℕ) (j : ℕ),
      ms.length + ds.length ≤ n → ms.Pairwise msStep → (∀ d ∈ ds, 1 ≤ d) →
      ∀ hj : j + 1 < (mergeTier ms ds).length,
      ¬ ((mergeTier ms ds)[j]'(by omega) = (0, ⟨4, by decide⟩) ∧
        (mergeTier ms ds)[j + 1]'hj = (0, ⟨2, by decide⟩))
  | 0, ms, ds, _, hn, _, _, hj => by cases ms <;> cases ds <;> simp at hn hj
  | _ + 1, _, [], j, _, hms, _, hj => fun ⟨h0, h1⟩ ↦ by
    simp only [mergeTier_nil_right] at h0 h1 hj
    have hst := List.pairwise_iff_getElem.mp hms j (j + 1) (by omega) hj (by omega)
    rw [h0, h1, msStep_def] at hst
    rcases hst with hlt | ⟨_, hcol⟩
    · dsimp at hlt; omega
    · have hnp : aabIsPrimary (⟨4, by decide⟩ : Fin 10) = false := by decide
      simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
      exact absurd hcol (by decide)
  | n + 1, [], d' :: ds', j, hn, _, hdpos, hj => fun ⟨h0, h1⟩ ↦ by
    simp only [mergeTier_nil_left, List.flatMap_cons] at h0 h1 hj
    have hd1 := hdpos d' List.mem_cons_self
    have hnot4 : (0, ⟨4, by decide⟩) ∉ blockOf d' := by
      rw [blockOf_def]
      by_cases hm : d' % 2 = 0
      · simp [hm]; omega
      · simp [hm]
    have hnot2 : (0, ⟨2, by decide⟩) ∉ blockOf d' := by
      rw [blockOf_def]
      by_cases hm : d' % 2 = 0
      · simp [hm]; omega
      · simp [hm]
    rcases j with _ | _ | j'
    · have hmem : (blockOf d' ++ ds'.flatMap blockOf)[1]'(by
          rw [List.length_append, blockOf_length]; omega) ∈ blockOf d' := by
        rw [List.getElem_append_left (by rw [blockOf_length]; omega)]
        exact List.getElem_mem _
      exact hnot2 (h1 ▸ hmem)
    · have hmem : (blockOf d' ++ ds'.flatMap blockOf)[1]'(by
          rw [List.length_append, blockOf_length]; omega) ∈ blockOf d' := by
        rw [List.getElem_append_left (by rw [blockOf_length]; omega)]
        exact List.getElem_mem _
      exact hnot4 (h0 ▸ hmem)
    · simp only [blockOf_eq_cons, List.cons_append, List.nil_append, List.length_cons,
        List.getElem_cons_succ, ← mergeTier_nil_left] at h0 h1 hj
      exact not_zero42_in_mergeTier_aux n [] ds' j'
        (by simp only [List.length_nil, List.length_cons] at hn ⊢; omega)
        .nil (fun u hu ↦ hdpos u (List.mem_cons_of_mem d' hu)) (by omega) ⟨h0, h1⟩
  | n + 1, a :: ms', d' :: ds', j, hn, hms, hdpos, hj => fun ⟨h0, h1⟩ ↦ by
    simp only [mergeTier_cons_cons] at h0 h1 hj; split_ifs at h0 h1 hj
    · cases j with
      | zero =>
        simp only [List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 hj
        cases ms' with
        | nil =>
          simp only [mergeTier_nil_left, List.flatMap_cons, blockOf_eq_cons, List.cons_append,
            List.nil_append, List.getElem_cons_zero] at h1
          rcases blockHead_colors d' with hc | hc <;> rw [h1] at hc <;> simp at hc
        | cons b ms'' =>
          simp only [mergeTier_cons_cons] at h1; split_ifs at h1
          · simp only [List.getElem_cons_zero] at h1
            have hab := (List.pairwise_cons.mp hms).1 b List.mem_cons_self
            rw [h0, h1, msStep_def] at hab
            rcases hab with hlt | ⟨_, hcol⟩
            · dsimp at hlt; omega
            · have hnp : aabIsPrimary (⟨4, by decide⟩ : Fin 10) = false := by decide
              simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
              exact absurd hcol (by decide)
          · simp only [blockOf_eq_cons, List.cons_append, List.nil_append,
              List.getElem_cons_zero] at h1
            rcases blockHead_colors d' with hc | hc <;> rw [h1] at hc <;> simp at hc
      | succ j' =>
        simp only [List.length_cons, List.getElem_cons_succ] at h0 h1 hj
        exact not_zero42_in_mergeTier_aux n ms' (d' :: ds') j'
          (by simp only [List.length_cons] at hn ⊢; omega)
          (List.pairwise_cons.mp hms).2 hdpos (by omega) ⟨h0, h1⟩
    · simp only [blockOf_eq_cons] at h0 h1 hj
      have hd1 := hdpos d' List.mem_cons_self
      have hnot4 : blockHead d' ≠ (0, ⟨4, by decide⟩) := by
        rw [blockHead_def]
        by_cases hm : d' % 2 = 0
        · simp [hm]; omega
        · simp [hm]
      rcases j with _ | _ | j'
      · exact hnot4 (by simpa using h0)
      · have htc := blockTail_colors d'
        have hbt4 : blockTail d' = (0, ⟨4, by decide⟩) := by simpa using h0
        rw [hbt4] at htc; simp at htc
      · simp only [List.cons_append, List.nil_append, List.length_cons,
          List.getElem_cons_succ] at h0 h1 hj
        exact not_zero42_in_mergeTier_aux n (a :: ms') ds' j'
          (by simp only [List.length_cons] at hn ⊢; omega)
          hms (fun u hu ↦ hdpos u (List.mem_cons_of_mem d' hu)) (by omega) ⟨h0, h1⟩

end Papers.arxiv_2207_12366
