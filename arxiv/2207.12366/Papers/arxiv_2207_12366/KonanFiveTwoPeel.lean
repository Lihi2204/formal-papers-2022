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

/-!
# Cut-Insertion & Block-Peeling Machinery for Konan's `(5, 2)` Companion Identity

Explicit rank-interleaving (`mergeTier`) and inverse block-peeling (`peelZeroBlocks`, `peelRest`,
`konanToCodeList`, `codeToKonanList`) bridging `IsAABCode n` and `(k, t)` level-color chains
satisfying `konanLevelStep` for Section 5 (`lines 441–456`) of Isaac Konan, *The arithmetical
combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_12366

private theorem tri_zero_eq : tri 0 = 0 := rfl
private theorem tri_succ_eq (r : ℕ) : tri (r + 1) = tri r + r := rfl

/-! ### Level-Shift Correspondences for `konanLevelStep` -/

/-- Extended `msAtomWt_shift` requiring positivity only for colors `0` and `1` (since `(0, 2)`
occurs inside `blockOf 0`). -/
theorem msAtomWt_shift' (m j : ℕ) (t : Fin 10) (hm : (t.1 = 0 ∨ t.1 = 1) → 1 ≤ m) :
    (ofAABLevelColor (m + j + 1, t)).1 = msAtomWt (m, t) + 5 * j := by
  rw [msAtomWt_def]
  rcases t with ⟨t, ht⟩
  dsimp only at hm ⊢
  interval_cases t <;> simp only [ofAABLevelColor_def] <;> simp at hm ⊢ <;> omega

/-- Code-level transition relation permitting `msStep` as well as `((m+1, 0), (m, 7))` and
`((m, 4), (m, 2))` insertion blocks. -/
@[expose] def konanMsStep (a b : ℕ × Fin 10) : Prop :=
  msStep a b ∨ (a.1 = b.1 + 1 ∧ a.2.1 = 0 ∧ b.2.1 = 7) ∨ (a.1 = b.1 ∧ a.2.1 = 4 ∧ b.2.1 = 2)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.konanMsStep`. -/
theorem konanMsStep_def (a b : ℕ × Fin 10) :
    konanMsStep a b ↔
      msStep a b ∨ (a.1 = b.1 + 1 ∧ a.2.1 = 0 ∧ b.2.1 = 7) ∨
        (a.1 = b.1 ∧ a.2.1 = 4 ∧ b.2.1 = 2) :=
  Iff.rfl

/-- Shift `m`-coordinates up by `off + idx` to obtain `(k, t)` coordinates. -/
@[expose] def konanMsToKt (off : ℕ) : List (ℕ × Fin 10) → List (ℕ × Fin 10)
  | [] => []
  | a :: t => (a.1 + off, a.2) :: konanMsToKt (off + 1) t

/-- Shift `(k, t)` coordinates down by `off + idx` to obtain `m`-coordinates. -/
@[expose] def konanKtToMs (off : ℕ) : List (ℕ × Fin 10) → List (ℕ × Fin 10)
  | [] => []
  | a :: t => (a.1 - off, a.2) :: konanKtToMs (off + 1) t

@[simp]
theorem konanMsToKt_length (off : ℕ) :
    ∀ ms : List (ℕ × Fin 10), (konanMsToKt off ms).length = ms.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (konanMsToKt_length (off + 1) t)

@[simp]
theorem konanKtToMs_length (off : ℕ) :
    ∀ kt : List (ℕ × Fin 10), (konanKtToMs off kt).length = kt.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (konanKtToMs_length (off + 1) t)

@[simp]
theorem konanKtToMs_msToKt (off : ℕ) :
    ∀ ms : List (ℕ × Fin 10), konanKtToMs off (konanMsToKt off ms) = ms
  | [] => rfl
  | a :: t => by simp [konanMsToKt, konanKtToMs, konanKtToMs_msToKt (off + 1) t]

private theorem konanKt_step_inv (off : ℕ) :
    ∀ {kt : List (ℕ × Fin 10)}, kt.IsChain konanLevelStep →
      (∀ u ∈ kt, off ≤ u.1 ∧ ((u.2.1 = 0 ∨ u.2.1 = 1) → off + 1 ≤ u.1)) →
      ∀ v ∈ kt.tail, (off + 1 ≤ v.1 ∧ ((v.2.1 = 0 ∨ v.2.1 = 1) → off + 2 ≤ v.1))
  | [], _, _, v, hv => by simp at hv
  | [_], _, _, v, hv => by simp at hv
  | a :: b :: t, hc, hinv, v, hv => by
    have hpw := (isChain_iff_pairwise_of_trans konanLevelStep konanLevelStep_trans _).mp hc
    have hab : konanLevelStep a v := (List.pairwise_cons.mp hpw).1 v hv
    have ha := hinv a List.mem_cons_self
    rw [konanLevelStep_def, aabLevelStep_def] at hab
    rcases hab with (h2 | ⟨hv1, hcol⟩) | ⟨hv1, ha0, _⟩ | ⟨hv1, _, hv2⟩
    · refine ⟨by omega, fun _ ↦ by omega⟩
    · refine ⟨by omega, fun h01 ↦ ?_⟩
      by_cases hp : aabIsPrimary a.2
      · rw [hp] at hcol
        simp only [↓reduceIte, Fin.le_def] at hcol
        rcases a with ⟨_, ⟨at', hat'⟩⟩
        dsimp only at hcol hp h01
        interval_cases at' <;> simp [aabIsPrimary_def] at hp <;>
          rcases h01 with h0 | h1 <;> omega
      · have hnp : aabIsPrimary a.2 = false := Bool.eq_false_iff.mpr hp
        rw [hnp] at hcol
        simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
        have ha01 : a.2.1 = 0 ∨ a.2.1 = 1 := by rcases h01 with h0 | h1 <;> omega
        have := ha.2 ha01
        omega
    · have ha01 : a.2.1 = 0 ∨ a.2.1 = 1 := Or.inl ha0
      have := ha.2 ha01
      exact ⟨by omega, fun _ ↦ by omega⟩
    · exact ⟨by omega, fun h01 ↦ by rcases h01 with h0 | h1 <;> omega⟩

/-- Right-inverse property `konanMsToKt off (konanKtToMs off kt) = kt` under `konanLevelStep` and
offset lower bounds. -/
theorem konanMsToKt_ktToMs (off : ℕ) :
    ∀ {kt : List (ℕ × Fin 10)}, kt.IsChain konanLevelStep →
      (∀ u ∈ kt, off ≤ u.1 ∧ ((u.2.1 = 0 ∨ u.2.1 = 1) → off + 1 ≤ u.1)) →
      konanMsToKt off (konanKtToMs off kt) = kt
  | [], _, _ => rfl
  | a :: t, hc, hinv => by
    have ha := (hinv a List.mem_cons_self).1
    have ht_ch : t.IsChain konanLevelStep := by
      cases t with
      | nil => exact List.IsChain.nil
      | cons _ _ => exact (List.isChain_cons_cons.mp hc).2
    have ht_inv := konanKt_step_inv off hc hinv
    simp only [konanKtToMs, konanMsToKt, Nat.sub_add_cancel ha,
      konanMsToKt_ktToMs (off + 1) ht_ch ht_inv]

/-- Converting a valid `(k, t)` chain down via `konanKtToMs` yields a `konanMsStep` chain. -/
theorem konanKtToMs_isChain (off : ℕ) :
    ∀ {kt : List (ℕ × Fin 10)}, kt.IsChain konanLevelStep →
      (∀ u ∈ kt, off ≤ u.1 ∧ ((u.2.1 = 0 ∨ u.2.1 = 1) → off + 1 ≤ u.1)) →
      (konanKtToMs off kt).IsChain konanMsStep
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | a :: b :: t, hc, hinv => by
    have ha := hinv a List.mem_cons_self
    have hc_bt := (List.isChain_cons_cons.mp hc).2
    have hinv_bt := konanKt_step_inv off hc hinv
    have hb := hinv_bt b List.mem_cons_self
    have hab := (List.isChain_cons_cons.mp hc).1
    rw [konanLevelStep_def, aabLevelStep_def] at hab
    simp only [konanKtToMs, List.isChain_cons_cons]
    refine ⟨?_, konanKtToMs_isChain (off + 1) hc_bt hinv_bt⟩
    rw [konanMsStep_def, msStep_def]
    rcases hab with (h2 | ⟨hv1, hcol⟩) | ⟨hv1, ha0, hb7⟩ | ⟨hv1, ha4, hb2⟩
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr ⟨by omega, hcol⟩)
    · have ha01 : a.2.1 = 0 ∨ a.2.1 = 1 := Or.inl ha0
      have ha_ge := ha.2 ha01
      exact Or.inr (Or.inl ⟨by omega, ha0, hb7⟩)
    · exact Or.inr (Or.inr ⟨by omega, ha4, hb2⟩)

/-- Every color-`0` or color-`1` atom in `konanKtToMs off kt` has `1 ≤ m`. -/
theorem konanKtToMs_small_col_ge_one (off : ℕ) :
    ∀ {kt : List (ℕ × Fin 10)}, kt.IsChain konanLevelStep →
      (∀ u ∈ kt, off ≤ u.1 ∧ ((u.2.1 = 0 ∨ u.2.1 = 1) → off + 1 ≤ u.1)) →
      ∀ a ∈ konanKtToMs off kt, (a.2.1 = 0 ∨ a.2.1 = 1) → 1 ≤ a.1
  | [], _, _, a, ha, _ => by simp [konanKtToMs] at ha
  | u :: t, hc, hinv, a, ha, h01 => by
    rw [konanKtToMs] at ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hu := (hinv u List.mem_cons_self).2 h01
      dsimp only; omega
    · have ht_ch : t.IsChain konanLevelStep := by
        cases t with
        | nil => exact List.IsChain.nil
        | cons _ _ => exact (List.isChain_cons_cons.mp hc).2
      exact konanKtToMs_small_col_ge_one (off + 1) ht_ch
        (konanKt_step_inv off hc hinv) a ha' h01

/-- Shifting an `m`-chain up by `konanMsToKt off` yields a `konanLevelStep` chain. -/
theorem konanMsToKt_isChain (off : ℕ) :
    ∀ {ms : List (ℕ × Fin 10)}, ms.IsChain konanMsStep →
      (konanMsToKt off ms).IsChain konanLevelStep
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    have hab := hc.1
    rw [konanMsStep_def, msStep_def] at hab
    simp only [konanMsToKt, List.isChain_cons_cons]
    refine ⟨?_, konanMsToKt_isChain (off + 1) hc.2⟩
    rw [konanLevelStep_def, aabLevelStep_def]
    rcases hab with (h1 | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr ⟨by omega, h2⟩)
    · exact Or.inr (Or.inl ⟨by omega, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2, h3⟩)

/-- Weight identity for `konanMsToKt (1 + o) km` when colors `0` and `1` have `1 ≤ a.1`. -/
theorem sum_ofAABLevelColor_konanMsToKt :
    ∀ (o : ℕ) (km : List (ℕ × Fin 10)),
      (∀ a ∈ km, (a.2.1 = 0 ∨ a.2.1 = 1) → 1 ≤ a.1) →
      ((konanMsToKt (1 + o) km).map (fun x ↦ (ofAABLevelColor x).1)).sum =
        msWt km + 5 * o * km.length + 5 * tri km.length
  | _, [], _ => by
    simp only [konanMsToKt, List.map_nil, List.sum_nil, msWt_nil, List.length_nil, tri_zero_eq]
    ring
  | o, a :: t, hpos => by
    have ha := hpos a List.mem_cons_self
    have ih := sum_ofAABLevelColor_konanMsToKt (o + 1) t
      fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
    simp only [konanMsToKt, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [show 1 + (o + 1) = 1 + o + 1 by omega] at ih
    rw [msWt_cons, tri_succ_eq, show a.1 + (1 + o) = a.1 + o + 1 by omega,
      msAtomWt_shift' a.1 o a.2 ha, ih]
    ring

/-! ### Insertion Blocks, Rank Ordering, `mergeTier`, and `peelRest` -/

/-- Two-element `(m, t)` block representing a gap `d : ℕ` from `ν`:
`[(q, 4), (q, 2)]` for `d = 2 * q`, and `[(q + 1, 0), (q, 7)]` for `d = 2 * q + 1`. -/
@[expose] def blockOf (d : ℕ) : List (ℕ × Fin 10) :=
  if d % 2 = 0 then [(d / 2, ⟨4, by decide⟩), (d / 2, ⟨2, by decide⟩)]
  else [(d / 2 + 1, ⟨0, by decide⟩), (d / 2, ⟨7, by decide⟩)]

/-- Definitional unfolding of `Papers.arxiv_2207_12366.blockOf`. -/
theorem blockOf_def (d : ℕ) :
    blockOf d =
      if d % 2 = 0 then [(d / 2, ⟨4, by decide⟩), (d / 2, ⟨2, by decide⟩)]
      else [(d / 2 + 1, ⟨0, by decide⟩), (d / 2, ⟨7, by decide⟩)] :=
  rfl

@[simp]
theorem blockOf_length (d : ℕ) : (blockOf d).length = 2 := by
  rw [blockOf_def]; split_ifs <;> rfl

theorem msWt_append (l₁ l₂ : List (ℕ × Fin 10)) :
    msWt (l₁ ++ l₂) = msWt l₁ + msWt l₂ := by
  rw [msWt_def, msWt_def, msWt_def, List.map_append, List.sum_append]

@[simp]
theorem msWt_blockOf (d : ℕ) : msWt (blockOf d) = 5 * d := by
  rw [blockOf_def]
  split_ifs with hd
  · simp only [msWt_cons, msWt_nil, msAtomWt_def, ofAABLevelColor_def]; omega
  · simp only [msWt_cons, msWt_nil, msAtomWt_def, ofAABLevelColor_def]; omega

/-- First element of `blockOf d`. -/
@[expose] def blockHead (d : ℕ) : ℕ × Fin 10 :=
  if d % 2 = 0 then (d / 2, ⟨4, by decide⟩) else (d / 2 + 1, ⟨0, by decide⟩)

/-- Second (last) element of `blockOf d`. -/
@[expose] def blockTail (d : ℕ) : ℕ × Fin 10 :=
  if d % 2 = 0 then (d / 2, ⟨2, by decide⟩) else (d / 2, ⟨7, by decide⟩)

theorem blockOf_eq_cons (d : ℕ) : blockOf d = [blockHead d, blockTail d] := by
  rw [blockOf_def, blockHead, blockTail]; split_ifs <;> rfl

/-- Tier rank of a code atom (always even: `4m`, `4m + 2`, or `4m + 4`). -/
@[expose] def atomRank (a : ℕ × Fin 10) : ℕ :=
  if a.2.1 ≤ 2 then 4 * a.1 else if a.2.1 ≤ 7 then 4 * a.1 + 2 else 4 * a.1 + 4

/-- Definitional unfolding of `Papers.arxiv_2207_12366.atomRank`. -/
theorem atomRank_def (a : ℕ × Fin 10) :
    atomRank a =
      if a.2.1 ≤ 2 then 4 * a.1 else if a.2.1 ≤ 7 then 4 * a.1 + 2 else 4 * a.1 + 4 :=
  rfl

/-- Tier rank of a gap index `d` (always odd: `2d + 1`), preventing ties with `atomRank`. -/
@[expose] def dsRank (d : ℕ) : ℕ := 2 * d + 1

/-- Definitional unfolding of `Papers.arxiv_2207_12366.dsRank`. -/
theorem dsRank_def (d : ℕ) : dsRank d = 2 * d + 1 := rfl

theorem atomRank_ne_dsRank (a : ℕ × Fin 10) (d : ℕ) : atomRank a ≠ dsRank d := by
  rw [atomRank_def, dsRank_def]; split_ifs <;> omega

theorem atomRank_le_of_msStep {a b : ℕ × Fin 10} (h : msStep a b) : atomRank a ≤ atomRank b := by
  rw [msStep_def] at h
  rw [atomRank_def, atomRank_def]
  rcases h with h1 | ⟨h1, h2⟩
  · split_ifs <;> omega
  · by_cases hp : aabIsPrimary a.2
    · rw [hp] at h2
      simp only [↓reduceIte, Fin.le_def] at h2
      split_ifs <;> omega
    · have hnp : aabIsPrimary a.2 = false := Bool.eq_false_iff.mpr hp
      rw [hnp] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at h2
      split_ifs <;> omega

theorem msStep_of_atomRank_lt {a b : ℕ × Fin 10} (h : atomRank a < atomRank b) : msStep a b := by
  rw [atomRank_def, atomRank_def] at h
  rw [msStep_def]
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨h1, ?_⟩
    by_cases hp : aabIsPrimary a.2 <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
    · rw [Fin.le_def]; split_ifs at h <;> omega
    · rw [Fin.lt_def]; split_ifs at h <;> omega
  · exfalso
    split_ifs at h <;> omega

/-- Interleave `ms` atoms with `blockOf d` gap blocks (`d ∈ dsPos`) in increasing tier order. -/
@[expose] def mergeTier : List (ℕ × Fin 10) → List ℕ → List (ℕ × Fin 10)
  | [], ds => ds.flatMap blockOf
  | ms, [] => ms
  | a :: ms', d :: ds' =>
    if atomRank a < dsRank d then a :: mergeTier ms' (d :: ds')
    else blockOf d ++ mergeTier (a :: ms') ds'
termination_by ms ds => ms.length + ds.length

/-- Peel contiguous `(0, 4) :: (0, 2)` zero-blocks immediately following `(0, 3)`. -/
@[expose] def peelZeroBlocks : List (ℕ × Fin 10) → List ℕ × List (ℕ × Fin 10)
  | a :: b :: t =>
    if a.1 = 0 ∧ a.2.1 = 4 ∧ b.1 = 0 ∧ b.2.1 = 2 then
      let r := peelZeroBlocks t
      (0 :: r.1, r.2)
    else ([], a :: b :: t)
  | l => ([], l)

/-- Peel `blockOf d` (`d ≥ 1`) pairs from a `konanMsStep`-chain back into `(ms, dsPos)`. -/
@[expose] def peelRest : List (ℕ × Fin 10) → List (ℕ × Fin 10) × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: t =>
    if a.2.1 = 0 ∧ b.2.1 = 7 ∧ a.1 = b.1 + 1 then
      let r := peelRest t
      (r.1, (2 * b.1 + 1) :: r.2)
    else if a.2.1 = 4 ∧ b.2.1 = 2 ∧ a.1 = b.1 ∧ 1 ≤ b.1 then
      let r := peelRest t
      (r.1, (2 * b.1) :: r.2)
    else
      let r := peelRest (b :: t)
      (a :: r.1, r.2)

/-- Inverse of `codeToKonanList`, peeling any leading `(0, 3)` + zero-blocks and then
`peelRest`. -/
@[expose] def konanToCodeList : List (ℕ × Fin 10) → List (ℕ × Fin 10) × List ℕ
  | [] => ([], [])
  | a :: rest =>
    if a.1 = 0 ∧ a.2.1 = 3 then
      let zr := peelZeroBlocks rest
      let pr := peelRest zr.2
      (a :: pr.1, zr.1 ++ pr.2)
    else peelRest (a :: rest)

/-- Forward map from an AAB code `(ms, ds)` to a Konan `m`-list by placing zero-blocks directly
after `(0, 3)` and tier-merging positive `d`-blocks with `ms`. -/
@[expose] def codeToKonanList (p : List (ℕ × Fin 10) × List ℕ) : List (ℕ × Fin 10) :=
  let zeros := p.2.takeWhile (· == 0)
  let dsPos := p.2.dropWhile (· == 0)
  if zeros = [] then mergeTier p.1 dsPos
  else match p.1 with
    | [] => zeros.flatMap blockOf ++ mergeTier [] dsPos
    | a :: msTail => a :: (zeros.flatMap blockOf ++ mergeTier msTail dsPos)

theorem konanMsStep_of_msStep {a b : ℕ × Fin 10} (h : msStep a b) : konanMsStep a b :=
  Or.inl h

theorem mergeTier_nil_left (ds : List ℕ) : mergeTier [] ds = ds.flatMap blockOf := by
  cases ds <;> simp [mergeTier]

@[simp]
theorem mergeTier_nil_right (ms : List (ℕ × Fin 10)) : mergeTier ms [] = ms := by
  cases ms <;> simp [mergeTier]

@[simp]
theorem mergeTier_length (ms : List (ℕ × Fin 10)) (ds : List ℕ) :
    (mergeTier ms ds).length = ms.length + 2 * ds.length := by
  match ms, ds with
  | [], ds =>
    induction ds with
    | nil => simp
    | cons d t ih =>
      rw [mergeTier_nil_left, List.flatMap_cons, List.length_append, blockOf_length]
      have ht := ih
      rw [mergeTier_nil_left] at ht
      simp only [List.length_nil, List.length_cons] at ht ⊢; omega
  | a :: ms', [] => simp
  | a :: ms', d :: ds' =>
    rw [mergeTier]
    split_ifs
    · have ih := mergeTier_length ms' (d :: ds')
      simp only [List.length_cons] at ih ⊢; omega
    · have ih := mergeTier_length (a :: ms') ds'
      simp only [List.length_append, blockOf_length, List.length_cons] at ih ⊢; omega
termination_by ms.length + ds.length

@[simp]
theorem msWt_mergeTier (ms : List (ℕ × Fin 10)) (ds : List ℕ) :
    msWt (mergeTier ms ds) = msWt ms + 5 * ds.sum := by
  match ms, ds with
  | [], ds =>
    induction ds with
    | nil => simp [msWt_nil]
    | cons d t ih =>
      rw [mergeTier_nil_left, List.flatMap_cons, msWt_append, msWt_blockOf]
      have ht := ih
      rw [mergeTier_nil_left] at ht
      simp only [msWt_nil, List.sum_cons] at ht ⊢; omega
  | a :: ms', [] => simp
  | a :: ms', d :: ds' =>
    rw [mergeTier]
    split_ifs
    · have ih := msWt_mergeTier ms' (d :: ds')
      rw [msWt_cons, ih, msWt_cons]; ring
    · have ih := msWt_mergeTier (a :: ms') ds'
      rw [msWt_append, msWt_blockOf, ih, List.sum_cons]; ring
termination_by ms.length + ds.length

private theorem msStep_atom_blockHead {a : ℕ × Fin 10} {d : ℕ}
    (hlt : atomRank a < dsRank d) : msStep a (blockHead d) := by
  rw [atomRank_def, dsRank_def] at hlt
  by_cases hmod : d % 2 = 0 <;> simp only [blockHead, hmod, ↓reduceIte] <;> rw [msStep_def]
  · by_cases ha : a.1 < d / 2
    · exact Or.inl ha
    · refine Or.inr ⟨by split_ifs at hlt <;> omega, ?_⟩
      have hle2 : a.2.1 ≤ 2 := by split_ifs at hlt <;> omega
      have hnp : aabIsPrimary a.2 = false := by
        rcases a with ⟨_, ⟨at', hat'⟩⟩; dsimp only at hle2 ⊢
        interval_cases at' <;> simp [aabIsPrimary_def] at *
      simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def]; omega
  · exact Or.inl (by split_ifs at hlt <;> omega)

private theorem msStep_blockTail_atom {d : ℕ} {a : ℕ × Fin 10}
    (hgt : dsRank d < atomRank a) : msStep (blockTail d) a := by
  rw [atomRank_def, dsRank_def] at hgt
  by_cases hmod : d % 2 = 0 <;> simp only [blockTail, hmod, ↓reduceIte] <;> rw [msStep_def]
  · by_cases ha : d / 2 < a.1
    · exact Or.inl ha
    · refine Or.inr ⟨by split_ifs at hgt <;> omega, ?_⟩
      have hnp : aabIsPrimary (⟨2, by decide⟩ : Fin 10) = false := by decide
      simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def]
      split_ifs at hgt <;> omega
  · by_cases ha : d / 2 < a.1
    · exact Or.inl ha
    · refine Or.inr ⟨by split_ifs at hgt <;> omega, ?_⟩
      have hnp : aabIsPrimary (⟨7, by decide⟩ : Fin 10) = false := by decide
      simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def]
      split_ifs at hgt <;> omega

private theorem msStep_blockTail_blockHead {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    msStep (blockTail d₁) (blockHead d₂) := by
  by_cases hm1 : d₁ % 2 = 0 <;> by_cases hm2 : d₂ % 2 = 0 <;>
    simp only [blockTail, blockHead, hm1, hm2, ↓reduceIte] <;> rw [msStep_def]
  · by_cases hlt : d₁ / 2 < d₂ / 2
    · exact Or.inl hlt
    · refine Or.inr ⟨by omega, ?_⟩
      have hnp : aabIsPrimary (⟨2, by decide⟩ : Fin 10) = false := by decide
      simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def]; decide
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)

private theorem konanMsStep_blockOf (d : ℕ) :
    konanMsStep (blockHead d) (blockTail d) := by
  dsimp only [blockHead, blockTail]
  rw [konanMsStep_def]
  split_ifs with hd
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem mergeTier_head? (ms : List (ℕ × Fin 10)) (ds : List ℕ) :
    (mergeTier ms ds).head? =
      match ms, ds with
      | [], [] => none
      | [], d :: _ => some (blockHead d)
      | a :: _, [] => some a
      | a :: _, d :: _ => if atomRank a < dsRank d then some a else some (blockHead d) := by
  cases ms with
  | nil =>
    cases ds with
    | nil => simp
    | cons d ds' => simp [mergeTier, blockOf_eq_cons]
  | cons a ms' =>
    cases ds with
    | nil => simp
    | cons d ds' =>
      by_cases h : atomRank a < dsRank d <;> simp [mergeTier, h, blockOf_eq_cons]

/-- `mergeTier ms ds` is a `konanMsStep`-chain whenever `ms` is `msStep`-pairwise and `ds` is
non-decreasing. -/
theorem mergeTier_isChain_konanMsStep (ms : List (ℕ × Fin 10)) (ds : List ℕ)
    (hms : ms.Pairwise msStep) (hds : ds.Pairwise (· ≤ ·)) :
    (mergeTier ms ds).IsChain konanMsStep := by
  match ms, ds with
  | [], [] => simp
  | [], d :: ds' =>
    have ih := mergeTier_isChain_konanMsStep [] ds' List.Pairwise.nil
      (List.pairwise_cons.mp hds).2
    rw [mergeTier, List.flatMap_cons, blockOf_eq_cons]
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    refine ⟨konanMsStep_blockOf d, ?_⟩
    cases ds' with
    | nil => simp
    | cons d₂ ds'' =>
      rw [← mergeTier_nil_left (d₂ :: ds'')]
      have hhd := mergeTier_head? [] (d₂ :: ds'')
      cases hmt : mergeTier [] (d₂ :: ds'') with
      | nil =>
        have hlen := mergeTier_length [] (d₂ :: ds'')
        rw [hmt] at hlen; simp at hlen
      | cons h t =>
        rw [hmt] at hhd ih
        simp only [List.head?_cons] at hhd
        obtain rfl := Option.some.inj hhd
        rw [List.isChain_cons_cons]
        exact ⟨Or.inl (msStep_blockTail_blockHead ((List.pairwise_cons.mp hds).1 d₂
          List.mem_cons_self)), ih⟩
  | a :: ms', [] =>
    rw [mergeTier_nil_right]
    exact ((isChain_iff_pairwise_of_trans msStep msStep_trans _).mpr hms).imp
      (fun {x y} h ↦ konanMsStep_of_msStep h)
  | a :: ms', d :: ds' =>
    rw [mergeTier]
    split_ifs with hlt
    · have ih := mergeTier_isChain_konanMsStep ms' (d :: ds') (List.pairwise_cons.mp hms).2 hds
      have hhd := mergeTier_head? ms' (d :: ds')
      cases hmt : mergeTier ms' (d :: ds') with
      | nil =>
        have hlen := mergeTier_length ms' (d :: ds')
        rw [hmt] at hlen; simp only [List.length_nil, List.length_cons] at hlen; omega
      | cons h t =>
        rw [hmt] at hhd ih
        simp only [List.head?_cons] at hhd
        rw [List.isChain_cons_cons]
        refine ⟨?_, ih⟩
        cases ms' with
        | nil =>
          obtain rfl := Option.some.inj hhd
          exact Or.inl (msStep_atom_blockHead hlt)
        | cons b ms'' =>
          dsimp only at hhd
          split_ifs at hhd
          · obtain rfl := Option.some.inj hhd
            exact Or.inl ((List.pairwise_cons.mp hms).1 h List.mem_cons_self)
          · obtain rfl := Option.some.inj hhd
            exact Or.inl (msStep_atom_blockHead hlt)
    · have hgt : dsRank d < atomRank a :=
        lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm (atomRank_ne_dsRank a d))
      have ih := mergeTier_isChain_konanMsStep (a :: ms') ds' hms (List.pairwise_cons.mp hds).2
      rw [blockOf_eq_cons]
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      refine ⟨konanMsStep_blockOf d, ?_⟩
      have hhd := mergeTier_head? (a :: ms') ds'
      cases hmt : mergeTier (a :: ms') ds' with
      | nil =>
        have hlen := mergeTier_length (a :: ms') ds'
        rw [hmt] at hlen; simp only [List.length_nil, List.length_cons] at hlen; omega
      | cons h t =>
        rw [hmt] at hhd ih
        simp only [List.head?_cons] at hhd
        rw [List.isChain_cons_cons]
        refine ⟨?_, ih⟩
        cases ds' with
        | nil =>
          obtain rfl := Option.some.inj hhd
          exact Or.inl (msStep_blockTail_atom hgt)
        | cons d₂ ds'' =>
          dsimp only at hhd
          split_ifs at hhd
          · obtain rfl := Option.some.inj hhd
            exact Or.inl (msStep_blockTail_atom hgt)
          · obtain rfl := Option.some.inj hhd
            exact Or.inl (msStep_blockTail_blockHead ((List.pairwise_cons.mp hds).1 d₂
              List.mem_cons_self))
termination_by ms.length + ds.length

/-! ### `peelRest` Inductive Structure & Mutual Inverses with `mergeTier` -/

/-- Local pattern-avoidance predicate needed for `peelRest` to invert `mergeTier`. -/
@[expose] def NoBadTriple : List (ℕ × Fin 10) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t =>
    ¬ (a = (0, ⟨4, by decide⟩) ∧ b = (0, ⟨2, by decide⟩)) ∧
      (match t with
      | [] => True
      | c :: _ =>
        ¬ ((a.2.1 = 8 ∨ a.2.1 = 9) ∧ b.1 = a.1 + 1 ∧ b.2.1 = 0 ∧ c.1 = a.1 ∧ c.2.1 = 7) ∧
        ¬ (1 ≤ a.1 ∧ a.2.1 = 3 ∧ b.1 = a.1 ∧ b.2.1 = 4 ∧ c.1 = a.1 ∧ c.2.1 = 2)) ∧
      NoBadTriple (b :: t)

theorem NoBadTriple.tail {a : ℕ × Fin 10} {t : List (ℕ × Fin 10)} (h : NoBadTriple (a :: t)) :
    NoBadTriple t := by
  cases t with
  | nil => trivial
  | cons b t' => exact h.2.2

/-- Recognize whether `l` begins with a `blockOf d` (`d ≥ 1`) pair and return `some d`. -/
@[expose] def isBlockHead : List (ℕ × Fin 10) → Option ℕ
  | a :: b :: _ =>
    if a.2.1 = 0 ∧ b.2.1 = 7 ∧ a.1 = b.1 + 1 then some (2 * b.1 + 1)
    else if a.2.1 = 4 ∧ b.2.1 = 2 ∧ a.1 = b.1 ∧ 1 ≤ b.1 then some (2 * b.1)
    else none
  | _ => none

private theorem blockHead_step_bounds {b : ℕ × Fin 10} {d : ℕ}
    (hb : b = blockTail d) (t : List (ℕ × Fin 10))
    (hc_bt : (b :: t).IsChain konanMsStep)
    (ih_ms : (peelRest t).1.Pairwise msStep)
    (ih_bnd : match isBlockHead t with
      | some d' => (∀ x ∈ (peelRest t).1, dsRank d' < atomRank x) ∧ ∀ d'' ∈ (peelRest t).2, d' ≤ d''
      | none => match t.head? with
        | none => (peelRest t).1 = [] ∧ (peelRest t).2 = []
        | some c => (peelRest t).1.head? = some c ∧ ∀ d' ∈ (peelRest t).2, atomRank c < dsRank d') :
    (∀ x ∈ (peelRest t).1, dsRank d < atomRank x) ∧ (∀ d' ∈ (peelRest t).2, d ≤ d') := by
  cases t with
  | nil =>
    simp only [isBlockHead, List.head?_nil] at ih_bnd
    rw [ih_bnd.1, ih_bnd.2]; simp
  | cons c t' =>
    have hbc_lt : dsRank d < atomRank c := by
      have hc' := (List.isChain_cons_cons.mp hc_bt).1
      rw [konanMsStep_def] at hc'
      by_cases hm : d % 2 = 0
      · simp only [blockTail, hm, ↓reduceIte] at hb
        subst hb
        rcases hc' with hs | ⟨_, h0, _⟩ | ⟨_, h4, _⟩
        · rw [msStep_def] at hs; rw [dsRank_def, atomRank_def]
          rcases hs with hlt | ⟨heq, hcol⟩
          · split_ifs <;> omega
          · have hnp : aabIsPrimary (⟨2, by decide⟩ : Fin 10) = false := by decide
            simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
            split_ifs <;> omega
        · simp at h0
        · simp at h4
      · simp only [blockTail, hm, ↓reduceIte] at hb
        subst hb
        rcases hc' with hs | ⟨_, h0, _⟩ | ⟨_, h4, _⟩
        · rw [msStep_def] at hs; rw [dsRank_def, atomRank_def]
          rcases hs with hlt | ⟨heq, hcol⟩
          · split_ifs <;> omega
          · have hnp : aabIsPrimary (⟨7, by decide⟩ : Fin 10) = false := by decide
            simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
            split_ifs <;> omega
        · simp at h0
        · simp at h4
    cases hbh_t : isBlockHead (c :: t') with
    | none =>
      rw [hbh_t, List.head?_cons] at ih_bnd
      have hcb_ds : ∀ d' ∈ (peelRest (c :: t')).2, d ≤ d' := fun d' hd' ↦ by
        have := lt_trans hbc_lt (ih_bnd.2 d' hd')
        rw [dsRank_def, dsRank_def] at this; omega
      refine ⟨fun x hx ↦ ?_, hcb_ds⟩
      cases hms_t : (peelRest (c :: t')).1 with
      | nil => rw [hms_t] at ih_bnd; simp at ih_bnd
      | cons y ys =>
        rw [hms_t, List.head?_cons] at ih_bnd
        obtain rfl := Option.some.inj ih_bnd.1
        rw [hms_t, List.mem_cons] at hx
        rcases hx with rfl | hys
        · exact hbc_lt
        · have hpw := (List.pairwise_cons.mp (hms_t ▸ ih_ms)).1 x hys
          exact lt_of_lt_of_le hbc_lt (atomRank_le_of_msStep hpw)
    | some d' =>
      rw [hbh_t] at ih_bnd
      have hdle : d ≤ d' := by
        cases t' with
        | nil => simp [isBlockHead] at hbh_t
        | cons c2 t'' =>
          have hc' := (List.isChain_cons_cons.mp hc_bt).1
          rw [konanMsStep_def] at hc'
          have hbc : msStep b c := by
            rcases hc' with hs | ⟨_, h0, _⟩ | ⟨_, h4, _⟩
            · exact hs
            · rw [hb, blockTail] at h0; split_ifs at h0
            · rw [hb, blockTail] at h4; split_ifs at h4 <;> simp at h4
          dsimp only [isBlockHead] at hbh_t
          by_cases hm : d % 2 = 0
          · simp only [blockTail, hm, ↓reduceIte] at hb
            subst hb; rw [msStep_def] at hbc
            have hnp : aabIsPrimary (⟨2, by decide⟩ : Fin 10) = false := by decide
            split_ifs at hbh_t with h1t h2t
            · obtain rfl := Option.some.inj hbh_t
              rcases hbc with hlt | ⟨heq, hcol⟩
              · omega
              · simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol; omega
            · obtain rfl := Option.some.inj hbh_t
              rcases hbc with hlt | ⟨heq, hcol⟩
              · omega
              · simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol; omega
          · simp only [blockTail, hm, ↓reduceIte] at hb
            subst hb; rw [msStep_def] at hbc
            have hnp : aabIsPrimary (⟨7, by decide⟩ : Fin 10) = false := by decide
            split_ifs at hbh_t with h1t h2t
            · obtain rfl := Option.some.inj hbh_t
              rcases hbc with hlt | ⟨heq, hcol⟩
              · omega
              · simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol; omega
            · obtain rfl := Option.some.inj hbh_t
              rcases hbc with hlt | ⟨heq, hcol⟩
              · omega
              · simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol; omega
      exact ⟨fun x hx ↦ lt_of_le_of_lt (by rw [dsRank_def, dsRank_def]; omega) (ih_bnd.1 x hx),
        fun d'' hd'' ↦ le_trans hdle (ih_bnd.2 d'' hd'')⟩

private theorem peelRest_props_aux :
    ∀ n : ℕ, ∀ l : List (ℕ × Fin 10), l.length ≤ n →
      l.IsChain konanMsStep → NoBadTriple l →
      (peelRest l).1.Pairwise msStep ∧ (peelRest l).2.Pairwise (· ≤ ·) ∧
        (∀ d ∈ (peelRest l).2, 1 ≤ d) ∧
        (match isBlockHead l with
        | some d => (∀ x ∈ (peelRest l).1, dsRank d < atomRank x) ∧
            (∀ d' ∈ (peelRest l).2, d ≤ d')
        | none => match l.head? with
          | none => (peelRest l).1 = [] ∧ (peelRest l).2 = []
          | some a => (peelRest l).1.head? = some a ∧
              ∀ d' ∈ (peelRest l).2, atomRank a < dsRank d') ∧
        mergeTier (peelRest l).1 (peelRest l).2 = l := by
  intro n
  induction n with
  | zero =>
    intro l hl _ _
    cases l with
    | nil => simp [peelRest, isBlockHead]
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l hl hc hnb
    cases l with
    | nil => simp [peelRest, isBlockHead]
    | cons a l' =>
      cases l' with
      | nil => simp [peelRest, isBlockHead]
      | cons b t =>
        have hc_bt : (b :: t).IsChain konanMsStep := (List.isChain_cons_cons.mp hc).2
        have hc_ab : konanMsStep a b := (List.isChain_cons_cons.mp hc).1
        have hnb_bt : NoBadTriple (b :: t) := hnb.tail
        by_cases h1 : a.2.1 = 0 ∧ b.2.1 = 7 ∧ a.1 = b.1 + 1
        · have ht_ch : t.IsChain konanMsStep := by
            cases t with | nil => exact .nil | cons _ _ => exact (List.isChain_cons_cons.mp hc_bt).2
          have iht := ih t (by simp only [List.length_cons] at hl; omega) ht_ch hnb_bt.tail
          rcases iht with ⟨ih_ms, ih_ds, ih_pos, ih_bnd, ih_mt⟩
          have hpeel : peelRest (a :: b :: t) =
              ((peelRest t).1, (2 * b.1 + 1) :: (peelRest t).2) := by
            simp [peelRest, h1]
          have hbh : isBlockHead (a :: b :: t) = some (2 * b.1 + 1) := by
            simp [isBlockHead, h1]
          have hb_eq : b = blockTail (2 * b.1 + 1) := by
            dsimp only [blockTail]; rw [ite_eq_right (by omega)]
            exact Prod.ext (by omega) (Fin.ext (by dsimp; omega))
          have hblock : [a, b] = blockOf (2 * b.1 + 1) := by
            rw [blockOf_def, ite_eq_right (by omega)]
            simp only [List.cons.injEq, Prod.ext_iff, Fin.ext_iff, and_true]
            exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
          have hbounds := blockHead_step_bounds hb_eq t hc_bt ih_ms ih_bnd
          rw [hpeel, hbh]
          refine ⟨ih_ms, List.pairwise_cons.mpr ⟨hbounds.2, ih_ds⟩, fun d hd ↦ ?_,
            ⟨hbounds.1, fun d' hd' ↦ by
              rcases List.mem_cons.mp hd' with rfl | hd''
              · exact le_rfl
              · exact hbounds.2 d' hd''⟩, ?_⟩
          · rcases List.mem_cons.mp hd with rfl | hd'
            · omega
            · exact ih_pos d hd'
          · cases hms_t : (peelRest t).1 with
            | nil =>
              simp only [mergeTier, List.flatMap_cons]
              rw [← hblock, List.cons_append, List.cons_append, List.nil_append,
                ← mergeTier_nil_left]
              congr 2; simpa [hms_t] using ih_mt
            | cons x xs =>
              have hnot : ¬ atomRank x < dsRank (2 * b.1 + 1) :=
                Nat.not_lt_of_ge (Nat.le_of_lt (hbounds.1 x (hms_t ▸ List.mem_cons_self)))
              rw [mergeTier, ite_eq_right hnot, ← hblock]
              simp only [List.cons_append, List.nil_append]
              congr 2; simpa [hms_t] using ih_mt
        · by_cases h2 : a.2.1 = 4 ∧ b.2.1 = 2 ∧ a.1 = b.1 ∧ 1 ≤ b.1
          · have ht_ch : t.IsChain konanMsStep := by
              cases t with
              | nil => exact .nil
              | cons _ _ => exact (List.isChain_cons_cons.mp hc_bt).2
            have iht := ih t (by simp only [List.length_cons] at hl; omega) ht_ch hnb_bt.tail
            rcases iht with ⟨ih_ms, ih_ds, ih_pos, ih_bnd, ih_mt⟩
            have hpeel : peelRest (a :: b :: t) =
                ((peelRest t).1, (2 * b.1) :: (peelRest t).2) := by
              rw [peelRest, ite_eq_right h1, ite_eq_left h2]
            have hbh : isBlockHead (a :: b :: t) = some (2 * b.1) := by
              rw [isBlockHead, ite_eq_right h1, ite_eq_left h2]
            have hb_eq : b = blockTail (2 * b.1) := by
              dsimp only [blockTail]; rw [ite_eq_left (by omega)]
              exact Prod.ext (by omega) (Fin.ext (by dsimp; omega))
            have hblock : [a, b] = blockOf (2 * b.1) := by
              rw [blockOf_def, ite_eq_left (by omega)]
              simp only [List.cons.injEq, Prod.ext_iff, Fin.ext_iff, and_true]
              exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
            have hbounds := blockHead_step_bounds hb_eq t hc_bt ih_ms ih_bnd
            rw [hpeel, hbh]
            refine ⟨ih_ms, List.pairwise_cons.mpr ⟨hbounds.2, ih_ds⟩, fun d hd ↦ ?_,
              ⟨hbounds.1, fun d' hd' ↦ by
                rcases List.mem_cons.mp hd' with rfl | hd''
                · exact le_rfl
                · exact hbounds.2 d' hd''⟩, ?_⟩
            · rcases List.mem_cons.mp hd with rfl | hd'
              · omega
              · exact ih_pos d hd'
            · cases hms_t : (peelRest t).1 with
              | nil =>
                simp only [mergeTier, List.flatMap_cons]
                rw [← hblock, List.cons_append, List.cons_append, List.nil_append,
                  ← mergeTier_nil_left]
                congr 2; simpa [hms_t] using ih_mt
              | cons x xs =>
                have hnot : ¬ atomRank x < dsRank (2 * b.1) :=
                  Nat.not_lt_of_ge (Nat.le_of_lt (hbounds.1 x (hms_t ▸ List.mem_cons_self)))
                rw [mergeTier, ite_eq_right hnot, ← hblock]
                simp only [List.cons_append, List.nil_append]
                congr 2; simpa [hms_t] using ih_mt
          · have ihbt := ih (b :: t) (by simp only [List.length_cons] at hl ⊢; omega) hc_bt hnb_bt
            rcases ihbt with ⟨ih_ms, ih_ds, ih_pos, ih_bnd, ih_mt⟩
            have hpeel : peelRest (a :: b :: t) =
                (a :: (peelRest (b :: t)).1, (peelRest (b :: t)).2) := by
              rw [peelRest, ite_eq_right h1, ite_eq_right h2]
            have hbh : isBlockHead (a :: b :: t) = none := by
              rw [isBlockHead, ite_eq_right h1, ite_eq_right h2]
            have hab : msStep a b := by
              rw [konanMsStep_def] at hc_ab
              rcases hc_ab with hs | ⟨heq, h0, h7⟩ | ⟨heq, h4, h2'⟩
              · exact hs
              · exact absurd ⟨h0, h7, heq⟩ h1
              · by_cases hb1 : 1 ≤ b.1
                · exact absurd ⟨h4, h2', heq, hb1⟩ h2
                · exfalso
                  exact hnb.1 ⟨Prod.ext (by omega) (Fin.ext h4), Prod.ext (by omega) (Fin.ext h2')⟩
            have hbounds : (∀ x ∈ (peelRest (b :: t)).1, msStep a x) ∧
                (∀ d' ∈ (peelRest (b :: t)).2, atomRank a < dsRank d') := by
              cases hbh_bt : isBlockHead (b :: t) with
              | none =>
                rw [hbh_bt, List.head?_cons] at ih_bnd
                have had : ∀ d' ∈ (peelRest (b :: t)).2, atomRank a < dsRank d' := fun d' hd' ↦
                  lt_of_le_of_lt (atomRank_le_of_msStep hab) (ih_bnd.2 d' hd')
                refine ⟨fun x hx ↦ ?_, had⟩
                cases hms_bt : (peelRest (b :: t)).1 with
                | nil => rw [hms_bt] at ih_bnd; simp at ih_bnd
                | cons y ys =>
                  rw [hms_bt, List.head?_cons] at ih_bnd
                  obtain rfl := Option.some.inj ih_bnd.1
                  rw [hms_bt, List.mem_cons] at hx
                  rcases hx with rfl | hys
                  · exact hab
                  · exact msStep_trans hab ((List.pairwise_cons.mp (hms_bt ▸ ih_ms)).1 x hys)
              | some d' =>
                rw [hbh_bt] at ih_bnd
                have had' : atomRank a < dsRank d' := by
                  cases t with
                  | nil => simp [isBlockHead] at hbh_bt
                  | cons c t' =>
                    have hno := hnb.2.1
                    dsimp only at hno
                    dsimp only [isBlockHead] at hbh_bt
                    rw [msStep_def] at hab
                    rw [atomRank_def, dsRank_def]
                    split_ifs at hbh_bt with h1b h2b
                    · obtain rfl := Option.some.inj hbh_bt
                      rcases hab with hlt | ⟨heq, hcol⟩
                      · by_cases haq : a.1 < c.1
                        · split_ifs <;> omega
                        · have ha_ne : ¬ (a.2.1 = 8 ∨ a.2.1 = 9) := fun h89 ↦
                            hno.1 ⟨h89, by omega, h1b.1, by omega, h1b.2.1⟩
                          split_ifs <;> omega
                      · exfalso
                        have hb0 : b.2 = ⟨0, by decide⟩ := Fin.ext h1b.1
                        rw [hb0] at hcol
                        by_cases hp : aabIsPrimary a.2
                        · simp only [hp, ↓reduceIte, Fin.le_def] at hcol
                          rcases a with ⟨_, ⟨at', hat'⟩⟩; dsimp only at hp hcol
                          interval_cases at'; simp [aabIsPrimary_def] at hp
                        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol; omega
                    · obtain rfl := Option.some.inj hbh_bt
                      rcases hab with hlt | ⟨heq, hcol⟩
                      · split_ifs <;> omega
                      · have ha_ne4 : a.2.1 ≠ 4 := fun h4 ↦ by
                          have ha4 : a.2 = ⟨4, by decide⟩ := Fin.ext h4
                          have hnp : aabIsPrimary a.2 = false := by rw [ha4]; decide
                          simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
                          omega
                        have ha_ne3 : a.2.1 ≠ 3 := fun h3 ↦
                          hno.2 ⟨by omega, h3, by omega, h2b.1, by omega, h2b.2.1⟩
                        by_cases hp : aabIsPrimary a.2
                        · simp only [hp, ↓reduceIte, Fin.le_def] at hcol
                          rcases a with ⟨_, ⟨at', hat'⟩⟩; dsimp only at hp hcol ha_ne3
                          interval_cases at' <;> simp [aabIsPrimary_def] at hp <;> omega
                        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
                          split_ifs <;> omega
                refine ⟨fun x hx ↦ msStep_of_atomRank_lt (lt_trans had' (ih_bnd.1 x hx)),
                  fun d'' hd'' ↦ lt_of_lt_of_le had' (by
                    have := ih_bnd.2 d'' hd''; rw [dsRank_def, dsRank_def]; omega)⟩
            rw [hpeel, hbh, List.head?_cons]
            refine ⟨List.pairwise_cons.mpr ⟨hbounds.1, ih_ms⟩, ih_ds, ih_pos,
              ⟨rfl, hbounds.2⟩, ?_⟩
            cases hds_bt : (peelRest (b :: t)).2 with
            | nil =>
              simp only [mergeTier_nil_right]
              rw [hds_bt, mergeTier_nil_right] at ih_mt
              exact congrArg (a :: ·) ih_mt
            | cons d'' ds'' =>
              have hlt : atomRank a < dsRank d'' := hbounds.2 d'' (hds_bt ▸ List.mem_cons_self)
              rw [mergeTier, ite_eq_left hlt]
              congr 1; simpa [hds_bt] using ih_mt

/-- Exact properties of `peelRest` and `mergeTier (peelRest l).1 (peelRest l).2 = l`. -/
theorem peelRest_props {l : List (ℕ × Fin 10)} (hc : l.IsChain konanMsStep) (hnb : NoBadTriple l) :
    (peelRest l).1.Pairwise msStep ∧ (peelRest l).2.Pairwise (· ≤ ·) ∧
      (∀ d ∈ (peelRest l).2, 1 ≤ d) ∧
      (match isBlockHead l with
      | some d =>
        (∀ x ∈ (peelRest l).1, dsRank d < atomRank x) ∧ (∀ d' ∈ (peelRest l).2, d ≤ d')
      | none => match l.head? with
        | none => (peelRest l).1 = [] ∧ (peelRest l).2 = []
        | some a => (peelRest l).1.head? = some a ∧
            ∀ d' ∈ (peelRest l).2, atomRank a < dsRank d') ∧
      mergeTier (peelRest l).1 (peelRest l).2 = l :=
  peelRest_props_aux l.length l le_rfl hc hnb

private theorem peelRest_mergeTier_aux :
    ∀ n : ℕ, ∀ (ms : List (ℕ × Fin 10)) (ds : List ℕ),
      ms.length + ds.length ≤ n → ms.Pairwise msStep → ds.Pairwise (· ≤ ·) →
      (∀ d ∈ ds, 1 ≤ d) → peelRest (mergeTier ms ds) = (ms, ds) := by
  intro n
  induction n with
  | zero =>
    intro ms ds hn _ _ _
    cases ms <;> cases ds <;> simp at hn ⊢; simp [peelRest]
  | succ n ih =>
    intro ms ds hn hms hds hdpos
    cases ds with
    | nil =>
      rw [mergeTier_nil_right]
      induction ms with
      | nil => simp [peelRest]
      | cons a ms' ihms =>
        cases ms' with
        | nil => simp [peelRest]
        | cons b ms'' =>
          have hab := (List.pairwise_cons.mp hms).1 b List.mem_cons_self
          have hnot1 : ¬ (a.2.1 = 0 ∧ b.2.1 = 7 ∧ a.1 = b.1 + 1) := fun h ↦ by
            rw [msStep_def] at hab; rcases hab with hlt | ⟨heq, _⟩ <;> omega
          have hnot2 : ¬ (a.2.1 = 4 ∧ b.2.1 = 2 ∧ a.1 = b.1 ∧ 1 ≤ b.1) := fun h ↦ by
            rw [msStep_def] at hab; rcases hab with hlt | ⟨_, hcol⟩
            · omega
            · have ha4 : a.2 = ⟨4, by decide⟩ := Fin.ext h.1
              have hnp : aabIsPrimary a.2 = false := by rw [ha4]; decide
              rw [hnp] at hcol
              simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol; omega
          rw [peelRest, ite_eq_right hnot1, ite_eq_right hnot2,
            ihms (List.pairwise_cons.mp hms).2 (by simp only [List.length_cons] at hn ⊢; omega)]
    | cons d ds' =>
      cases ms with
      | nil =>
        have hih := ih [] ds' (by simp only [List.length_cons, List.length_nil] at hn ⊢; omega)
          .nil (List.pairwise_cons.mp hds).2 fun u hu ↦ hdpos u (List.mem_cons_of_mem _ hu)
        rw [mergeTier, List.flatMap_cons, blockOf_def]
        have hd1 : 1 ≤ d := hdpos d List.mem_cons_self
        split_ifs with hmod
        · simp only [List.cons_append, List.nil_append]
          rw [peelRest, ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl, rfl, by omega⟩,
            ← mergeTier_nil_left, hih]
          exact Prod.ext rfl (congrArg (· :: ds') (by omega))
        · simp only [List.cons_append, List.nil_append]
          rw [peelRest, ite_eq_left ⟨rfl, rfl, rfl⟩, ← mergeTier_nil_left, hih]
          exact Prod.ext rfl (congrArg (· :: ds') (by omega))
      | cons a ms' =>
        rw [mergeTier]
        split_ifs with hlt
        · have hih := ih ms' (d :: ds') (by simp only [List.length_cons] at hn ⊢; omega)
            (List.pairwise_cons.mp hms).2 hds hdpos
          have hhd := mergeTier_head? ms' (d :: ds')
          cases hmt : mergeTier ms' (d :: ds') with
          | nil =>
            have hlen := mergeTier_length ms' (d :: ds')
            rw [hmt] at hlen; simp only [List.length_nil, List.length_cons] at hlen; omega
          | cons b t =>
            rw [hmt] at hhd hih
            simp only [List.head?_cons] at hhd
            have hnot1 : ¬ (a.2.1 = 0 ∧ b.2.1 = 7 ∧ a.1 = b.1 + 1) := by
              cases ms' with
              | nil =>
                obtain rfl := Option.some.inj hhd
                dsimp only [blockHead]; split_ifs <;> simp
              | cons c ms'' =>
                dsimp only at hhd
                split_ifs at hhd
                · obtain rfl := Option.some.inj hhd
                  have hac := (List.pairwise_cons.mp hms).1 b List.mem_cons_self
                  intro h; rw [msStep_def] at hac; rcases hac with h1 | ⟨h1, _⟩ <;> omega
                · obtain rfl := Option.some.inj hhd
                  dsimp only [blockHead]; split_ifs <;> simp
            have hnot2 : ¬ (a.2.1 = 4 ∧ b.2.1 = 2 ∧ a.1 = b.1 ∧ 1 ≤ b.1) := by
              cases ms' with
              | nil =>
                obtain rfl := Option.some.inj hhd
                dsimp only [blockHead]; split_ifs <;> simp
              | cons c ms'' =>
                dsimp only at hhd
                split_ifs at hhd
                · obtain rfl := Option.some.inj hhd
                  have hac := (List.pairwise_cons.mp hms).1 b List.mem_cons_self
                  intro h; rw [msStep_def] at hac; rcases hac with h1 | ⟨_, hcol⟩
                  · omega
                  · have ha4 : a.2 = ⟨4, by decide⟩ := Fin.ext h.1
                    have hnp : aabIsPrimary a.2 = false := by rw [ha4]; decide
                    rw [hnp] at hcol
                    simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol; omega
                · obtain rfl := Option.some.inj hhd
                  dsimp only [blockHead]; split_ifs <;> simp
            rw [peelRest, ite_eq_right hnot1, ite_eq_right hnot2, hih]
        · have hih := ih (a :: ms') ds' (by simp only [List.length_cons] at hn ⊢; omega)
            hms (List.pairwise_cons.mp hds).2 fun u hu ↦ hdpos u (List.mem_cons_of_mem _ hu)
          have hd1 : 1 ≤ d := hdpos d List.mem_cons_self
          rw [blockOf_def]
          split_ifs with hmod
          · simp only [List.cons_append, List.nil_append]
            rw [peelRest, ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl, rfl, by omega⟩, hih]
            exact Prod.ext rfl (congrArg (· :: ds') (by omega))
          · simp only [List.cons_append, List.nil_append]
            rw [peelRest, ite_eq_left ⟨rfl, rfl, rfl⟩, hih]
            exact Prod.ext rfl (congrArg (· :: ds') (by omega))

/-- `peelRest` left-inverts `mergeTier` on valid `(ms, dsPos)` inputs. -/
theorem peelRest_mergeTier {ms : List (ℕ × Fin 10)} {ds : List ℕ}
    (hms : ms.Pairwise msStep) (hds : ds.Pairwise (· ≤ ·)) (hdpos : ∀ d ∈ ds, 1 ≤ d) :
    peelRest (mergeTier ms ds) = (ms, ds) :=
  peelRest_mergeTier_aux (ms.length + ds.length) ms ds le_rfl hms hds hdpos

@[simp]
theorem konanMsToKt_nil (off : ℕ) : konanMsToKt off [] = [] := rfl

@[simp]
theorem konanMsToKt_cons (off : ℕ) (a : ℕ × Fin 10) (t : List (ℕ × Fin 10)) :
    konanMsToKt off (a :: t) = (a.1 + off, a.2) :: konanMsToKt (off + 1) t := rfl

@[simp]
theorem konanKtToMs_nil (off : ℕ) : konanKtToMs off [] = [] := rfl

@[simp]
theorem konanKtToMs_cons (off : ℕ) (a : ℕ × Fin 10) (t : List (ℕ × Fin 10)) :
    konanKtToMs off (a :: t) = (a.1 - off, a.2) :: konanKtToMs (off + 1) t := rfl

/-- Definitional unfolding of `Papers.arxiv_2207_12366.blockHead`. -/
theorem blockHead_def (d : ℕ) :
    blockHead d = if d % 2 = 0 then (d / 2, ⟨4, by decide⟩) else (d / 2 + 1, ⟨0, by decide⟩) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2207_12366.blockTail`. -/
theorem blockTail_def (d : ℕ) :
    blockTail d = if d % 2 = 0 then (d / 2, ⟨2, by decide⟩) else (d / 2, ⟨7, by decide⟩) :=
  rfl

/-- Definitional equation for `Papers.arxiv_2207_12366.mergeTier` on two `cons` lists. -/
theorem mergeTier_cons_cons (a : ℕ × Fin 10) (ms' : List (ℕ × Fin 10)) (d : ℕ) (ds' : List ℕ) :
    mergeTier (a :: ms') (d :: ds') =
      if atomRank a < dsRank d then a :: mergeTier ms' (d :: ds')
      else blockOf d ++ mergeTier (a :: ms') ds' := by
  rw [mergeTier]

@[simp]
theorem peelZeroBlocks_nil : peelZeroBlocks [] = ([], []) := rfl

@[simp]
theorem peelZeroBlocks_singleton (a : ℕ × Fin 10) : peelZeroBlocks [a] = ([], [a]) := rfl

/-- Definitional equation for `Papers.arxiv_2207_12366.peelZeroBlocks` on `a :: b :: t`. -/
theorem peelZeroBlocks_cons_cons (a b : ℕ × Fin 10) (t : List (ℕ × Fin 10)) :
    peelZeroBlocks (a :: b :: t) =
      if a.1 = 0 ∧ a.2.1 = 4 ∧ b.1 = 0 ∧ b.2.1 = 2 then
        let r := peelZeroBlocks t
        (0 :: r.1, r.2)
      else ([], a :: b :: t) :=
  rfl

@[simp]
theorem isBlockHead_nil : isBlockHead [] = none := rfl

@[simp]
theorem isBlockHead_singleton (a : ℕ × Fin 10) : isBlockHead [a] = none := rfl

/-- Definitional equation for `Papers.arxiv_2207_12366.isBlockHead` on `a :: b :: t`. -/
theorem isBlockHead_cons_cons (a b : ℕ × Fin 10) (t : List (ℕ × Fin 10)) :
    isBlockHead (a :: b :: t) =
      if a.2.1 = 0 ∧ b.2.1 = 7 ∧ a.1 = b.1 + 1 then some (2 * b.1 + 1)
      else if a.2.1 = 4 ∧ b.2.1 = 2 ∧ a.1 = b.1 ∧ 1 ≤ b.1 then some (2 * b.1)
      else none :=
  rfl

@[simp]
theorem konanToCodeList_nil : konanToCodeList [] = ([], []) := rfl

/-- Definitional equation for `Papers.arxiv_2207_12366.konanToCodeList` on `a :: rest`. -/
theorem konanToCodeList_cons (a : ℕ × Fin 10) (rest : List (ℕ × Fin 10)) :
    konanToCodeList (a :: rest) =
      if a.1 = 0 ∧ a.2.1 = 3 then
        let zr := peelZeroBlocks rest
        let pr := peelRest zr.2
        (a :: pr.1, zr.1 ++ pr.2)
      else peelRest (a :: rest) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2207_12366.codeToKonanList`. -/
theorem codeToKonanList_def (ms : List (ℕ × Fin 10)) (ds : List ℕ) :
    codeToKonanList (ms, ds) =
      let zeros := ds.takeWhile (· == 0)
      let dsPos := ds.dropWhile (· == 0)
      if zeros = [] then mergeTier ms dsPos
      else match ms with
        | [] => zeros.flatMap blockOf ++ mergeTier [] dsPos
        | a :: msTail => a :: (zeros.flatMap blockOf ++ mergeTier msTail dsPos) :=
  rfl

end Papers.arxiv_2207_12366
