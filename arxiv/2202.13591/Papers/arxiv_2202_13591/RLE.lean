module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Kouta Okabe, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, "Minimal Absent Words on Run-Length Encoded Strings",
   arXiv:2202.13591, https://arxiv.org/abs/2202.13591. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Infix

/-!
# Run-Length Encoding and RLE Substring Characterizations

This module provides the run-length encoding (`rle`, `expandRLE`, `IsValidRLE`, `rleSize`) for
Section 2.2 of Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`, `main.tex:225-243`),
together with exact characterizations of substring occurrences via run indices.

## Main definitions

- `rle`: run-length encoding of a list into maximal constant runs `(a, p)`.
- `expandRLE`: expansion of a list of `(a, p)` runs back into characters.
- `IsValidRLE`: positive run lengths with distinct adjacent characters.
- `rleSize`: number of runs `R(w) = (rle w).length`.
- `runStart`: starting character index of run `idx` in `expandRLE rs`.

## Main results

- `expandRLE_rle`, `isValidRLE_rle`, `rle_expandRLE`: bijection between lists and valid RLEs.
- `replicate_isPrefix_drop_expandRLE_iff`, `isInfix_expandRLE_single_iff`: single-run substring
  characterization.
- `expandRLE_isPrefix_drop_expandRLE_iff`, `isInfix_expandRLE_ge_two_iff`: multi-run prefix and
  substring characterizations in terms of matching run windows.
-/

public section

namespace Papers.arxiv_2202_13591

/-- Run-length encoding of a list, collapsing each maximal consecutive run of equal characters
into a pair `(a, p)` with `p ≥ 1`. -/
@[expose] def rle {β : Type*} [DecidableEq β] : List β → List (β × ℕ)
  | [] => []
  | a :: xs =>
    match rle xs with
    | [] => [(a, 1)]
    | (b, p) :: rest => if a = b then (b, p + 1) :: rest else (a, 1) :: (b, p) :: rest

/-- Expansion of a run-length encoding `rs` into the underlying list of characters. -/
@[expose] def expandRLE {γ : Type*} (rs : List (γ × ℕ)) : List γ :=
  rs.flatMap fun p => List.replicate p.2 p.1

/-- A run-length encoding `rs` is valid if every run has exponent `≥ 1` and adjacent runs carry
distinct characters. -/
structure IsValidRLE {γ : Type*} (rs : List (γ × ℕ)) : Prop where
  /-- Every run has exponent at least `1`. -/
  pos : ∀ p ∈ rs, 1 ≤ p.2
  /-- Consecutive runs have distinct characters. -/
  chain : rs.IsChain (fun p q => p.1 ≠ q.1)

/-- The RLE size `R(w)` of a string `w`, i.e., the number of maximal character runs. -/
@[expose] def rleSize {β : Type*} [DecidableEq β] (w : List β) : ℕ :=
  (rle w).length

/-- Prefix sum of run lengths before index `idx`, giving the starting character position of run
`idx` in `expandRLE rs`. -/
def runStart {γ : Type*} (rs : List (γ × ℕ)) (idx : ℕ) : ℕ :=
  ((rs.take idx).map Prod.snd).sum

section BasicRLE

variable {β γ : Type*}

@[simp] theorem expandRLE_nil : expandRLE ([] : List (γ × ℕ)) = [] := rfl

@[simp] theorem expandRLE_cons (p : γ × ℕ) (rs : List (γ × ℕ)) :
    expandRLE (p :: rs) = List.replicate p.2 p.1 ++ expandRLE rs := rfl

theorem expandRLE_singleton (a : γ) (p : ℕ) :
    expandRLE [(a, p)] = List.replicate p a := by
  simp [expandRLE]

theorem expandRLE_append (rs₁ rs₂ : List (γ × ℕ)) :
    expandRLE (rs₁ ++ rs₂) = expandRLE rs₁ ++ expandRLE rs₂ := by
  simp [expandRLE, List.flatMap_append]

/-- Mapping a function over characters commutes with `expandRLE`. -/
theorem map_expandRLE {δ : Type*} (f : γ → δ) (rs : List (γ × ℕ)) :
    (expandRLE rs).map f = expandRLE (rs.map fun p => (f p.1, p.2)) := by
  simp [expandRLE, List.flatMap_map, List.map_flatMap, List.map_replicate]

theorem length_expandRLE (rs : List (γ × ℕ)) :
    (expandRLE rs).length = (rs.map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons p rest ih => simp [expandRLE_cons, ih]

theorem mem_expandRLE_iff {rs : List (γ × ℕ)} (hpos : ∀ p ∈ rs, 1 ≤ p.2) {a : γ} :
    a ∈ expandRLE rs ↔ ∃ p ∈ rs, p.1 = a := by
  simp only [expandRLE, List.mem_flatMap, List.mem_replicate]
  constructor
  · rintro ⟨p, hp, -, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, by have := hpos p hp; omega, rfl⟩

theorem IsValidRLE.infix {rs₁ rs₂ : List (γ × ℕ)} (h : IsValidRLE rs₂) (hsub : rs₁ <:+: rs₂) :
    IsValidRLE rs₁ :=
  ⟨fun p hp => h.1 p (hsub.subset hp), h.2.infix hsub⟩

theorem IsValidRLE.append {rs₁ rs₂ : List (γ × ℕ)}
    (h₁ : IsValidRLE rs₁) (h₂ : IsValidRLE rs₂)
    (hjoin : ∀ (hne₁ : rs₁ ≠ []) (hne₂ : rs₂ ≠ []),
      (rs₁.getLast hne₁).1 ≠ (rs₂.head hne₂).1) :
    IsValidRLE (rs₁ ++ rs₂) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact h₁.1 p hp
    · exact h₂.1 p hp
  · cases rs₁ with
    | nil => simpa using h₂.2
    | cons a l₁ =>
      cases rs₂ with
      | nil => simpa using h₁.2
      | cons b l₂ =>
        rw [List.isChain_append]
        refine ⟨h₁.2, h₂.2, ?_⟩
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l₁)] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
        subst hx; subst hy
        exact hjoin (List.cons_ne_nil a l₁) (List.cons_ne_nil b l₂)

theorem IsValidRLE.map_char {δ : Type*} {f : γ → δ} (hf : Function.Injective f)
    {rs : List (γ × ℕ)} (h : IsValidRLE rs) :
    IsValidRLE (rs.map fun p => (f p.1, p.2)) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact h.1 p hp
  · rw [List.isChain_map]
    exact h.2.imp fun _ _ hab heq => hab (hf heq)

variable [DecidableEq β]

@[simp] theorem rle_nil : rle ([] : List β) = [] := rfl

@[simp] theorem rle_singleton (a : β) : rle [a] = [(a, 1)] := rfl

@[simp] theorem rleSize_nil : rleSize ([] : List β) = 0 := rfl

@[simp] theorem rleSize_singleton (a : β) : rleSize [a] = 1 := rfl

/-- The RLE size `rleSize w` equals the number of runs `(rle w).length`. -/
theorem rleSize_eq_length_rle (w : List β) : rleSize w = (rle w).length := rfl

/-- Run-length encoding of a repeated pair `[a, a]`. -/
theorem rle_pair_eq (a : β) : rle [a, a] = [(a, 2)] := by
  simp [rle]

/-- Run-length encoding of a distinct pair `[a, b]` with `a ≠ b`. -/
theorem rle_pair_ne {a b : β} (hab : a ≠ b) : rle [a, b] = [(a, 1), (b, 1)] := by
  simp [rle, hab]

/-- RLE size of a repeated pair `[a, a]` is `1`. -/
theorem rleSize_pair_eq (a : β) : rleSize [a, a] = 1 := by
  simp [rleSize, rle_pair_eq]

/-- RLE size of a distinct pair `[a, b]` with `a ≠ b` is `2`. -/
theorem rleSize_pair_ne {a b : β} (hab : a ≠ b) : rleSize [a, b] = 2 := by
  simp [rleSize, rle_pair_ne hab]

/-- Expanding `rle w` recovers `w`. -/
theorem expandRLE_rle (w : List β) : expandRLE (rle w) = w := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    simp only [rle]
    cases hr : rle xs with
    | nil =>
      have hxs : xs = [] := by rw [← ih, hr]; rfl
      simp [hxs]
    | cons bp rest =>
      rcases bp with ⟨b, p⟩
      have hxs : List.replicate p b ++ expandRLE rest = xs := by
        simpa [expandRLE_cons, hr] using ih
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, expandRLE_cons, List.replicate_succ, List.cons_append, hxs]
      · simp only [hab, ↓reduceIte, expandRLE_cons, List.replicate_one, List.singleton_append, hxs]

/-- Every `rle w` is a valid run-length encoding. -/
theorem isValidRLE_rle (w : List β) : IsValidRLE (rle w) := by
  induction w with
  | nil => exact ⟨by simp, List.IsChain.nil⟩
  | cons a xs ih =>
    obtain ⟨hpos, hchain⟩ := ih
    simp only [rle]
    cases hr : rle xs with
    | nil => exact ⟨by simp, List.IsChain.singleton _⟩
    | cons bp rest =>
      rcases bp with ⟨b, p⟩
      rw [hr] at hpos hchain
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · omega
          · exact hpos q (List.mem_cons_of_mem _ hq)
        · cases rest with
          | nil => exact List.IsChain.singleton _
          | cons cq rest' =>
            rw [List.isChain_cons_cons] at hchain ⊢
            exact ⟨hchain.1, hchain.2⟩
      · simp only [hab, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact le_rfl
          · exact hpos q hq
        · exact List.isChain_cons_cons.mpr ⟨hab, hchain⟩

@[simp] theorem rle_eq_nil_iff (w : List β) : rle w = [] ↔ w = [] := by
  constructor
  · intro h; rw [← expandRLE_rle w, h]; rfl
  · rintro rfl; rfl

@[simp] theorem rleSize_eq_zero_iff (w : List β) : rleSize w = 0 ↔ w = [] := by
  simp [rleSize]

/-- `rle` of a non-empty constant run `List.replicate p a` is `[(a, p)]`. -/
theorem rle_replicate {a : β} {p : ℕ} (hp : 1 ≤ p) : rle (List.replicate p a) = [(a, p)] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction k with
  | zero => rfl
  | succ k ih =>
    change rle (a :: List.replicate (k + 1) a) = [(a, k + 2)]
    rw [rle, ih]
    simp

/-- Prepending a constant run of a distinct character prepends a single run to `rle`. -/
theorem rle_replicate_append {a b : β} {p q : ℕ} {xs : List β} {rest : List (β × ℕ)}
    (hp : 1 ≤ p) (hab : a ≠ b) (hxs : rle xs = (b, q) :: rest) :
    rle (List.replicate p a ++ xs) = (a, p) :: (b, q) :: rest := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction k with
  | zero =>
    change rle (a :: xs) = (a, 1) :: (b, q) :: rest
    rw [rle, hxs]
    simp [hab]
  | succ k ih =>
    change rle (a :: (List.replicate (k + 1) a ++ xs)) = (a, k + 2) :: (b, q) :: rest
    rw [rle, ih]
    simp

/-- Taking `rle` of the expansion of a valid RLE recovers the original RLE. -/
theorem rle_expandRLE {rs : List (β × ℕ)} (h : IsValidRLE rs) : rle (expandRLE rs) = rs := by
  induction rs with
  | nil => rfl
  | cons ap rest ih =>
    rcases ap with ⟨a, p⟩
    have hp : 1 ≤ p := h.1 (a, p) List.mem_cons_self
    cases rest with
    | nil =>
      rw [expandRLE_singleton, rle_replicate hp]
    | cons bq rest' =>
      rcases bq with ⟨b, q⟩
      have hab : a ≠ b := (List.isChain_cons_cons.mp h.2).1
      have hrest : IsValidRLE ((b, q) :: rest') :=
        ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), (List.isChain_cons_cons.mp h.2).2⟩
      rw [expandRLE_cons, rle_replicate_append hp hab (ih hrest)]

/-- The RLE size of `expandRLE rs` is `rs.length` for any valid RLE `rs`. -/
theorem rleSize_expandRLE {rs : List (β × ℕ)} (h : IsValidRLE rs) :
    rleSize (expandRLE rs) = rs.length := by
  rw [rleSize, rle_expandRLE h]

/-- `rle` commutes with `List.map` by an injective function. -/
theorem rle_map_injective {δ : Type*} [DecidableEq δ] {f : β → δ} (hf : Function.Injective f)
    (w : List β) :
    rle (w.map f) = (rle w).map (fun p => (f p.1, p.2)) := by
  have hval : IsValidRLE ((rle w).map fun p => (f p.1, p.2)) :=
    (isValidRLE_rle w).map_char hf
  have hexp : expandRLE ((rle w).map fun p => (f p.1, p.2)) = w.map f := by
    conv_rhs => rw [← expandRLE_rle w]
    simp [expandRLE, List.flatMap_map, List.map_flatMap, List.map_replicate]
  rw [← hexp, rle_expandRLE hval]

/-- `rleSize w ≤ w.length`. -/
theorem rleSize_le_length (w : List β) : rleSize w ≤ w.length := by
  have hval := isValidRLE_rle w
  have hlen : w.length = ((rle w).map Prod.snd).sum := by
    rw [← length_expandRLE, expandRLE_rle]
  rw [rleSize, hlen]
  have aux : ∀ rs : List (β × ℕ), (∀ p ∈ rs, 1 ≤ p.2) → rs.length ≤ (rs.map Prod.snd).sum := by
    intro rs hpos
    induction rs with
    | nil => simp
    | cons p rest ih =>
      have hp := hpos p List.mem_cons_self
      have hrest := ih fun q hq => hpos q (List.mem_cons_of_mem _ hq)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact aux (rle w) hval.1

/-- Characters appearing in `w` are exactly the first components of `rle w`. -/
theorem mem_iff_exists_mem_rle {w : List β} {a : β} :
    a ∈ w ↔ ∃ p ∈ rle w, p.1 = a := by
  conv_lhs => rw [← expandRLE_rle w]
  exact mem_expandRLE_iff (isValidRLE_rle w).1

end BasicRLE

section RunStartAndSubstrings

variable {γ : Type*}

@[simp] theorem runStart_zero (rs : List (γ × ℕ)) : runStart rs 0 = 0 := by
  simp [runStart]

theorem runStart_succ (rs : List (γ × ℕ)) {idx : ℕ} (h : idx < rs.length) :
    runStart rs (idx + 1) = runStart rs idx + rs[idx].2 := by
  simp only [runStart, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    Nat.add_zero]

theorem runStart_le_length (rs : List (γ × ℕ)) (idx : ℕ) :
    runStart rs idx ≤ (expandRLE rs).length := by
  rw [runStart, length_expandRLE]
  have h : rs = rs.take idx ++ rs.drop idx := (List.take_append_drop idx rs).symm
  conv_rhs => rw [h, List.map_append, List.sum_append]
  omega

theorem runStart_length (rs : List (γ × ℕ)) :
    runStart rs rs.length = (expandRLE rs).length := by
  rw [runStart, List.take_length, length_expandRLE]

theorem runStart_strictMono {rs : List (γ × ℕ)} (hpos : ∀ p ∈ rs, 1 ≤ p.2)
    {i j : ℕ} (hij : i < j) (hj : j ≤ rs.length) :
    runStart rs i < runStart rs j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : runStart rs (j + 1) = runStart rs j + rs[j].2 := runStart_succ rs (by omega)
    have hjp : 1 ≤ rs[j].2 := hpos rs[j] (List.getElem_mem _)
    by_cases h : i = j
    · subst h; omega
    · have := ih (by omega) (by omega)
      omega

/-- Every character position `pos < (expandRLE rs).length` lies in a unique run `idx < rs.length`
with `runStart rs idx ≤ pos < runStart rs (idx + 1)` and `(expandRLE rs)[pos] = rs[idx].1`. -/
theorem locate_in_expandRLE {rs : List (γ × ℕ)} (hpos : ∀ p ∈ rs, 1 ≤ p.2)
    {pos : ℕ} (hlt : pos < (expandRLE rs).length) :
    ∃ (idx : ℕ) (hidx : idx < rs.length),
      runStart rs idx ≤ pos ∧ pos < runStart rs (idx + 1) ∧
      (expandRLE rs)[pos]'hlt = rs[idx].1 := by
  induction rs generalizing pos with
  | nil => simp at hlt
  | cons p rest ih =>
    rcases p with ⟨a, len⟩
    have hlen_pos : 1 ≤ len := hpos (a, len) List.mem_cons_self
    by_cases hlt_len : pos < len
    · refine ⟨0, by simp, by simp, by simp [runStart, hlt_len], ?_⟩
      simp only [expandRLE_cons]
      rw [List.getElem_append_left (by simp [hlt_len])]
      simp
    · have hrest_lt : pos - len < (expandRLE rest).length := by
        simp only [expandRLE_cons, List.length_append, List.length_replicate] at hlt
        omega
      have hrest_pos : ∀ q ∈ rest, 1 ≤ q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
      obtain ⟨idx, hidx, hlo, hhi, hchar⟩ := ih hrest_pos hrest_lt
      refine ⟨idx + 1, by simp [hidx], ?_, ?_, ?_⟩
      · simp only [runStart, List.take_succ_cons, List.map_cons, List.sum_cons] at hlo ⊢
        omega
      · simp only [runStart, List.take_succ_cons, List.map_cons, List.sum_cons] at hhi ⊢
        omega
      · simp only [expandRLE_cons]
        rw [List.getElem_append_right (by simp; omega)]
        simpa [List.length_replicate] using hchar

/-- Dropping `runStart rs idx` characters from `expandRLE rs` yields `expandRLE (rs.drop idx)`. -/
theorem drop_runStart_expandRLE (rs : List (γ × ℕ)) (idx : ℕ) :
    (expandRLE rs).drop (runStart rs idx) = expandRLE (rs.drop idx) := by
  have hsplit : expandRLE rs = expandRLE (rs.take idx) ++ expandRLE (rs.drop idx) := by
    rw [← expandRLE_append, List.take_append_drop]
  have hlen : (expandRLE (rs.take idx)).length = runStart rs idx := by
    rw [length_expandRLE, runStart]
  rw [hsplit, ← hlen, List.drop_left]

/-- Character lookup inside run `idx` of `expandRLE rs`. -/
theorem getElem_expandRLE_of_run {rs : List (γ × ℕ)} {idx off : ℕ}
    (hidx : idx < rs.length) (hoff : off < rs[idx].2)
    (hlt : runStart rs idx + off < (expandRLE rs).length) :
    (expandRLE rs)[runStart rs idx + off]'hlt = rs[idx].1 := by
  have hget : (expandRLE rs)[runStart rs idx + off]'hlt =
      ((expandRLE rs).drop (runStart rs idx))[off]'(by simp; omega) := by
    simp
  rw [hget]
  have hdrop := drop_runStart_expandRLE rs idx
  have hcons : rs.drop idx = rs[idx] :: rs.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  have heq : (expandRLE rs).drop (runStart rs idx) =
      List.replicate rs[idx].2 rs[idx].1 ++ expandRLE (rs.drop (idx + 1)) := by
    rw [hdrop, hcons, expandRLE_cons]
  have hget2 : ((expandRLE rs).drop (runStart rs idx))[off]'(by simp; omega) =
      (List.replicate rs[idx].2 rs[idx].1 ++ expandRLE (rs.drop (idx + 1)))[off]'(by
        simp; omega) := by
    congr 1
  rw [hget2, List.getElem_append_left (by simp [hoff]), List.getElem_replicate]

/-- Uniqueness of the run index containing position `pos`. -/
theorem runIdx_unique {rs : List (γ × ℕ)} (hpos : ∀ p ∈ rs, 1 ≤ p.2)
    {i j pos : ℕ} (hi : i < rs.length) (hj : j < rs.length)
    (hlo₁ : runStart rs i ≤ pos) (hhi₁ : pos < runStart rs (i + 1))
    (hlo₂ : runStart rs j ≤ pos) (hhi₂ : pos < runStart rs (j + 1)) :
    i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · have hle : runStart rs (i + 1) ≤ runStart rs j := by
      by_cases heq : i + 1 = j
      · subst heq; exact le_rfl
      · exact le_of_lt (runStart_strictMono hpos (by omega) (by omega))
    omega
  · have hle : runStart rs (j + 1) ≤ runStart rs i := by
      by_cases heq : j + 1 = i
      · subst heq; exact le_rfl
      · exact le_of_lt (runStart_strictMono hpos (by omega) (by omega))
    omega

/-- Prefix matching of a single run `List.replicate k a` against `(expandRLE ts).drop pos`. -/
theorem replicate_isPrefix_drop_expandRLE_iff {ts : List (γ × ℕ)} (hval : IsValidRLE ts)
    {a : γ} {k pos : ℕ} (hk : 1 ≤ k) :
    List.replicate k a <+: (expandRLE ts).drop pos ↔
      ∃ (idx : ℕ) (hidx : idx < ts.length),
        runStart ts idx ≤ pos ∧ pos + k ≤ runStart ts (idx + 1) ∧ ts[idx].1 = a := by
  constructor
  · intro hpre
    have hlen : pos + k ≤ (expandRLE ts).length := by
      have := hpre.length_le
      simp at this
      omega
    obtain ⟨idx, hidx, hlo, hhi, hch0⟩ := locate_in_expandRLE hval.1 (pos := pos) (by omega)
    have h0 : (expandRLE ts)[pos]'(by omega) = a := by
      have hget := List.IsPrefix.getElem hpre (i := 0) (by simp; omega)
      simp only [List.getElem_replicate, List.getElem_drop, Nat.add_zero] at hget
      exact hget.symm
    have hcha : ts[idx].1 = a := by rw [← hch0, h0]
    refine ⟨idx, hidx, hlo, ?_, hcha⟩
    by_contra hgt
    push Not at hgt
    have hbound : runStart ts (idx + 1) < (expandRLE ts).length := by omega
    have hidx1 : idx + 1 < ts.length := by
      by_contra hge
      have heq : idx + 1 = ts.length := by omega
      have hfull : runStart ts (idx + 1) = (expandRLE ts).length := by
        rw [heq, runStart_length]
      omega
    have hch1 : (expandRLE ts)[runStart ts (idx + 1)]'hbound = ts[idx + 1].1 := by
      simpa using getElem_expandRLE_of_run (rs := ts) (idx := idx + 1) (off := 0) hidx1
        (hval.1 ts[idx + 1] (List.getElem_mem _)) hbound
    have hget1 := List.IsPrefix.getElem hpre (i := runStart ts (idx + 1) - pos) (by simp; omega)
    simp only [List.getElem_replicate, List.getElem_drop,
      show pos + (runStart ts (idx + 1) - pos) = runStart ts (idx + 1) by omega] at hget1
    have hne : ts[idx].1 ≠ ts[idx + 1].1 := List.isChain_iff_getElem.mp hval.2 idx hidx1
    exact hne (by rw [hcha, hget1, hch1])
  · rintro ⟨idx, hidx, hlo, hhi, hcha⟩
    have hlen_le : pos + k ≤ (expandRLE ts).length :=
      hhi.trans (runStart_le_length ts (idx + 1))
    refine ⟨((expandRLE ts).drop pos).drop k, ?_⟩
    have htake_eq : ((expandRLE ts).drop pos).take k = List.replicate k a := by
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
      simp only [List.length_replicate] at hi₂
      rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]
      have hbound : pos + i < (expandRLE ts).length := by omega
      have hoff : pos + i - runStart ts idx < ts[idx].2 := by
        have := runStart_succ ts hidx
        omega
      have heq : runStart ts idx + (pos + i - runStart ts idx) = pos + i := by omega
      have hchar := getElem_expandRLE_of_run (rs := ts) (idx := idx)
        (off := pos + i - runStart ts idx) hidx hoff (by omega)
      have hget_eq : (expandRLE ts)[pos + i]'hbound =
          (expandRLE ts)[runStart ts idx + (pos + i - runStart ts idx)]'(by omega) := by
        congr 1; exact heq.symm
      rw [hget_eq, hchar, hcha]
    rw [← htake_eq, List.take_append_drop]

/-- Exact characterization of when a single-run string `List.replicate k a` (`k ≥ 1`) occurs as a
substring of `expandRLE ts`. -/
theorem isInfix_expandRLE_single_iff {ts : List (γ × ℕ)} (hval : IsValidRLE ts)
    {a : γ} {k : ℕ} (hk : 1 ≤ k) :
    List.replicate k a <:+: expandRLE ts ↔ ∃ p ∈ ts, p.1 = a ∧ k ≤ p.2 := by
  constructor
  · rintro ⟨l₁, l₂, hEq⟩
    have hpre : List.replicate k a <+: (expandRLE ts).drop l₁.length := by
      rw [← hEq, List.append_assoc, List.drop_left]
      exact List.prefix_append _ _
    obtain ⟨idx, hidx, hlo, hhi, hcha⟩ :=
      (replicate_isPrefix_drop_expandRLE_iff hval hk).mp hpre
    have hstep := runStart_succ ts hidx
    exact ⟨ts[idx], List.getElem_mem _, hcha, by omega⟩
  · rintro ⟨⟨b, len⟩, hmem, rfl, hkle⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    have hpre : List.replicate k b <+: (expandRLE ts).drop (runStart ts idx) := by
      rw [replicate_isPrefix_drop_expandRLE_iff hval hk]
      have hstep := runStart_succ ts hidx
      exact ⟨idx, hidx, le_rfl, by rw [hstep, hget]; omega, by rw [hget]⟩
    exact hpre.isInfix.trans (List.drop_suffix _ _).isInfix

/-- Exact characterization of when a multi-run string `expandRLE rs` (`rs.length ≥ 2`) occurs as a
prefix of `(expandRLE ts).drop pos`. -/
theorem expandRLE_isPrefix_drop_expandRLE_iff {rs ts : List (γ × ℕ)}
    (hr : IsValidRLE rs) (ht : IsValidRLE ts) (hr2 : 2 ≤ rs.length) (pos : ℕ) :
    expandRLE rs <+: (expandRLE ts).drop pos ↔
      ∃ (idx : ℕ) (_ : idx + rs.length ≤ ts.length),
        pos + rs[0].2 = runStart ts (idx + 1) ∧
        rs[0].2 ≤ ts[idx].2 ∧
        ts[idx].1 = rs[0].1 ∧
        (∀ j, 1 ≤ j → ∀ (hj' : j + 1 < rs.length),
          ts[idx + j]'(by omega) = rs[j]'(by omega)) ∧
        (ts[idx + (rs.length - 1)]'(by omega)).1 = rs[rs.length - 1].1 ∧
        rs[rs.length - 1].2 ≤ (ts[idx + (rs.length - 1)]'(by omega)).2 := by
  induction rs generalizing pos with
  | nil => simp at hr2
  | cons p₀ rest ih =>
    rcases p₀ with ⟨a, k⟩
    cases rest with
    | nil => simp at hr2
    | cons p₁ rest' =>
      rcases p₁ with ⟨b, l⟩
      have hk : 1 ≤ k := hr.1 (a, k) List.mem_cons_self
      have hl : 1 ≤ l := hr.1 (b, l) (List.mem_cons_of_mem _ List.mem_cons_self)
      have hab : a ≠ b := (List.isChain_cons_cons.mp hr.2).1
      have hrest_val : IsValidRLE ((b, l) :: rest') :=
        ⟨fun x hx => hr.1 x (List.mem_cons_of_mem _ hx), (List.isChain_cons_cons.mp hr.2).2⟩
      cases rest' with
      | nil =>
        constructor
        · intro hpre
          rw [expandRLE_cons, expandRLE_singleton] at hpre
          dsimp only at hpre
          have hpre1 : List.replicate k a <+: (expandRLE ts).drop pos :=
            (List.prefix_append _ _).trans hpre
          have hpre2 : List.replicate l b <+: (expandRLE ts).drop (pos + k) := by
            rcases hpre with ⟨t, htEq⟩
            have hdrop := congrArg (List.drop k) htEq
            rw [List.append_assoc, List.drop_left' List.length_replicate, List.drop_drop] at hdrop
            exact ⟨t, hdrop⟩
          obtain ⟨idx, hidx, hlo1, hhi1, hcha⟩ :=
            (replicate_isPrefix_drop_expandRLE_iff ht hk).mp hpre1
          obtain ⟨idx2, hidx2, hlo2, hhi2, hchb⟩ :=
            (replicate_isPrefix_drop_expandRLE_iff ht hl).mp hpre2
          have hpos_eq : pos + k = runStart ts (idx + 1) := by
            by_contra hne
            have hlt : pos + k < runStart ts (idx + 1) := by omega
            have hidx_eq : idx = idx2 :=
              runIdx_unique ht.1 hidx hidx2 (by omega) hlt hlo2 (by omega)
            subst hidx_eq
            exact hab (hcha.symm.trans hchb)
          have hidx2_eq : idx2 = idx + 1 := by
            have hbound : idx + 1 < ts.length := by
              by_contra hge
              have heq : idx + 1 = ts.length := by omega
              have hfull : runStart ts (idx + 1) = (expandRLE ts).length := by
                rw [heq, runStart_length]
              have := runStart_le_length ts (idx2 + 1)
              omega
            have hlt2 := runStart_strictMono ht.1 (i := idx + 1) (j := idx + 2)
              (by omega) (by omega)
            exact (runIdx_unique ht.1 hbound hidx2 le_rfl hlt2 (hpos_eq ▸ hlo2)
              (by omega)).symm
          subst hidx2_eq
          have hs1 := runStart_succ ts hidx
          have hs2 := runStart_succ ts hidx2
          refine ⟨idx, by simp; omega, hpos_eq, ?_, hcha, ?_, hchb, ?_⟩
          · dsimp only [List.getElem_cons_zero]; omega
          · intro j hj hj'; simp at hj'; omega
          · dsimp only [List.length_cons, List.length_nil, List.getElem_cons_succ,
              List.getElem_cons_zero]
            have hidx_eq : idx + (0 + 1 + 1 - 1) = idx + 1 := by omega
            have hget : ts[idx + (0 + 1 + 1 - 1)]'(by omega) = ts[idx + 1]'(by omega) := by
              congr 1
            rw [hget]
            omega
        · rintro ⟨idx, hlen, hpos_eq, hkle, hcha, -, hchb, hlle⟩
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
            show 2 - 1 = 1 from rfl,
            List.getElem_cons_zero, List.getElem_cons_succ] at hlen hpos_eq hkle hcha hchb hlle
          rw [expandRLE_cons, expandRLE_singleton]
          dsimp only
          have hs1 := runStart_succ ts (by omega : idx < ts.length)
          have hs2 := runStart_succ ts (by omega : idx + 1 < ts.length)
          have hpre1 : List.replicate k a <+: (expandRLE ts).drop pos :=
            (replicate_isPrefix_drop_expandRLE_iff ht hk).mpr
              ⟨idx, by omega, by omega, by omega, hcha⟩
          have hpre2 : List.replicate l b <+: (expandRLE ts).drop (pos + k) :=
            (replicate_isPrefix_drop_expandRLE_iff ht hl).mpr
              ⟨idx + 1, by omega, by omega, by omega, hchb⟩
          rcases hpre1 with ⟨t₁, ht₁⟩
          have ht₁_drop : t₁ = (expandRLE ts).drop (pos + k) := by
            have := congrArg (List.drop k) ht₁
            simpa [List.drop_drop, Nat.add_comm] using this
          rcases hpre2 with ⟨t₂, ht₂⟩
          refine ⟨t₂, ?_⟩
          rw [List.append_assoc, ht₂, ← ht₁_drop, ht₁]
      | cons p₂ rest'' =>
        have hih := ih hrest_val (by simp) (pos + k)
        constructor
        · intro hpre
          rw [expandRLE_cons] at hpre
          dsimp only at hpre
          have hpre1 : List.replicate k a <+: (expandRLE ts).drop pos :=
            (List.prefix_append _ _).trans hpre
          have hpre2 : expandRLE ((b, l) :: p₂ :: rest'') <+: (expandRLE ts).drop (pos + k) := by
            rcases hpre with ⟨t, htEq⟩
            have hdrop := congrArg (List.drop k) htEq
            rw [List.append_assoc, List.drop_left' List.length_replicate, List.drop_drop] at hdrop
            exact ⟨t, hdrop⟩
          obtain ⟨idx, hidx, hlo1, hhi1, hcha⟩ :=
            (replicate_isPrefix_drop_expandRLE_iff ht hk).mp hpre1
          obtain ⟨idx2, hlen2, hpos2, hlle, hchb, hmid2, hlast_ch, hlast_le⟩ := hih.mp hpre2
          dsimp only [List.getElem_cons_zero] at hpos2 hlle hchb
          have hlen2' : idx2 + (rest''.length + 2) ≤ ts.length := by simpa using hlen2
          have hpos_eq : pos + k = runStart ts (idx + 1) := by
            by_contra hne
            have hlt : pos + k < runStart ts (idx + 1) := by omega
            have hstep2 := runStart_succ ts (by omega : idx2 < ts.length)
            have hidx_eq : idx = idx2 := runIdx_unique ht.1 hidx (by omega)
              (by omega) hlt (by omega) (by omega)
            subst hidx_eq
            exact hab (hcha.symm.trans hchb)
          have hidx2_eq : idx2 = idx + 1 := by
            have hstep2 := runStart_succ ts (by omega : idx2 < ts.length)
            have hbound : idx + 1 < ts.length := by
              by_contra hge
              have heq : idx + 1 = ts.length := by omega
              have hfull : runStart ts (idx + 1) = (expandRLE ts).length := by
                rw [heq, runStart_length]
              have := runStart_le_length ts (idx2 + 1)
              omega
            have hlt2 := runStart_strictMono ht.1 (i := idx + 1) (j := idx + 2)
              (by omega) (by omega)
            exact (runIdx_unique ht.1 hbound (by omega) le_rfl hlt2
              (by omega) (by omega)).symm
          subst hidx2_eq
          have hs1 := runStart_succ ts hidx
          have hs2 := runStart_succ ts (by omega : idx + 1 < ts.length)
          have hts_idx1 : ts[idx + 1]'(by omega) = (b, l) := by
            ext
            · exact hchb
            · omega
          refine ⟨idx, by simp; omega, hpos_eq, by dsimp; omega, hcha, ?_, ?_, ?_⟩
          · intro j hj hj'
            cases j with
            | zero => omega
            | succ j' =>
              cases j' with
              | zero => exact hts_idx1
              | succ j'' =>
                have h := hmid2 (j'' + 1) (by omega) (by simp at hj' ⊢; omega)
                have hidx_eq : idx + (j'' + 2) = idx + 1 + (j'' + 1) := by omega
                simpa [hidx_eq] using h
          · simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] at hlast_ch ⊢
            have hget : ts[idx + (rest''.length + 2)]'(by omega) =
                ts[idx + 1 + (rest''.length + 1)]'(by omega) := by congr 1; omega
            rw [hget]; exact hlast_ch
          · simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] at hlast_le ⊢
            have hget : ts[idx + (rest''.length + 2)]'(by omega) =
                ts[idx + 1 + (rest''.length + 1)]'(by omega) := by congr 1; omega
            rw [hget]; exact hlast_le
        · rintro ⟨idx, hlen, hpos_eq, hkle, hcha, hmid, hlast_ch, hlast_le⟩
          dsimp only [List.getElem_cons_zero] at hpos_eq hkle hcha
          have hlen' : idx + (rest''.length + 3) ≤ ts.length := by simpa using hlen
          have hs1 := runStart_succ ts (by omega : idx < ts.length)
          have hpre1 : List.replicate k a <+: (expandRLE ts).drop pos :=
            (replicate_isPrefix_drop_expandRLE_iff ht hk).mpr
              ⟨idx, by omega, by omega, by omega, hcha⟩
          have hts1 : ts[idx + 1]'(by omega) = (b, l) := by
            simpa using hmid 1 (le_refl 1) (by simp)
          have hs2 := runStart_succ ts (by omega : idx + 1 < ts.length)
          have hpre2 : expandRLE ((b, l) :: p₂ :: rest'') <+: (expandRLE ts).drop (pos + k) := by
            rw [hih]
            refine ⟨idx + 1, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [List.getElem_cons_zero]
              rw [hpos_eq, hs2, hts1]
            · simp [hts1]
            · simp [hts1]
            · intro j hj hj'
              have h := hmid (j + 1) (by omega) (by simp at hj' ⊢; omega)
              have hidx_eq : idx + 1 + j = idx + (j + 1) := by omega
              simpa [hidx_eq] using h
            · simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] at hlast_ch ⊢
              have hget : ts[idx + 1 + (rest''.length + 1)]'(by omega) =
                  ts[idx + (rest''.length + 2)]'(by omega) := by congr 1; omega
              rw [hget]; exact hlast_ch
            · simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] at hlast_le ⊢
              have hget : ts[idx + 1 + (rest''.length + 1)]'(by omega) =
                  ts[idx + (rest''.length + 2)]'(by omega) := by congr 1; omega
              rw [hget]; exact hlast_le
          rw [expandRLE_cons]
          dsimp only
          rcases hpre1 with ⟨t₁, ht₁⟩
          have ht₁_drop : t₁ = (expandRLE ts).drop (pos + k) := by
            have := congrArg (List.drop k) ht₁
            simpa [List.drop_drop, Nat.add_comm] using this
          rcases hpre2 with ⟨t₂, ht₂⟩
          refine ⟨t₂, ?_⟩
          rw [List.append_assoc, ht₂, ← ht₁_drop, ht₁]

/-- Exact characterization of when a multi-run string `expandRLE rs` (`rs.length ≥ 2`) occurs as a
substring of `expandRLE ts`. -/
theorem isInfix_expandRLE_ge_two_iff {rs ts : List (γ × ℕ)}
    (hr : IsValidRLE rs) (ht : IsValidRLE ts) (hr2 : 2 ≤ rs.length) :
    expandRLE rs <:+: expandRLE ts ↔
      ∃ (idx : ℕ) (_ : idx + rs.length ≤ ts.length),
        rs[0].2 ≤ ts[idx].2 ∧
        ts[idx].1 = rs[0].1 ∧
        (∀ j, 1 ≤ j → ∀ (hj' : j + 1 < rs.length),
          ts[idx + j]'(by omega) = rs[j]'(by omega)) ∧
        (ts[idx + (rs.length - 1)]'(by omega)).1 = rs[rs.length - 1].1 ∧
        rs[rs.length - 1].2 ≤ (ts[idx + (rs.length - 1)]'(by omega)).2 := by
  constructor
  · rintro ⟨l₁, l₂, hEq⟩
    have hpre : expandRLE rs <+: (expandRLE ts).drop l₁.length := by
      rw [← hEq, List.append_assoc, List.drop_left]
      exact List.prefix_append _ _
    obtain ⟨idx, hlen, -, hkle, hcha, hmid, hlast_ch, hlast_le⟩ :=
      (expandRLE_isPrefix_drop_expandRLE_iff hr ht hr2 l₁.length).mp hpre
    exact ⟨idx, hlen, hkle, hcha, hmid, hlast_ch, hlast_le⟩
  · rintro ⟨idx, hlen, hkle, hcha, hmid, hlast_ch, hlast_le⟩
    have hs := runStart_succ ts (by omega : idx < ts.length)
    let pos := runStart ts (idx + 1) - rs[0].2
    have hpre : expandRLE rs <+: (expandRLE ts).drop pos := by
      rw [expandRLE_isPrefix_drop_expandRLE_iff hr ht hr2 pos]
      exact ⟨idx, hlen, by omega, hkle, hcha, hmid, hlast_ch, hlast_le⟩
    exact hpre.isInfix.trans (List.drop_suffix _ _).isInfix

end RunStartAndSubstrings

end Papers.arxiv_2202_13591
