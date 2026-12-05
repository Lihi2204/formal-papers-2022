module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Balko, Marian Poljak, "On
   off-diagonal ordered Ramsey numbers of nested matchings", arXiv:2201.07637,
   https://arxiv.org/abs/2201.07637, DOI: https://doi.org/10.1016/j.disc.2022.113223. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrderedGraph.NestedMatching

/-!
# Dynamic-Programming LRAT Certificate Verifier for `OR(NM_n^<, K_3^<)`

Kernel-checkable LRAT certificate verifier and soundness bridge under standard Lean axioms for the
exact `OR(NM_4^<, K_3^<) ≤ 16` and `OR(NM_5^<, K_3^<) ≤ 20` upper bounds in
`Papers.arxiv_2201_07637.ExactSmallRamsey`.

## Main declarations

- **Fixed-depth 8-ary tables (`N8`, `T8`)**: `N8`, `T8`, `N8.ofList64`, `N8.ofFn`, `T8.ofBlocks`,
  `T8.ofFn`, `T8.get`, `T8.set`.
- **Dynamic-programming encoding & soundness**: `edgeVar`, `dpVar`, `hasNM`, `decodeVar`,
  `varTagList`, `buildVarT8`, `checkEdgeVars`, `checkDpVarsK`, `evalVar`, `evalClause`,
  `origClause`, `origClause_sound`, `checkRangeAux`, `checkRangeAux_sound`.

## Source correspondence

Supports the SAT-certified upper bounds in `main.tex`
(`arXiv:2201.07637`, Section 3.2, lines 590–593).

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2201_07637

/-! ### 1. Fixed-depth 8-ary lookup tables -/

section OctreeTables

/-- Fixed-fanout `8`-ary node used to build depth-`4` (`4096`-slot) lookup tables. -/
structure N8 (α : Type) where
  /-- Child slot `0`. -/
  c0 : α
  /-- Child slot `1`. -/
  c1 : α
  /-- Child slot `2`. -/
  c2 : α
  /-- Child slot `3`. -/
  c3 : α
  /-- Child slot `4`. -/
  c4 : α
  /-- Child slot `5`. -/
  c5 : α
  /-- Child slot `6`. -/
  c6 : α
  /-- Child slot `7`. -/
  c7 : α

/-- Definitional constructor helper filling all `8` slots of `N8` with `x`. -/
def N8.mkConst {α : Type} (x : α) : N8 α := ⟨x, x, x, x, x, x, x, x⟩

/-- Index lookup in `N8` (`0`..`7`, clamping `≥ 7` to `c7`). -/
def N8.get {α : Type} (t : N8 α) : Nat → α
  | 0 => t.c0 | 1 => t.c1 | 2 => t.c2 | 3 => t.c3
  | 4 => t.c4 | 5 => t.c5 | 6 => t.c6 | _ => t.c7

/-- Functional slot update in `N8`. -/
def N8.set {α : Type} (t : N8 α) (i : Nat) (v : α) : N8 α :=
  match i with
  | 0 => { t with c0 := v } | 1 => { t with c1 := v }
  | 2 => { t with c2 := v } | 3 => { t with c3 := v }
  | 4 => { t with c4 := v } | 5 => { t with c5 := v }
  | 6 => { t with c6 := v } | _ => { t with c7 := v }

/-- Depth-`4` `8`-ary table (`8^4 = 4096` slots). -/
abbrev T8 (α : Type) := N8 (N8 (N8 (N8 α)))

/-- Constant `T8` table filled with `x`. -/
def T8.mkConst {α : Type} (x : α) : T8 α :=
  N8.mkConst (N8.mkConst (N8.mkConst (N8.mkConst x)))

/-- Keyed lookup in `T8` (`k < 4096`). -/
def T8.get {α : Type} (t : T8 α) (k : Nat) : α :=
  N8.get (N8.get (N8.get (N8.get t (k / 512)) ((k / 64) % 8)) ((k / 8) % 8)) (k % 8)

/-- Keyed update in `T8` (`k < 4096`). -/
def T8.set {α : Type} (t : T8 α) (k : Nat) (v : α) : T8 α :=
  let i3 := k / 512
  let t3 := N8.get t i3
  let i2 := (k / 64) % 8
  let t2 := N8.get t3 i2
  let i1 := (k / 8) % 8
  let t1 := N8.get t2 i1
  N8.set t i3 (N8.set t3 i2 (N8.set t2 i1 (N8.set t1 (k % 8) v)))

private lemma N8.get_set_eq {α : Type} (t : N8 α) (i : Nat) (v : α) :
    (t.set i v).get i = v := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private lemma N8.get_set_ne {α : Type} (t : N8 α) {i j : Nat} (hi : i < 8) (hj : j < 8)
    (hne : i ≠ j) (v : α) : (t.set i v).get j = t.get j := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    first | rfl | exact absurd rfl hne | omega

private lemma T8.get_set_eq {α : Type} (t : T8 α) (k : Nat) (v : α) :
    (t.set k v).get k = v := by
  dsimp only [T8.get, T8.set]
  rw [N8.get_set_eq, N8.get_set_eq, N8.get_set_eq, N8.get_set_eq]

private lemma T8.get_set_ne {α : Type} (t : T8 α) {k₁ k₂ : Nat} (hk₁ : k₁ < 4096)
    (hk₂ : k₂ < 4096) (hne : k₁ ≠ k₂) (v : α) : (t.set k₁ v).get k₂ = t.get k₂ := by
  dsimp only [T8.get, T8.set]
  by_cases h3 : k₁ / 512 = k₂ / 512
  · rw [h3, N8.get_set_eq]
    by_cases h2 : (k₁ / 64) % 8 = (k₂ / 64) % 8
    · rw [h2, N8.get_set_eq]
      by_cases h1 : (k₁ / 8) % 8 = (k₂ / 8) % 8
      · rw [h1, N8.get_set_eq]
        exact N8.get_set_ne _ (by omega) (by omega) (by omega) v
      · rw [N8.get_set_ne _ (by omega) (by omega) h1]
    · rw [N8.get_set_ne _ (by omega) (by omega) h2]
  · rw [N8.get_set_ne _ (by omega) (by omega) h3]

private lemma N8.get_mkConst {α : Type} (x : α) (m : Nat) : (N8.mkConst x).get m = x := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private lemma T8.get_mkConst {α : Type} (x : α) (k : Nat) : (T8.mkConst x).get k = x := by
  dsimp only [T8.get, T8.mkConst]
  rw [N8.get_mkConst, N8.get_mkConst, N8.get_mkConst, N8.get_mkConst]

/-- Defaulting list indexing at index `n`. -/
def listGetD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD d xs n

/-- Construct an `8`-slot `N8` block from the prefix of a list (defaulting missing entries). -/
def N8.ofList8 {α : Type} (d : α) (xs : List α) : N8 α :=
  ⟨listGetD d xs 0, listGetD d xs 1, listGetD d xs 2, listGetD d xs 3,
   listGetD d xs 4, listGetD d xs 5, listGetD d xs 6, listGetD d xs 7⟩

/-- Construct a `64`-slot `N8 (N8 α)` block from the prefix of a list. -/
def N8.ofList64 {α : Type} (d : α) (xs : List α) : N8 (N8 α) :=
  ⟨N8.ofList8 d (xs.take 8), N8.ofList8 d ((xs.drop 8).take 8),
   N8.ofList8 d ((xs.drop 16).take 8), N8.ofList8 d ((xs.drop 24).take 8),
   N8.ofList8 d ((xs.drop 32).take 8), N8.ofList8 d ((xs.drop 40).take 8),
   N8.ofList8 d ((xs.drop 48).take 8), N8.ofList8 d ((xs.drop 56).take 8)⟩

/-- Construct a `T8` table from a flat list of `64`-slot blocks (`N8 (N8 α)`). -/
def T8.ofBlocks {α : Type} (d : α) (blocks : List (N8 (N8 α))) : T8 α :=
  let blk0 : N8 (N8 α) := N8.mkConst (N8.mkConst d)
  let row := fun i ↦ N8.ofList8 blk0 (blocks.drop (8 * i))
  ⟨row 0, row 1, row 2, row 3, row 4, row 5, row 6, row 7⟩

/-- Construct an `8`-slot `N8` block by evaluating `f` on `0`..`7`. -/
def N8.ofFn {α : Type} (f : Nat → α) : N8 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

/-- Construct a `4096`-slot `T8` table by evaluating `f` at each slot index. -/
def T8.ofFn {α : Type} (f : Nat → α) : T8 α :=
  N8.ofFn fun b3 ↦ N8.ofFn fun b2 ↦ N8.ofFn fun b1 ↦
    N8.ofFn fun b0 ↦ f (512 * b3 + 64 * b2 + 8 * b1 + b0)

end OctreeTables

/-! ### 2. Dynamic-programming variables and rainbow semantics -/

section DpSemantics

/-- SAT variable index for upper-triangular edge `(i, j)` (`i < j < N`). -/
def edgeVar (N i j : Nat) : Nat :=
  1 + j - (i + 1) + (i * (2 * N - 1 - i)) / 2

/-- Cumulative DP variable offset for sizes strictly smaller than `m + 1`. -/
def kOffN (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let cnt := N - (2 * (m + 1) - 1)
    kOffN N m + (cnt * (cnt + 1)) / 2

/-- SAT variable index for DP predicate `dp(i, j, k)` (`1 ≤ k`, `i + 2*k - 1 ≤ j < N`). -/
def dpVar (N i j k : Nat) : Nat :=
  let base := (N * (N - 1)) / 2
  let rOff := kOffN N (k - 1)
  let iOff := (i * (2 * N - 4 * k + 3 - i)) / 2
  base + rOff + iOff + (j - (i + 2 * k - 1)) + 1

/-- Boolean DP predicate recording whether `G` contains an ordered `NM_k^<` inside `[i, j]`. -/
def hasNM {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j k : ℕ) : Bool :=
  if hk : k = 0 then true
  else if hij : i + (2 * k - 1) ≤ j ∧ j < N then
    hasNM G (i + 1) j k ||
    (if hj0 : 0 < j then hasNM G i (j - 1) k else false) ||
    (decide (G.Adj ⟨i, by omega⟩ ⟨j, hij.2⟩) &&
      if k = 1 then true
      else if hj0 : 0 < j then hasNM G (i + 1) (j - 1) (k - 1) else false)
  else false
termination_by (k, j - i)
decreasing_by all_goals omega

private lemma hasNM_mono_left {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {i j k : ℕ} (hk : 1 ≤ k) (hlo : i + 1 + (2 * k - 1) ≤ j) (hj : j < N)
    (h : hasNM G (i + 1) j k = true) : hasNM G i j k = true := by
  have hk0 : k ≠ 0 := by omega
  have hcond : i + (2 * k - 1) ≤ j ∧ j < N := ⟨by omega, hj⟩
  nth_rw 1 [hasNM]
  simp only [hk0, ↓reduceDIte, hcond, and_self, h, Bool.true_or]

private lemma hasNM_mono_right {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {i j k : ℕ} (hk : 1 ≤ k) (hlo : i + (2 * k - 1) ≤ j - 1) (hj : j < N)
    (h : hasNM G i (j - 1) k = true) : hasNM G i j k = true := by
  have hj0 : 0 < j := by omega
  have hk0 : k ≠ 0 := by omega
  have hcond : i + (2 * k - 1) ≤ j ∧ j < N := ⟨by omega, hj⟩
  nth_rw 1 [hasNM]
  simp only [hk0, ↓reduceDIte, hcond, and_self, hj0, h, Bool.or_true, Bool.true_or]

private lemma hasNM_base {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {i j : ℕ} (hi : i < j) (hj : j < N)
    (hadj : G.Adj ⟨i, by omega⟩ ⟨j, hj⟩) : hasNM G i j 1 = true := by
  have hk0 : (1 : ℕ) ≠ 0 := by omega
  have hcond : i + (2 * 1 - 1) ≤ j ∧ j < N := ⟨by omega, hj⟩
  have hj0 : 0 < j := by omega
  nth_rw 1 [hasNM]
  simp only [hk0, ↓reduceDIte, hcond, and_self, hj0, decide_eq_true hadj, ↓reduceIte,
    Bool.and_true, Bool.or_true]

private lemma hasNM_step {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {i j k : ℕ} (hk : 2 ≤ k) (hlo : i + (2 * k - 1) ≤ j) (hj : j < N)
    (hadj : G.Adj ⟨i, by omega⟩ ⟨j, hj⟩)
    (hsub : hasNM G (i + 1) (j - 1) (k - 1) = true) : hasNM G i j k = true := by
  have hj0 : 0 < j := by omega
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hcond : i + (2 * k - 1) ≤ j ∧ j < N := ⟨hlo, hj⟩
  nth_rw 1 [hasNM]
  simp only [hk0, ↓reduceDIte, hcond, and_self, hj0, hk1, ↓reduceIte, decide_eq_true hadj, hsub,
    Bool.and_self, Bool.or_true]

private lemma exists_rainbow_of_hasNM {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∀ k d i j : ℕ, d = j - i → 1 ≤ k → i + (2 * k - 1) ≤ j → j < N →
      hasNM G i j k = true →
      ∃ a b : Fin k → Fin N, StrictMono a ∧ StrictAnti b ∧
        ∀ t : Fin k, i ≤ (a t).1 ∧ (a t).1 < (b t).1 ∧ (b t).1 ≤ j ∧ G.Adj (a t) (b t) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihd =>
      intro i j hd hk hij hj htrue
      rw [hasNM] at htrue
      have hk0 : k ≠ 0 := by omega
      have hcond : i + (2 * k - 1) ≤ j ∧ j < N := ⟨hij, hj⟩
      simp only [hk0, ↓reduceDIte, hcond, and_self, Bool.or_eq_true] at htrue
      rcases htrue with (h1 | h2) | h3
      · by_cases hij1 : i + 1 + (2 * k - 1) ≤ j
        · obtain ⟨a, b, ha, hb, hab⟩ :=
            ihd (j - (i + 1)) (by omega) (i + 1) j rfl hk hij1 hj h1
          exact ⟨a, b, ha, hb, fun t ↦ let ht := hab t; ⟨by omega, ht.2.1, ht.2.2.1, ht.2.2.2⟩⟩
        · exfalso; rw [hasNM] at h1
          have hbad : ¬ (i + 1 + (2 * k - 1) ≤ j ∧ j < N) := fun h ↦ hij1 h.1
          simp only [hk0, ↓reduceDIte, hbad] at h1
          exact Bool.noConfusion h1
      · split_ifs at h2 with hj0
        · by_cases hij2 : i + (2 * k - 1) ≤ j - 1
          · obtain ⟨a, b, ha, hb, hab⟩ :=
              ihd (j - 1 - i) (by omega) i (j - 1) rfl hk hij2 (by omega) h2
            exact ⟨a, b, ha, hb, fun t ↦ let ht := hab t; ⟨ht.1, ht.2.1, by omega, ht.2.2.2⟩⟩
          · exfalso; rw [hasNM] at h2
            have hbad : ¬ (i + (2 * k - 1) ≤ j - 1 ∧ j - 1 < N) := fun h ↦ hij2 h.1
            simp only [hk0, ↓reduceDIte, hbad] at h2
            exact Bool.noConfusion h2
      · rw [Bool.and_eq_true, decide_eq_true_eq] at h3
        rcases eq_or_lt_of_le hk with rfl | hk2
        · refine ⟨fun _ ↦ ⟨i, by omega⟩, fun _ ↦ ⟨j, hj⟩,
            fun u v huv ↦ absurd huv (by omega), fun u v huv ↦ absurd huv (by omega),
            fun _ ↦ ⟨le_rfl, Fin.lt_def.mpr (by dsimp; omega), le_rfl, h3.1⟩⟩
        · have hk1 : k ≠ 1 := by omega
          have hj0 : 0 < j := by omega
          have hsub : hasNM G (i + 1) (j - 1) (k - 1) = true := by
            simpa [hk1, hj0] using h3.2
          obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ :=
            ihk (k - 1) (by omega) (j - 1 - (i + 1)) (i + 1) (j - 1) rfl
              (by omega) (by omega) (by omega) hsub
          let a : Fin k → Fin N :=
            fun t ↦ if ht : t.1 = 0 then ⟨i, by omega⟩ else a₀ ⟨t.1 - 1, by omega⟩
          let b : Fin k → Fin N :=
            fun t ↦ if ht : t.1 = 0 then ⟨j, hj⟩ else b₀ ⟨t.1 - 1, by omega⟩
          refine ⟨a, b, ?_, ?_, ?_⟩
          · intro u v huv
            dsimp only [a]
            by_cases hu : u.1 = 0 <;> by_cases hv : v.1 = 0
            · omega
            · simp only [hu, ↓reduceDIte, hv]
              exact Fin.lt_def.mpr (by have := (hab₀ ⟨v.1 - 1, by omega⟩).1; dsimp; omega)
            · omega
            · simp only [hu, hv, ↓reduceDIte]
              exact ha₀ (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp huv; omega))
          · intro u v huv
            dsimp only [b]
            by_cases hu : u.1 = 0 <;> by_cases hv : v.1 = 0
            · omega
            · simp only [hu, ↓reduceDIte, hv]
              exact Fin.lt_def.mpr (by have := (hab₀ ⟨v.1 - 1, by omega⟩).2.2.1; dsimp; omega)
            · omega
            · simp only [hu, hv, ↓reduceDIte]
              exact hb₀ (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp huv; omega))
          · intro t
            dsimp only [a, b]
            by_cases ht : t.1 = 0
            · simp only [ht, ↓reduceDIte]
              exact ⟨le_rfl, by omega, le_rfl, h3.1⟩
            · simp only [ht, ↓reduceDIte]
              have h := hab₀ ⟨t.1 - 1, by omega⟩
              exact ⟨by omega, h.2.1, by omega, h.2.2.2⟩

private lemma hasNM_eq_false_of_orderedFree {N n : ℕ} (hn : 1 ≤ n) (hN : 2 * n ≤ N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hfree : (nestedMatchingGraph n).OrderedFree G) :
    hasNM G 0 (N - 1) n = false := by
  by_contra h
  have htrue : hasNM G 0 (N - 1) n = true := by cases h' : hasNM G 0 (N - 1) n <;> simp_all
  obtain ⟨a, b, ha, hb, hab⟩ :=
    exists_rainbow_of_hasNM G n (N - 1) 0 (N - 1) rfl hn (by omega) (by omega) htrue
  exact hfree (isOrderedContained_nestedMatchingGraph_iff.mpr
    ⟨a, b, ha, hb, fun t ↦ ⟨(hab t).2.1, (hab t).2.2.2⟩⟩)

/-- Canonical ordered list of `(k, i, j)` variable descriptors (`0` for edges, `k ≥ 1` for DP). -/
def varTagList (N n : ℕ) : List (Nat × Nat × Nat) :=
  let edges := (List.range N).flatMap fun i ↦
    ((List.range N).filter (i < ·)).map fun j ↦ (0, i, j)
  let dps := (List.range' 1 n).flatMap fun k ↦
    (List.range N).flatMap fun i ↦
      ((List.range N).filter (i + (2 * k - 1) ≤ ·)).map fun j ↦ (k, i, j)
  (0, 0, 0) :: (edges ++ dps)

/-- Decode upper-triangular index `pos` into `(row, offset)` for initial row width `w`. -/
def findTriPos : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _ => (0, 0)
  | fuel + 1, w, pos, i =>
    if pos < w then (i, pos)
    else findTriPos fuel (w - 1) (pos - w) (i + 1)

/-- Decode DP variable `x` across sizes `k..n` into `(k, i, j)`. -/
def decodeVarLoop (N n x : ℕ) : ℕ → ℕ → Nat × Nat × Nat
  | 0, _ => (0, 0, 0)
  | fuel + 1, k =>
    if k > n then (0, 0, 0)
    else
      let lo := (N * (N - 1)) / 2 + kOffN N (k - 1) + 1
      let cnt := N - (2 * k - 1)
      let hi := lo + (cnt * (cnt + 1)) / 2
      if x < hi then
        let p := findTriPos N cnt (x - lo) 0
        (k, p.1, p.1 + (2 * k - 1) + p.2)
      else decodeVarLoop N n x fuel (k + 1)

/-- Decode SAT variable index `x` into `(k, i, j)` (`0` for edges, `k ≥ 1` for DP). -/
def decodeVar (N n x : ℕ) : Nat × Nat × Nat :=
  if x = 0 then (0, 0, 0)
  else if x ≤ (N * (N - 1)) / 2 then
    let p := findTriPos N (N - 1) (x - 1) 0
    (0, p.1, p.1 + 1 + p.2)
  else decodeVarLoop N n x n 1

/-- `T8` inverse lookup table mapping variable IDs to `(k, i, j)`. -/
def buildVarT8 (N n : ℕ) : T8 (Nat × Nat × Nat) :=
  T8.ofFn (decodeVar N n)

/-- Check that `vt` agrees with `edgeVar N i j` for all `0 ≤ i < j < N`. -/
def checkEdgeVars (N : ℕ) (vt : T8 (Nat × Nat × Nat)) : Bool :=
  (List.range N).all fun i ↦ (List.range N).all fun j ↦
    !(decide (i < j)) ||
      (let p := vt.get (edgeVar N i j)
       decide (p.1 = 0 ∧ p.2.1 = i ∧ p.2.2 = j ∧ edgeVar N i j < 4096))

/-- Check that `vt` agrees with `dpVar N i j k` for a single DP layer `k`. -/
def checkDpVarsK (N k : ℕ) (vt : T8 (Nat × Nat × Nat)) : Bool :=
  (List.range N).all fun i ↦ (List.range N).all fun j ↦
    !(decide (i + (2 * k - 1) ≤ j)) ||
      (let p := vt.get (dpVar N i j k)
       decide (p.1 = k ∧ p.2.1 = i ∧ p.2.2 = j ∧ dpVar N i j k < 4096))

private lemma vt_edgeVar {N : ℕ} {vt : T8 (Nat × Nat × Nat)} (h : checkEdgeVars N vt = true)
    {i j : ℕ} (hi : i < j) (hj : j < N) :
    vt.get (edgeVar N i j) = (0, i, j) ∧ edgeVar N i j < 4096 := by
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr (hi.trans hj))
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h2
  rcases h2 with hbad | ⟨h1', h2', h3', h4'⟩
  · exact absurd hi hbad
  · exact ⟨Prod.ext h1' (Prod.ext h2' h3'), h4'⟩

private lemma vt_dpVar {N n : ℕ} {vt : T8 (Nat × Nat × Nat)}
    (h : ∀ k, 1 ≤ k → k ≤ n → checkDpVarsK N k vt = true)
    {k i j : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hij : i + (2 * k - 1) ≤ j) (hj : j < N) :
    vt.get (dpVar N i j k) = (k, i, j) ∧ dpVar N i j k < 4096 := by
  have hi_mem : i ∈ List.range N := List.mem_range.mpr (by omega)
  have hj_mem : j ∈ List.range N := List.mem_range.mpr hj
  have h1 := List.all_eq_true.mp (h k hk1 hkn) i hi_mem
  have h2 := List.all_eq_true.mp h1 j hj_mem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h2
  rcases h2 with hbad | ⟨h1', h2', h3', h4'⟩
  · exact absurd hij hbad
  · exact ⟨Prod.ext h1' (Prod.ext h2' h3'), h4'⟩

/-- Variable valuation induced by a graph `G : SimpleGraph (Fin N)` via `vt`. -/
def evalVar {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (vt : T8 (Nat × Nat × Nat)) (x : ℕ) : Bool :=
  let (k, i, j) := vt.get x
  if hi : i < N then
    if hj : j < N then
      if k = 0 then decide (G.Adj ⟨i, hi⟩ ⟨j, hj⟩)
      else hasNM G i j k
    else false
  else false

private lemma evalVar_edgeVar {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {vt : T8 (Nat × Nat × Nat)} (hc : checkEdgeVars N vt = true) {i j : ℕ}
    (hi : i < j) (hj : j < N) :
    evalVar G vt (edgeVar N i j) = decide (G.Adj ⟨i, by omega⟩ ⟨j, hj⟩) := by
  have h := (vt_edgeVar hc hi hj).1
  dsimp only [evalVar]; rw [h]
  simp [show i < N by omega, hj]

private lemma evalVar_dpVar {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {vt : T8 (Nat × Nat × Nat)} (hc : ∀ k, 1 ≤ k → k ≤ n → checkDpVarsK N k vt = true)
    {k i j : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hij : i + (2 * k - 1) ≤ j) (hj : j < N) :
    evalVar G vt (dpVar N i j k) = hasNM G i j k := by
  have h := (vt_dpVar hc hk1 hkn hij hj).1
  dsimp only [evalVar]; rw [h]
  simp [show i < N by omega, hj, show k ≠ 0 by omega]

end DpSemantics

/-! ### 3. LRAT resolution checker and soundness theorem -/

section LratChecker

/-- Variable index of a signed integer literal. -/
def litVar (l : Int) : Nat := l.natAbs

/-- Polarity of a signed integer literal (`true` iff `0 < l`). -/
def litPol (l : Int) : Bool := decide (0 < l)

/-- Evaluate a clause `List Int` under a Boolean variable assignment `v`. -/
def evalClause (v : Nat → Bool) : List Int → Bool
  | [] => false
  | l :: ls => (v (litVar l) == litPol l) || evalClause v ls

/-- Assign all literals of a clause to false inside the unit-propagation table `a`. -/
def setNegList (a : T8 (Option Bool)) : List Int → T8 (Option Bool)
  | [] => a
  | l :: ls => setNegList (a.set (litVar l) (some (!litPol l))) ls

/-- Check that every remaining literal in a clause is currently falsified under `a`. -/
def checkRest (a : T8 (Option Bool)) : List Int → Bool
  | [] => true
  | l :: ls =>
    match a.get (litVar l) with
    | some b => if b == litPol l then false else checkRest a ls
    | none => false

/-- Check whether `cl` is falsified (`some none`) or propagates a single unit (`some (some l)`). -/
def checkHint (a : T8 (Option Bool)) : List Int → Option (Option Int)
  | [] => some none
  | l :: ls =>
    match a.get (litVar l) with
    | some b => if b == litPol l then none else checkHint a ls
    | none => if checkRest a ls then some (some l) else none

/-- Decode an original DP CNF clause from its packed natural-number tag `h ≥ 2048`. -/
def origClause (N n h : Nat) : Option (List Int) :=
  let code := h - 2048
  let kind := code % 8
  let rest := code / 8
  let i := rest % 32
  let rest2 := rest / 32
  let j := rest2 % 32
  let k := rest2 / 32
  match kind with
  | 0 => some [-(dpVar N 0 (N - 1) n : Int)]
  | 1 =>
    if i < j ∧ j < k ∧ k < N then
      some [(edgeVar N i j : Int), (edgeVar N i k : Int), (edgeVar N j k : Int)]
    else none
  | 2 =>
    if i + 2 * k ≤ j ∧ j < N ∧ 1 ≤ k ∧ k ≤ n then
      some [-(dpVar N (i + 1) j k : Int), (dpVar N i j k : Int)]
    else none
  | 3 =>
    if i + 2 * k ≤ j ∧ j < N ∧ 1 ≤ k ∧ k ≤ n then
      some [-(dpVar N i (j - 1) k : Int), (dpVar N i j k : Int)]
    else none
  | 4 =>
    if i + 1 ≤ j ∧ j < N then
      some [-(edgeVar N i j : Int), (dpVar N i j 1 : Int)]
    else none
  | 5 =>
    if i + (2 * k - 1) ≤ j ∧ j < N ∧ 2 ≤ k ∧ k ≤ n then
      some [-(edgeVar N i j : Int), -(dpVar N (i + 1) (j - 1) (k - 1) : Int),
        (dpVar N i j k : Int)]
    else none
  | _ => none

/-- Look up either a previously derived clause (`1 ≤ h < bound`) or an original DP CNF clause. -/
def getClause (N n : Nat) (db : T8 (List Int)) (bound h : Nat) : Option (List Int) :=
  if h < 2048 then
    if 1 ≤ h ∧ h < bound then some (db.get h) else none
  else origClause N n h

/-- Execute an LRAT reverse-unit-propagation hint chain starting from negated clause `a`. -/
def runHints (N n : Nat) (db : T8 (List Int)) (bound : Nat)
    (a : T8 (Option Bool)) : List Nat → Bool
  | [] => false
  | hnd :: hs =>
    match getClause N n db bound hnd with
    | none => false
    | some cl =>
      match checkHint a cl with
      | none => false
      | some none => true
      | some (some l) => runHints N n db bound (a.set (litVar l) (some (litPol l))) hs

/-- Recursive binary-split checker verifying derived LRAT clauses in `[lo, lo + len)`. -/
def checkRangeAux (N n : Nat) (db : T8 (List Int)) (ht : T8 (List Nat)) :
    Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | _, lo, 1 =>
    (db.get lo).all (fun l ↦ decide (litVar l < 4096)) &&
      runHints N n db lo (setNegList (T8.mkConst none) (db.get lo)) (ht.get lo)
  | 0, _, _ => false
  | fuel + 1, lo, len =>
    let half := len / 2
    checkRangeAux N n db ht fuel lo half &&
      checkRangeAux N n db ht fuel (lo + half) (len - half)

private lemma litVar_nat {m : Nat} : litVar (m : Int) = m := rfl
private lemma litVar_neg_nat {m : Nat} : litVar (-(m : Int)) = m := Int.natAbs_neg m
private lemma litPol_nat {m : Nat} (hm : 0 < m) : litPol (m : Int) = true := by
  simp [litPol, hm]
private lemma litPol_neg_nat {m : Nat} : litPol (-(m : Int)) = false := by
  simp [litPol]

private lemma origClause_tri_sound {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hblue : (⊤ : SimpleGraph (Fin 3)).OrderedFree Gᶜ)
    {vt : T8 (Nat × Nat × Nat)} (he : checkEdgeVars N vt = true)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hkN : k < N) :
    (∀ l ∈ [(edgeVar N i j : Int), (edgeVar N i k : Int), (edgeVar N j k : Int)],
        litVar l < 4096) ∧
      evalClause (evalVar G vt)
        [(edgeVar N i j : Int), (edgeVar N i k : Int), (edgeVar N j k : Int)] = true := by
  have hvt12 := vt_edgeVar he hij (hjk.trans hkN)
  have hvt13 := vt_edgeVar he (hij.trans hjk) hkN
  have hvt23 := vt_edgeVar he hjk hkN
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    exacts [hvt12.2, hvt13.2, hvt23.2]
  · simp only [evalClause, Bool.or_eq_true, beq_iff_eq]
    by_cases hij_adj : G.Adj ⟨i, by omega⟩ ⟨j, hjk.trans hkN⟩
    · left; rw [litVar_nat, litPol_nat (by dsimp [edgeVar]; omega),
        evalVar_edgeVar G he hij (hjk.trans hkN)]; simp [hij_adj]
    by_cases hik_adj : G.Adj ⟨i, by omega⟩ ⟨k, hkN⟩
    · right; left; rw [litVar_nat, litPol_nat (by dsimp [edgeVar]; omega),
        evalVar_edgeVar G he (hij.trans hjk) hkN]; simp [hik_adj]
    by_cases hjk_adj : G.Adj ⟨j, hjk.trans hkN⟩ ⟨k, hkN⟩
    · right; right; left; rw [litVar_nat, litPol_nat (by dsimp [edgeVar]; omega),
        evalVar_edgeVar G he hjk hkN]; simp [hjk_adj]
    exfalso
    let v0 : Fin N := ⟨i, by omega⟩
    let v1 : Fin N := ⟨j, hjk.trans hkN⟩
    let v2 : Fin N := ⟨k, hkN⟩
    let f : Fin 3 → Fin N := ![v0, v1, v2]
    have hf : StrictMono f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact absurd hab (by decide)
      · exact Fin.lt_def.mpr (by dsimp [f, v0, v1]; exact hij)
      · exact Fin.lt_def.mpr (by dsimp [f, v0, v2]; exact hij.trans hjk)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact Fin.lt_def.mpr (by dsimp [f, v1, v2]; exact hjk)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    refine hblue ⟨OrderedCopy.ofStrictMono f hf (fun {a b} hab ↦ by
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact ⟨Fin.ne_of_lt (hf (by decide)), hij_adj⟩
      · exact ⟨Fin.ne_of_lt (hf (by decide)), hik_adj⟩
      · exact ⟨Fin.ne_of_gt (hf (by decide)), fun h ↦ hij_adj h.symm⟩
      · exact absurd rfl hab
      · exact ⟨Fin.ne_of_lt (hf (by decide)), hjk_adj⟩
      · exact ⟨Fin.ne_of_gt (hf (by decide)), fun h ↦ hik_adj h.symm⟩
      · exact ⟨Fin.ne_of_gt (hf (by decide)), fun h ↦ hjk_adj h.symm⟩
      · exact absurd rfl hab)⟩

/-- Soundness of `origClause`: every decoded original DP CNF clause holds under `evalVar G vt`. -/
theorem origClause_sound {N n : ℕ} (hn : 1 ≤ n) (hN : 2 * n ≤ N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hred : (nestedMatchingGraph n).OrderedFree G)
    (hblue : (⊤ : SimpleGraph (Fin 3)).OrderedFree Gᶜ)
    {vt : T8 (Nat × Nat × Nat)} (he : checkEdgeVars N vt = true)
    (hd : ∀ k, 1 ≤ k → k ≤ n → checkDpVarsK N k vt = true)
    {h : Nat} {cl : List Int} (hcl : origClause N n h = some cl) :
    (∀ l ∈ cl, litVar l < 4096) ∧ evalClause (evalVar G vt) cl = true := by
  dsimp only [origClause] at hcl
  split at hcl
  · injection hcl with hcl; subst hcl
    have h0 := hasNM_eq_false_of_orderedFree hn hN hred
    have hvt := vt_dpVar (n := n) hd (k := n) (i := 0) (j := N - 1)
      hn le_rfl (by omega) (by omega)
    have hev := evalVar_dpVar (n := n) G hd (k := n) (i := 0) (j := N - 1)
      hn le_rfl (by omega) (by omega)
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · simp only [List.mem_singleton] at hl; subst hl; rw [litVar_neg_nat]; exact hvt.2
    · simp only [evalClause, Bool.or_false, beq_iff_eq]
      rw [litVar_neg_nat, litPol_neg_nat, hev, h0]
  · split_ifs at hcl with hcond
    rcases hcond with ⟨hij, hjk, hkN⟩
    injection hcl with hcl; subst hcl
    exact origClause_tri_sound hblue he hij hjk hkN
  · split_ifs at hcl with hcond
    rcases hcond with ⟨h1, h2, h3, h4⟩
    injection hcl with hcl; subst hcl
    set i := (h - 2048) / 8 % 32
    set j := (h - 2048) / 8 / 32 % 32
    set k := (h - 2048) / 8 / 32 / 32
    have hvt1 := vt_dpVar (n := n) hd (k := k) (i := i + 1) (j := j) h3 h4 (by omega) h2
    have hvt2 := vt_dpVar (n := n) hd (k := k) (i := i) (j := j) h3 h4 (by omega) h2
    have hev1 := evalVar_dpVar (n := n) G hd (k := k) (i := i + 1) (j := j) h3 h4 (by omega) h2
    have hev2 := evalVar_dpVar (n := n) G hd (k := k) (i := i) (j := j) h3 h4 (by omega) h2
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [litVar_neg_nat]; exact hvt1.2
      · exact hvt2.2
    · simp only [evalClause, Bool.or_eq_true, beq_iff_eq]
      rw [litVar_neg_nat, litPol_neg_nat, litVar_nat,
        litPol_nat (by dsimp [dpVar]; omega), hev1, hev2]
      cases hb : hasNM G (i + 1) j k with
      | false => left; rfl
      | true => right; left; exact hasNM_mono_left G h3 (by omega) h2 hb
  · split_ifs at hcl with hcond
    rcases hcond with ⟨h1, h2, h3, h4⟩
    injection hcl with hcl; subst hcl
    set i := (h - 2048) / 8 % 32
    set j := (h - 2048) / 8 / 32 % 32
    set k := (h - 2048) / 8 / 32 / 32
    have hvt1 := vt_dpVar (n := n) hd (k := k) (i := i) (j := j - 1) h3 h4 (by omega) (by omega)
    have hvt2 := vt_dpVar (n := n) hd (k := k) (i := i) (j := j) h3 h4 (by omega) h2
    have hev1 := evalVar_dpVar (n := n) G hd (k := k) (i := i) (j := j - 1) h3 h4
      (by omega) (by omega)
    have hev2 := evalVar_dpVar (n := n) G hd (k := k) (i := i) (j := j) h3 h4 (by omega) h2
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [litVar_neg_nat]; exact hvt1.2
      · exact hvt2.2
    · simp only [evalClause, Bool.or_eq_true, beq_iff_eq]
      rw [litVar_neg_nat, litPol_neg_nat, litVar_nat,
        litPol_nat (by dsimp [dpVar]; omega), hev1, hev2]
      cases hb : hasNM G i (j - 1) k with
      | false => left; rfl
      | true => right; left; exact hasNM_mono_right G h3 (by omega) h2 hb
  · split_ifs at hcl with hcond
    rcases hcond with ⟨h1, h2⟩
    injection hcl with hcl; subst hcl
    set i := (h - 2048) / 8 % 32
    set j := (h - 2048) / 8 / 32 % 32
    have hvt1 := vt_edgeVar he (i := i) (j := j) (by omega) h2
    have hvt2 := vt_dpVar (n := n) hd (k := 1) (i := i) (j := j) le_rfl hn (by omega) h2
    have hev1 := evalVar_edgeVar G he (i := i) (j := j) (by omega) h2
    have hev2 := evalVar_dpVar (n := n) G hd (k := 1) (i := i) (j := j) le_rfl hn (by omega) h2
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [litVar_neg_nat]; exact hvt1.2
      · exact hvt2.2
    · simp only [evalClause, Bool.or_eq_true, beq_iff_eq]
      rw [litVar_neg_nat, litPol_neg_nat, litVar_nat,
        litPol_nat (by dsimp [dpVar]; omega), hev1, hev2]
      cases hb : decide (G.Adj ⟨i, by omega⟩ ⟨j, h2⟩) with
      | false => left; rfl
      | true => right; left; exact hasNM_base G (by omega) h2 (of_decide_eq_true hb)
  · split_ifs at hcl with hcond
    rcases hcond with ⟨h1, h2, h3, h4⟩
    injection hcl with hcl; subst hcl
    set i := (h - 2048) / 8 % 32
    set j := (h - 2048) / 8 / 32 % 32
    set k := (h - 2048) / 8 / 32 / 32
    have hvt1 := vt_edgeVar he (i := i) (j := j) (by omega) h2
    have hvt2 := vt_dpVar (n := n) hd (k := k - 1) (i := i + 1) (j := j - 1)
      (by omega) (by omega) (by omega) (by omega)
    have hvt3 := vt_dpVar (n := n) hd (k := k) (i := i) (j := j) (by omega) h4 h1 h2
    have hev1 := evalVar_edgeVar G he (i := i) (j := j) (by omega) h2
    have hev2 := evalVar_dpVar (n := n) G hd (k := k - 1) (i := i + 1) (j := j - 1)
      (by omega) (by omega) (by omega) (by omega)
    have hev3 := evalVar_dpVar (n := n) G hd (k := k) (i := i) (j := j) (by omega) h4 h1 h2
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [litVar_neg_nat]; exact hvt1.2
      · rw [litVar_neg_nat]; exact hvt2.2
      · exact hvt3.2
    · simp only [evalClause, Bool.or_eq_true, beq_iff_eq]
      rw [litVar_neg_nat, litPol_neg_nat, litVar_neg_nat, litPol_neg_nat,
        litVar_nat, litPol_nat (by dsimp [dpVar]; omega), hev1, hev2, hev3]
      cases hb1 : decide (G.Adj ⟨i, by omega⟩ ⟨j, h2⟩) with
      | false => left; rfl
      | true =>
        cases hb2 : hasNM G (i + 1) (j - 1) (k - 1) with
        | false => right; left; rfl
        | true => right; right; left; exact hasNM_step G h3 h1 h2 (of_decide_eq_true hb1) hb2
  · cases hcl

private def Agree (v : Nat → Bool) (a : T8 (Option Bool)) : Prop :=
  ∀ k b, k < 4096 → a.get k = some b → v k = b

private lemma agree_mkConst (v : Nat → Bool) : Agree v (T8.mkConst none) := fun k b _ h ↦ by
  rw [T8.get_mkConst] at h; cases h

private lemma agree_set {v : Nat → Bool} {a : T8 (Option Bool)} (ha : Agree v a)
    {k : Nat} (hk : k < 4096) {b : Bool} (hvk : v k = b) : Agree v (a.set k (some b)) := by
  intro k' b' hk' hget
  by_cases heq : k = k'
  · subst heq; rw [T8.get_set_eq] at hget; injection hget with hb; exact hb ▸ hvk
  · rw [T8.get_set_ne _ hk hk' heq] at hget; exact ha k' b' hk' hget

private lemma agree_setNegList {v : Nat → Bool} :
    ∀ {a : T8 (Option Bool)} {lits : List Int},
      (∀ l ∈ lits, litVar l < 4096) → evalClause v lits = false → Agree v a →
      Agree v (setNegList a lits)
  | _, [], _, _, ha => ha
  | a, x :: ls, hbd, heval, ha => by
    simp only [evalClause, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at heval
    have hnot : v (litVar x) = !(litPol x) := by
      cases h1 : v (litVar x) <;> cases h2 : litPol x <;> simp_all
    exact agree_setNegList (lits := ls) (fun y hy ↦ hbd y (List.mem_cons_of_mem x hy)) heval.2
      (agree_set ha (hbd x List.mem_cons_self) hnot)

private lemma checkRest_sound {v : Nat → Bool} {a : T8 (Option Bool)} (ha : Agree v a) :
    ∀ {ls : List Int}, (∀ l ∈ ls, litVar l < 4096) → checkRest a ls = true →
      evalClause v ls = false
  | [], _, _ => rfl
  | l :: ls, hbd, h => by
    dsimp only [checkRest] at h
    cases hget : a.get (litVar l) with
    | none => simp [hget] at h
    | some b =>
      simp only [hget] at h
      by_cases hpol : (b == litPol l) = true
      · simp only [hpol, ↓reduceIte] at h; cases h
      · simp only [hpol] at h
        have hv := ha (litVar l) b (hbd l List.mem_cons_self) hget
        have hne : (v (litVar l) == litPol l) = false := by
          rw [hv]; exact Bool.eq_false_iff.mpr hpol
        simp only [evalClause, hne, Bool.false_or]
        exact checkRest_sound ha (fun x hx ↦ hbd x (List.mem_cons_of_mem l hx)) h

private lemma checkHint_sound {v : Nat → Bool} :
    ∀ {a : T8 (Option Bool)} {cl : List Int},
      (∀ l ∈ cl, litVar l < 4096) → Agree v a → evalClause v cl = true →
      match checkHint a cl with
      | none => True
      | some none => False
      | some (some l) => Agree v (a.set (litVar l) (some (litPol l)))
  | _, [], _, _, hev => by simp [evalClause] at hev
  | a, l :: ls, hbd, ha, hev => by
    dsimp only [checkHint]
    cases hget : a.get (litVar l) with
    | some b =>
      dsimp only
      by_cases hpol : (b == litPol l) = true
      · simp only [hpol, ↓reduceIte]
      · simp only [hpol]
        have hv := ha (litVar l) b (hbd l List.mem_cons_self) hget
        have hne : (v (litVar l) == litPol l) = false := by
          rw [hv]; exact Bool.eq_false_iff.mpr hpol
        simp only [evalClause, hne, Bool.false_or] at hev
        exact checkHint_sound (fun x hx ↦ hbd x (List.mem_cons_of_mem l hx)) ha hev
    | none =>
      dsimp only
      by_cases hrest : checkRest a ls = true
      · simp only [hrest, ↓reduceIte]
        have hls := checkRest_sound ha (fun x hx ↦ hbd x (List.mem_cons_of_mem l hx)) hrest
        simp only [evalClause, hls, Bool.or_false, beq_iff_eq] at hev
        exact agree_set ha (hbd l List.mem_cons_self) hev
      · simp only [hrest]; trivial

private lemma runHints_sound {N n : ℕ} {db : T8 (List Int)} {bound : ℕ} {v : Nat → Bool}
    (hdb : ∀ h cl, getClause N n db bound h = some cl →
      (∀ l ∈ cl, litVar l < 4096) ∧ evalClause v cl = true) :
    ∀ {a : T8 (Option Bool)} {hs : List Nat}, Agree v a →
      runHints N n db bound a hs = true → False
  | _, [], _, h => by simp [runHints] at h
  | a, hnd :: hs, ha, h => by
    dsimp only [runHints] at h
    cases hcl : getClause N n db bound hnd with
    | none => simp [hcl] at h
    | some cl =>
      simp only [hcl] at h
      obtain ⟨hbd, heval⟩ := hdb hnd cl hcl
      have hchk := checkHint_sound hbd ha heval
      cases hres : checkHint a cl with
      | none => simp [hres] at h
      | some o =>
        cases o with
        | none => simp [hres] at hchk
        | some l =>
          simp only [hres] at h hchk
          exact runHints_sound hdb hchk h

private lemma checkRangeAux_one_sound {N n : ℕ} {db : T8 (List Int)} {ht : T8 (List Nat)}
    {v : Nat → Bool}
    (horig : ∀ h cl, origClause N n h = some cl →
      (∀ l ∈ cl, litVar l < 4096) ∧ evalClause v cl = true)
    (fuel r : ℕ)
    (hchk : checkRangeAux N n db ht fuel r 1 = true)
    (hprev : ∀ s, 1 ≤ s → s < r →
      (∀ l ∈ db.get s, litVar l < 4096) ∧ evalClause v (db.get s) = true) :
    (∀ l ∈ db.get r, litVar l < 4096) ∧ evalClause v (db.get r) = true := by
  have hrun : ((db.get r).all (fun l ↦ decide (litVar l < 4096)) &&
      runHints N n db r (setNegList (T8.mkConst none) (db.get r)) (ht.get r)) = true := by
    cases fuel <;> exact hchk
  rw [Bool.and_eq_true, List.all_eq_true] at hrun
  have hbd : ∀ l ∈ db.get r, litVar l < 4096 := fun l hl ↦ of_decide_eq_true (hrun.1 l hl)
  refine ⟨hbd, ?_⟩
  by_contra hnot
  have hfls : evalClause v (db.get r) = false := by
    cases h' : evalClause v (db.get r) <;> simp_all
  have ha := agree_setNegList hbd hfls (agree_mkConst v)
  have hget : ∀ h cl, getClause N n db r h = some cl →
      (∀ l ∈ cl, litVar l < 4096) ∧ evalClause v cl = true := fun h cl hcl ↦ by
    dsimp only [getClause] at hcl
    split_ifs at hcl with hlt hb
    · injection hcl with hcl; subst hcl
      exact hprev h hb.1 hb.2
    · exact horig h cl hcl
  exact runHints_sound hget ha hrun.2

/-- Soundness of `checkRangeAux`: every derived clause in `[lo, lo + len)` is satisfied by `v`. -/
theorem checkRangeAux_sound {N n : ℕ} {db : T8 (List Int)} {ht : T8 (List Nat)}
    {v : Nat → Bool}
    (horig : ∀ h cl, origClause N n h = some cl →
      (∀ l ∈ cl, litVar l < 4096) ∧ evalClause v cl = true) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → lo + len ≤ 4096 → 1 ≤ lo →
      checkRangeAux N n db ht fuel lo len = true →
      (∀ r, 1 ≤ r → r < lo →
        (∀ l ∈ db.get r, litVar l < 4096) ∧ evalClause v (db.get r) = true) →
      ∀ r, lo ≤ r → r < lo + len →
        (∀ l ∈ db.get r, litVar l < 4096) ∧ evalClause v (db.get r) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hpow hlim hlo1 hchk hprev r hr1 hr2
    have hlen : len ≤ 1 := by simpa using hpow
    rcases eq_or_lt_of_le hlen with rfl | h0
    · have hr : r = lo := by omega
      subst hr; exact checkRangeAux_one_sound horig 0 r hchk hprev
    · omega
  | succ fuel ih =>
    intro lo len hpow hlim hlo1 hchk hprev r hr1 hr2
    rcases Nat.eq_zero_or_pos len with rfl | hlen_pos
    · omega
    rcases eq_or_lt_of_le (show 1 ≤ len by omega) with rfl | hlen2
    · have hr : r = lo := by omega
      subst hr; exact checkRangeAux_one_sound horig (fuel + 1) r hchk hprev
    · have hcase : checkRangeAux N n db ht (fuel + 1) lo len =
          (checkRangeAux N n db ht fuel lo (len / 2) &&
            checkRangeAux N n db ht fuel (lo + len / 2) (len - len / 2)) := by
        rcases len with _ | _ | len
        · exact absurd hlen2 (by decide)
        · exact absurd hlen2 (by decide)
        · rfl
      rw [hcase, Bool.and_eq_true] at hchk
      have hpow1 : len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hpow; omega
      have hpow2 : len - len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hpow; omega
      have hleft := ih lo (len / 2) hpow1 (by omega) hlo1 hchk.1 hprev
      by_cases hr_half : r < lo + len / 2
      · exact hleft r hr1 hr_half
      · refine ih (lo + len / 2) (len - len / 2) hpow2 (by omega) (by omega) hchk.2
          ?_ r (by omega) (by omega)
        intro s hs1 hs2
        by_cases hs_lo : s < lo
        · exact hprev s hs1 hs_lo
        · exact hleft s (by omega) hs2

end LratChecker

end Papers.arxiv_2201_07637
