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

public import Mathlib.Data.Nat.Notation

/-!
# Decidable Combinatorial Verification Engine for Covering Systems of Size $k \le 5$

This module implements the finite combinatorial case-analysis decision procedure for minimal
ordered interval covering systems with $2 \le k \le 5$ intervals (`arXiv:2205.07225v1`, Section 2,
Remark 2.9 / Theorem 1.3), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07225.gridStride`: grid spacing `4` separating adjacent raw endpoints.
- `Papers.arxiv_2205_07225.WholeRule`, `Papers.arxiv_2205_07225.VfItem`: flat rules for
  whole-interval covering and intermediate-value split constraints.
- `Papers.arxiv_2205_07225.allZoneLists`: exhaustive enumeration of valid boundary-zone layouts.
- `Papers.arxiv_2205_07225.checkZoneLayout`: decidable verifier for a single boundary-zone
  layout across all unpruned permutations of `Fin k`.
- `Papers.arxiv_2205_07225.checkZonesList`: binary-tree batch verifier over a list of zone
  layouts.
- `Papers.arxiv_2205_07225.checkAllZones_two`,
  `Papers.arxiv_2205_07225.checkAllZones_three`: exhaustive proofs for $k \in \{2, 3\}$.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 2, Remark 2.9 & Section 1, Theorem 1.3: combinatorial reduction and verification engine
    for all permutations and boundary-zone configurations with $2 \le k \le 5$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-- Flat record for a whole-interval image rule `f([a, b]) = [c, d]`. -/
structure WholeRule where
  /-- Left domain endpoint grid coordinate. -/
  a : ℕ
  /-- Right domain endpoint grid coordinate. -/
  b : ℕ
  /-- Left image endpoint grid coordinate. -/
  c : ℕ
  /-- Right image endpoint grid coordinate. -/
  d : ℕ
  deriving DecidableEq

/-- Flat record for an interval-valued point constraint `lo ≤ f(p) ≤ hi`. -/
structure VfItem where
  /-- Domain point grid coordinate. -/
  p : ℕ
  /-- Lower bound on `f(p)`. -/
  lo : ℕ
  /-- Upper bound on `f(p)`. -/
  hi : ℕ
  /-- `true` if generated from an inserted midpoint split. -/
  gen : Bool
  deriving DecidableEq

/-- Grid spacing separating consecutive raw endpoint/split coordinates so midpoint bisection can
refine each elementary interval up to twice without losing strict integer spacing. -/
def gridStride : ℕ := 4

/-- Strict call-by-value WHNF evaluation helper for natural numbers. -/
def withNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- Extensional simplification lemma for `withNat`. -/
@[simp]
theorem withNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) : withNat n k = k n := by
  cases n <;> rfl

/-- Strict call-by-value WHNF evaluation helper for lists of natural numbers. -/
def withNatList {α : Type*} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => withNat x fun x' ↦ withNatList xs fun xs' ↦ k (x' :: xs')

/-- Extensional simplification lemma for `withNatList` with an arbitrary continuation. -/
@[simp]
theorem withNatList_eq {α : Type*} (xs : List ℕ) (k : List ℕ → α) :
    withNatList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [withNatList, ih]

/-- Lookup the `n`-th element of a list of natural numbers, defaulting to `0`. -/
def nthZero : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthZero xs n

/-- Boolean membership test for `ℕ` in a list. -/
def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys =>
    match Nat.beq x y with
    | true => true
    | false => memNat x ys

/-- Contiguous range `[s, s + 1, ..., s + n - 1]`. -/
def rangeFrom : ℕ → ℕ → List ℕ
  | _, 0 => []
  | s, n + 1 => s :: rangeFrom (s + 1) n

/-- Count occurrences of `target` in a list of natural numbers. -/
def countEq (target : ℕ) : List ℕ → ℕ
  | [] => 0
  | z :: zs =>
    match Nat.beq z target with
    | true => countEq target zs + 1
    | false => countEq target zs

/-- Count occurrences of `target` strictly before position `q` in a list. -/
def countEqBefore (target : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _, [] => 0
  | q + 1, z :: zs =>
    match Nat.beq z target with
    | true => countEqBefore target q zs + 1
    | false => countEqBefore target q zs

/-- Non-empty-accumulator fold over `VfItem` constraints inside `[u, v]`. -/
noncomputable def foldVfBox1 (u v : ℕ) (vf : List VfItem) (accL accR : ℕ) :
    Option (ℕ × ℕ) :=
  List.rec
    (fun accL accR ↦
      match Nat.ble accL accR with
      | true => some (accL, accR)
      | false => none)
    (fun item _ ih accL accR ↦
      match item with
      | ⟨p, lo, hi, _⟩ =>
        match Nat.ble u p && Nat.ble p v with
        | true =>
          ih (match Nat.ble accL hi with | true => accL | false => hi)
             (match Nat.ble accR lo with | true => lo | false => accR)
        | false => ih accL accR)
    vf accL accR

/-- Initial fold over `VfItem` constraints inside `[u, v]`. -/
noncomputable def foldVfBox0 (u v : ℕ) (vf : List VfItem) : Option (ℕ × ℕ) :=
  List.rec none
    (fun item rest ih ↦
      match item with
      | ⟨p, lo, hi, _⟩ =>
        match Nat.ble u p && Nat.ble p v with
        | true => foldVfBox1 u v rest hi lo
        | false => ih)
    vf

/-- Non-empty-accumulator fold over exact point rules `(p, y)` inside `[u, v]`. -/
noncomputable def foldPtBox1 (u v : ℕ) (vf : List VfItem)
    (pf : List (ℕ × ℕ)) (accL accR : ℕ) : Option (ℕ × ℕ) :=
  List.rec
    (fun accL accR ↦ foldVfBox1 u v vf accL accR)
    (fun item _ ih accL accR ↦
      match item with
      | (p, y) =>
        match Nat.ble u p && Nat.ble p v with
        | true =>
          ih (match Nat.ble accL y with | true => accL | false => y)
             (match Nat.ble accR y with | true => y | false => accR)
        | false => ih accL accR)
    pf accL accR

/-- Initial fold over exact point rules `(p, y)` and `VfItem` constraints inside `[u, v]`. -/
noncomputable def foldPtBox0 (u v : ℕ) (vf : List VfItem)
    (pf : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  List.rec
    (foldVfBox0 u v vf)
    (fun item rest ih ↦
      match item with
      | (p, y) =>
        match Nat.ble u p && Nat.ble p v with
        | true => foldPtBox1 u v vf rest y y
        | false => ih)
    pf

/-- Non-empty-accumulator fold over whole-interval rules inside `[u, v]`. -/
noncomputable def foldWholeBox1 (u v : ℕ) (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (wholes : List WholeRule) (accL accR : ℕ) : Option (ℕ × ℕ) :=
  List.rec
    (fun accL accR ↦ foldPtBox1 u v vf pf accL accR)
    (fun item _ ih accL accR ↦
      match item with
      | ⟨a, b, c, d⟩ =>
        match Nat.ble u a && Nat.ble b v with
        | true =>
          ih (match Nat.ble accL c with | true => accL | false => c)
             (match Nat.ble accR d with | true => d | false => accR)
        | false => ih accL accR)
    wholes accL accR

/-- Initial fold over whole-interval rules, point rules, and `VfItem` constraints in `[u, v]`. -/
noncomputable def foldWholeBox0 (u v : ℕ) (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (wholes : List WholeRule) : Option (ℕ × ℕ) :=
  List.rec
    (foldPtBox0 u v vf pf)
    (fun item rest ih ↦
      match item with
      | ⟨a, b, c, d⟩ =>
        match Nat.ble u a && Nat.ble b v with
        | true => foldWholeBox1 u v pf vf rest c d
        | false => ih)
    wholes

/-- Guaranteed covered image interval `[L, R]` inside `f([u, v])` deduced from whole-interval rules,
exact point rules `(p, y)`, and interval-valued point rules `VfItem`. -/
noncomputable def giBox (u v : ℕ) (wholeRules : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem) : Option (ℕ × ℕ) :=
  foldWholeBox0 u v pf vf wholeRules

/-- Check whether iterating `giBox` from `(cu, cv)` covers `[u₀, v₀]` within `1 .. rem` steps. -/
noncomputable def cycleTail (wholes : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem) (u₀ v₀ : ℕ) (rem cu cv : ℕ) : Bool :=
  Nat.rec
    (fun _ _ ↦ false)
    (fun _ ih cu cv ↦
      match giBox cu cv wholes pf vf with
      | none => false
      | some (L, R) =>
        match Nat.ble L u₀ && Nat.ble v₀ R with
        | true => true
        | false =>
          match Nat.ble R L || (Nat.beq cu L && Nat.beq cv R) with
          | true => false
          | false => ih L R)
    rem cu cv

/-- Check whether `[u, v] ⊆ [L₁, R₁] ∪ [L₂, R₂]`. -/
def coveredByTwo (u v L₁ R₁ L₂ R₂ : ℕ) : Bool :=
  (Nat.ble L₁ u && Nat.ble v R₁) ||
    (Nat.ble L₂ u && Nat.ble v R₂) ||
    (Nat.ble L₁ u && Nat.ble v R₂ && Nat.ble L₂ R₁) ||
    (Nat.ble L₂ u && Nat.ble v R₁ && Nat.ble L₁ R₂)

/-- Check whether `(u₁, v₁)` with 2-step box `[L₁, R₁]` pairs with any box in `boxes` to form a
2-interval covering under `f^[2]`. -/
noncomputable def checkPairWith (u₁ v₁ L₁ R₁ : ℕ) (boxes : List WholeRule) : Bool :=
  List.rec false
    (fun item _ ih ↦
      match item with
      | ⟨u₂, v₂, L₂, R₂⟩ =>
        match coveredByTwo u₁ v₁ L₁ R₁ L₂ R₂ && coveredByTwo u₂ v₂ L₁ R₁ L₂ R₂ with
        | true => true
        | false => ih)
    boxes

/-- Check whole intervals for a `1`-cycle, `2`-covering pair under `f^[2]`, or longer `≤ k`-cycle.
-/
noncomputable def checkWholeLoop (kSub2 : ℕ) (usePair2 : Bool) (wholes : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (rem : List WholeRule) (boxes2 : List WholeRule) : Bool :=
  List.rec
    (fun _ ↦ false)
    (fun item _ ih boxes2 ↦
      match item with
      | ⟨u₀, v₀, c₀, d₀⟩ =>
        match Nat.ble c₀ u₀ && Nat.ble v₀ d₀ with
        | true => true
        | false =>
          match giBox c₀ d₀ wholes pf vf with
          | none => ih boxes2
          | some (L, R) =>
            match Nat.ble L u₀ && Nat.ble v₀ R with
            | true => true
            | false =>
              match usePair2 with
              | true =>
                match checkPairWith u₀ v₀ L R boxes2 with
                | true => true
                | false =>
                  match Nat.ble R L || (Nat.beq c₀ L && Nat.beq d₀ R) with
                  | true => ih (⟨u₀, v₀, L, R⟩ :: boxes2)
                  | false =>
                    match cycleTail wholes pf vf u₀ v₀ kSub2 L R with
                    | true => true
                    | false => ih (⟨u₀, v₀, L, R⟩ :: boxes2)
              | false =>
                match Nat.ble R L || (Nat.beq c₀ L && Nat.beq d₀ R) with
                | true => ih boxes2
                | false =>
                  match cycleTail wholes pf vf u₀ v₀ kSub2 L R with
                  | true => true
                  | false => ih boxes2)
    rem boxes2

/-- Check proper candidate subintervals for a periodic covering cycle of length `1 .. k`. -/
noncomputable def checkPropLoop (kSub1 : ℕ) (wholes : List WholeRule)
    (pf : List (ℕ × ℕ)) (vf : List VfItem) (subs : List (ℕ × ℕ)) : Bool :=
  List.rec false
    (fun item _ ih ↦
      match item with
      | (u₀, v₀) =>
        match foldPtBox0 u₀ v₀ vf pf with
        | none => ih
        | some (L, R) =>
          match Nat.ble L u₀ && Nat.ble v₀ R with
          | true => true
          | false =>
            match Nat.ble R L || (Nat.beq u₀ L && Nat.beq v₀ R) with
            | true => ih
            | false =>
              match cycleTail wholes pf vf u₀ v₀ kSub1 L R with
              | true => true
              | false => ih)
    subs

/-- Insert `x` into a sorted list of natural numbers, preserving duplicates. -/
def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: y :: ys
    | false => y :: insertSorted x ys

/-- Insert `x` into a strictly sorted list of natural numbers, deduplicating. -/
def insertSortedUnique (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    match Nat.beq x y with
    | true => y :: ys
    | false =>
      match Nat.ble x y with
      | true => x :: y :: ys
      | false => y :: insertSortedUnique x ys

/-- Filter elements `q` satisfying `lo ≤ q ≤ hi`. -/
def filterBetween (lo hi : ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: qs =>
    match Nat.ble lo q && Nat.ble q hi with
    | true => q :: filterBetween lo hi qs
    | false => filterBetween lo hi qs

/-- Test whether any element `q` in the list satisfies `lo ≤ q ≤ hi`. -/
def anyBetween (lo hi : ℕ) : List ℕ → Bool
  | [] => false
  | q :: qs =>
    match Nat.ble lo q && Nat.ble q hi with
    | true => true
    | false => anyBetween lo hi qs

/-- Append all `(x, y)` pairs with `y` from the tail, excluding `(am, bm)`. -/
def pairsWith (x am bm : ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | y :: ys, acc =>
    match Nat.beq x am && Nat.beq y bm with
    | true => pairsWith x am bm ys acc
    | false => (x, y) :: pairsWith x am bm ys acc

/-- Enumerate all proper pairs `(x, y)` from a sorted point list inside `[am, bm]`. -/
def properPairs (am bm : ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | x :: xs, acc => pairsWith x am bm xs (properPairs am bm xs acc)

/-- Collect sorted unique domain coordinates from `pf` falling in `[am, bm]`. -/
def addPfPts (am bm : ℕ) : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | item :: rest, acc =>
    match item with
    | (p, _) =>
      match Nat.ble am p && Nat.ble p bm with
      | true => addPfPts am bm rest (insertSortedUnique p acc)
      | false => addPfPts am bm rest acc

/-- Collect sorted unique domain coordinates from `vf` falling in `[am, bm]`. -/
def addVfPts (am bm : ℕ) : List VfItem → List ℕ → List ℕ
  | [], acc => acc
  | item :: rest, acc =>
    match item with
    | ⟨p, _, _, _⟩ =>
      match Nat.ble am p && Nat.ble p bm with
      | true => addVfPts am bm rest (insertSortedUnique p acc)
      | false => addVfPts am bm rest acc

/-- Minimal proper candidate subintervals spanned by constrained rule points inside each
`[a_m, b_m]`. -/
def minimalProperSubs (pf : List (ℕ × ℕ)) (vf : List VfItem) :
    List ℕ → List ℕ → List (ℕ × ℕ)
  | am :: as_, bm :: bs =>
    let pts := addVfPts am bm vf (addPfPts am bm pf [])
    match pts with
    | [] => minimalProperSubs pf vf as_ bs
    | [_] => minimalProperSubs pf vf as_ bs
    | _ => properPairs am bm pts (minimalProperSubs pf vf as_ bs)
  | _, _ => []

/-- Find the first `VfItem` whose image interval `[lo, hi]` contains an active midpoint. -/
def splitBisect (active : List ℕ) :
    List VfItem → Option (List VfItem × VfItem × ℕ × List VfItem)
  | [] => none
  | item :: rest =>
    match item with
    | ⟨_, lo, hi, _⟩ =>
      withNat (lo + 2) fun lo2 ↦
        match Nat.ble lo2 hi with
        | true =>
          withNat (lo + 1) fun lo1 ↦
            withNat (hi - 1) fun hi1 ↦
              match filterBetween lo1 hi1 active with
              | [] =>
                match splitBisect active rest with
                | none => none
                | some (bef, it, mid, aft) => some (item :: bef, it, mid, aft)
              | mids => some ([], item, nthZero mids (mids.length / 2), rest)
        | false =>
          match splitBisect active rest with
          | none => none
          | some (bef, it, mid, aft) => some (item :: bef, it, mid, aft)

/-- Find the first uninserted initial `VfItem` (`gen = false`). -/
def splitInsert :
    List VfItem → Option (List VfItem × (ℕ × ℕ × ℕ) × List VfItem)
  | [] => none
  | item :: rest =>
    match item with
    | ⟨p, lo, hi, false⟩ => some ([], (p, lo, hi), rest)
    | ⟨_, _, _, true⟩ =>
      match splitInsert rest with
      | none => none
      | some (bef, trip, aft) => some (item :: bef, trip, aft)

/-- Check if any whole rule covers `target` and maps it into `≤ bm`. -/
noncomputable def hasRuleUpperBound (target bm : ℕ) (wholes : List WholeRule) : Bool :=
  List.rec false
    (fun item _ ih ↦
      match item with
      | ⟨ar, br, _, dr⟩ =>
        match Nat.ble ar target && Nat.ble target br && Nat.ble dr bm with
        | true => true
        | false => ih)
    wholes

/-- Check if any whole rule covers `target` and maps it into `≥ am`. -/
noncomputable def hasRuleLowerBound (target am : ℕ) (wholes : List WholeRule) : Bool :=
  List.rec false
    (fun item _ ih ↦
      match item with
      | ⟨ar, br, cr, _⟩ =>
        match Nat.ble ar target && Nat.ble target br && Nat.ble am cr with
        | true => true
        | false => ih)
    wholes

/-- Overlap period-`≤ 2` win test (Example 2.6 left/right overlap conditions on whole intervals). -/
noncomputable def hasWholeOverlapWin (allRules wholes : List WholeRule) : Bool :=
  List.rec false
    (fun item _ ih ↦
      match item with
      | ⟨am, bm, cm, dm⟩ =>
        match Nat.ble (am + 1) cm && Nat.ble cm bm && Nat.ble (bm + 1) dm &&
            hasRuleUpperBound dm bm allRules with
        | true => true
        | false =>
          match Nat.ble (cm + 1) am && Nat.ble am dm && Nat.ble (dm + 1) bm &&
              hasRuleLowerBound cm am allRules with
          | true => true
          | false => ih)
    wholes

/-- Generate generated `VfItem` constraints when inserting midpoint `mid` inside `(lo, hi)`. -/
def buildSlotExtras (mid lo hi : ℕ) (aIdx bIdx cIdx dIdx pi ro2 : List ℕ) :
    ℕ → List VfItem × List ℕ
  | 0 => ([], [])
  | n + 1 =>
    match buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 n with
    | (evf, hori) =>
      let am := nthZero aIdx n
      let bm := nthZero bIdx n
      match Nat.ble am lo && Nat.ble hi bm with
      | true =>
        let pim := nthZero pi n
        let item : VfItem := ⟨mid, nthZero cIdx pim, nthZero dIdx pim, true⟩
        let hori' :=
          match memNat n ro2 with
          | true => n :: hori
          | false => hori
        (item :: evf, hori')
      | false => (evf, hori)

/-- Remove elements of `rem` from a list of natural numbers. -/
def removeList (rem : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    match memNat x rem with
    | true => removeList rem xs
    | false => x :: removeList rem xs

/-- Check whether `pf` contains points in `[am, bm]` with `p₁ ≤ f(p₁)` and `f(p₂) ≤ p₂`. -/
noncomputable def hasPfIntervalFixedPt (am bm : ℕ) (pf : List (ℕ × ℕ))
    (hasGe hasLe : Bool) : Bool :=
  List.rec
    (fun hasGe hasLe ↦ hasGe && hasLe)
    (fun item _ ih hasGe hasLe ↦
      match item with
      | (p, y) =>
        match Nat.ble am p && Nat.ble p bm with
        | true =>
          let hasGe' := hasGe || Nat.ble p y
          let hasLe' := hasLe || Nat.ble y p
          match hasGe' && hasLe' with
          | true => true
          | false => ih hasGe' hasLe'
        | false => ih hasGe hasLe)
    pf hasGe hasLe

/-- Check whether any interval `[am, bm]` admits an IVT fixed-point witness in `pf`. -/
noncomputable def hasPfFixedPt (pf : List (ℕ × ℕ)) : List ℕ → List ℕ → Bool
  | am :: as_, bm :: bs =>
    match hasPfIntervalFixedPt am bm pf false false with
    | true => true
    | false => hasPfFixedPt pf as_ bs
  | _, _ => false

/-- Bounded case-splitting search verifying that every continuous realization of a minimal ordered
covering admits a periodic point of period `≤ k`. -/
noncomputable def solveNode (k kSub1 kSub2 : ℕ) (usePair2 : Bool)
    (aIdx bIdx cIdx dIdx pi : List ℕ) (wholeRules : List WholeRule) :
    ℕ → List ℕ → List ℕ → List (ℕ × ℕ) → List VfItem →
      List ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, ro1, ro2, pf, vf, active, propSubs =>
    match hasPfFixedPt pf aIdx bIdx with
    | true => true
    | false =>
      match checkWholeLoop kSub2 usePair2 wholeRules pf vf wholeRules [] with
      | true => true
      | false =>
        match checkPropLoop kSub1 wholeRules pf vf propSubs with
        | true => true
        | false =>
          match ro1 with
          | m :: rest1 =>
            match Nat.ble (m + 1) k with
            | true =>
              withNat (nthZero aIdx m) fun am ↦
                withNat (nthZero bIdx m) fun bm ↦
                  withNat (nthZero pi m) fun pim ↦
                    withNat (nthZero cIdx pim) fun cm ↦
                      withNat (nthZero dIdx pim) fun dm ↦
                        let pf1 := (am, dm) :: (bm, cm) :: pf
                        let pf2 := (am, cm) :: (bm, dm) :: pf
                        solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                            rest1 ro2 pf1 vf active propSubs &&
                          solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                            rest1 ro2 pf2 vf active propSubs
            | false => false
          | [] =>
            match splitBisect active vf with
            | some (bef, it, mid, aft) =>
              match it with
              | ⟨p, lo, hi, gen⟩ =>
                solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                    [] ro2 pf (bef ++ ⟨p, lo, mid, gen⟩ :: aft) active propSubs &&
                  solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                    [] ro2 pf (bef ++ ⟨p, mid, hi, gen⟩ :: aft) active propSubs
            | none =>
              match splitInsert vf with
              | some (bef, trip, aft) =>
                match trip with
                | (p, lo, hi) =>
                  let vfRest := bef ++ aft
                  let pfLo := (p, lo) :: pf
                  let pfHi := (p, hi) :: pf
                  solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                      [] ro2 pfLo vfRest active propSubs &&
                    solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                      [] ro2 pfHi vfRest active propSubs &&
                    (withNat (lo + 2) fun lo2 ↦
                      withNat (lo + 1) fun lo1 ↦
                        withNat (hi - 1) fun hi1 ↦
                          match Nat.ble lo2 hi && !(anyBetween lo1 hi1 active) with
                          | true =>
                            withNat ((lo + hi) / 2) fun mid ↦
                              withNatList (insertSorted mid active) fun newActive ↦
                                match buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 k with
                                | (extraVf, hitOri) =>
                                  let newRo2 := removeList hitOri ro2
                                  let newPf := (p, mid) :: pf
                                  let newVf := vfRest ++ extraVf
                                  solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi
                                    wholeRules fuel hitOri newRo2 newPf newVf newActive
                                    (minimalProperSubs newPf newVf aIdx bIdx)
                          | false => false)
              | none =>
                match ro2 with
                | m :: rest2 =>
                  match Nat.ble (m + 1) k with
                  | true =>
                    withNat (nthZero aIdx m) fun am ↦
                      withNat (nthZero bIdx m) fun bm ↦
                        withNat (nthZero pi m) fun pim ↦
                          withNat (nthZero cIdx pim) fun cm ↦
                            withNat (nthZero dIdx pim) fun dm ↦
                              let pf1 := (am, dm) :: (bm, cm) :: pf
                              let pf2 := (am, cm) :: (bm, dm) :: pf
                              solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi
                                  wholeRules fuel [] rest2 pf1 vf active propSubs &&
                                solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi
                                  wholeRules fuel [] rest2 pf2 vf active propSubs
                  | false => false
                | [] => false

/-- Raw coordinate of left endpoint `a_m` for zone sequence `zones`. -/
def aRaw (zones : List ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => aRaw zones m + 2 + countEq (2 * m) zones

/-- Raw coordinate of right endpoint `b_m` for zone sequence `zones`. -/
def bRaw (zones : List ℕ) (m : ℕ) : ℕ :=
  aRaw zones m + 1 + countEq (2 * m) zones

/-- Raw coordinate of interior split point `q` for zone sequence `zones`. -/
def splitRaw (zones : List ℕ) (q : ℕ) : ℕ :=
  let zq := nthZero zones q
  aRaw zones (zq / 2) + 1 + countEqBefore zq q zones

/-- Raw coordinate of image left endpoint `c_q` for zone sequence `zones`. -/
def cRawOf (zones : List ℕ) (q : ℕ) : ℕ :=
  match Nat.beq q 0 with
  | true => 0
  | false =>
    let zq := nthZero zones (q - 1)
    match Nat.beq (zq % 2) 0 with
    | true => splitRaw zones (q - 1)
    | false => aRaw zones (zq / 2 + 1)

/-- Raw coordinate of image right endpoint `d_q` for `k` intervals and zone sequence `zones`. -/
def dRawOf (k : ℕ) (zones : List ℕ) (q : ℕ) : ℕ :=
  match Nat.beq q (k - 1) with
  | true => bRaw zones (k - 1)
  | false =>
    let zq := nthZero zones q
    match Nat.beq (zq % 2) 0 with
    | true => splitRaw zones q
    | false => bRaw zones (zq / 2)

/-- Scale raw grid indices by `gridStride`. -/
def mapGrid (f : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | m :: ms => (gridStride * f m) :: mapGrid f ms

/-- Map a natural-number function over a list without typeclass overhead. -/
def mapNatFn (f : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => f x :: mapNatFn f xs

/-- Find the first index `i + idx₀` where `x = q`. -/
def findIdxEq (q : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, x :: xs =>
    match Nat.beq x q with
    | true => i
    | false => findIdxEq q (i + 1) xs

/-- Invert permutation list `pi` on domain `qs`. -/
def buildInvPi (pi : List ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: qs => findIdxEq q 0 pi :: buildInvPi pi qs

/-- Precompute image indices `q` whose `[c_q, d_q]` strictly overlaps `[aj, bj]`. -/
def computeQOverFor (aj bj : ℕ) (q : ℕ) : List ℕ → List ℕ → List ℕ
  | c :: cs, d :: ds =>
    let rest := computeQOverFor aj bj (q + 1) cs ds
    match Nat.ble (c + 1) bj && Nat.ble (aj + 1) d with
    | true => q :: rest
    | false => rest
  | _, _ => []

/-- Precompute overlapping image lists for all intervals `[a_j, b_j]`. -/
def buildQOverlaps (cRaws dRaws : List ℕ) : List ℕ → List ℕ → List (List ℕ)
  | a :: as_, b :: bs =>
    computeQOverFor a b 0 cRaws dRaws :: buildQOverlaps cRaws dRaws as_ bs
  | _, _ => []

/-- Map a list of `q` indices through `invPi`. -/
def mapInvPi (invPi : List ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: qs => nthZero invPi q :: mapInvPi invPi qs

/-- Lookup the `n`-th list in an adjacency list. -/
def nthList : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthList xs n

/-- Partition neighbors into updated `seen` list and newly discovered vertices. -/
def appendNew (seen : List ℕ) : List ℕ → List ℕ × List ℕ
  | [] => (seen, [])
  | v :: vs =>
    match appendNew seen vs with
    | (seen1, added1) =>
      match memNat v seen1 with
      | true => (seen1, added1)
      | false => (v :: seen1, v :: added1)

/-- Map precomputed zone overlaps through `invPi` to obtain interval adjacency lists. -/
def mapOverlaps (invPi : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | qs :: rest => mapInvPi invPi qs :: mapOverlaps invPi rest

/-- Breadth-first closure from seed vertices along the interval-covering adjacency graph. -/
def bfsClose (adj : List (List ℕ)) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, u :: q, seen =>
    match appendNew seen (nthList adj u) with
    | (seen', added) => bfsClose adj fuel (q ++ added) seen'

/-- Decidable check that some vertex generates a proper nonempty closed subfamily under BFS. -/
def hasProperClosedStart (k : ℕ) (adj : List (List ℕ)) : ℕ → Bool
  | 0 => false
  | v + 1 =>
    match Nat.ble ((bfsClose adj k [v] [v]).length + 1) k with
    | true => true
    | false => hasProperClosedStart k adj v

/-- Prepend initial split `VfItem`s in descending order for interval with base `base`. -/
def addSplitPtsDesc (base cm dm : ℕ) (rest : List VfItem) : ℕ → List VfItem
  | 0 => rest
  | t + 1 => ⟨gridStride * (base + 1 + t), cm, dm, false⟩ :: addSplitPtsDesc base cm dm rest t

/-- Prepend initial split `VfItem`s in ascending order for interval with base `base`. -/
def addSplitPtsAsc (base cm dm total : ℕ) (rest : List VfItem) : ℕ → List VfItem
  | 0 => rest
  | t + 1 =>
    ⟨gridStride * (base + total - t), cm, dm, false⟩ ::
      addSplitPtsAsc base cm dm total rest t

/-- Build initial `VfItem` list in descending coordinate order. -/
def buildInitVfDesc (aRaws splitCnts cIdx dIdx pi : List ℕ) : ℕ → List VfItem
  | 0 => []
  | m + 1 =>
    let rest := buildInitVfDesc aRaws splitCnts cIdx dIdx pi m
    let cnt := nthZero splitCnts m
    let pim := nthZero pi m
    addSplitPtsDesc (nthZero aRaws m) (nthZero cIdx pim) (nthZero dIdx pim) rest cnt

/-- Build initial `VfItem` list in ascending coordinate order. -/
def buildInitVfAscLoop (aRaws splitCnts cIdx dIdx pi : List ℕ) (k : ℕ) : ℕ → List VfItem
  | 0 => []
  | r + 1 =>
    let m := k - 1 - r
    let rest := buildInitVfAscLoop aRaws splitCnts cIdx dIdx pi k r
    let cnt := nthZero splitCnts m
    let pim := nthZero pi m
    addSplitPtsAsc (nthZero aRaws m) (nthZero cIdx pim) (nthZero dIdx pim) cnt rest cnt

/-- Split interval indices into `(splitOri, unsplitOri)` according to `splitCnts`. -/
def splitOriLists (splitCnts : List ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([], [])
  | m + 1 =>
    match splitOriLists splitCnts m with
    | (sp, unsp) =>
      match Nat.beq (nthZero splitCnts m) 0 with
      | true => (sp, m :: unsp)
      | false => (m :: sp, unsp)

/-- Build whole-interval rules directly from pre-forced endpoint lists and permutation `pi`. -/
def buildWholeRulesFast (cIdx dIdx : List ℕ) :
    List ℕ → List Nat → List ℕ → List WholeRule
  | a :: as_, b :: bs, q :: qs =>
    ⟨a, b, nthZero cIdx q, nthZero dIdx q⟩ :: buildWholeRulesFast cIdx dIdx as_ bs qs
  | _, _, _ => []

/-- Check a single permutation leaf that survived direct period-1 pruning. -/
noncomputable def checkOneLeaf (k kSub1 kSub2 : ℕ) (usePair2 revVf : Bool)
    (ks aRaws splitCnts aIdx bIdx cIdx dIdx : List ℕ)
    (qOverlaps : List (List ℕ)) (baseActive splitOri unsplitOri pi : List ℕ) : Bool :=
  let invPi := buildInvPi pi ks
  let adj := mapOverlaps invPi qOverlaps
  match hasProperClosedStart k adj k with
  | true => true
  | false =>
    let wholes := buildWholeRulesFast cIdx dIdx aIdx bIdx pi
    match hasWholeOverlapWin wholes wholes with
    | true => true
    | false =>
      match checkWholeLoop kSub2 usePair2 wholes [] [] wholes [] with
      | true => true
      | false =>
        let initVf :=
          match revVf with
          | true => buildInitVfAscLoop aRaws splitCnts cIdx dIdx pi k k
          | false => buildInitVfDesc aRaws splitCnts cIdx dIdx pi k
        let initProps := minimalProperSubs [] initVf aIdx bIdx
        solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholes 20 splitOri unsplitOri
          [] initVf baseActive initProps

/-- Append `revPi` in reverse onto `acc`. -/
def appendRevAcc : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | x :: xs, acc => appendRevAcc xs (x :: acc)

/-- Remove the first occurrence of `x` from a list of natural numbers. -/
def eraseOneNat (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys =>
    match Nat.beq x y with
    | true => ys
    | false => y :: eraseOneNat x ys

/-- Try each candidate image index `q` from `remQ` at interval `[am, bm]`, pruning direct period-1
matches across the entire remaining subtree. -/
noncomputable def tryPermQs (cIdx dIdx : List ℕ)
    (nextStep : List ℕ → List ℕ → Bool)
    (revPi remQ : List ℕ) (am bm : ℕ) (qs : List ℕ) : Bool :=
  List.rec true
    (fun q _ ih ↦
      let cq := nthZero cIdx q
      let dq := nthZero dIdx q
      match (Nat.ble cq am && Nat.ble bm dq) || (Nat.ble am cq && Nat.ble dq bm) with
      | true => ih
      | false =>
        match nextStep (q :: revPi) (eraseOneNat q remQ) with
        | true => ih
        | false => false)
    qs

/-- Backtracking search over all permutations of `Fin k`, pruning direct period-1 prefixes
immediately. -/
noncomputable def dfsPerms (k kSub1 kSub2 : ℕ) (usePair2 revVf : Bool)
    (ks aRaws splitCnts aIdx bIdx cIdx dIdx : List ℕ)
    (qOverlaps : List (List ℕ)) (baseActive splitOri unsplitOri : List ℕ)
    (revPi remQ : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ =>
    checkOneLeaf k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts aIdx bIdx cIdx dIdx
      qOverlaps baseActive splitOri unsplitOri (appendRevAcc revPi [])
  | am :: as_, bm :: bs =>
    tryPermQs cIdx dIdx
      (fun rP rQ ↦ dfsPerms k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts aIdx bIdx cIdx dIdx
        qOverlaps baseActive splitOri unsplitOri rP rQ as_ bs)
      revPi remQ am bm remQ
  | _, _ => false

/-- Sum of a list of natural numbers. -/
def sumNatList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sumNatList xs

/-- Pair adjacent Booleans with `&&`. -/
def pairBoolList : List Bool → List Bool
  | [] => []
  | [b₁] => [b₁]
  | b₁ :: b₂ :: bs => (b₁ && b₂) :: pairBoolList bs

/-- Linear `&&` fold over a list of Booleans. -/
def allBoolLinear : List Bool → Bool
  | [] => true
  | b :: bs => b && allBoolLinear bs

/-- Bounded-depth binary tree `&&` fold over a list of Booleans. -/
def foldBoolTree : ℕ → List Bool → Bool
  | 0, bs => allBoolLinear bs
  | d + 1, bs => foldBoolTree d (pairBoolList bs)

/-- Map a Boolean predicate over a list without typeclass overhead. -/
def mapToBool {α : Type*} (f : α → Bool) : List α → List Bool
  | [] => []
  | x :: xs => f x :: mapToBool f xs

/-- Balanced-depth `&&` fold over a list using `foldBoolTree 8`. -/
def allTree {α : Type*} (f : α → Bool) (xs : List α) : Bool :=
  foldBoolTree 8 (mapToBool f xs)

/-- Soundness of `allBoolLinear`: every element is `true`. -/
theorem allBoolLinear_eq_true {bs : List Bool} (h : allBoolLinear bs = true) :
    ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => intro _ hb; cases hb
  | cons x xs ih =>
    simp only [allBoolLinear, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact h.1
    · exact ih h.2 b hb'

/-- Soundness of `pairBoolList`: every input element is `true` if every paired output is `true`. -/
theorem pairBoolList_eq_true {bs : List Bool}
    (h : ∀ b ∈ pairBoolList bs, b = true) : ∀ b ∈ bs, b = true := by
  match bs with
  | [] => intro _ hb; cases hb
  | [y] =>
    intro b hb
    rcases List.mem_singleton.mp hb with rfl
    exact h b (by simp [pairBoolList])
  | b₁ :: b₂ :: rest =>
    have h₁₂ : (b₁ && b₂) = true := h (b₁ && b₂) (by simp [pairBoolList])
    simp only [Bool.and_eq_true] at h₁₂
    have hrest := pairBoolList_eq_true (bs := rest)
      (fun b hb ↦ h b (by simp [pairBoolList, hb]))
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact h₁₂.1
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · exact h₁₂.2
      · exact hrest b hb''

/-- Soundness of `foldBoolTree`: every element is `true`. -/
theorem foldBoolTree_eq_true : ∀ {d : ℕ} {bs : List Bool},
    foldBoolTree d bs = true → ∀ b ∈ bs, b = true
  | 0, _, h => allBoolLinear_eq_true h
  | _ + 1, _, h => pairBoolList_eq_true (foldBoolTree_eq_true h)

/-- Helper: mapping `f` preserves list membership. -/
theorem mem_mapToBool {α : Type*} {f : α → Bool} {x : α} {xs : List α}
    (hx : x ∈ xs) : f x ∈ mapToBool f xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [mapToBool]
    · simp [mapToBool, ih hx']

/-- Soundness of `allTree`: every element satisfies `f x = true`. -/
theorem allTree_eq_true {α : Type*} {f : α → Bool} {xs : List α}
    (h : allTree f xs = true) : ∀ x ∈ xs, f x = true := fun x hx ↦
  foldBoolTree_eq_true h (f x) (mem_mapToBool hx)

/-- Prepend `z` onto each tail list and push onto accumulator `acc`. -/
def prependEachAcc (z : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], acc => acc
  | tail :: tails, acc => (z :: tail) :: prependEachAcc z tails acc

/-- Expand boundary-zone choices enforcing the even/odd monotonicity rule. -/
def expandZoneChoices (subFn : ℕ → List (List ℕ)) : List ℕ → List (List ℕ)
  | [] => []
  | z :: zs =>
    let nxt := match Nat.beq (z % 2) 0 with | true => z | false => z + 1
    prependEachAcc z (subFn nxt) (expandZoneChoices subFn zs)

/-- Exhaustive list of valid boundary-zone sequences of length `m` in `lo .. bound - 1`. -/
def allZoneLists (bound : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, lo => expandZoneChoices (allZoneLists bound m) (rangeFrom lo (bound - lo))

/-- Verify all permutations of `Fin k` for a single boundary-zone layout `zones`. -/
noncomputable def checkZoneLayout (k : ℕ) (usePair2 : Bool) (zones : List ℕ) : Bool :=
  withNat (k - 1) fun kSub1 ↦
    withNat (k - 2) fun kSub2 ↦
      let revVf := Nat.ble 16 (sumNatList zones)
      withNatList (rangeFrom 0 k) fun ks ↦
        withNatList (mapNatFn (aRaw zones) ks) fun aRaws ↦
          withNatList (mapNatFn (bRaw zones) ks) fun bRaws ↦
            withNatList (mapNatFn (cRawOf zones) ks) fun cRaws ↦
              withNatList (mapNatFn (dRawOf k zones) ks) fun dRaws ↦
                withNatList (mapNatFn (fun j ↦ countEq (2 * j) zones) ks) fun splitCnts ↦
                  withNatList (mapGrid id aRaws) fun aIdx ↦
                    withNatList (mapGrid id bRaws) fun bIdx ↦
                      withNatList (mapGrid id cRaws) fun cIdx ↦
                        withNatList (mapGrid id dRaws) fun dIdx ↦
                          withNatList (mapGrid id (rangeFrom 0 (aRaw zones k))) fun baseActive ↦
                            let qOverlaps := buildQOverlaps cRaws dRaws aRaws bRaws
                            match splitOriLists splitCnts k with
                            | (splitOri, unsplitOri) =>
                              dfsPerms k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts
                                aIdx bIdx cIdx dIdx qOverlaps baseActive splitOri unsplitOri
                                [] ks aIdx bIdx

/-- Check all zone layouts in `zs` across all permutations of `Fin k`. -/
noncomputable def checkZonesList (k : ℕ) (usePair2 : Bool) (zs : List (List ℕ)) : Bool :=
  allTree (checkZoneLayout k usePair2) zs

/-- Exhaustive combinatorial verification for `k = 2` (`allZoneLists 3 1 0`). -/
theorem checkAllZones_two :
    checkZonesList 2 false (allZoneLists 3 1 0) = true := by
  rfl

/-- Exhaustive combinatorial verification for `k = 3` (`allZoneLists 5 2 0`). -/
theorem checkAllZones_three :
    checkZonesList 3 false (allZoneLists 5 2 0) = true := by
  rfl

end Papers.arxiv_2205_07225
