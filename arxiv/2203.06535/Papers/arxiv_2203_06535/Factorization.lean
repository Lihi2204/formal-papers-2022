module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Klíma, Jonatan Kolegar, "Well
   quasi-orders arising from finite ordered semigroups", arXiv:2203.06535,
   https://arxiv.org/abs/2203.06535. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WellFoundedSet
public import Papers.arxiv_2203_06535.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Forall2
import Mathlib.Order.Interval.Finset.Nat

/-!
# Stuttering Higman Lemma and Simon's Factorization Forest Theorem

This module develops two self-contained combinatorial tools used in the proof of Proposition
`p:bucher` (`Papers/arxiv_2203_06535/Bucher.lean`):

1. A *stuttering Higman lemma*: for any preorder `R` on `Q` that is a well quasi-order on `s`,
   the relation `StutLE R` on `List Q` — matching each element `x` either to a single `y ≥ x`
   or to a sandwich block `y₁ :: m ++ [y₂]` (`m ≠ []`) with `y₁ ≥ x` and `y₂ ≥ x` — is a
   well quasi-order on lists over `s`.
2. *Simon's Factorization Forest Theorem* for finite semigroups, proved unconditionally via
   Green stability (`Defs.lean`) and induction on maximal `J`-classes, giving an explicit
   height bound `factForestHeight (Fintype.card S)`.

## Main definitions

* `StutLE`: stuttering list embedding relation.
* `FactTree`: factorization trees of bounded height over a semigroup homomorphism `σ : A^+ → S`.
* `factForestHeight`: explicit height bound as a function of `|S|`.

## Main results

* `partiallyWellOrderedOn_stutLE`: Stuttering Higman Lemma via Mathlib's
  `Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`.
* `exists_factTree_of_finite`: Simon's Factorization Forest Theorem.
-/

public section

namespace Papers.arxiv_2203_06535

universe u v

/-! ### Stuttering Higman Lemma -/

section StutteringHigman

/-- Stuttering list embedding: each element `x` of the left list is matched either to a single
element `y` with `R x y`, or to a sandwich `y₁ :: m ++ [y₂]` with nonempty `m`, `R x y₁`, and
`R x y₂`. -/
inductive StutLE {Q : Type*} (R : Q → Q → Prop) : List Q → List Q → Prop
  | nil : StutLE R [] []
  | single {x y : Q} {xs ys : List Q}
      (hxy : R x y) (hrest : StutLE R xs ys) : StutLE R (x :: xs) (y :: ys)
  | sandwich {x y₁ y₂ : Q} {m xs ys : List Q}
      (h₁ : R x y₁) (h₂ : R x y₂) (hm : m ≠ []) (hrest : StutLE R xs ys) :
      StutLE R (x :: xs) (y₁ :: (m ++ y₂ :: ys))

private def expandOdd {Q : Type*} (x₀ : Q) : List (Q × Q) → List Q
  | [] => [x₀]
  | (a, b) :: t => x₀ :: a :: expandOdd b t

private def lastOdd {Q : Type*} (x₀ : Q) : List (Q × Q) → Q
  | [] => x₀
  | (_, b) :: t => lastOdd b t

private def triplesOdd {Q : Type*} (x₀ : Q) : List (Q × Q) → List (Q × Q × Q)
  | [] => []
  | (a, b) :: t => (x₀, a, b) :: triplesOdd b t

private def prefixOdd {Q : Type*} (x₀ : Q) : List (Q × Q) → List Q
  | [] => [x₀]
  | (a, b) :: t => x₀ :: a :: prefixOdd b t

private theorem expandOdd_ne_nil {Q : Type*} (x₀ : Q) (p : List (Q × Q)) :
    expandOdd x₀ p ≠ [] := by
  cases p <;> simp [expandOdd]

private theorem prefixOdd_ne_nil {Q : Type*} (x₀ : Q) (p : List (Q × Q)) :
    prefixOdd x₀ p ≠ [] := by
  cases p <;> simp [prefixOdd]

private theorem expandOdd_eq_dropLast_append_lastOdd {Q : Type*} (x₀ : Q) (p : List (Q × Q)) :
    ∃ init : List Q, expandOdd x₀ p = init ++ [lastOdd x₀ p] := by
  induction p generalizing x₀ with
  | nil => exact ⟨[], rfl⟩
  | cons ab t ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨init, hinit⟩ := ih b
    exact ⟨x₀ :: a :: init, by simp [expandOdd, lastOdd, hinit]⟩

private theorem prefixOdd_eq_append_lastOdd {Q : Type*} (x₀ : Q) (p : List (Q × Q)) :
    ∃ init : List Q, prefixOdd x₀ p = init ++ [lastOdd x₀ p] := by
  induction p generalizing x₀ with
  | nil => exact ⟨[], rfl⟩
  | cons ab t ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨init, hinit⟩ := ih b
    exact ⟨x₀ :: a :: init, by simp [prefixOdd, lastOdd, hinit]⟩

private theorem lastOdd_append {Q : Type*} (x₀ : Q) (p₁ : List (Q × Q)) (ab : Q × Q)
    (p₂ : List (Q × Q)) :
    lastOdd x₀ (p₁ ++ ab :: p₂) = lastOdd ab.2 p₂ := by
  induction p₁ generalizing x₀ with
  | nil => rfl
  | cons cd t ih => exact ih cd.2

private theorem triplesOdd_append {Q : Type*} (x₀ : Q) (p₁ : List (Q × Q)) (ab : Q × Q)
    (p₂ : List (Q × Q)) :
    triplesOdd x₀ (p₁ ++ ab :: p₂) =
      triplesOdd x₀ p₁ ++ (lastOdd x₀ p₁, ab.1, ab.2) :: triplesOdd ab.2 p₂ := by
  induction p₁ generalizing x₀ with
  | nil => rfl
  | cons cd t ih =>
    simp only [List.cons_append, triplesOdd, lastOdd, ih]

private theorem expandOdd_append {Q : Type*} (x₀ : Q) (p₁ : List (Q × Q)) (ab : Q × Q)
    (p₂ : List (Q × Q)) :
    expandOdd x₀ (p₁ ++ ab :: p₂) = prefixOdd x₀ p₁ ++ ab.1 :: expandOdd ab.2 p₂ := by
  induction p₁ generalizing x₀ with
  | nil => rfl
  | cons cd t ih =>
    simp only [List.cons_append, expandOdd, prefixOdd, ih]

private theorem sublistForall₂_cons_left_iff_triples {Q : Type*}
    {R₃ : Q × Q × Q → Q × Q × Q → Prop}
    {t : Q × Q × Q} {ts : List (Q × Q × Q)} {y₀ : Q} {q : List (Q × Q)}
    (h : List.SublistForall₂ R₃ (t :: ts) (triplesOdd y₀ q)) :
    ∃ (q₁ q₂ : List (Q × Q)) (c d : Q),
      q = q₁ ++ (c, d) :: q₂ ∧
      R₃ t (lastOdd y₀ q₁, c, d) ∧
      List.SublistForall₂ R₃ ts (triplesOdd d q₂) := by
  induction q generalizing y₀ with
  | nil => cases h
  | cons cd q' ih =>
    rcases cd with ⟨c, d⟩
    simp only [triplesOdd] at h
    cases h with
    | cons hhead htail =>
      exact ⟨[], q', c, d, rfl, hhead, htail⟩
    | cons_right htail =>
      obtain ⟨q₁, q₂, c', d', hq', hrel, hsub⟩ := ih htail
      exact ⟨(c, d) :: q₁, q₂, c', d', by simp [hq'], hrel, hsub⟩

private theorem stutLE_expandOdd {Q : Type*} {R : Q → Q → Prop}
    {x₀ y₀ : Q} {p q : List (Q × Q)}
    (hhead : R x₀ y₀)
    (hlast : R (lastOdd x₀ p) (lastOdd y₀ q))
    (htrip : List.SublistForall₂
      (fun t₁ t₂ : Q × Q × Q ↦ R t₁.1 t₂.1 ∧ R t₁.2.1 t₂.2.1 ∧ R t₁.2.2 t₂.2.2)
      (triplesOdd x₀ p) (triplesOdd y₀ q)) :
    StutLE R (expandOdd x₀ p) (expandOdd y₀ q) := by
  induction p generalizing x₀ y₀ q with
  | nil =>
    cases q with
    | nil =>
      exact StutLE.single hhead StutLE.nil
    | cons cd q' =>
      rcases cd with ⟨c, d⟩
      obtain ⟨init, hinit⟩ := expandOdd_eq_dropLast_append_lastOdd d q'
      simp only [expandOdd, lastOdd] at hlast ⊢
      rw [hinit]
      have hlist : y₀ :: c :: (init ++ [lastOdd d q']) =
          y₀ :: ((c :: init) ++ lastOdd d q' :: []) := by simp
      rw [hlist]
      exact StutLE.sandwich hhead hlast (List.cons_ne_nil c init) StutLE.nil
  | cons ab p' ih =>
    rcases ab with ⟨a, b⟩
    simp only [triplesOdd, lastOdd] at htrip hlast
    obtain ⟨q₁, q₂, c, d, rfl, ⟨hxz, hac, hbd⟩, hsub⟩ :=
      sublistForall₂_cons_left_iff_triples htrip
    rw [lastOdd_append] at hlast
    have hrest : StutLE R (expandOdd b p') (expandOdd d q₂) := ih hbd hlast hsub
    have hrest' : StutLE R (a :: expandOdd b p') (c :: expandOdd d q₂) :=
      StutLE.single hac hrest
    cases q₁ with
    | nil =>
      simp only [List.nil_append, expandOdd]
      exact StutLE.single hhead hrest'
    | cons ef q₁' =>
      rcases ef with ⟨e, f⟩
      simp only [List.cons_append, expandOdd]
      rw [expandOdd_append]
      obtain ⟨mid, hmid⟩ := prefixOdd_eq_append_lastOdd f q₁'
      rw [hmid]
      have hz : lastOdd y₀ ((e, f) :: q₁') = lastOdd f q₁' := rfl
      rw [hz] at hxz
      have hlist : y₀ :: e :: ((mid ++ [lastOdd f q₁']) ++ c :: expandOdd d q₂) =
          y₀ :: ((e :: mid) ++ lastOdd f q₁' :: c :: expandOdd d q₂) := by simp
      rw [hlist]
      exact StutLE.sandwich hhead hxz (List.cons_ne_nil e mid) hrest'

private theorem exists_expandOdd_of_odd {Q : Type*} {s : Set Q} {l : List Q}
    (hl : ∀ x ∈ l, x ∈ s) (hodd : Odd l.length) :
    ∃ (x₀ : Q) (p : List (Q × Q)),
      l = expandOdd x₀ p ∧ x₀ ∈ s ∧ ∀ ab ∈ p, ab.1 ∈ s ∧ ab.2 ∈ s := by
  obtain ⟨k, hk⟩ := hodd
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at hk
    | cons x tl =>
      cases tl with
      | nil =>
        exact ⟨x, [], rfl, hl x (List.mem_cons_self), fun _ h ↦ by cases h⟩
      | cons _ _ => simp at hk
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons x tl =>
      cases tl with
      | nil => simp at hk
      | cons a tl' =>
        have htl'_len : tl'.length = 2 * k + 1 := by simp at hk; omega
        have htl'_mem : ∀ z ∈ tl', z ∈ s := fun z hz ↦
          hl z (List.mem_cons_of_mem x (List.mem_cons_of_mem a hz))
        obtain ⟨b, p', htl'_eq, hb, hp'⟩ := ih htl'_mem htl'_len
        refine ⟨x, (a, b) :: p', ?_, hl x List.mem_cons_self, ?_⟩
        · simp [expandOdd, htl'_eq]
        · rintro ⟨u, v⟩ huv
          rw [List.mem_cons] at huv
          rcases huv with hEq | hmem
          · injection hEq with hu hv
            subst hu; subst hv
            exact ⟨hl u (List.mem_cons_of_mem x List.mem_cons_self), hb⟩
          · exact hp' (u, v) hmem

private theorem lastOdd_mem {Q : Type*} {s : Set Q} {x₀ : Q} {p : List (Q × Q)}
    (hx₀ : x₀ ∈ s) (hp : ∀ ab ∈ p, ab.1 ∈ s ∧ ab.2 ∈ s) : lastOdd x₀ p ∈ s := by
  induction p generalizing x₀ with
  | nil => exact hx₀
  | cons ab t ih =>
    have hab := hp ab List.mem_cons_self
    exact ih hab.2 (fun z hz ↦ hp z (List.mem_cons_of_mem ab hz))

private theorem triplesOdd_mem {Q : Type*} {s : Set Q} {x₀ : Q} {p : List (Q × Q)}
    (hx₀ : x₀ ∈ s) (hp : ∀ ab ∈ p, ab.1 ∈ s ∧ ab.2 ∈ s) :
    ∀ t ∈ triplesOdd x₀ p, t ∈ s ×ˢ (s ×ˢ s) := by
  induction p generalizing x₀ with
  | nil => intro _ h; cases h
  | cons ab t ih =>
    rcases ab with ⟨a, b⟩
    intro z hz
    simp only [triplesOdd, List.mem_cons] at hz
    have hab := hp (a, b) List.mem_cons_self
    rcases hz with rfl | hmem
    · exact ⟨hx₀, hab.1, hab.2⟩
    · exact ih hab.2 (fun w hw ↦ hp w (List.mem_cons_of_mem (a, b) hw)) z hmem

/-- **Stuttering Higman Lemma**: If `R` is a preorder on `Q` that is a well quasi-order on `s`,
then `StutLE R` is a well quasi-order on `{ l : List Q | ∀ x ∈ l, x ∈ s }`. -/
theorem partiallyWellOrderedOn_stutLE {Q : Type*} (R : Q → Q → Prop) [IsPreorder Q R]
    {s : Set Q} (hs : s.PartiallyWellOrderedOn R) :
    { l : List Q | ∀ x ∈ l, x ∈ s }.PartiallyWellOrderedOn (StutLE R) := by
  let R₃ : Q × Q × Q → Q × Q × Q → Prop :=
    fun t₁ t₂ ↦ R t₁.1 t₂.1 ∧ R t₁.2.1 t₂.2.1 ∧ R t₁.2.2 t₂.2.2
  have hR₂_pre : IsPreorder (Q × Q) (fun x y ↦ R x.1 y.1 ∧ R x.2 y.2) :=
    { refl := fun x ↦ ⟨refl x.1, refl x.2⟩
      trans := fun _ _ _ h₁ h₂ ↦ ⟨IsTrans.trans _ _ _ h₁.1 h₂.1, IsTrans.trans _ _ _ h₁.2 h₂.2⟩ }
  have hR₃_pre : IsPreorder (Q × Q × Q) R₃ :=
    { refl := fun x ↦ ⟨refl x.1, refl x.2.1, refl x.2.2⟩
      trans := fun _ _ _ h₁ h₂ ↦
        ⟨IsTrans.trans _ _ _ h₁.1 h₂.1, IsTrans.trans _ _ _ h₁.2.1 h₂.2.1,
          IsTrans.trans _ _ _ h₁.2.2 h₂.2.2⟩ }
  have hs₃ : (s ×ˢ (s ×ˢ s)).PartiallyWellOrderedOn R₃ :=
    hs.prod (hs.prod hs)
  have hsub : { ts : List (Q × Q × Q) | ∀ t ∈ ts, t ∈ s ×ˢ (s ×ˢ s) }.PartiallyWellOrderedOn
      (List.SublistForall₂ R₃) :=
    hs₃.partiallyWellOrderedOn_sublistForall₂ R₃
  have hbig :
      ((s ×ˢ s) ×ˢ { ts : List (Q × Q × Q) | ∀ t ∈ ts, t ∈ s ×ˢ (s ×ˢ s) }).PartiallyWellOrderedOn
        (fun u v ↦ (R u.1.1 v.1.1 ∧ R u.1.2 v.1.2) ∧ List.SublistForall₂ R₃ u.2 v.2) :=
    (hs.prod hs).prod hsub
  have hodd_pwo : { l : List Q | (∀ x ∈ l, x ∈ s) ∧ Odd l.length }.PartiallyWellOrderedOn
      (StutLE R) := by
    rw [Set.partiallyWellOrderedOn_iff_exists_lt]
    intro f hf
    choose x₀ p hex hx₀ hp using fun n ↦ exists_expandOdd_of_odd (hf n).1 (hf n).2
    let enc : ℕ → (Q × Q) × List (Q × Q × Q) :=
      fun n ↦ ((x₀ n, lastOdd (x₀ n) (p n)), triplesOdd (x₀ n) (p n))
    have henc : ∀ n, enc n ∈
        (s ×ˢ s) ×ˢ { ts : List (Q × Q × Q) | ∀ t ∈ ts, t ∈ s ×ˢ (s ×ˢ s) } := fun n ↦
      ⟨⟨hx₀ n, lastOdd_mem (hx₀ n) (hp n)⟩, triplesOdd_mem (hx₀ n) (hp n)⟩
    obtain ⟨m, n, hmn, ⟨h1, h2⟩, h3⟩ := hbig.exists_lt henc
    refine ⟨m, n, hmn, ?_⟩
    rw [hex m, hex n]
    exact stutLE_expandOdd h1 h2 h3
  have heven_pwo :
      { l : List Q | (∀ x ∈ l, x ∈ s) ∧ l ≠ [] ∧ Even l.length }.PartiallyWellOrderedOn
        (StutLE R) := by
    have himg : ((fun p : Q × List Q ↦ p.1 :: p.2) ''
        (s ×ˢ { l : List Q | (∀ x ∈ l, x ∈ s) ∧ Odd l.length })).PartiallyWellOrderedOn
        (StutLE R) :=
      (hs.prod hodd_pwo).image_of_monotone_on (fun _ _ _ _ ⟨h1, h2⟩ ↦ StutLE.single h1 h2)
    refine himg.mono ?_
    rintro l ⟨hl, hne, heven⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons a tl =>
      refine ⟨(a, tl), ⟨hl a List.mem_cons_self, fun x hx ↦ hl x (List.mem_cons_of_mem a hx), ?_⟩,
        rfl⟩
      obtain ⟨k, hk⟩ := heven
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by dsimp only; omega⟩
  have hnil_pwo : ({[]} : Set (List Q)).PartiallyWellOrderedOn (StutLE R) := by
    rw [Set.partiallyWellOrderedOn_iff_exists_lt]
    intro f hf
    exact ⟨0, 1, Nat.zero_lt_one, by rw [hf 0, hf 1]; exact StutLE.nil⟩
  have hunion := hnil_pwo.union (hodd_pwo.union heven_pwo)
  refine hunion.mono ?_
  intro l hl
  cases l with
  | nil => exact Or.inl rfl
  | cons a tl =>
    rcases Nat.even_or_odd (a :: tl).length with hev | hodd
    · exact Or.inr (Or.inr ⟨hl, List.cons_ne_nil a tl, hev⟩)
    · exact Or.inr (Or.inl ⟨hl, hodd⟩)

end StutteringHigman

/-! ### Simon's Factorization Forest Theorem -/

section FactorizationForest

/-- Helper: flattening a nonempty list of `toList w` is nonempty. -/
theorem flatten_map_toList_ne_nil {A : Type*} {ws : List (FreeSemigroup A)} (hne : ws ≠ []) :
    (ws.map toList).flatten ≠ [] := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w ws =>
    simp only [List.map_cons, List.flatten_cons]
    exact List.append_ne_nil_of_left_ne_nil (toList_ne_nil w) _

/-- Product of a nonempty list of words in `FreeSemigroup A`. -/
@[expose] def prodWords {A : Type*} (ws : List (FreeSemigroup A)) (hne : ws ≠ []) :
    FreeSemigroup A :=
  ofList (ws.map toList).flatten (flatten_map_toList_ne_nil hne)

theorem toList_prodWords {A : Type*} (ws : List (FreeSemigroup A)) (hne : ws ≠ []) :
    toList (prodWords ws hne) = (ws.map toList).flatten := by
  simp [prodWords]

theorem prodWords_singleton {A : Type*} (w : FreeSemigroup A) :
    prodWords [w] (List.cons_ne_nil w []) = w := by
  apply toList_injective
  simp [prodWords]

theorem prodWords_cons {A : Type*} (w : FreeSemigroup A) {ws : List (FreeSemigroup A)}
    (hne : ws ≠ []) :
    prodWords (w :: ws) (List.cons_ne_nil w ws) = w * prodWords ws hne := by
  apply toList_injective
  simp [prodWords]

theorem map_prodWords_of_const_idem {A S : Type*} [Semigroup S]
    (σ : FreeSemigroup A →ₙ* S) {e : S} (he : IsIdempotentElem e)
    {ws : List (FreeSemigroup A)} (hne : ws ≠ []) (heval : ∀ w ∈ ws, σ w = e) :
    σ (prodWords ws hne) = e := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    cases ws with
    | nil =>
      rw [prodWords_singleton]
      exact heval w List.mem_cons_self
    | cons w' ws' =>
      rw [prodWords_cons w (List.cons_ne_nil w' ws'), map_mul,
        heval w List.mem_cons_self,
        ih (List.cons_ne_nil w' ws') (fun z hz ↦ heval z (List.mem_cons_of_mem w hz)), he.eq]

/-- Factorization tree of height at most `h` for a word `w ∈ A^+` under `σ : A^+ → S`. -/
inductive FactTree {A S : Type*} [Semigroup S] (σ : FreeSemigroup A →ₙ* S) :
    ℕ → FreeSemigroup A → Prop
  | leaf (h : ℕ) (a : A) : FactTree σ h (FreeSemigroup.of a)
  | bin {h : ℕ} {u v : FreeSemigroup A}
      (hu : FactTree σ h u) (hv : FactTree σ h v) : FactTree σ (h + 1) (u * v)
  | idem {h : ℕ} {e : S} (he : IsIdempotentElem e)
      {ws : List (FreeSemigroup A)} (hne : ws ≠ [])
      (heval : ∀ w ∈ ws, σ w = e) (htree : ∀ w ∈ ws, FactTree σ h w) :
      FactTree σ (h + 1) (prodWords ws hne)

theorem FactTree.mono {A S : Type*} [Semigroup S] {σ : FreeSemigroup A →ₙ* S}
    {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {w : FreeSemigroup A} (ht : FactTree σ h₁ w) :
    FactTree σ h₂ w := by
  induction ht generalizing h₂ with
  | leaf _ a => exact .leaf h₂ a
  | @bin h u v _ _ ihu ihv =>
    obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h₂ ≠ 0)
    exact .bin (ihu (by omega)) (ihv (by omega))
  | @idem h e he ws hne heval _ ih =>
    obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h₂ ≠ 0)
    exact .idem he hne heval (fun w hw ↦ ih w hw (by omega))

theorem FactTree.subst {A B S : Type*} [Semigroup S]
    {σ : FreeSemigroup A →ₙ* S} {φ : FreeSemigroup B →ₙ* S}
    (f : B → FreeSemigroup A) (hcompat : ∀ b, φ (FreeSemigroup.of b) = σ (f b))
    {h₀ h₁ : ℕ} (hf : ∀ b, FactTree σ h₀ (f b))
    {z : FreeSemigroup B} (hz : FactTree φ h₁ z) :
    FactTree σ (h₀ + h₁) (FreeSemigroup.lift f z) := by
  have hliff : ∀ u : FreeSemigroup B, φ u = σ (FreeSemigroup.lift f u) := by
    intro u
    induction u using FreeSemigroup.recOnMul with
    | ih1 b => simpa using hcompat b
    | ih2 b u _ ih => simp [map_mul, hcompat b, ih]
  induction hz with
  | leaf h b =>
    simpa using (hf b).mono (Nat.le_add_right h₀ h)
  | @bin h u v _ _ ihu ihv =>
    rw [map_mul, ← Nat.add_assoc]
    exact .bin ihu ihv
  | @idem h e he ws hne heval htree ih =>
    have hne' : ws.map (FreeSemigroup.lift f) ≠ [] := by simp [hne]
    have hprod : FreeSemigroup.lift f (prodWords ws hne) =
        prodWords (ws.map (FreeSemigroup.lift f)) hne' := by
      clear ih heval htree
      induction ws with
      | nil => exact absurd rfl hne
      | cons w ws ihw =>
        cases ws with
        | nil => simp [prodWords_singleton]
        | cons w' ws' =>
          have hR : prodWords (List.map (FreeSemigroup.lift f) (w :: w' :: ws')) hne' =
              FreeSemigroup.lift f w *
                prodWords (List.map (FreeSemigroup.lift f) (w' :: ws')) (by simp) :=
            prodWords_cons (FreeSemigroup.lift f w) (by simp)
          rw [prodWords_cons w (List.cons_ne_nil w' ws'), map_mul, hR,
            ihw (List.cons_ne_nil w' ws') (by simp)]
    rw [hprod, ← Nat.add_assoc]
    refine .idem he hne' ?_ ?_
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      rw [← hliff w]
      exact heval w hw
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      exact ih w hw

/-- Explicit factorization forest height bound as a function of `|S|`. -/
@[expose] def factForestHeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => factForestHeight n + 3 * (n + 1) ^ 2 + 2

private theorem factForestHeight_mono {m n : ℕ} (h : m ≤ n) :
    factForestHeight m ≤ factForestHeight n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [factForestHeight]
    omega

/-! #### Green Stability Corollaries in a Single `J`-Class -/

private theorem isIdempotentElem_of_mul_eq_left_in_greenJ {S : Type*} [Semigroup S] [Finite S]
    {p x : S} (hJ : GreenJ p x) (hpx : p * x = p) : IsIdempotentElem x := by
  have hL : GreenLLe p x := (greenLLe_iff p x).mpr ⟨(p : WithOne S), by rw [← WithOne.coe_mul, hpx]⟩
  have hJx : GreenJLe x p := ((greenJ_iff p x).mp hJ).2
  obtain ⟨t, ht⟩ := (greenLLe_iff x p).mp (greenLLe_of_greenJLe_of_greenLLe hL hJx)
  rw [IsIdempotentElem]
  apply WithOne.coe_injective
  calc
    ((x * x : S) : WithOne S) = (x : WithOne S) * (x : WithOne S) := WithOne.coe_mul x x
    _ = (t * (p : WithOne S)) * (x : WithOne S) := by rw [ht]
    _ = t * ((p * x : S) : WithOne S) := by rw [mul_assoc, WithOne.coe_mul]
    _ = t * (p : WithOne S) := by rw [hpx]
    _ = (x : WithOne S) := ht

private theorem eq_of_mul_eq_left_of_greenRLe_in_greenJ {S : Type*} [Semigroup S] [Finite S]
    {p q e₁ e₂ : S} (hJp1 : GreenJ p e₁) (hJq1 : GreenJ q e₁)
    (hp1 : p * e₁ = p) (hp2 : p * e₂ = p)
    (hr1 : GreenRLe e₁ q) (hr2 : GreenRLe e₂ q) : e₁ = e₂ := by
  have he1_idem : IsIdempotentElem e₁ := isIdempotentElem_of_mul_eq_left_in_greenJ hJp1 hp1
  have hL1 : GreenLLe p e₁ :=
    (greenLLe_iff p e₁).mpr ⟨(p : WithOne S), by rw [← WithOne.coe_mul, hp1]⟩
  obtain ⟨t, ht⟩ := (greenLLe_iff e₁ p).mp
    (greenLLe_of_greenJLe_of_greenLLe hL1 ((greenJ_iff p e₁).mp hJp1).2)
  have hrq1 : GreenRLe q e₁ :=
    greenRLe_of_greenJLe_of_greenRLe hr1 ((greenJ_iff q e₁).mp hJq1).1
  have hr21 : GreenRLe e₂ e₁ := greenRLe_trans hr2 hrq1
  obtain ⟨y, hy⟩ := (greenRLe_iff e₂ e₁).mp hr21
  have he12_eq_e2 : e₁ * e₂ = e₂ := by
    apply WithOne.coe_injective
    calc
      ((e₁ * e₂ : S) : WithOne S) = (e₁ : WithOne S) * (e₂ : WithOne S) := WithOne.coe_mul e₁ e₂
      _ = (e₁ : WithOne S) * ((e₁ : WithOne S) * y) := by rw [hy]
      _ = ((e₁ * e₁ : S) : WithOne S) * y := by rw [← mul_assoc, WithOne.coe_mul]
      _ = (e₁ : WithOne S) * y := by rw [he1_idem.eq]
      _ = (e₂ : WithOne S) := hy
  have he12_eq_e1 : e₁ * e₂ = e₁ := by
    apply WithOne.coe_injective
    calc
      ((e₁ * e₂ : S) : WithOne S) = (e₁ : WithOne S) * (e₂ : WithOne S) := WithOne.coe_mul e₁ e₂
      _ = (t * (p : WithOne S)) * (e₂ : WithOne S) := by rw [ht]
      _ = t * ((p * e₂ : S) : WithOne S) := by rw [mul_assoc, WithOne.coe_mul]
      _ = t * (p : WithOne S) := by rw [hp2]
      _ = (e₁ : WithOne S) := ht
  exact he12_eq_e1.symm.trans he12_eq_e2

/-! #### Single Maximal `J`-Class Factorization -/

private def evalWith {A S : Type*} [Semigroup S] (σ : FreeSemigroup A →ₙ* S)
    (g : WithOne S) (w : FreeSemigroup A) : S :=
  match g with
  | 1 => σ w
  | (s : S) => s * σ w

private theorem evalWith_mul {A S : Type*} [Semigroup S] (σ : FreeSemigroup A →ₙ* S)
    (g : WithOne S) (u v : FreeSemigroup A) :
    evalWith σ g (u * v) = evalWith σ g u * σ v := by
  cases g using WithOne.recOneCoe with
  | one => exact map_mul σ u v
  | coe s =>
    change s * σ (u * v) = (s * σ u) * σ v
    rw [map_mul, mul_assoc]

private theorem evalWith_coe {A S : Type*} [Semigroup S] (σ : FreeSemigroup A →ₙ* S)
    (s : S) (w : FreeSemigroup A) :
    evalWith σ (s : WithOne S) w = s * σ w := rfl

private theorem evalWith_one {A S : Type*} [Semigroup S] (σ : FreeSemigroup A →ₙ* S)
    (w : FreeSemigroup A) : evalWith σ 1 w = σ w := rfl

private def subword {A : Type*} (w : FreeSemigroup A) (a b : ℕ) (hab : a < b)
    (hbl : b ≤ w.length) : FreeSemigroup A :=
  ofList (((toList w).drop a).take (b - a)) (by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_take, List.length_drop, length_toList, List.length_nil] at hlen
    omega)

private theorem toList_subword {A : Type*} (w : FreeSemigroup A) (a b : ℕ) (hab : a < b)
    (hbl : b ≤ w.length) :
    toList (subword w a b hab hbl) = ((toList w).drop a).take (b - a) := by
  simp [subword]

private theorem length_subword {A : Type*} (w : FreeSemigroup A) (a b : ℕ) (hab : a < b)
    (hbl : b ≤ w.length) : (subword w a b hab hbl).length = b - a := by
  rw [← length_toList, toList_subword]
  simp only [List.length_take, List.length_drop, length_toList]
  omega

private theorem subword_full {A : Type*} (w : FreeSemigroup A)
    (hpos : 0 < w.length := Nat.succ_pos _) :
    subword w 0 w.length hpos le_rfl = w := by
  apply toList_injective
  unfold subword
  simp [← length_toList]

private theorem subword_mul_subword {A : Type*} (w : FreeSemigroup A) {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hcl : c ≤ w.length) :
    subword w a b hab (by omega) * subword w b c hbc hcl =
      subword w a c (lt_trans hab hbc) hcl := by
  apply toList_injective
  rw [toList_mul, toList_subword, toList_subword, toList_subword]
  have hdrop : (toList w).drop b = ((toList w).drop a).drop (b - a) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdrop]
  have hsum : c - a = (b - a) + (c - b) := by omega
  rw [hsum, List.take_add]

private theorem firstLetter_subword {A : Type*} (w : FreeSemigroup A) {a b : ℕ}
    (hab : a < b) (hbl : b ≤ w.length) :
    firstLetter (subword w a b hab hbl) = (toList w)[a]'(by rw [length_toList]; omega) := by
  have hget : (toList (subword w a b hab hbl))[0]'(by rw [length_toList]; exact Nat.succ_pos _) =
      firstLetter (subword w a b hab hbl) := rfl
  rw [← hget]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, toList_subword,
    List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]

private theorem subword_subword {A : Type*} (w : FreeSemigroup A) {a b c d : ℕ}
    (hab : a < b) (hbl : b ≤ w.length) (hcd : c < d)
    (hdl : d ≤ (subword w a b hab hbl).length) :
    subword (subword w a b hab hbl) c d hcd hdl =
      subword w (a + c) (a + d) (by omega) (by rw [length_subword] at hdl; omega) := by
  have hdl' : d ≤ b - a := by rwa [length_subword] at hdl
  apply toList_injective
  rw [toList_subword, toList_subword, toList_subword]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, length_toList]; omega
  · intro i hi₁ hi₂
    simp only [List.getElem_take, List.getElem_drop]
    congr 1
    omega

private theorem greenRLe_of_firstLetter {A S : Type*} [Semigroup S]
    (σ : FreeSemigroup A →ₙ* S) (u : FreeSemigroup A) :
    GreenRLe (σ u) (σ (FreeSemigroup.of (firstLetter u))) := by
  cases u with
  | mk a tl =>
    cases tl with
    | nil => exact greenRLe_refl _
    | cons b tl' =>
      have h : (⟨a, b :: tl'⟩ : FreeSemigroup A) =
          FreeSemigroup.of a * ofList (b :: tl') (List.cons_ne_nil b tl') := rfl
      rw [h, map_mul]
      exact greenRLe_mul_right _ _

private noncomputable def splitPairs {A S : Type*} [Semigroup S] [DecidableEq S]
    (σ : FreeSemigroup A →ₙ* S) (g : WithOne S) (w : FreeSemigroup A) : Finset (S × S) :=
  (Finset.Ico 1 w.length).attach.image fun ⟨r, hr⟩ ↦
    (evalWith σ g (subword w 0 r (Finset.mem_Ico.mp hr).1
      (by have := (Finset.mem_Ico.mp hr).2; omega)),
      σ (FreeSemigroup.of ((toList w)[r]'(by rw [length_toList]; exact (Finset.mem_Ico.mp hr).2))))

private theorem factTree_of_maximal_greenJ_aux {A S : Type*} [Semigroup S] [Finite S]
    [DecidableEq S] (σ : FreeSemigroup A →ₙ* S)
    {J : Set S} (hJ_equiv : ∀ x ∈ J, ∀ y ∈ J, GreenJ x y)
    (hJ_up : ∀ x y : S, x * y ∈ J → x ∈ J ∧ y ∈ J) :
    ∀ k : ℕ, ∀ (g : WithOne S) (w : FreeSemigroup A),
      evalWith σ g w ∈ J → (splitPairs σ g w).card ≤ k → FactTree σ (3 * k) w := by
  intro k
  induction k with
  | zero =>
    intro g w _ hcard
    have hempty : Finset.Ico 1 w.length = ∅ := by
      by_contra hne
      obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < (splitPairs σ g w).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩⟩
      omega
    have hw_len : w.length = 1 := by
      have h1 : 1 ≤ w.length := Nat.succ_le_succ (Nat.zero_le _)
      have h2 : ¬(1 < w.length) := fun hlt ↦ by
        have hmem : 1 ∈ Finset.Ico 1 w.length := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty 1 hmem
      omega
    cases w with
    | mk a tl =>
      have htl : tl = [] := by
        simp only [FreeSemigroup.length, Nat.add_eq_right] at hw_len
        exact List.eq_nil_of_length_eq_zero hw_len
      subst htl
      exact FactTree.leaf 0 a
  | succ k ih =>
    intro g w hgJ hcard
    by_cases hle : (splitPairs σ g w).card ≤ k
    · exact (ih g w hgJ hle).mono (by omega)
    · have hne_sp : (splitPairs σ g w).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨⟨p, q⟩, hpq⟩ := hne_sp
      let pairAt : ∀ r : ℕ, 1 ≤ r → r < w.length → S × S := fun r hr1 hr2 ↦
        (evalWith σ g (subword w 0 r hr1 (le_of_lt hr2)),
          σ (FreeSemigroup.of ((toList w)[r]'(by rw [length_toList]; exact hr2))))
      let R : Finset ℕ := (Finset.Ico 1 w.length).filter fun r ↦
        if h : 1 ≤ r ∧ r < w.length then pairAt r h.1 h.2 = (p, q) else False
      have hR_mem : ∀ r, r ∈ R ↔ ∃ (h1 : 1 ≤ r) (h2 : r < w.length), pairAt r h1 h2 = (p, q) := by
        intro r
        simp only [R, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, hif⟩
          rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)] at hif
          exact ⟨h1, h2, hif⟩
        · rintro ⟨h1, h2, heq⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
          exact heq
      have hR_ne : R.Nonempty := by
        obtain ⟨⟨r, hr⟩, _, hr_eq⟩ := Finset.mem_image.mp hpq
        exact ⟨r, (hR_mem r).mpr ⟨(Finset.mem_Ico.mp hr).1, (Finset.mem_Ico.mp hr).2, hr_eq⟩⟩
      let rs : List ℕ := R.sort (· ≤ ·)
      have hrs_ne : rs ≠ [] := by
        intro hnil
        obtain ⟨r, hr⟩ := hR_ne
        have : r ∈ rs := (Finset.mem_sort (· ≤ ·)).mpr hr
        rw [hnil] at this
        cases this
      have hrs_strict : rs.Pairwise (· < ·) :=
        (R.pairwise_sort (· ≤ ·)).imp₂ (fun _ _ hle hne ↦ lt_of_le_of_ne hle hne)
          (R.sort_nodup (· ≤ ·))
      have hrs_mem : ∀ r ∈ rs, r ∈ R := fun r hr ↦ (Finset.mem_sort (· ≤ ·)).mp hr
      have hmem_rs : ∀ r ∈ R, r ∈ rs := fun r hr ↦ (Finset.mem_sort (· ≤ ·)).mpr hr
      have hpref_J : ∀ (r : ℕ) (h1 : 1 ≤ r) (h2 : r < w.length),
          evalWith σ g (subword w 0 r h1 (le_of_lt h2)) ∈ J ∧
          σ (subword w r w.length h2 le_rfl) ∈ J := by
        intro r h1 h2
        have hsplit : subword w 0 r h1 (le_of_lt h2) * subword w r w.length h2 le_rfl = w := by
          rw [subword_mul_subword w h1 h2 le_rfl, subword_full]
        have hev : evalWith σ g (subword w 0 r h1 (le_of_lt h2)) *
            σ (subword w r w.length h2 le_rfl) ∈ J := by
          rw [← evalWith_mul, hsplit]
          exact hgJ
        exact hJ_up _ _ hev
      have hsub_J : ∀ (a b : ℕ) (hab : a < b) (hbl : b ≤ w.length),
          σ (subword w a b hab hbl) ∈ J := by
        intro a b hab hbl
        have h1 : σ w ∈ J := by
          cases g using WithOne.recOneCoe with
          | one => exact hgJ
          | coe s => exact (hJ_up s (σ w) hgJ).2
        have h2 : σ (subword w 0 b (by omega) hbl) ∈ J := by
          by_cases hbw : b = w.length
          · subst hbw; rwa [subword_full]
          · have hsp : subword w 0 b (by omega) hbl *
                subword w b w.length (by omega) le_rfl = w := by
              rw [subword_mul_subword w (by omega) (by omega) le_rfl, subword_full]
            rw [← hsp, map_mul] at h1
            exact (hJ_up _ _ h1).1
        by_cases ha0 : a = 0
        · subst ha0; exact h2
        · have hsp : subword w 0 a (by omega) (by omega) * subword w a b hab hbl =
              subword w 0 b (by omega) hbl :=
            subword_mul_subword w (by omega) hab hbl
          rw [← hsp, map_mul] at h2
          exact (hJ_up _ _ h2).2
      have hpair_at_R : ∀ r ∈ rs,
          ∃ (h1 : 1 ≤ r) (h2 : r < w.length),
            evalWith σ g (subword w 0 r h1 (le_of_lt h2)) = p ∧
            σ (FreeSemigroup.of ((toList w)[r]'(by rw [length_toList]; exact h2))) = q := by
        intro r hr
        obtain ⟨h1, h2, heq⟩ := (hR_mem r).mp (hrs_mem r hr)
        exact ⟨h1, h2, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      have hsub_splitPairs_le : ∀ (a b : ℕ) (hab : a < b) (hbl : b ≤ w.length)
          (g' : WithOne S)
          (hg' : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s < b - a),
            evalWith σ g' (subword (subword w a b hab hbl) 0 s hs1
                (by rw [length_subword]; omega)) =
              evalWith σ g (subword w 0 (a + s) (by omega) (by omega)))
          (hmiss : ∀ r, a < r → r < b → r ∉ R),
          (splitPairs σ g' (subword w a b hab hbl)).card ≤ k := by
        intro a b hab hbl g' hg' hmiss
        have hsub_erase : splitPairs σ g' (subword w a b hab hbl) ⊆
            (splitPairs σ g w).erase (p, q) := by
          intro x hx
          obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hx
          have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
          have hs2 : s < b - a := by
            have := (Finset.mem_Ico.mp hs).2
            rwa [length_subword] at this
          have hras1 : 1 ≤ a + s := by omega
          have hras2 : a + s < w.length := by omega
          have hlet : (toList (subword w a b hab hbl))[s]'(by
              rw [length_toList, length_subword]; exact hs2) =
              (toList w)[a + s]'(by rw [length_toList]; exact hras2) := by
            simp [toList_subword, List.getElem_take, List.getElem_drop]
          have hpair_eq : (evalWith σ g' (subword (subword w a b hab hbl) 0 s hs1 (by
              rw [length_subword]; omega)),
              σ (FreeSemigroup.of ((toList (subword w a b hab hbl))[s]'(by
                rw [length_toList, length_subword]; exact hs2)))) =
              pairAt (a + s) hras1 hras2 := by
            refine Prod.ext (hg' s hs1 hs2) ?_
            rw [hlet]
          rw [Finset.mem_erase]
          dsimp only
          refine ⟨?_, ?_⟩
          · intro hEq
            exact hmiss (a + s) (by omega) (by omega)
              ((hR_mem (a + s)).mpr ⟨hras1, hras2, hpair_eq.symm.trans hEq⟩)
          · rw [hpair_eq]
            exact Finset.mem_image.mpr ⟨⟨a + s, Finset.mem_Ico.mpr ⟨hras1, hras2⟩⟩,
              Finset.mem_attach _ _, rfl⟩
        have hle_er := Finset.card_le_card hsub_erase
        rw [Finset.card_erase_of_mem hpq] at hle_er
        omega
      let r₀ := rs.head hrs_ne
      let rₘ := rs.getLast hrs_ne
      have hr₀_mem : r₀ ∈ rs := List.head_mem hrs_ne
      have hrₘ_mem : rₘ ∈ rs := List.getLast_mem hrs_ne
      obtain ⟨hr₀_1, hr₀_lt, hp_r₀, hq_r₀⟩ := hpair_at_R r₀ hr₀_mem
      obtain ⟨hrₘ_1, hrₘ_lt, hp_rₘ, hq_rₘ⟩ := hpair_at_R rₘ hrₘ_mem
      have hp_J : p ∈ J := hp_r₀ ▸ (hpref_J r₀ hr₀_1 hr₀_lt).1
      have hq_J : q ∈ J := by
        have h1 : σ (subword w r₀ (r₀ + 1) (by omega) (by omega)) ∈ J :=
          hsub_J r₀ (r₀ + 1) (by omega) (by omega)
        have hsub1 : subword w r₀ (r₀ + 1) (by omega) (by omega) =
            FreeSemigroup.of ((toList w)[r₀]'(by rw [length_toList]; exact hr₀_lt)) := by
          apply toList_injective
          rw [toList_subword, toList_of]
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, length_toList, List.length_singleton]
            omega
          · intro i hi₁ hi₂
            have hi0 : i = 0 := by simp at hi₂; omega
            subst hi0
            simp [List.getElem_take, List.getElem_drop]
        rw [hsub1, hq_r₀] at h1
        exact h1
      have hr₀_min : ∀ r ∈ R, r₀ ≤ r := by
        intro r hr
        have hmem := hmem_rs r hr
        cases hrs_eq : rs with
        | nil => exact absurd hrs_eq hrs_ne
        | cons x xs =>
          have hx : r₀ = x := by simp [r₀, hrs_eq]
          rw [hrs_eq, List.mem_cons] at hmem
          rcases hmem with rfl | htail
          · rw [hx]
          · rw [hrs_eq, List.pairwise_cons] at hrs_strict
            exact hx ▸ le_of_lt (hrs_strict.1 r htail)
      have hrₘ_max : ∀ r ∈ R, r ≤ rₘ := by
        intro r hr
        have hmem := hmem_rs r hr
        have hsplit := (List.dropLast_append_getLast hrs_ne).symm
        have hmem' : r ∈ rs.dropLast ++ [rₘ] := hsplit ▸ hmem
        rw [List.mem_append, List.mem_singleton] at hmem'
        rcases hmem' with hdl | rfl
        · rw [hsplit, List.pairwise_append] at hrs_strict
          exact le_of_lt (hrs_strict.2.2 r hdl rₘ List.mem_cons_self)
        · exact le_rfl
      -- Tree for `w_pre = subword w 0 r₀`
      let w_pre := subword w 0 r₀ hr₀_1 (le_of_lt hr₀_lt)
      have hw_pre_tree : FactTree σ (3 * k) w_pre := by
        refine ih g w_pre (hp_r₀.symm ▸ hp_J) ?_
        refine hsub_splitPairs_le 0 r₀ hr₀_1 (le_of_lt hr₀_lt) g (fun s hs1 hs2 ↦ ?_) ?_
        · rw [subword_subword]
        · intro r hr0 hrr0 hrR
          have := hr₀_min r hrR
          omega
      -- Tree for `w_suf = subword w rₘ w.length`
      let w_suf := subword w rₘ w.length hrₘ_lt le_rfl
      have hw_suf_tree : FactTree σ (3 * k) w_suf := by
        have hJ_suf : evalWith σ (p : WithOne S) w_suf ∈ J := by
          rw [evalWith_coe, ← hp_rₘ, ← evalWith_mul, subword_mul_subword w hrₘ_1 hrₘ_lt le_rfl,
            subword_full]
          exact hgJ
        refine ih (p : WithOne S) w_suf hJ_suf ?_
        refine hsub_splitPairs_le rₘ w.length hrₘ_lt le_rfl (p : WithOne S) (fun s hs1 hs2 ↦ ?_) ?_
        · rw [subword_subword, evalWith_coe, ← hp_rₘ, ← evalWith_mul]
          simp only [Nat.add_zero]
          rw [subword_mul_subword]
        · intro r hrm _ hrR
          have := hrₘ_max r hrR
          omega
      -- Now handle `rs.length = 1` vs `rs.length ≥ 2`
      by_cases hsingle : rs.length = 1
      · have hr_eq : r₀ = rₘ := by
          cases hrs_eq : rs with
          | nil => exact absurd hrs_eq hrs_ne
          | cons x xs =>
            cases xs with
            | nil => simp [r₀, rₘ, hrs_eq]
            | cons _ _ => simp [hrs_eq] at hsingle
        have hw_eq : w_pre * w_suf = w := by
          have : w_suf = subword w r₀ w.length hr₀_lt le_rfl := by
            simp only [w_suf, hr_eq]
          rw [this, subword_mul_subword w hr₀_1 hr₀_lt le_rfl, subword_full]
        rw [← hw_eq]
        exact (FactTree.bin hw_pre_tree hw_suf_tree).mono (by omega)
      · -- `2 ≤ rs.length`: build the middle idempotent blocks `u_0, ..., u_{m-1}`
        have hrs_ge2 : 2 ≤ rs.length := by
          have : 1 ≤ rs.length := List.length_pos_of_ne_nil hrs_ne
          omega
        have hconsec : ∀ i (hi : i + 1 < rs.length),
            rs[i]'(by omega) < rs[i + 1] ∧
            (∀ r, rs[i]'(by omega) < r → r < rs[i + 1] → r ∉ R) := by
          intro i hi
          have hlt : rs[i]'(by omega) < rs[i + 1] :=
            List.pairwise_iff_getElem.mp hrs_strict i (i + 1) (by omega) hi (Nat.lt_succ_self i)
          refine ⟨hlt, fun r hr1 hr2 hrR ↦ ?_⟩
          obtain ⟨j, hj, hrj⟩ := List.getElem_of_mem (hmem_rs r hrR)
          have hord : ∀ a b (ha : a < rs.length) (hb : b < rs.length),
              a < b → rs[a] < rs[b] :=
            fun a b ha hb hab ↦ List.pairwise_iff_getElem.mp hrs_strict a b ha hb hab
          by_cases hji : j ≤ i
          · by_cases hjeq : j = i
            · subst hjeq; omega
            · have := hord j i hj (by omega) (by omega); omega
          · by_cases hj1 : j = i + 1
            · subst hj1; omega
            · have := hord (i + 1) j hi hj (by omega); omega
        let m := rs.length - 1
        have hm_pos : 0 < m := by omega
        let block : Fin m → FreeSemigroup A := fun i ↦
          have hi : i.val + 1 < rs.length := by omega
          have hlt := (hconsec i.val hi).1
          have hrb : rs[i.val + 1] < w.length :=
            ((hR_mem _).mp (hrs_mem _ (List.getElem_mem hi))).2.1
          subword w (rs[i.val]'(by omega)) rs[i.val + 1] hlt (le_of_lt hrb)
        let ws : List (FreeSemigroup A) := List.ofFn block
        have hws_ne : ws ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp [ws] at this
          omega
        have hblock_props : ∀ i : Fin m,
            p * σ (block i) = p ∧
            GreenRLe (σ (block i)) q ∧
            σ (block i) ∈ J ∧
            FactTree σ (3 * k) (block i) := by
          intro i
          have hi1 : i.val < rs.length := by omega
          have hi2 : i.val + 1 < rs.length := by omega
          set a := rs[i.val]
          set b := rs[i.val + 1]
          have hab : a < b := (hconsec i.val hi2).1
          have hmiss := (hconsec i.val hi2).2
          obtain ⟨ha1, ha_lt, hpa, hqa⟩ := hpair_at_R a (List.getElem_mem hi1)
          obtain ⟨hb1, hb_lt, hpb, _⟩ := hpair_at_R b (List.getElem_mem hi2)
          have hblk_eq : block i = subword w a b hab (le_of_lt hb_lt) := by
            apply toList_injective
            simp only [block, toList_subword, a, b]
          have hp_mul : p * σ (block i) = p := by
            rw [hblk_eq]
            conv_lhs => rw [← hpa]
            rw [← evalWith_mul, subword_mul_subword w ha1 hab (le_of_lt hb_lt), hpb]
          have hR_q : GreenRLe (σ (block i)) q := by
            have hfl : firstLetter (block i) = (toList w)[a]'(by rw [length_toList]; exact ha_lt) :=
              firstLetter_subword w hab (le_of_lt hb_lt)
            have := greenRLe_of_firstLetter σ (block i)
            rwa [hfl, hqa] at this
          have hblk_J : σ (block i) ∈ J := hsub_J a b hab (le_of_lt hb_lt)
          have htree : FactTree σ (3 * k) (block i) := by
            rw [hblk_eq]
            refine ih (p : WithOne S) _ (by rw [evalWith_coe, ← hblk_eq, hp_mul]; exact hp_J) ?_
            refine hsub_splitPairs_le a b hab (le_of_lt hb_lt) (p : WithOne S) (fun s hs1 hs2 ↦ ?_)
              hmiss
            rw [subword_subword, evalWith_coe, ← hpa, ← evalWith_mul]
            simp only [Nat.add_zero]
            rw [subword_mul_subword]
          exact ⟨hp_mul, hR_q, hblk_J, htree⟩
        let e : S := σ (block ⟨0, hm_pos⟩)
        have he_props := hblock_props ⟨0, hm_pos⟩
        have he_idem : IsIdempotentElem e :=
          isIdempotentElem_of_mul_eq_left_in_greenJ (hJ_equiv p hp_J e he_props.2.2.1) he_props.1
        have hws_eval : ∀ u ∈ ws, σ u = e := by
          intro u hu
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
          have hi_props := hblock_props i
          exact eq_of_mul_eq_left_of_greenRLe_in_greenJ
            (hJ_equiv p hp_J _ hi_props.2.2.1)
            (hJ_equiv q hq_J _ hi_props.2.2.1)
            hi_props.1 he_props.1 hi_props.2.1 he_props.2.1
        have hws_tree : ∀ u ∈ ws, FactTree σ (3 * k) u := by
          intro u hu
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
          exact (hblock_props i).2.2.2
        have hmid_tree : FactTree σ (3 * k + 1) (prodWords ws hws_ne) :=
          FactTree.idem he_idem hws_ne hws_eval hws_tree
        -- Verify `prodWords ws hws_ne = subword w r₀ rₘ`
        have hr₀_lt_rₘ : r₀ < rₘ := by
          have hr0_eq : r₀ = rs[0]'(by omega) := List.head_eq_getElem hrs_ne
          have hrm_eq : rₘ = rs[m]'(by omega) := by
            simp only [rₘ, List.getLast_eq_getElem, m]
          rw [hr0_eq, hrm_eq]
          exact List.pairwise_iff_getElem.mp hrs_strict 0 m (by omega) (by omega) hm_pos
        have hprod_eq : prodWords ws hws_ne = subword w r₀ rₘ hr₀_lt_rₘ (le_of_lt hrₘ_lt) := by
          have hprefix_prod : ∀ t : ℕ, (ht : t < m) →
              let sub_ws := (List.finRange (t + 1)).map fun j ↦ block ⟨j.val, by omega⟩
              prodWords sub_ws (by simp [sub_ws]) =
                subword w (rs[0]'(by omega)) (rs[t + 1]'(by omega))
                  (List.pairwise_iff_getElem.mp hrs_strict 0 (t + 1) (by omega) (by omega)
                    (Nat.succ_pos t))
                  (le_of_lt ((hR_mem _).mp (hrs_mem _ (List.getElem_mem (by omega)))).2.1) := by
            intro t
            induction t with
            | zero =>
              intro ht
              simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
                prodWords_singleton]
              rfl
            | succ t iht =>
              intro ht
              have hsplit_fin : List.finRange (t + 2) =
                  (List.finRange (t + 1)).map Fin.castSucc ++ [Fin.last (t + 1)] := by
                apply List.ext_getElem
                · simp
                · intro i hi₁ hi₂
                  simp only [List.length_finRange] at hi₁
                  by_cases hlt : i < t + 1
                  · rw [List.getElem_append_left (by simp [hlt])]
                    simp
                  · have hieq : i = t + 1 := by omega
                    subst hieq
                    rw [List.getElem_append_right (by simp)]
                    simp [Fin.ext_iff]
              have hmap_split :
                  ((List.finRange (t + 2)).map fun j ↦ block ⟨j.val, by omega⟩) =
                  ((List.finRange (t + 1)).map fun j ↦ block ⟨j.val, by omega⟩) ++
                    [block ⟨t + 1, ht⟩] := by
                rw [hsplit_fin, List.map_append, List.map_map, List.map_singleton]
                rfl
              have hne1 : ((List.finRange (t + 1)).map fun j ↦ block ⟨j.val, by omega⟩) ≠ [] := by
                simp
              have hprod_app : prodWords
                    (((List.finRange (t + 1)).map fun j ↦ block ⟨j.val, by omega⟩) ++
                      [block ⟨t + 1, ht⟩]) (by simp) =
                  prodWords ((List.finRange (t + 1)).map fun j ↦ block ⟨j.val, by omega⟩) hne1 *
                    block ⟨t + 1, ht⟩ := by
                apply toList_injective
                simp [prodWords]
              dsimp only
              apply toList_injective
              rw [toList_prodWords, hmap_split, ← toList_prodWords _ (by simp), hprod_app,
                iht (by omega)]
              exact congrArg toList (subword_mul_subword w _ _ _)
          have hws_eq : ws = (List.finRange m).map fun j ↦ block ⟨j.val, j.isLt⟩ := by
            simp [ws, List.ofFn_eq_map]
          have hlast := hprefix_prod (m - 1) (by omega)
          have hsub_eq :
              ws = (List.finRange ((m - 1) + 1)).map fun j ↦ block ⟨j.val, by omega⟩ := by
            rw [hws_eq]
            apply List.ext_getElem
            · simp; omega
            · intro i hi₁ hi₂
              simp only [List.getElem_map, List.getElem_finRange]
              rfl
          apply toList_injective
          rw [toList_prodWords, hsub_eq, ← toList_prodWords _ (by simp), hlast]
          have hr0_eq : r₀ = rs[0]'(by omega) := List.head_eq_getElem hrs_ne
          have hrm_eq : rₘ = rs[(m - 1) + 1]'(by omega) := by
            simp only [rₘ, List.getLast_eq_getElem]
            congr 1
            omega
          simp only [toList_subword, hr0_eq, hrm_eq]
        have hw_eq : (w_pre * prodWords ws hws_ne) * w_suf = w := by
          rw [hprod_eq, subword_mul_subword w hr₀_1 hr₀_lt_rₘ (le_of_lt hrₘ_lt),
            subword_mul_subword w (lt_trans hr₀_1 hr₀_lt_rₘ) hrₘ_lt le_rfl, subword_full]
        rw [← hw_eq]
        have hleft := FactTree.bin (hw_pre_tree.mono (by omega : 3 * k ≤ 3 * k + 1)) hmid_tree
        have hfull := FactTree.bin hleft (hw_suf_tree.mono (by omega : 3 * k ≤ 3 * k + 2))
        exact hfull.mono (by omega)

/-! #### Maximal `J`-Class Existence and Greedy Ideal Splitting -/

private theorem exists_maximal_greenJ {S : Type*} [Semigroup S] [Finite S] [Nonempty S] :
    ∃ J : Set S,
      J.Nonempty ∧
      (∀ x ∈ J, ∀ y ∈ J, GreenJ x y) ∧
      (∀ x y : S, x * y ∈ J → x ∈ J ∧ y ∈ J) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let cardIdeal : S → ℕ := fun s ↦ (Finset.univ.filter fun t : S ↦ GreenJLe t s).card
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ cardIdeal Finset.univ_nonempty
  let J : Set S := { x : S | GreenJ x m }
  refine ⟨J, ⟨m, greenJ_refl m⟩, fun x hx y hy ↦ greenJ_trans hx (greenJ_symm hy), ?_⟩
  have hup : ∀ x z : S, x ∈ J → GreenJLe x z → z ∈ J := by
    intro x z hx hxz
    have hmx : GreenJLe m x := ((greenJ_iff x m).mp hx).2
    have hmz : GreenJLe m z := greenJLe_trans hmx hxz
    have hsub : Finset.univ.filter (fun t : S ↦ GreenJLe t m) ⊆
        Finset.univ.filter (fun t : S ↦ GreenJLe t z) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact greenJLe_trans ht hmz
    have hcard_le : cardIdeal z ≤ cardIdeal m := hm_max z (Finset.mem_univ z)
    have hfin_eq : Finset.univ.filter (fun t : S ↦ GreenJLe t m) =
        Finset.univ.filter (fun t : S ↦ GreenJLe t z) :=
      Finset.eq_of_subset_of_card_le hsub hcard_le
    rw [Set.mem_ofPred_eq, greenJ_iff]
    refine ⟨?_, hmz⟩
    have hzm : z ∈ Finset.univ.filter (fun t : S ↦ GreenJLe t z) := by
      simp [greenJLe_refl]
    rw [← hfin_eq] at hzm
    simpa using hzm
  intro x y hxy
  exact ⟨hup (x * y) x hxy (greenJLe_mul_right x y), hup (x * y) y hxy (greenJLe_mul_left x y)⟩

private theorem greedy_ideal_split {A S : Type*} [Semigroup S]
    (σ : FreeSemigroup A →ₙ* S) (J : Set S)
    {h₀ : ℕ} (hJ_tree : ∀ u : FreeSemigroup A, σ u ∈ J → FactTree σ h₀ u)
    (w : FreeSemigroup A) (hw : σ w ∉ J) :
    ∃ (us : List (FreeSemigroup A)) (hne : us ≠ []) (rem : Option (FreeSemigroup A)),
      (∀ u ∈ us, σ u ∉ J ∧ FactTree σ (h₀ + 1) u) ∧
      (∀ r, rem = some r → FactTree σ h₀ r) ∧
      match rem with
      | none => w = prodWords us hne
      | some r => w = prodWords us hne * r := by
  classical
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    have hex : ∃ r : ℕ, 1 ≤ r ∧ r ≤ w.length ∧ ∃ (h1 : 0 < r) (h2 : r ≤ w.length),
        σ (subword w 0 r h1 h2) ∉ J :=
      ⟨w.length, Nat.succ_pos _, le_rfl, Nat.succ_pos _, le_rfl, by rwa [subword_full]⟩
    let P : ℕ → Prop := fun r ↦ ∃ (h1 : 0 < r) (h2 : r ≤ w.length), σ (subword w 0 r h1 h2) ∉ J
    have hPex : ∃ r, P r := ⟨w.length, Nat.succ_pos _, le_rfl, by rwa [subword_full]⟩
    let r := Nat.find hPex
    obtain ⟨hr_pos, hr_le, hr_notJ⟩ := Nat.find_spec hPex
    let u := subword w 0 r hr_pos hr_le
    have hu_tree : FactTree σ (h₀ + 1) u := by
      by_cases hr1 : r = 1
      · have hu_len : u.length = 1 := by rw [length_subword]; omega
        cases hu_mk : u with
        | mk a tl =>
          have htl : tl = [] := by
            rw [hu_mk] at hu_len
            simp only [FreeSemigroup.length, Nat.add_eq_right] at hu_len
            exact List.eq_nil_of_length_eq_zero hu_len
          subst htl
          exact FactTree.leaf (h₀ + 1) a
      · have hr_ge2 : 2 ≤ r := by omega
        have hprev_J : σ (subword w 0 (r - 1) (by omega) (by omega)) ∈ J := by
          by_contra hnot
          have := Nat.find_min hPex (m := r - 1) (by omega)
          exact this ⟨by omega, by omega, hnot⟩
        have hlast_of : subword w (r - 1) r (by omega) hr_le =
            FreeSemigroup.of ((toList w)[r - 1]'(by rw [length_toList]; omega)) := by
          apply toList_injective
          rw [toList_subword, toList_of]
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, length_toList, List.length_singleton]
            omega
          · intro i hi₁ hi₂
            have hi0 : i = 0 := by simp at hi₂; omega
            subst hi0
            simp [List.getElem_take, List.getElem_drop]
        have hu_split : u = subword w 0 (r - 1) (by omega) (by omega) *
            subword w (r - 1) r (by omega) hr_le :=
          (subword_mul_subword w (by omega) (by omega) hr_le).symm
        rw [hu_split, hlast_of]
        exact FactTree.bin (hJ_tree _ hprev_J) (FactTree.leaf h₀ _)
    by_cases hfull : r = w.length
    · refine ⟨[u], List.cons_ne_nil u [], none, ?_, fun _ h ↦ absurd h (by simp), ?_⟩
      · intro x hx
        rw [List.mem_singleton] at hx
        subst hx
        exact ⟨hr_notJ, hu_tree⟩
      · rw [prodWords_singleton]
        dsimp only [u]
        apply toList_injective
        rw [toList_subword, hfull]
        simp [← length_toList]
    · have hr_lt : r < w.length := lt_of_le_of_ne hr_le hfull
      let w' := subword w r w.length hr_lt le_rfl
      have hw_split : w = u * w' :=
        (subword_full w).symm.trans (subword_mul_subword w hr_pos hr_lt le_rfl).symm
      by_cases hw'J : σ w' ∈ J
      · refine ⟨[u], List.cons_ne_nil u [], some w', ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_singleton] at hx
          subst hx
          exact ⟨hr_notJ, hu_tree⟩
        · intro x hx
          injection hx with hx'
          subst hx'
          exact hJ_tree w' hw'J
        · rw [prodWords_singleton]
          exact hw_split
      · have hw'_len : w'.length < n := by
          rw [length_subword, ← hn]
          omega
        obtain ⟨us, hne, rem, hus, hrem, hmatch⟩ := ih w'.length hw'_len w' hw'J rfl
        refine ⟨u :: us, List.cons_ne_nil u us, rem, ?_, hrem, ?_⟩
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact ⟨hr_notJ, hu_tree⟩
          · exact hus x hmem
        · cases rem with
          | none =>
            dsimp only at hmatch ⊢
            rw [prodWords_cons u hne, ← hmatch]
            exact hw_split
          | some r' =>
            dsimp only at hmatch ⊢
            rw [prodWords_cons u hne, mul_assoc, ← hmatch]
            exact hw_split

/-- **Simon's Factorization Forest Theorem**: For every finite semigroup `S`, every homomorphism
`σ : A^+ → S`, and every word `w ∈ A^+`, there exists a factorization tree of height at most
`factForestHeight (Fintype.card S)`. -/
theorem exists_factTree_of_finite {S : Type u} [Semigroup S] [Fintype S]
    {A : Type v} (σ : FreeSemigroup A →ₙ* S) (w : FreeSemigroup A) :
    FactTree σ (factForestHeight (Fintype.card S)) w := by
  classical
  suffices h : ∀ n : ℕ, ∀ (T : Type u) [Semigroup T] [Fintype T], Fintype.card T = n →
      ∀ (B : Type v) (φ : FreeSemigroup B →ₙ* T) (z : FreeSemigroup B),
        FactTree φ (factForestHeight n) z from
    h (Fintype.card S) S rfl A σ w
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T _ _ hcard B φ z
    cases n with
    | zero =>
      have hEmpty : IsEmpty T := Fintype.card_eq_zero_iff.mp hcard
      exact isEmptyElim (φ z)
    | succ n =>
      have hneT : Nonempty T := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨J, ⟨m, hmJ⟩, hJ_equiv, hJ_up⟩ := exists_maximal_greenJ (S := T)
      have hJ_tree : ∀ u : FreeSemigroup B, φ u ∈ J → FactTree φ (3 * (n + 1) ^ 2) u := by
        intro u hu
        have hcard_sp : (splitPairs φ 1 u).card ≤ (n + 1) ^ 2 := by
          calc
            (splitPairs φ 1 u).card ≤ Fintype.card (T × T) := Finset.card_le_univ _
            _ = (n + 1) ^ 2 := by rw [Fintype.card_prod, hcard, sq]
        exact factTree_of_maximal_greenJ_aux φ hJ_equiv hJ_up ((n + 1) ^ 2) 1 u hu hcard_sp
      by_cases hzJ : φ z ∈ J
      · exact (hJ_tree z hzJ).mono (by simp only [factForestHeight]; omega)
      · obtain ⟨us, hne, rem, hus, hrem, hmatch⟩ := greedy_ideal_split φ J hJ_tree z hzJ
        -- Build subsemigroup `I = { x : T // x ∉ J }`
        let I := { x : T // x ∉ J }
        have hI_mul : ∀ x y : I, x.val * y.val ∉ J := fun x y hxy ↦ x.property (hJ_up _ _ hxy).1
        let instSemigroupI : Semigroup I :=
          { mul := fun x y ↦ ⟨x.val * y.val, hI_mul x y⟩
            mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.val y.val z.val) }
        have hI_card_lt : Fintype.card I < n + 1 := by
          have h := Fintype.card_subtype_compl (fun x : T ↦ x ∈ J)
          have hJ_pos : 0 < Fintype.card { x : T // x ∈ J } :=
            Fintype.card_pos_iff.mpr ⟨⟨m, hmJ⟩⟩
          change Fintype.card { x : T // x ∉ J } < n + 1
          rw [h, hcard]
          omega
        -- Lift `Fin us.length` into `Type v` via `ULift`
        let idxA := ULift.{v} (Fin us.length)
        let f : idxA → FreeSemigroup B := fun i ↦ us[i.down.val]'i.down.isLt
        let φ_I : FreeSemigroup idxA →ₙ* I :=
          @FreeSemigroup.lift idxA I instSemigroupI fun i ↦
            ⟨φ (f i), (hus (f i) (List.getElem_mem i.down.isLt)).1⟩
        let idxList : List (FreeSemigroup idxA) :=
          (List.finRange us.length).map fun i ↦ FreeSemigroup.of (ULift.up i)
        have hidx_ne : idxList ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [idxList, List.length_map, List.length_finRange, List.length_nil] at hlen
          exact hne (List.eq_nil_of_length_eq_zero hlen)
        let idxWord : FreeSemigroup idxA := prodWords idxList hidx_ne
        have hidx_tree : @FactTree idxA I instSemigroupI φ_I (factForestHeight (Fintype.card I))
            idxWord :=
          @ih (Fintype.card I) hI_card_lt I instSemigroupI inferInstance rfl idxA φ_I idxWord
        -- Map `FactTree` from `I` to `T` via subtype inclusion `I →ₙ* T`
        let incl : @MulHom I T instSemigroupI.toMul _ :=
          { toFun := Subtype.val
            map_mul' := fun _ _ ↦ rfl }
        let φ_T : FreeSemigroup idxA →ₙ* T := incl.comp φ_I
        have htree_T : FactTree φ_T (factForestHeight (Fintype.card I)) idxWord := by
          have hmap : ∀ {h z'}, @FactTree idxA I instSemigroupI φ_I h z' → FactTree φ_T h z' := by
            intro h z' ht
            induction ht with
            | leaf h a => exact FactTree.leaf h a
            | bin _ _ ih1 ih2 => exact FactTree.bin ih1 ih2
            | idem he hne' heval _ ihw =>
              exact FactTree.idem (he.map incl) hne'
                (fun u hu ↦ congrArg Subtype.val (heval u hu)) ihw
          exact hmap hidx_tree
        have hcompat : ∀ i : idxA, φ_T (FreeSemigroup.of i) = φ (f i) := fun _ ↦ rfl
        have hf_tree : ∀ i : idxA, FactTree φ (3 * (n + 1) ^ 2 + 1) (f i) := fun i ↦
          (hus (f i) (List.getElem_mem i.down.isLt)).2
        have hsubst := htree_T.subst f hcompat hf_tree
        have hlift_eq : FreeSemigroup.lift f idxWord = prodWords us hne := by
          have hgen : ∀ l : List (Fin us.length), (hl : l ≠ []) →
              FreeSemigroup.lift f
                (prodWords (l.map fun i ↦ FreeSemigroup.of (ULift.up i)) (by simp [hl])) =
              prodWords (l.map fun i ↦ us[i.val]'i.isLt) (by simp [hl]) := by
            intro l
            induction l with
            | nil => intro hl; exact absurd rfl hl
            | cons i l ihl =>
              intro _
              cases l with
              | nil =>
                simp [prodWords_singleton, f]
              | cons j l' =>
                have hL : prodWords
                    ((i :: j :: l').map fun x ↦ FreeSemigroup.of (ULift.up x)) (by simp) =
                    FreeSemigroup.of (ULift.up i) *
                      prodWords ((j :: l').map fun x ↦ FreeSemigroup.of (ULift.up x)) (by simp) :=
                  prodWords_cons (FreeSemigroup.of (ULift.up i)) (by simp)
                have hR : prodWords ((i :: j :: l').map fun x ↦ us[x.val]'x.isLt) (by simp) =
                    us[i.val]'i.isLt *
                      prodWords ((j :: l').map fun x ↦ us[x.val]'x.isLt) (by simp) :=
                  prodWords_cons (us[i.val]'i.isLt) (by simp)
                rw [hL, map_mul, hR, FreeSemigroup.lift_of, ihl (List.cons_ne_nil j l')]
          have hfin : (List.finRange us.length).map (fun i ↦ us[i.val]'i.isLt) = us := by
            apply List.ext_getElem <;> simp
          have h1 := hgen (List.finRange us.length) (by
            intro hnil
            have hlen := congrArg List.length hnil
            simp only [List.length_finRange, List.length_nil] at hlen
            exact hne (List.eq_nil_of_length_eq_zero hlen))
          simpa [idxWord, idxList, hfin] using h1
        rw [hlift_eq] at hsubst
        have hH_le : factForestHeight (Fintype.card I) ≤ factForestHeight n :=
          factForestHeight_mono (by omega)
        cases rem with
        | none =>
          rw [hmatch]
          exact hsubst.mono (by simp only [factForestHeight]; omega)
        | some r =>
          rw [hmatch]
          have hr_tree := (hrem r rfl).mono
            (by omega : 3 * (n + 1) ^ 2 ≤ 3 * (n + 1) ^ 2 + 1 + factForestHeight (Fintype.card I))
          exact (FactTree.bin hsubst hr_tree).mono (by simp only [factForestHeight]; omega)

end FactorizationForest

end Papers.arxiv_2203_06535
