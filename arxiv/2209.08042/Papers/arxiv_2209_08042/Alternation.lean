module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chugh, Supartha Podder, Swagato
   Sanyal, "Decision Tree Complexity versus Block Sensitivity and Degree", arXiv:2209.08042,
   https://arxiv.org/abs/2209.08042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.BooleanAnalysis.MaximalSupport
import Mathlib.Tactic.Linarith
public import Papers.arxiv_2209_08042.Basic
import Papers.arxiv_2209_08042.MaximinCertificate

/-!
# Alternation number, zebra functions, and bounded-alternation complexity bounds

This module formalizes:
* Section 2 (monotone paths, alternation number, Observations `obs:path` and `obs:alt_restr`),
* Section 4 and Appendix B (zebra functions, stripes, Propositions `prop:groundwork-for-stripes`
  and `prop:zebra-useful-facts`, Lemma `lemma:C-of-f_i`, and Theorem `thm:zebra-d-bs-deg`), and
* Section 5 (Algorithms `algo: iteration generation` and `algo: iteration generation_poly`, and
  Theorem `theorem:k-alternation-d-bs`)

of `arXiv:2209.08042`.

## Main definitions

* `MonotonePath`: monotone increasing paths in the Boolean hypercube `{0,1}^n`.
* `MonotonePath.altCount`, `alternationNumber`: alternation number of a path and of a Boolean
  function `alt(f)`.
* `IsZebra`, `altPoint`, `stripe`, `IsMinimalStripePoint`, `IsMaximalStripePoint`,
  `stripeThreshold`: zebra functions and their stripe decomposition.

## Main results

* `obs_path`, `obs_alt_restr`: existence of monotone paths and monotonicity of `alt(f)` under
  subcube restrictions.
* `prop_groundwork_for_stripes`, `prop_zebra_useful_facts`: well-definedness and structural
  properties of zebra stripes.
* `lemma_C_of_f_i`: `C(f_i) ≤ s(f) ≤ 2 * deg(f)^2` for stripe threshold functions `f_i`.
* `thm_zebra_d_bs`, `thm_zebra_c_deg`: `D(f) ≤ 2 * bs(f)^2` and `C(f) ≤ 4 * deg(f)^2` for every
  zebra function `f`.
* `thm_k_alternation_d_bs`, `thm_k_alternation_d_deg`: `D(f) ≤ 2 * alt(f) * bs(f)^2` and
  `D(f) ≤ alt(f) * deg(f)^2` for every Boolean function `f`.
-/

public section

namespace Papers.arxiv_2209_08042

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset

/-! ### Monotone paths and alternation number (Section 2) -/

/-- A monotone increasing path in the Boolean hypercube `{0,1}^n` from `p` to `q`: each step
flips a single `false` bit to `true`. -/
inductive MonotonePath {n : ℕ} : BitString n → BitString n → Type where
  /-- Empty path from `x` to itself. -/
  | nil (x : BitString n) : MonotonePath x x
  /-- Single `0 → 1` step at coordinate `i` followed by a monotone path from the updated string. -/
  | step {x y : BitString n} (i : Fin n) (hi : x i = false)
      (rest : MonotonePath (Function.update x i true) y) : MonotonePath x y

namespace MonotonePath

variable {n : ℕ}

/-- The alternation number `alt_f(P)` of a monotone path `P` with respect to `f`: the number of
edges along `P` where `f` changes value. -/
def altCount (f : BooleanFunction n) : {p q : BitString n} → MonotonePath p q → ℕ
  | _, _, .nil _ => 0
  | x, _, .step i _ rest =>
      (if f x ≠ f (Function.update x i true) then 1 else 0) + rest.altCount f

/-- Concatenation of two composable monotone paths. -/
def append : {p q r : BitString n} → MonotonePath p q → MonotonePath q r → MonotonePath p r
  | _, _, _, .nil _, Q => Q
  | _, _, _, .step i hi rest, Q => .step i hi (rest.append Q)

/-- Alternation count is additive under path concatenation. -/
@[simp]
theorem altCount_append (f : BooleanFunction n) {p q r : BitString n}
    (P : MonotonePath p q) (Q : MonotonePath q r) :
    (P.append Q).altCount f = P.altCount f + Q.altCount f := by
  induction P with
  | nil _ => simp [append, altCount]
  | step i hi rest ih =>
    simp only [append, altCount, ih]
    omega

/-- Endpoints of a monotone path satisfy `p ≤ q`. -/
theorem le {p q : BitString n} (P : MonotonePath p q) : p ≤ q := by
  induction P with
  | nil _ => exact le_rfl
  | step i _ rest ih =>
    intro j
    by_cases hj : j = i
    · subst hj
      exact le_trans (by simp) (ih j)
    · simpa [hj] using ih j

/-- The alternation count of a path is at most the Hamming weight difference of its endpoints. -/
theorem altCount_le_weight_sub (f : BooleanFunction n) {p q : BitString n}
    (P : MonotonePath p q) : P.altCount f ≤ weight q - weight p := by
  induction P with
  | nil _ => simp [altCount]
  | @step x y i hi rest ih =>
    have hstep : weight (Function.update x i true) = weight x + 1 := weight_update_true hi
    have hle : weight (Function.update x i true) ≤ weight y := monotone_weight rest.le
    simp only [altCount]
    split_ifs <;> omega

/-- If `f` takes different values at the endpoints of `P`, then `P` has at least one
alternation. -/
theorem one_le_altCount_of_ne {f : BooleanFunction n} {p q : BitString n}
    (P : MonotonePath p q) (hne : f p ≠ f q) : 1 ≤ P.altCount f := by
  induction P with
  | nil _ => exact absurd rfl hne
  | @step x y i hi rest ih =>
    simp only [altCount]
    by_cases h1 : f x ≠ f (Function.update x i true)
    · simp [h1]
    · push Not at h1
      have h2 := ih (h1 ▸ hne)
      omega

/-- Discrete intermediate value property along a monotone path: every value `k ≤ alt_f(P)` is
realized as the alternation count of some prefix of `P`. -/
theorem exists_prefix_altCount_eq {f : BooleanFunction n} {p q : BitString n}
    (P : MonotonePath p q) {k : ℕ} (hk : k ≤ P.altCount f) :
    ∃ x : BitString n, p ≤ x ∧ x ≤ q ∧ ∃ Q : MonotonePath p x, Q.altCount f = k := by
  induction P generalizing k with
  | nil x =>
    simp only [altCount, Nat.le_zero] at hk
    subst hk
    exact ⟨x, le_rfl, le_rfl, .nil x, rfl⟩
  | @step x y i hi rest ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨x, le_rfl, (MonotonePath.step i hi rest).le, .nil x, rfl⟩
    · simp only [altCount] at hk
      have hstep_le : x ≤ Function.update x i true := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      split_ifs at hk with hchg
      · obtain ⟨z, hxz, hzy, Q, hQ⟩ := ih (k := k - 1) (by omega)
        refine ⟨z, hstep_le.trans hxz, hzy, .step i hi Q, ?_⟩
        simp only [altCount, hQ]
        split_ifs
        omega
      · simp only [Nat.zero_add] at hk
        obtain ⟨z, hxz, hzy, Q, hQ⟩ := ih (k := k) hk
        refine ⟨z, hstep_le.trans hxz, hzy, .step i hi Q, ?_⟩
        simp only [altCount, hQ]
        split_ifs
        omega

/-- Projecting a monotone path through a subcube restriction `ρ.fill`: steps on coordinates fixed
by `ρ` collapse while steps on free coordinates remain `0 → 1` steps. -/
def mapFill (ρ : BitString.PartialAssignment (Fin n)) :
    {p q : BitString n} → MonotonePath p q → MonotonePath (ρ.fill p) (ρ.fill q)
  | _, _, .nil x => .nil (ρ.fill x)
  | x, _, .step i hi rest =>
    match hρ : ρ i with
    | none =>
      have hfill_i : ρ.fill x i = false := by rw [PartialAssignment.fill_of_eq_none hρ, hi]
      have hfill_upd : ρ.fill (Function.update x i true) =
          Function.update (ρ.fill x) i true :=
        PartialAssignment.fill_update_of_eq_none hρ x true
      .step i hfill_i (hfill_upd ▸ rest.mapFill ρ)
    | some b =>
      have hfill_upd : ρ.fill (Function.update x i true) = ρ.fill x :=
        PartialAssignment.fill_update_of_ne_none (by simp [hρ]) x true
      hfill_upd ▸ rest.mapFill ρ

/-- Projecting a monotone path through `ρ.fill` preserves the alternation count with respect to
`f ∘ ρ.fill`. -/
@[simp]
theorem altCount_mapFill (f : BooleanFunction n) (ρ : BitString.PartialAssignment (Fin n))
    {p q : BitString n} (P : MonotonePath p q) :
    (P.mapFill ρ).altCount f = P.altCount (f ∘ ρ.fill) := by
  induction P with
  | nil _ => rfl
  | @step x y i hi rest ih =>
    simp only [mapFill, altCount, Function.comp_apply]
    split
    · next hρ =>
      have hfill_upd : ρ.fill (Function.update x i true) =
          Function.update (ρ.fill x) i true :=
        PartialAssignment.fill_update_of_eq_none hρ x true
      have hcast : ∀ {a b : BitString n} (h : a = b) (Q : MonotonePath a (ρ.fill y)),
          (h ▸ Q).altCount f = Q.altCount f := by
        rintro a _ rfl Q; rfl
      simp only [altCount, hcast hfill_upd, ih, hfill_upd]
    · next b hρ =>
      have hfill_upd : ρ.fill (Function.update x i true) = ρ.fill x :=
        PartialAssignment.fill_update_of_ne_none (by simp [hρ]) x true
      have hcast : ∀ {a b : BitString n} (h : a = b) (Q : MonotonePath a (ρ.fill y)),
          (h ▸ Q).altCount f = Q.altCount f := by
        rintro a _ rfl Q; rfl
      rw [hcast hfill_upd, ih]
      simp [hfill_upd]

end MonotonePath

/-- **Observation `obs:path`**: whenever `x ≤ y` in `{0,1}^n`, there exists a monotone
increasing path from `x` to `y`. -/
theorem obs_path {n : ℕ} {x y : BitString n} (hxy : x ≤ y) : Nonempty (MonotonePath x y) := by
  suffices ∀ d (x y : BitString n), x ≤ y → weight y - weight x = d →
      Nonempty (MonotonePath x y) from this (weight y - weight x) x y hxy rfl
  intro d
  induction d with
  | zero =>
    intro x y hxy hd
    have hsub : (univ.filter fun i : Fin n ↦ x i = true) ⊆
        univ.filter fun i : Fin n ↦ y i = true := fun i hi ↦ by
      have hxi : x i = true := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ i, le_antisymm (Bool.le_true _) (hxi ▸ hxy i)⟩
    have hcard : #(univ.filter fun i : Fin n ↦ x i = true) =
        #(univ.filter fun i : Fin n ↦ y i = true) := by
      have hle : weight x ≤ weight y := monotone_weight hxy
      change weight x = weight y
      omega
    have heq_set := eq_of_subset_of_card_le hsub hcard.ge
    have heq : x = y := funext fun i ↦ Bool.eq_iff_iff.2 <| by
      have := Finset.ext_iff.1 heq_set i
      simpa using this
    subst heq
    exact ⟨.nil x⟩
  | succ d ih =>
    intro x y hxy hd
    have hlt : weight x < weight y := by
      have := monotone_weight hxy
      omega
    have hex : ∃ i : Fin n, x i = false ∧ y i = true := by
      by_contra hall
      push Not at hall
      have hsub : (univ.filter fun i : Fin n ↦ y i = true) ⊆
          univ.filter fun i : Fin n ↦ x i = true := fun i hi ↦ by
        have hyi : y i = true := (mem_filter.1 hi).2
        refine mem_filter.2 ⟨mem_univ i, ?_⟩
        cases hxi : x i
        · exact absurd hyi (hall i hxi)
        · rfl
      have := card_le_card hsub
      change weight y ≤ weight x at this
      omega
    obtain ⟨i, hxi, hyi⟩ := hex
    have hle' : Function.update x i true ≤ y := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [hyi]
      · simpa [hj] using hxy j
    have hw' : weight (Function.update x i true) = weight x + 1 := weight_update_true hxi
    obtain ⟨rest⟩ := ih (Function.update x i true) y hle' (by omega)
    exact ⟨.step i hxi rest⟩

/-- Maximum alternation number of a monotone path from `x` to `1^n` with respect to `f`. -/
noncomputable def upperAlt {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℕ :=
  sSup {k : ℕ | ∃ P : MonotonePath x (fun _ ↦ true), P.altCount f = k}

/-- The alternation number `alt(f)` of a Boolean function `f`: the maximum alternation number of
any monotone path from `0^n` to `1^n`. -/
noncomputable def alternationNumber {n : ℕ} (f : BooleanFunction n) : ℕ :=
  upperAlt f (fun _ ↦ false)

private theorem upperAltSet_bddAbove {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    BddAbove {k : ℕ | ∃ P : MonotonePath x (fun _ ↦ true), P.altCount f = k} :=
  ⟨n, by
    rintro k ⟨P, rfl⟩
    exact (P.altCount_le_weight_sub f).trans (by
      have := weight_le_length (fun _ : Fin n ↦ true)
      omega)⟩

private theorem upperAltSet_nonempty {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    {k : ℕ | ∃ P : MonotonePath x (fun _ ↦ true), P.altCount f = k}.Nonempty := by
  obtain ⟨P⟩ := obs_path (x := x) (y := fun _ ↦ true) (fun _ ↦ Bool.le_true _)
  exact ⟨P.altCount f, P, rfl⟩

/-- Every monotone path from `x` to `1^n` has alternation count at most `upperAlt f x`. -/
theorem altCount_le_upperAlt {n : ℕ} (f : BooleanFunction n) {x : BitString n}
    (P : MonotonePath x (fun _ ↦ true)) : P.altCount f ≤ upperAlt f x :=
  le_csSup (upperAltSet_bddAbove f x) ⟨P, rfl⟩

/-- Some monotone path from `x` to `1^n` attains `upperAlt f x`. -/
theorem exists_monotonePath_altCount_eq_upperAlt {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    ∃ P : MonotonePath x (fun _ ↦ true), P.altCount f = upperAlt f x :=
  Nat.sSup_mem (upperAltSet_nonempty f x) (upperAltSet_bddAbove f x)

/-- Every monotone path from `0^n` to `1^n` has alternation count at most `alt(f)`. -/
theorem altCount_le_alternationNumber {n : ℕ} (f : BooleanFunction n)
    (P : MonotonePath (fun _ ↦ false) (fun _ ↦ true)) :
    P.altCount f ≤ alternationNumber f :=
  altCount_le_upperAlt f P

/-- Some monotone path from `0^n` to `1^n` attains `alt(f)`. -/
theorem exists_monotonePath_altCount_eq_alternationNumber {n : ℕ} (f : BooleanFunction n) :
    ∃ P : MonotonePath (fun _ ↦ false) (fun _ ↦ true), P.altCount f = alternationNumber f :=
  exists_monotonePath_altCount_eq_upperAlt f (fun _ ↦ false)

/-- **Observation `obs:alt_restr`**: restricting `f` to any subcube does not increase its
alternation number (`alt(f|_C) ≤ alt(f)`). -/
theorem obs_alt_restr {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    alternationNumber (f ∘ ρ.fill) ≤ alternationNumber f := by
  obtain ⟨P, hP⟩ := exists_monotonePath_altCount_eq_alternationNumber (f ∘ ρ.fill)
  obtain ⟨Q₀⟩ := obs_path (x := fun _ : Fin n ↦ false) (y := ρ.fill (fun _ ↦ false))
    (fun _ ↦ Bool.false_le _)
  obtain ⟨Q₁⟩ := obs_path (x := ρ.fill (fun _ ↦ true)) (y := fun _ : Fin n ↦ true)
    (fun _ ↦ Bool.le_true _)
  have hle := altCount_le_alternationNumber f ((Q₀.append (P.mapFill ρ)).append Q₁)
  simp only [MonotonePath.altCount_append, MonotonePath.altCount_mapFill] at hle
  omega

/-! ### Zebra functions and stripe decomposition (Section 4 & Appendix B) -/

/-- A Boolean function `f : {0,1}^n → {0,1}` is a *zebra function* if every monotone path from
`0^n` to `1^n` has the same alternation number (Section 4.1). -/
def IsZebra {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∀ P Q : MonotonePath (fun _ ↦ false) (fun _ ↦ true), P.altCount f = Q.altCount f

/-- For a zebra function `f`, every monotone path from `0^n` to `1^n` has alternation count
equal to `alt(f)`. -/
theorem altCount_eq_alternationNumber_of_isZebra {n : ℕ} {f : BooleanFunction n}
    (hf : IsZebra f) (P : MonotonePath (fun _ ↦ false) (fun _ ↦ true)) :
    P.altCount f = alternationNumber f := by
  obtain ⟨Q, hQ⟩ := exists_monotonePath_altCount_eq_alternationNumber f
  exact (hf P Q).trans hQ

/-- **Proposition `prop:groundwork-for-stripes`**: for a zebra function `f` and `x ≤ y`, any two
monotone paths from `x` to `y` have the same alternation number. -/
theorem prop_groundwork_for_stripes {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    {x y : BitString n} (P₁ P₂ : MonotonePath x y) :
    P₁.altCount f = P₂.altCount f := by
  obtain ⟨Q₁⟩ := obs_path (x := fun _ : Fin n ↦ false) (y := x) (fun _ ↦ Bool.false_le _)
  obtain ⟨Q₂⟩ := obs_path (x := y) (y := fun _ : Fin n ↦ true) (fun _ ↦ Bool.le_true _)
  have h := hf ((Q₁.append P₁).append Q₂) ((Q₁.append P₂).append Q₂)
  simp only [MonotonePath.altCount_append] at h
  omega

/-- Alternation number `alt_f(x)` of a point `x ∈ {0,1}^n` with respect to `f` (`alt-of-points`),
well-defined independently of the chosen path from `0^n` to `x` for every zebra function. -/
noncomputable def altPoint {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℕ :=
  (obs_path (x := fun _ : Fin n ↦ false) (y := x) (fun _ ↦ Bool.false_le _)).some.altCount f

/-- For a zebra function `f`, any monotone path from `0^n` to `x` has alternation count
`alt_f(x)`. -/
theorem altCount_eq_altPoint {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    {x : BitString n} (P : MonotonePath (fun _ ↦ false) x) :
    P.altCount f = altPoint f x :=
  prop_groundwork_for_stripes hf P _

/-- `alt_f(0^n) = 0`. -/
theorem altPoint_zero {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f) :
    altPoint f (fun _ ↦ false) = 0 :=
  (altCount_eq_altPoint hf (.nil _)).symm

/-- `alt_f(1^n) = alt(f)` for a zebra function. -/
theorem altPoint_one {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f) :
    altPoint f (fun _ ↦ true) = alternationNumber f := by
  obtain ⟨P⟩ := obs_path (x := fun _ : Fin n ↦ false) (y := fun _ ↦ true) (fun _ ↦ Bool.false_le _)
  rw [← altCount_eq_altPoint hf P, altCount_eq_alternationNumber_of_isZebra hf P]

/-- For a zebra function `f` and a monotone path `P` from `x` to `y`,
`alt_f(y) = alt_f(x) + alt_f(P)`. -/
theorem altPoint_add_altCount {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    {x y : BitString n} (P : MonotonePath x y) :
    altPoint f x + P.altCount f = altPoint f y := by
  obtain ⟨Q⟩ := obs_path (x := fun _ : Fin n ↦ false) (y := x) (fun _ ↦ Bool.false_le _)
  rw [← altCount_eq_altPoint hf Q, ← altCount_eq_altPoint hf (Q.append P),
    MonotonePath.altCount_append]

/-- `alt_f` is monotone on `{0,1}^n` for every zebra function `f`. -/
theorem altPoint_mono {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    {x y : BitString n} (hxy : x ≤ y) : altPoint f x ≤ altPoint f y := by
  obtain ⟨P⟩ := obs_path hxy
  have := altPoint_add_altCount hf P
  omega

/-- `alt_f(x) ≤ alt(f)` for every point `x`. -/
theorem altPoint_le_alternationNumber {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    (x : BitString n) : altPoint f x ≤ alternationNumber f :=
  (altPoint_mono hf (fun _ ↦ Bool.le_true _)).trans_eq (altPoint_one hf)

/-- The parity of `alt_f(x)` determines `f(x)` relative to `f(0^n)` for every zebra function. -/
theorem eval_eq_xor_altPoint_mod_two {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    (x : BitString n) :
    f x = (f (fun _ ↦ false) ^^ decide (altPoint f x % 2 = 1)) := by
  have hpath : ∀ {p q : BitString n} (P : MonotonePath p q),
      f q = (f p ^^ decide (P.altCount f % 2 = 1)) := by
    intro p q P
    induction P with
    | nil _ => simp [MonotonePath.altCount]
    | @step a b i hi rest ih =>
      rw [ih, MonotonePath.altCount]
      split_ifs with hchg
      · have hnot : f (Function.update a i true) = !f a := by
          cases h1 : f a <;> cases h2 : f (Function.update a i true) <;> simp_all
        rw [hnot]
        cases f a <;> cases hmod : rest.altCount f % 2 with
        | zero => simp [Nat.add_mod, hmod]
        | succ m =>
          have hm : m = 0 := by omega
          subst hm
          simp [Nat.add_mod, hmod]
      · push Not at hchg
        rw [← hchg, Nat.zero_add]
  obtain ⟨P⟩ := obs_path (x := fun _ : Fin n ↦ false) (y := x) (fun _ ↦ Bool.false_le _)
  rw [← altCount_eq_altPoint hf P]
  exact hpath P

/-- The `i`-th stripe `STRIPE_f(i) = {x | alt_f(x) = i}` of a zebra function `f`. -/
def stripe {n : ℕ} (f : BooleanFunction n) (i : ℕ) : Set (BitString n) :=
  {x | altPoint f x = i}

/-- `x` is a minimal point of `STRIPE_f(i)` if `x ∈ STRIPE_f(i)` and no `y < x` lies in
`STRIPE_f(i)`. -/
def IsMinimalStripePoint {n : ℕ} (f : BooleanFunction n) (i : ℕ) (x : BitString n) : Prop :=
  x ∈ stripe f i ∧ ∀ y : BitString n, y < x → y ∉ stripe f i

/-- `x` is a maximal point of `STRIPE_f(i)` if `x ∈ STRIPE_f(i)` and no `y > x` lies in
`STRIPE_f(i)`. -/
def IsMaximalStripePoint {n : ℕ} (f : BooleanFunction n) (i : ℕ) (x : BitString n) : Prop :=
  x ∈ stripe f i ∧ ∀ y : BitString n, x < y → y ∉ stripe f i

/-- **Proposition `prop:zebra-useful-facts` (1)**: the stripes `STRIPE_f(0), …, STRIPE_f(alt(f))`
form a pairwise disjoint partition of `{0,1}^n`. -/
theorem prop_zebra_useful_facts_part1 {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f) :
    (∀ i j, i < j → Disjoint (stripe f i) (stripe f j)) ∧
    (⋃ i ≤ alternationNumber f, stripe f i) = Set.univ := by
  refine ⟨fun i j hij ↦ Set.disjoint_left.2 fun x hxi hxj ↦ ?_, ?_⟩
  · change altPoint f x = i at hxi
    change altPoint f x = j at hxj
    omega
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨altPoint f x, altPoint_le_alternationNumber hf x, rfl⟩

/-- **Proposition `prop:zebra-useful-facts` (2)**: each stripe is monochromatic and adjacent
stripes take opposite values. -/
theorem prop_zebra_useful_facts_part2 {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f) :
    (∀ i, ∀ x ∈ stripe f i, ∀ y ∈ stripe f i, f x = f y) ∧
    (∀ i, ∀ x ∈ stripe f i, ∀ y ∈ stripe f (i + 1), f x ≠ f y) := by
  refine ⟨fun i x hx y hy ↦ ?_, fun i x hx y hy ↦ ?_⟩
  · rw [eval_eq_xor_altPoint_mod_two hf x, eval_eq_xor_altPoint_mod_two hf y]
    change altPoint f x = i at hx
    change altPoint f y = i at hy
    rw [hx, hy]
  · rw [eval_eq_xor_altPoint_mod_two hf x, eval_eq_xor_altPoint_mod_two hf y]
    change altPoint f x = i at hx
    change altPoint f y = i + 1 at hy
    rw [hx, hy]
    cases f (fun _ ↦ false) <;> rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
      simp [Nat.add_mod, h]

/-- **Proposition `prop:zebra-useful-facts` (3)**: every point `x ∈ STRIPE_f(i)` lies above a
minimal point of `STRIPE_f(i)` and below a maximal point of `STRIPE_f(i)`. -/
theorem prop_zebra_useful_facts_part3 {n : ℕ} {f : BooleanFunction n} {i : ℕ} {x : BitString n}
    (hx : x ∈ stripe f i) :
    (∃ y : BitString n, y ≤ x ∧ IsMinimalStripePoint f i y) ∧
    (∃ y : BitString n, x ≤ y ∧ IsMaximalStripePoint f i y) := by
  classical
  constructor
  · obtain ⟨y, hy_mem, hy_min⟩ :=
      exists_min_image (univ.filter fun z : BitString n ↦ z ≤ x ∧ z ∈ stripe f i) weight
        ⟨x, mem_filter.2 ⟨mem_univ x, le_rfl, hx⟩⟩
    obtain ⟨hyx, hys⟩ := (mem_filter.1 hy_mem).2
    refine ⟨y, hyx, hys, fun z hzy hzs ↦ ?_⟩
    have hw_lt : weight z < weight y := by
      have hle : weight z ≤ weight y := monotone_weight hzy.le
      have hne : z ≠ y := hzy.ne
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      have hzj : z j = false ∧ y j = true := by
        have hle_j := hzy.le j
        cases hz : z j <;> cases hy : y j <;> simp_all [Bool.le_iff_imp]
      have hssub : (univ.filter fun k : Fin n ↦ z k = true) ⊂
          univ.filter fun k : Fin n ↦ y k = true := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
        · have hzk : z k = true := (mem_filter.1 hk).2
          exact mem_filter.2 ⟨mem_univ k, le_antisymm (Bool.le_true _) (hzk ▸ hzy.le k)⟩
        · have : j ∈ univ.filter fun k : Fin n ↦ z k = true :=
            heq.symm ▸ mem_filter.2 ⟨mem_univ j, hzj.2⟩
          exact Bool.false_ne_true (hzj.1.symm.trans (mem_filter.1 this).2)
      exact card_lt_card hssub
    have := hy_min z (mem_filter.2 ⟨mem_univ z, hzy.le.trans hyx, hzs⟩)
    omega
  · obtain ⟨y, hy_mem, hy_max⟩ :=
      exists_max_image (univ.filter fun z : BitString n ↦ x ≤ z ∧ z ∈ stripe f i) weight
        ⟨x, mem_filter.2 ⟨mem_univ x, le_rfl, hx⟩⟩
    obtain ⟨hxy, hys⟩ := (mem_filter.1 hy_mem).2
    refine ⟨y, hxy, hys, fun z hyz hzs ↦ ?_⟩
    have hw_lt : weight y < weight z := by
      have hne : y ≠ z := hyz.ne
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      have hyj : y j = false ∧ z j = true := by
        have hle_j := hyz.le j
        cases hy : y j <;> cases hz : z j <;> simp_all [Bool.le_iff_imp]
      have hssub : (univ.filter fun k : Fin n ↦ y k = true) ⊂
          univ.filter fun k : Fin n ↦ z k = true := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
        · have hyk : y k = true := (mem_filter.1 hk).2
          exact mem_filter.2 ⟨mem_univ k, le_antisymm (Bool.le_true _) (hyk ▸ hyz.le k)⟩
        · have : j ∈ univ.filter fun k : Fin n ↦ y k = true :=
            heq.symm ▸ mem_filter.2 ⟨mem_univ j, hyj.2⟩
          exact Bool.false_ne_true (hyj.1.symm.trans (mem_filter.1 this).2)
      exact card_lt_card hssub
    have := hy_max z (mem_filter.2 ⟨mem_univ z, hxy.trans hyz.le, hzs⟩)
    omega

/-- **Proposition `prop:zebra-useful-facts` (4) (minimal point)**: flipping any `1`-bit of a
minimal point `x ∈ STRIPE_f(i)` lands in `STRIPE_f(i - 1)` and flips `f`. -/
theorem prop_zebra_useful_facts_part4_min {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    {i : ℕ} {x : BitString n} (hmin : IsMinimalStripePoint f i x) {j : Fin n} (hj : x j = true) :
    Function.update x j false ∈ stripe f (i - 1) ∧ IsSensitiveCoord f x j := by
  let y := Function.update x j false
  have hyx : y < x := by
    refine lt_iff_le_and_ne.2 ⟨fun k ↦ ?_, fun heq ↦ ?_⟩
    · by_cases hk : k = j
      · subst hk; simp [y]
      · simp [y, hk]
    · have := congrFun heq j
      simp [y, hj] at this
  have hynot : y ∉ stripe f i := hmin.2 y hyx
  have hstep_eq : Function.update y j true = x := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [y, hj]
    · simp [y, hk]
  have hyj : y j = false := by simp [y]
  let P : MonotonePath y x := hstep_eq ▸ MonotonePath.step j hyj (.nil (Function.update y j true))
  have hPalt : P.altCount f = if f y ≠ f x then 1 else 0 := by
    have hcast : ∀ {a : BitString n} (h : Function.update y j true = a),
        (h ▸ MonotonePath.step j hyj (.nil (Function.update y j true))).altCount f =
          if f y ≠ f a then 1 else 0 := by
      rintro a rfl
      simp [MonotonePath.altCount]
    exact hcast hstep_eq
  have hadd := altPoint_add_altCount hf P
  have hxi : altPoint f x = i := hmin.1
  rw [hPalt, hxi] at hadd
  have hne : f y ≠ f x := by
    intro heq
    simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hadd
    exact hynot hadd
  split_ifs at hadd
  refine ⟨?_, ?_⟩
  · change altPoint f y = i - 1
    omega
  · change f (Function.update x j (!x j)) ≠ f x
    rw [hj, Bool.not_true]
    exact hne

/-- **Proposition `prop:zebra-useful-facts` (4) (maximal point)**: flipping any `0`-bit of a
maximal point `x ∈ STRIPE_f(i)` lands in `STRIPE_f(i + 1)` and flips `f`. -/
theorem prop_zebra_useful_facts_part4_max {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    {i : ℕ} {x : BitString n} (hmax : IsMaximalStripePoint f i x) {j : Fin n} (hj : x j = false) :
    Function.update x j true ∈ stripe f (i + 1) ∧ IsSensitiveCoord f x j := by
  let y := Function.update x j true
  have hxy : x < y := by
    refine lt_iff_le_and_ne.2 ⟨fun k ↦ ?_, fun heq ↦ ?_⟩
    · by_cases hk : k = j
      · subst hk; simp [y]
      · simp [y, hk]
    · have := congrFun heq j
      simp [y, hj] at this
  have hynot : y ∉ stripe f i := hmax.2 y hxy
  let P : MonotonePath x y := MonotonePath.step j hj (.nil y)
  have hadd := altPoint_add_altCount hf P
  have hxi : altPoint f x = i := hmax.1
  simp only [P, MonotonePath.altCount, hxi] at hadd
  change i + ((if f x ≠ f y then 1 else 0) + 0) = altPoint f y at hadd
  have hne : f x ≠ f y := by
    intro heq
    simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hadd
    exact hynot hadd.symm
  split_ifs at hadd
  refine ⟨by change altPoint f y = i + 1; omega, ?_⟩
  change f (Function.update x j (!x j)) ≠ f x
  rw [hj, Bool.not_false]
  exact hne.symm

/-- **Proposition `prop:zebra-useful-facts` (5)**: the class of zebra functions is closed under
arbitrary subcube restrictions (in particular, single-variable restrictions `f|_{x_j = b}`). -/
theorem prop_zebra_useful_facts_part5 {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    (ρ : BitString.PartialAssignment (Fin n)) : IsZebra (f ∘ ρ.fill) := by
  intro P Q
  rw [← MonotonePath.altCount_mapFill f ρ P, ← MonotonePath.altCount_mapFill f ρ Q]
  exact prop_groundwork_for_stripes hf (P.mapFill ρ) (Q.mapFill ρ)

/-! ### Lemma `lemma:C-of-f_i` and Theorem `thm:zebra-d-bs-deg` -/

/-- The monotone stripe-threshold function `f_i(x) = 1 ↔ x ∈ ⋃_{j ≥ i} STRIPE_f(j)`
(`lemma:C-of-f_i`). -/
noncomputable def stripeThreshold {n : ℕ} (f : BooleanFunction n) (i : ℕ) : BooleanFunction n :=
  fun x ↦ decide (i ≤ altPoint f x)

/-- **Lemma `lemma:C-of-f_i` (sharpened)**: for a zebra function `f` and `i ≤ alt(f)`,
`C(f_i) ≤ s(f)`. -/
theorem certificateComplexity_stripeThreshold_le_sensitivity {n : ℕ} {f : BooleanFunction n}
    (hf : IsZebra f) {i : ℕ} (hi : i ≤ alternationNumber f) :
    certificateComplexity (stripeThreshold f i) ≤ sensitivity f := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · refine Finset.sup_le fun x _ ↦ ?_
    refine (certificateComplexityAt_le (S := ∅) fun y _ ↦ ?_).trans (Nat.zero_le _)
    simp [stripeThreshold]
  · refine Finset.sup_le fun x _ ↦ ?_
    by_cases hix : i ≤ altPoint f x
    · -- `f_i(x) = true`: find a point `x' ≤ x` in `STRIPE_f(i)` and a minimal point `y ≤ x'`.
      obtain ⟨P⟩ := obs_path (x := fun _ : Fin n ↦ false) (y := x) (fun _ ↦ Bool.false_le _)
      have hPalt : P.altCount f = altPoint f x := altCount_eq_altPoint hf P
      obtain ⟨x', _, hx'x, Q, hQ⟩ := P.exists_prefix_altCount_eq (k := i) (hPalt ▸ hix)
      have hx's : x' ∈ stripe f i := (altCount_eq_altPoint hf Q).symm.trans hQ
      obtain ⟨y, hyx', hymin⟩ := (prop_zebra_useful_facts_part3 hx's).1
      have hyx : y ≤ x := hyx'.trans hx'x
      let S : Finset (Fin n) := univ.filter fun j ↦ y j = true
      have hcert : IsCertificate (stripeThreshold f i) x S := fun z hz ↦ by
        have hyz : y ≤ z := fun j ↦ by
          cases hyj : y j
          · exact Bool.false_le _
          · have hxj : x j = true := le_antisymm (Bool.le_true _) (hyj ▸ hyx j)
            have hzj : z j = x j := hz j (mem_filter.2 ⟨mem_univ j, hyj⟩)
            rw [hzj, hxj]
        have hiz : i ≤ altPoint f z := hymin.1 ▸ altPoint_mono hf hyz
        simp [stripeThreshold, hix, hiz]
      have hsens : ∀ j ∈ S, IsSensitiveCoord f y j := fun j hj ↦
        (prop_zebra_useful_facts_part4_min hf hymin (mem_filter.1 hj).2).2
      exact (certificateComplexityAt_le hcert).trans
        (card_le_sensitivity_of_forall_isSensitiveCoord hsens)
    · -- `f_i(x) = false`: `alt_f(x) ≤ i - 1`; find `x' ≥ x` in `STRIPE_f(i - 1)` and maximal `y`.
      push Not at hix
      obtain ⟨P⟩ := obs_path (x := x) (y := fun _ : Fin n ↦ true) (fun _ ↦ Bool.le_true _)
      have hadd := altPoint_add_altCount hf P
      rw [altPoint_one hf] at hadd
      obtain ⟨x', hxx', _, Q, hQ⟩ :=
        P.exists_prefix_altCount_eq (f := f) (k := (i - 1) - altPoint f x) (by omega)
      have hx's : x' ∈ stripe f (i - 1) := by
        have h := altPoint_add_altCount hf Q
        rw [hQ] at h
        change altPoint f x' = i - 1
        omega
      obtain ⟨y, hx'y, hymax⟩ := (prop_zebra_useful_facts_part3 hx's).2
      have hxy : x ≤ y := hxx'.trans hx'y
      let S : Finset (Fin n) := univ.filter fun j ↦ y j = false
      have hcert : IsCertificate (stripeThreshold f i) x S := fun z hz ↦ by
        have hzy : z ≤ y := fun j ↦ by
          cases hyj : y j
          · have hxj : x j = false := le_antisymm (hyj ▸ hxy j) (Bool.false_le _)
            have hzj : z j = x j := hz j (mem_filter.2 ⟨mem_univ j, hyj⟩)
            rw [hzj, hxj]
          · exact Bool.le_true _
        have hiz : ¬ i ≤ altPoint f z := by
          have h1 : altPoint f z ≤ i - 1 := hymax.1 ▸ altPoint_mono hf hzy
          omega
        have hix' : ¬ i ≤ altPoint f x := by omega
        simp [stripeThreshold, hix', hiz]
      have hsens : ∀ j ∈ S, IsSensitiveCoord f y j := fun j hj ↦
        (prop_zebra_useful_facts_part4_max hf hymax (mem_filter.1 hj).2).2
      exact (certificateComplexityAt_le hcert).trans
        (card_le_sensitivity_of_forall_isSensitiveCoord hsens)

/-- **Lemma `lemma:C-of-f_i`**: for a zebra function `f` and `i ≤ alt(f)`,
`C(f_i) ≤ 2 * deg(f)^2`. -/
theorem lemma_C_of_f_i {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f)
    {i : ℕ} (hi : i ≤ alternationNumber f) :
    certificateComplexity (stripeThreshold f i) ≤ 2 * degree f ^ 2 :=
  (certificateComplexity_stripeThreshold_le_sensitivity hf hi).trans
    ((sensitivity_le_blockSensitivity f).trans (blockSensitivity_le_two_mul_degree_sq f))

/-- For every zebra function `f`, `C_min(f) ≤ s(f)`. -/
theorem minCertificateComplexity_le_sensitivity_of_isZebra {n : ℕ} {f : BooleanFunction n}
    (hf : IsZebra f) : minCertificateComplexity f ≤ sensitivity f := by
  classical
  set k := alternationNumber f
  have h1 : (fun _ : Fin n ↦ true) ∈ stripe f k := altPoint_one hf
  obtain ⟨x, -, hxmin⟩ := (prop_zebra_useful_facts_part3 h1).1
  let S : Finset (Fin n) := univ.filter fun j ↦ x j = true
  have hcert : IsCertificate f x S := fun y hy ↦ by
    have hxy : x ≤ y := fun j ↦ by
      cases hxj : x j
      · exact Bool.false_le _
      · rw [hy j (mem_filter.2 ⟨mem_univ j, hxj⟩), hxj]
    have hys : y ∈ stripe f k :=
      le_antisymm (altPoint_le_alternationNumber hf y) (hxmin.1 ▸ altPoint_mono hf hxy)
    exact (prop_zebra_useful_facts_part2 hf).1 k y hys x hxmin.1
  have hsens : ∀ j ∈ S, IsSensitiveCoord f x j := fun j hj ↦
    (prop_zebra_useful_facts_part4_min hf hxmin (mem_filter.1 hj).2).2
  exact (minCertificateComplexity_le_card hcert).trans
    (card_le_sensitivity_of_forall_isSensitiveCoord hsens)

/-- For every zebra function `f`, `C_min^*(f) ≤ s(f) ≤ bs(f)`. -/
theorem maximinCertificateComplexity_le_blockSensitivity_of_isZebra {n : ℕ}
    {f : BooleanFunction n} (hf : IsZebra f) :
    maximinCertificateComplexity f ≤ blockSensitivity f := by
  refine maximinCertificateComplexity_le_of_forall fun ρ ↦ ?_
  exact (minCertificateComplexity_le_sensitivity_of_isZebra
    (prop_zebra_useful_facts_part5 hf ρ)).trans
    ((sensitivity_comp_fill_le f ρ).trans (sensitivity_le_blockSensitivity f))

/-- **Theorem `thm:zebra-d-bs-deg` (1)**: for every zebra function `f`,
`D(f) ≤ 2 * bs(f)^2`. -/
theorem thm_zebra_d_bs {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f) :
    DecisionTree.complexity f ≤ 2 * blockSensitivity f ^ 2 :=
  (lemma_d_n_cstar_bs f).trans (by
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (maximinCertificateComplexity_le_blockSensitivity_of_isZebra hf)))

/-- **Theorem `thm:zebra-d-bs-deg` (2)**: for every zebra function `f`,
`C(f) ≤ 2 * s(f) ≤ 4 * deg(f)^2`. -/
theorem thm_zebra_c_deg {n : ℕ} {f : BooleanFunction n} (hf : IsZebra f) :
    certificateComplexity f ≤ 4 * degree f ^ 2 := by
  classical
  have hle2s : certificateComplexity f ≤ 2 * sensitivity f := by
    refine Finset.sup_le fun x _ ↦ ?_
    set i := altPoint f x
    have hi : i ≤ alternationNumber f := altPoint_le_alternationNumber hf x
    obtain ⟨S₁, hS₁, hS₁card⟩ := exists_isCertificate_card_eq (stripeThreshold f i) x
    have hS₁le : S₁.card ≤ sensitivity f :=
      hS₁card.trans_le ((certificateComplexityAt_le_certificateComplexity _ x).trans
        (certificateComplexity_stripeThreshold_le_sensitivity hf hi))
    by_cases hik : i = alternationNumber f
    · have hcert : IsCertificate f x S₁ := fun y hy ↦ by
        have h1 := hS₁ y hy
        have hx1 : stripeThreshold f i x = true := by simp [stripeThreshold, i]
        rw [hx1] at h1
        have hy1 : i ≤ altPoint f y := by simpa [stripeThreshold] using h1
        have hys : y ∈ stripe f i :=
          le_antisymm (hik ▸ altPoint_le_alternationNumber hf y) hy1
        exact (prop_zebra_useful_facts_part2 hf).1 i y hys x rfl
      exact (certificateComplexityAt_le hcert).trans (by omega)
    · have hi1 : i + 1 ≤ alternationNumber f := by omega
      obtain ⟨S₀, hS₀, hS₀card⟩ := exists_isCertificate_card_eq (stripeThreshold f (i + 1)) x
      have hS₀le : S₀.card ≤ sensitivity f :=
        hS₀card.trans_le ((certificateComplexityAt_le_certificateComplexity _ x).trans
          (certificateComplexity_stripeThreshold_le_sensitivity hf hi1))
      have hcert : IsCertificate f x (S₁ ∪ S₀) := fun y hy ↦ by
        have h1 := hS₁ y fun j hj ↦ hy j (mem_union_left S₀ hj)
        have h0 := hS₀ y fun j hj ↦ hy j (mem_union_right S₁ hj)
        have hx1 : stripeThreshold f i x = true := by simp [stripeThreshold, i]
        have hx0 : stripeThreshold f (i + 1) x = false := by simp [stripeThreshold, i]
        rw [hx1] at h1
        rw [hx0] at h0
        have hy1 : i ≤ altPoint f y := by simpa [stripeThreshold] using h1
        have hy0 : ¬ i + 1 ≤ altPoint f y := by simpa [stripeThreshold] using h0
        have hys : y ∈ stripe f i := by change altPoint f y = i; omega
        exact (prop_zebra_useful_facts_part2 hf).1 i y hys x rfl
      exact (certificateComplexityAt_le hcert).trans ((card_union_le S₁ S₀).trans (by omega))
  exact hle2s.trans <|
    ((Nat.mul_le_mul_left 2 ((sensitivity_le_blockSensitivity f).trans
      (blockSensitivity_le_two_mul_degree_sq f))).trans_eq (by ring))

/-! ### Bounded alternation number (Section 5, Theorem `theorem:k-alternation-d-bs`) -/

/-- Upper-cone certificate bound corresponding to Algorithm `algo: iteration generation`:
for every `x`, there exists `y ≥ x` such that `f` is constant on `{z | y ≤ z}` and
`weight y - weight x ≤ upperAlt f x * s(f)`. -/
private theorem exists_upper_const_sensitivity {n : ℕ} (f : BooleanFunction n) :
    ∀ k (x : BitString n), upperAlt f x ≤ k →
      ∃ y : BitString n, x ≤ y ∧ (∀ z : BitString n, y ≤ z → f z = f y) ∧
        weight y - weight x ≤ k * sensitivity f := by
  intro k
  induction k with
  | zero =>
    intro x hx
    refine ⟨x, le_rfl, fun z hxz ↦ ?_, by simp⟩
    by_contra hne
    obtain ⟨P⟩ := obs_path hxz
    obtain ⟨Q⟩ := obs_path (x := z) (y := fun _ ↦ true) (fun _ ↦ Bool.le_true _)
    have h1 := P.one_le_altCount_of_ne (Ne.symm hne)
    have h2 := altCount_le_upperAlt f (P.append Q)
    rw [MonotonePath.altCount_append] at h2
    omega
  | succ k ih =>
    intro x hx
    classical
    by_cases hconst : ∀ z : BitString n, x ≤ z → f z = f x
    · exact ⟨x, le_rfl, hconst, by simp⟩
    · push Not at hconst
      obtain ⟨z₀, hxz₀, hfz₀⟩ := hconst
      obtain ⟨x', hx'_mem, hx'_min⟩ :=
        exists_min_image (univ.filter fun z : BitString n ↦ x ≤ z ∧ f z ≠ f x) weight
          ⟨z₀, mem_filter.2 ⟨mem_univ z₀, hxz₀, hfz₀⟩⟩
      obtain ⟨hxx', hfx'⟩ := (mem_filter.1 hx'_mem).2
      -- Every new `1`-bit of `x'` beyond `x` is sensitive for `f` at `x'`.
      let D : Finset (Fin n) := univ.filter fun j ↦ x' j = true ∧ x j = false
      have hsens : ∀ j ∈ D, IsSensitiveCoord f x' j := fun j hj ↦ by
        obtain ⟨hx'j, hxj⟩ := (mem_filter.1 hj).2
        change f (Function.update x' j (!x' j)) ≠ f x'
        rw [hx'j, Bool.not_true]
        intro heq
        have hxw : x ≤ Function.update x' j false := fun r ↦ by
          by_cases hr : r = j
          · subst hr; simp [hxj]
          · simpa [hr] using hxx' r
        have hwlt : weight (Function.update x' j false) < weight x' := by
          have := weight_update_false hx'j
          omega
        have := hx'_min (Function.update x' j false)
          (mem_filter.2 ⟨mem_univ _, hxw, heq.symm ▸ hfx'⟩)
        omega
      have hD_card : D.card = weight x' - weight x := by
        have hsub : (univ.filter fun j : Fin n ↦ x j = true) ⊆
            univ.filter fun j : Fin n ↦ x' j = true := fun j hj ↦ by
          have hxj : x j = true := (mem_filter.1 hj).2
          exact mem_filter.2 ⟨mem_univ j, le_antisymm (Bool.le_true _) (hxj ▸ hxx' j)⟩
        have hD_eq : D = (univ.filter fun j : Fin n ↦ x' j = true) \
            (univ.filter fun j : Fin n ↦ x j = true) := by
          ext j
          simp only [D, mem_filter, mem_sdiff, mem_univ, true_and, Bool.not_eq_true]
        rw [hD_eq, card_sdiff_of_subset hsub]
        rfl
      have hdiff_le : weight x' - weight x ≤ sensitivity f :=
        hD_card ▸ card_le_sensitivity_of_forall_isSensitiveCoord hsens
      -- `upperAlt f x' ≤ k` since any path `x → x'` has at least `1` alternation.
      have halt_drop : upperAlt f x' ≤ k := by
        obtain ⟨P⟩ := obs_path hxx'
        obtain ⟨Q, hQ⟩ := exists_monotonePath_altCount_eq_upperAlt f x'
        have h1 := P.one_le_altCount_of_ne (Ne.symm hfx')
        have h2 := altCount_le_upperAlt f (P.append Q)
        rw [MonotonePath.altCount_append, hQ] at h2
        omega
      obtain ⟨y, hx'y, hyconst, hywt⟩ := ih x' halt_drop
      have hw1 : weight x ≤ weight x' := monotone_weight hxx'
      have hw2 : weight x' ≤ weight y := monotone_weight hx'y
      refine ⟨y, hxx'.trans hx'y, hyconst, ?_⟩
      rw [Nat.succ_mul]
      omega

/-- **Section 5, Part (i)**: for every Boolean function `f`,
`C_min(f) ≤ alt(f) * s(f)` and `C_min^*(f) ≤ alt(f) * bs(f)`. -/
theorem maximinCertificateComplexity_le_alternationNumber_mul_blockSensitivity {n : ℕ}
    (f : BooleanFunction n) :
    maximinCertificateComplexity f ≤ alternationNumber f * blockSensitivity f := by
  classical
  have hmin (g : BooleanFunction n) :
      minCertificateComplexity g ≤ alternationNumber g * sensitivity g := by
    obtain ⟨y, _, hyconst, hywt⟩ :=
      exists_upper_const_sensitivity g (alternationNumber g) (fun _ ↦ false) le_rfl
    have h0 : weight (fun _ : Fin n ↦ false) = 0 := by simp [weight]
    rw [h0, Nat.sub_zero] at hywt
    let S : Finset (Fin n) := univ.filter fun j ↦ y j = true
    have hcert : IsCertificate g y S := fun z hz ↦ by
      refine hyconst z fun j ↦ ?_
      cases hyj : y j
      · exact Bool.false_le _
      · rw [hz j (mem_filter.2 ⟨mem_univ j, hyj⟩), hyj]
    exact (minCertificateComplexity_le_card hcert).trans hywt
  refine maximinCertificateComplexity_le_of_forall fun ρ ↦ ?_
  exact (hmin (f ∘ ρ.fill)).trans <|
    Nat.mul_le_mul (obs_alt_restr f ρ)
      ((sensitivity_comp_fill_le f ρ).trans (sensitivity_le_blockSensitivity f))

/-- **Theorem `theorem:k-alternation-d-bs` (1)**: for every Boolean function `f`,
`D(f) ≤ 2 * alt(f) * bs(f)^2`. -/
theorem thm_k_alternation_d_bs {n : ℕ} (f : BooleanFunction n) :
    DecisionTree.complexity f ≤ 2 * alternationNumber f * blockSensitivity f ^ 2 :=
  (lemma_d_n_cstar_bs f).trans (by
    calc 2 * maximinCertificateComplexity f * blockSensitivity f
        ≤ 2 * (alternationNumber f * blockSensitivity f) * blockSensitivity f :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 2
              (maximinCertificateComplexity_le_alternationNumber_mul_blockSensitivity f))
      _ = 2 * alternationNumber f * blockSensitivity f ^ 2 := by ring)

/-- Upper-cone certificate bound corresponding to Algorithm `algo: iteration generation_poly`:
for every `x`, there exists `y ≥ x` such that `f` is constant on `{z | y ≤ z}` and
`weight y - weight x ≤ upperAlt f x * deg(f)`. -/
private theorem exists_upper_const_degree {n : ℕ} (f : BooleanFunction n) :
    ∀ k (x : BitString n), upperAlt f x ≤ k →
      ∃ y : BitString n, x ≤ y ∧ (∀ z : BitString n, y ≤ z → f z = f y) ∧
        weight y - weight x ≤ k * degree f := by
  intro k
  induction k with
  | zero =>
    intro x hx
    refine ⟨x, le_rfl, fun z hxz ↦ ?_, by simp⟩
    by_contra hne
    obtain ⟨P⟩ := obs_path hxz
    obtain ⟨Q⟩ := obs_path (x := z) (y := fun _ ↦ true) (fun _ ↦ Bool.le_true _)
    have h1 := P.one_le_altCount_of_ne (Ne.symm hne)
    have h2 := altCount_le_upperAlt f (P.append Q)
    rw [MonotonePath.altCount_append] at h2
    omega
  | succ k ih =>
    intro x hx
    classical
    by_cases hconst : ∀ z : BitString n, x ≤ z → f z = f x
    · exact ⟨x, le_rfl, hconst, by simp⟩
    · push Not at hconst
      obtain ⟨z₀, hxz₀, hfz₀⟩ := hconst
      let S : Finset (Fin n) := univ.filter fun i ↦ x i = true
      let ρ : BitString.PartialAssignment (Fin n) :=
        fun i ↦ if i ∈ S then some true else none
      let g : BooleanFunction n := f ∘ ρ.fill
      have hfill_x : ρ.fill x = x := by
        funext i
        by_cases hi : i ∈ S
        · simp [ρ, PartialAssignment.fill, hi, (mem_filter.1 hi).2]
        · simp [ρ, PartialAssignment.fill, hi]
      have hfill_z₀ : ρ.fill z₀ = z₀ := by
        funext i
        by_cases hi : i ∈ S
        · have hxi : x i = true := (mem_filter.1 hi).2
          have hz₀i : z₀ i = true := le_antisymm (Bool.le_true _) (hxi ▸ hxz₀ i)
          simp [ρ, PartialAssignment.fill, hi, hz₀i]
        · simp [ρ, PartialAssignment.fill, hi]
      have hdeg_g_pos : degree g ≠ 0 := by
        intro h0
        have hbs0 : blockSensitivity g = 0 := Nat.eq_zero_of_le_zero <| by
          simpa [h0] using blockSensitivity_le_two_mul_degree_sq g
        have hD0 : DecisionTree.complexity g = 0 := Nat.eq_zero_of_le_zero <| by
          simpa [hbs0] using complexity_le_blockSensitivity_pow_three g
        have hgc := complexity_eq_zero_iff.1 hD0 z₀ x
        simp only [g, Function.comp_apply, hfill_z₀, hfill_x] at hgc
        exact hfz₀ hgc
      obtain ⟨M, hMcard, hMcoeff⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hdeg_g_pos
      change #M = degree g at hMcard
      have hMne : M.Nonempty := card_pos.1 (by omega)
      -- Pick `w` agreeing with `x` outside `M` such that `g w ≠ g x`.
      obtain ⟨w, hw, hgw⟩ := exists_ne_on_face_of_fourierCoeff_maximal hMne hMcoeff
        (fun T hMT ↦ fourierCoeff_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree _)
          (hMcard.symm.trans_lt (card_lt_card hMT))) x
      let x' : BitString n := ρ.fill w
      have hxx' : x ≤ x' := fun i ↦ by
        cases hxi : x i
        · exact Bool.false_le _
        · have hiS : i ∈ S := mem_filter.2 ⟨mem_univ i, hxi⟩
          simp [x', ρ, hiS]
      have hfx' : f x' ≠ f x := by
        intro heq
        apply hgw
        change bitVal ℝ (f (ρ.fill w)) = bitVal ℝ (f (ρ.fill x))
        rw [hfill_x, heq]
      -- New `1`-bits of `x'` beyond `x` lie inside `M`, so `weight x' - weight x ≤ #M ≤ deg(f)`.
      have hnew_sub : (univ.filter fun i : Fin n ↦ x' i = true) \
          (univ.filter fun i : Fin n ↦ x i = true) ⊆ M := by
        intro i hi
        obtain ⟨hx'i_mem, hxi_nmem⟩ := mem_sdiff.1 hi
        have hx'i : x' i = true := (mem_filter.1 hx'i_mem).2
        have hxi : x i = false := by
          have : x i ≠ true := fun h ↦ hxi_nmem (mem_filter.2 ⟨mem_univ i, h⟩)
          cases h : x i <;> simp_all
        have hiS : i ∉ S := by simp [S, hxi]
        have hwi : w i = true := by simpa [x', ρ, PartialAssignment.fill, hiS] using hx'i
        by_contra hiM
        have := hw i hiM
        rw [hwi, hxi] at this
        exact Bool.noConfusion this
      have hsub_wt : (univ.filter fun i : Fin n ↦ x i = true) ⊆
          univ.filter fun i : Fin n ↦ x' i = true := fun i hi ↦ by
        have hxi : x i = true := (mem_filter.1 hi).2
        exact mem_filter.2 ⟨mem_univ i, le_antisymm (Bool.le_true _) (hxi ▸ hxx' i)⟩
      have hdiff_le : weight x' - weight x ≤ degree f := by
        calc weight x' - weight x
            = #((univ.filter fun i : Fin n ↦ x' i = true) \
                (univ.filter fun i : Fin n ↦ x i = true)) := (card_sdiff_of_subset hsub_wt).symm
          _ ≤ #M := card_le_card hnew_sub
          _ = degree g := hMcard
          _ ≤ degree f := degree_comp_fill_le f ρ
      have halt_drop : upperAlt f x' ≤ k := by
        obtain ⟨P⟩ := obs_path hxx'
        obtain ⟨Q, hQ⟩ := exists_monotonePath_altCount_eq_upperAlt f x'
        have h1 := P.one_le_altCount_of_ne (Ne.symm hfx')
        have h2 := altCount_le_upperAlt f (P.append Q)
        rw [MonotonePath.altCount_append, hQ] at h2
        omega
      obtain ⟨y, hx'y, hyconst, hywt⟩ := ih x' halt_drop
      have hw1 : weight x ≤ weight x' := monotone_weight hxx'
      have hw2 : weight x' ≤ weight y := monotone_weight hx'y
      refine ⟨y, hxx'.trans hx'y, hyconst, ?_⟩
      rw [Nat.succ_mul]
      omega

/-- **Section 5, Part (ii)**: for every Boolean function `f`,
`C_min^*(f) ≤ alt(f) * deg(f)`. -/
theorem maximinCertificateComplexity_le_alternationNumber_mul_degree {n : ℕ}
    (f : BooleanFunction n) :
    maximinCertificateComplexity f ≤ alternationNumber f * degree f := by
  classical
  have hmin (g : BooleanFunction n) :
      minCertificateComplexity g ≤ alternationNumber g * degree g := by
    obtain ⟨y, _, hyconst, hywt⟩ :=
      exists_upper_const_degree g (alternationNumber g) (fun _ ↦ false) le_rfl
    have h0 : weight (fun _ : Fin n ↦ false) = 0 := by simp [weight]
    rw [h0, Nat.sub_zero] at hywt
    let S : Finset (Fin n) := univ.filter fun j ↦ y j = true
    have hcert : IsCertificate g y S := fun z hz ↦ by
      refine hyconst z fun j ↦ ?_
      cases hyj : y j
      · exact Bool.false_le _
      · rw [hz j (mem_filter.2 ⟨mem_univ j, hyj⟩), hyj]
    exact (minCertificateComplexity_le_card hcert).trans hywt
  refine maximinCertificateComplexity_le_of_forall fun ρ ↦ ?_
  exact (hmin (f ∘ ρ.fill)).trans <|
    Nat.mul_le_mul (obs_alt_restr f ρ) (degree_comp_fill_le f ρ)

/-- **Theorem `theorem:k-alternation-d-bs` (2)**: for every Boolean function `f`,
`D(f) ≤ alt(f) * deg(f)^2`. -/
theorem thm_k_alternation_d_deg {n : ℕ} (f : BooleanFunction n) :
    DecisionTree.complexity f ≤ alternationNumber f * degree f ^ 2 :=
  (lemma_d_n_cstar_deg f).trans (by
    calc maximinCertificateComplexity f * degree f
        ≤ (alternationNumber f * degree f) * degree f :=
          Nat.mul_le_mul_right _
            (maximinCertificateComplexity_le_alternationNumber_mul_degree f)
      _ = alternationNumber f * degree f ^ 2 := by ring)

/-! ### Subclasses and non-vacuity witnesses for zebra functions -/

/-- Every monotone Boolean function is a zebra function (with alternation number at most `1`). -/
theorem isZebra_of_monotone {n : ℕ} {f : BooleanFunction n} (hf : Monotone f) : IsZebra f := by
  have hval : ∀ {p q : BitString n} (P : MonotonePath p q),
      P.altCount f = if f p = f q then 0 else 1 := by
    intro p q P
    induction P with
    | nil _ => simp [MonotonePath.altCount]
    | @step x y i hi rest ih =>
      have hstep : x ≤ Function.update x i true := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      have h1 : f x ≤ f (Function.update x i true) := hf hstep
      have h2 : f (Function.update x i true) ≤ f y := hf rest.le
      simp only [MonotonePath.altCount, ih]
      cases hx : f x <;> cases hm : f (Function.update x i true) <;> cases hy : f y <;>
        simp_all [Bool.le_iff_imp]
  intro P Q
  rw [hval P, hval Q]

/-- Every symmetric Boolean function is a zebra function. -/
theorem isZebra_of_isSymmetric {n : ℕ} {f : BooleanFunction n} (hf : f.IsSymmetric) :
    IsZebra f := by
  obtain ⟨g, hg⟩ := hf.exists_eq_comp_weight
  have hval : ∀ {p q : BitString n} (P : MonotonePath p q),
      P.altCount f = ∑ k ∈ Ico (weight p) (weight q), if g k ≠ g (k + 1) then 1 else 0 := by
    intro p q P
    induction P with
    | nil _ => simp [MonotonePath.altCount]
    | @step x y i hi rest ih =>
      have hw : weight (Function.update x i true) = weight x + 1 := weight_update_true hi
      have hle : weight x + 1 ≤ weight y := hw ▸ monotone_weight rest.le
      rw [MonotonePath.altCount, ih, hw, ← hg x, ← hg (Function.update x i true), hw,
        sum_eq_sum_Ico_succ_bot (by omega : weight x < weight y)]
  intro P Q
  rw [hval P, hval Q]

/-- A concrete 3-bit zebra function (`f(x) = 1 ↔ 3 ≤ 2 x₀ + 2 x₁ + 3 x₂ < 6`) that is neither
monotone nor symmetric, witnessing non-triviality of the zebra function class. -/
def nonMonotoneNonSymmetricZebra : BooleanFunction 3 :=
  fun x ↦
    let s := 2 * (x 0).toNat + 2 * (x 1).toNat + 3 * (x 2).toNat
    decide (3 ≤ s ∧ s < 6)

/-- `nonMonotoneNonSymmetricZebra` is a zebra function with alternation number `2`. -/
theorem isZebra_nonMonotoneNonSymmetricZebra :
    IsZebra nonMonotoneNonSymmetricZebra ∧
      ¬ Monotone nonMonotoneNonSymmetricZebra ∧
      ¬ nonMonotoneNonSymmetricZebra.IsSymmetric := by
  -- Every monotone path from `000` to `111` has alternation count `2`.
  have hstep : ∀ {x y : BitString 3} (P : MonotonePath x y), y = (fun _ ↦ true) →
      P.altCount nonMonotoneNonSymmetricZebra =
        if x = fun _ ↦ true then 0
        else if nonMonotoneNonSymmetricZebra x = true then 1
        else 2 := by
    intro x y P
    induction P with
    | nil a => rintro rfl; simp [MonotonePath.altCount]
    | @step a b i hi rest ih =>
      rintro rfl
      -- Since `b = 111`, exhaust the finitely many `(a, i)` pairs directly.
      have hgoal : ∀ (u : BitString 3) (j : Fin 3), u j = false →
          (if nonMonotoneNonSymmetricZebra u ≠
              nonMonotoneNonSymmetricZebra (Function.update u j true) then 1 else 0) +
          (if Function.update u j true = fun _ ↦ true then 0
           else if nonMonotoneNonSymmetricZebra (Function.update u j true) = true then 1
           else 2) =
          (if u = fun _ ↦ true then 0
           else if nonMonotoneNonSymmetricZebra u = true then 1
           else 2) := by
        decide
      rw [MonotonePath.altCount, ih rfl]
      exact hgoal a i hi
  refine ⟨fun P Q ↦ by rw [hstep P rfl, hstep Q rfl], ?_, ?_⟩
  · intro hmono
    have hle : (fun i : Fin 3 ↦ decide (i.val < 2)) ≤ (fun _ : Fin 3 ↦ true) := by decide
    have hval := hmono hle
    exact absurd hval (by decide)
  · intro hsym
    have hwt : weight (fun i : Fin 3 ↦ decide (i = 0)) =
        weight (fun i : Fin 3 ↦ decide (i = 2)) := by decide
    have hval := hsym _ _ hwt
    exact absurd hval (by decide)

end Papers.arxiv_2209_08042
