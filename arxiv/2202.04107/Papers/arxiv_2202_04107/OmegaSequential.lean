module

public import Papers.arxiv_2202_04107.SequentialMachine

/-!
# $\omega$-Sequential Functions, Rooted Tree Endomorphisms, and Finite-State Criteria

Formalization of Section 4 (`Lakturi_21.tex`, lines 285–407), Section 5 (`Lakturi_21.tex`,
lines 408–565), and Definition 7.12 and Lemma 7.13 (`Lakturi_21.tex`, lines 792–808) of
Jānis Buls, *The Lamplighter Group* (`arXiv:2202.04107v1`), built on
`Papers.«arxiv-2202.04107».SequentialMachine` and `PaperLib`.

## Main declarations

- **Infinite-word prefix/prepend utilities and periodic words (`WordInf`)**:
  - `WordInf.omegaPrepend_apply_lt`, `WordInf.omegaPrepend_apply_add`,
    `WordInf.omegaPrepend_omegaTake_drop_add`, `WordInf.omegaTake_omegaPrepend_add`,
    `WordInf.omegaTake_eq_omegaTake_iff`, `WordInf.ext_omegaTake`.
  - `WordInf.periodicOmega`, `WordInf.omegaTake_periodicOmega_length`,
    `WordInf.periodicOmega_singleton`, `WordInf.omegaPrepend_periodicOmega`.
- **$\omega$-sequential functions, remainders, prefix maps, and bijections (`TreeAut`)**:
  - `TreeAut.IsOmegaSequential`, `TreeAut.isOmegaSequential_iff`,
    `TreeAut.isOmegaSequential_iff_forall_nat`, `TreeAut.IsOmegaSequential.id`,
    `TreeAut.not_isOmegaSequential_shift_fin2`,
    `TreeAut.IsOmegaSequential.omegaTake_prepend_eq`, `TreeAut.IsOmegaSequential.comp`.
  - `TreeAut.omegaRemainder`, `TreeAut.omegaPrefixMap`,
    `TreeAut.IsOmegaSequential.omegaPrefixMap_val_eq`,
    `TreeAut.IsOmegaSequential.apply_omegaPrepend`,
    `TreeAut.IsOmegaSequential.omegaRemainder`, `TreeAut.omegaRemainder_append`.
  - `TreeAut.IsOmegaSequential.bijective_omegaPrefixMap`,
    `TreeAut.IsOmegaSequential.bijective_omegaRemainder`,
    `TreeAut.IsOmegaSequential.symm_of_bijective`.
- **Rooted tree endomorphisms/automorphisms and $\omega$-sequential correspondence (`TreeAut`)**:
  - `TreeAut.treeArcSet`, `TreeAut.IsTreeEnd`, `TreeAut.IsTreeAut`,
    `TreeAut.isSequential_iff_isTreeEnd`, `TreeAut.isTreeAut_iff_isTreeAutPerm`,
    `TreeAut.IsTreeAut.sequentialRemainder`.
  - `TreeAut.inducedSeq`, `TreeAut.inducedSeq_id`,
    `TreeAut.IsOmegaSequential.inducedSeq_eq_omegaTake_prepend`,
    `TreeAut.IsOmegaSequential.inducedSeq_eq_omegaTake_periodic`,
    `TreeAut.IsOmegaSequential.isSequential_inducedSeq`,
    `TreeAut.IsOmegaSequential.bijective_inducedSeq_of_bijective`,
    `TreeAut.IsOmegaSequential.isTreeAut_inducedSeq_of_bijective`,
    `TreeAut.IsOmegaSequential.toTreeAut`,
    `TreeAut.IsOmegaSequential.sequentialRemainder_inducedSeq`.
  - `TreeAut.IsSequential.inducedOmegaSeq`, `TreeAut.IsSequential.omegaTake_inducedOmegaSeq`,
    `TreeAut.IsSequential.tendsto_finite_inducedOmegaSeq`,
    `TreeAut.IsSequential.isOmegaSequential_inducedOmegaSeq`,
    `TreeAut.IsSequential.inducedSeq_inducedOmegaSeq`,
    `TreeAut.IsOmegaSequential.inducedOmegaSeq_inducedSeq`.
  - `TreeAut.MealyMachine.inducedOmegaSeq_evalWord`, `TreeAut.MealyMachine.inducedSeq_evalInf`,
    `TreeAut.MealyMachine.eq_evalInf_of_apply_singleton_prepend`.
  - `IsTreeAutPerm.isSequential`, `TreeAut.isSequential`, `TreeAut.omegaAutSubgroup`,
    `TreeAut.permListToOmegaSubgroupMulEquiv`, `TreeAut.toOmegaPerm`,
    `TreeAut.Fin2.toOmegaPerm_odometer_ne_one`, `TreeAut.treeAutOppToOmegaPermHom`,
    `TreeAut.MealyMachine.stateOmegaPerm`, `TreeAut.MealyMachine.omegaAutomatonGroup`,
    `TreeAut.MealyMachine.automatonGroupMulEquivOmega`.
- **Finite-state $\omega$-sequential functions (`TreeAut`)**:
  - `TreeAut.omegaStateSet`, `TreeAut.IsFiniteStateOmega`,
    `TreeAut.IsOmegaSequential.isRestrictedSequential_inducedSeq_iff`,
    `TreeAut.MealyMachine.isFiniteStateOmega_evalInf`,
    `TreeAut.eq_omegaStateSet_of_mem_of_forall_singleton`.

## Source correspondence

Correspondence with `Lakturi_21.tex` (`arXiv:2202.04107v1`):

- **Section 4 ($\omega$-sequential functions, lines 285–407)**:
  - Definition 4.1: `TreeAut.IsOmegaSequential`, `TreeAut.isOmegaSequential_iff`,
    `TreeAut.isOmegaSequential_iff_forall_nat`.
  - Proposition 4.2: `TreeAut.IsOmegaSequential.comp`.
  - Remainder and finite prefix decomposition (lines 307–316):
    `TreeAut.IsOmegaSequential.omegaTake_prepend_eq`, `TreeAut.omegaRemainder`,
    `TreeAut.omegaPrefixMap`, `TreeAut.IsOmegaSequential.omegaPrefixMap_val_eq`,
    `TreeAut.IsOmegaSequential.apply_omegaPrepend`.
  - Proposition 4.3: `TreeAut.IsOmegaSequential.omegaRemainder`.
  - Lemma 4.4: `TreeAut.omegaRemainder_append`.
  - Lemma 4.5: `TreeAut.IsOmegaSequential.bijective_omegaPrefixMap`.
  - Lemma 4.6: `TreeAut.IsOmegaSequential.bijective_omegaRemainder`.
  - Lemma 4.7: `TreeAut.IsOmegaSequential.symm_of_bijective`.
- **Section 5 (Endomorphisms, lines 408–565)**:
  - Example 5.1 & Definition 5.2: `TreeAut.treeArcSet`, `TreeAut.IsTreeEnd`,
    `TreeAut.IsTreeAut`.
  - Proposition 5.3 (`\label{P5.3}`): `TreeAut.isSequential_iff_isTreeEnd`,
    `TreeAut.isTreeAut_iff_isTreeAutPerm`.
  - Proposition 5.4: `TreeAut.IsTreeAut.sequentialRemainder`.
  - Periodic infinite words (lines 470–473): `WordInf.periodicOmega`,
    `WordInf.omegaTake_periodicOmega_length`, `WordInf.periodicOmega_singleton`.
  - Proposition 5.5 (`\label{prop5.5}`): `TreeAut.inducedSeq`,
    `TreeAut.IsOmegaSequential.inducedSeq_eq_omegaTake_periodic`,
    `TreeAut.IsOmegaSequential.inducedSeq_eq_omegaTake_prepend`,
    `TreeAut.IsOmegaSequential.isSequential_inducedSeq`.
  - Proposition 5.6 (`\label{P5.5}`) & Corollary 5.7:
    `TreeAut.IsOmegaSequential.bijective_inducedSeq_of_bijective`,
    `TreeAut.IsOmegaSequential.isTreeAut_inducedSeq_of_bijective`,
    `TreeAut.IsOmegaSequential.toTreeAut`.
  - Proposition 5.8: `TreeAut.IsOmegaSequential.sequentialRemainder_inducedSeq`.
  - Proposition 5.9 (`\label{prop5.8}`): `TreeAut.IsSequential.inducedOmegaSeq`,
    `TreeAut.IsSequential.omegaTake_inducedOmegaSeq`,
    `TreeAut.IsSequential.tendsto_finite_inducedOmegaSeq`,
    `TreeAut.IsSequential.isOmegaSequential_inducedOmegaSeq`,
    `TreeAut.IsSequential.inducedSeq_inducedOmegaSeq`,
    `TreeAut.IsOmegaSequential.inducedOmegaSeq_inducedSeq`,
    `TreeAut.omegaAutSubgroup`, `TreeAut.permListToOmegaSubgroupMulEquiv`.
- **Section 7 finite-state items (lines 792–808)**:
  - Definition 7.12: `TreeAut.omegaStateSet`, `TreeAut.IsFiniteStateOmega`.
  - Lemma 7.13 (`\label{lemma7.13}`): `TreeAut.eq_omegaStateSet_of_mem_of_forall_singleton`.
-/

@[expose] public section

namespace Papers.arxiv_2202_04107

/-! ### 1. Infinite-Word Prefix/Prepend Utilities and Periodic Infinite Words -/

namespace WordInf

section InfiniteWordHelpers

variable {A : Type*}

/-- Indexing `omegaPrepend u x` strictly inside the finite prefix `u` yields `u[i]`. -/
@[simp, grind =]
theorem omegaPrepend_apply_lt (u : List A) (x : ℕ → A) {i : ℕ} (hi : i < u.length) :
    omegaPrepend u x i = u[i] := by
  rw [omegaPrepend_def]
  simp [hi]

/-- Indexing `omegaPrepend u x` at `u.length + k` yields `x k`. -/
@[simp, grind =]
theorem omegaPrepend_apply_add (u : List A) (x : ℕ → A) (k : ℕ) :
    omegaPrepend u x (u.length + k) = x k := by
  rw [omegaPrepend_def]
  have hnotlt : ¬ u.length + k < u.length := by omega
  simp [hnotlt]

/-- Re-attaching the length-`n` prefix of `x` and `fun k ↦ x (n + k)` recovers `x`. -/
@[simp, grind =]
theorem omegaPrepend_omegaTake_drop_add (x : ℕ → A) (n : ℕ) :
    omegaPrepend (omegaTake x n) (fun k ↦ x (n + k)) = x := by
  have heq : (fun k ↦ x (n + k)) = fun k ↦ x (k + n) := by
    funext k
    rw [Nat.add_comm]
  rw [heq, omegaPrepend_omegaTake_drop]

/-- Taking `u.length + n` letters from `omegaPrepend u x` concatenates `u` with `omegaTake x n`. -/
@[simp, grind =]
theorem omegaTake_omegaPrepend_add (u : List A) (x : ℕ → A) (n : ℕ) :
    omegaTake (omegaPrepend u x) (u.length + n) = u ++ omegaTake x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, omegaTake_succ, ih, omegaPrepend_apply_add, omegaTake_succ,
      List.append_assoc]

/-- Two length-`n` prefixes `omegaTake x n` and `omegaTake y n` are equal if and only if `x` and
`y` agree at every index `k < n`. -/
theorem omegaTake_eq_omegaTake_iff {x y : ℕ → A} {n : ℕ} :
    omegaTake x n = omegaTake y n ↔ ∀ k < n, x k = y k := by
  constructor
  · intro h k hk
    have hk₁ : k < (omegaTake x n).length := by simpa using hk
    have hk₂ : k < (omegaTake y n).length := by simpa using hk
    have hget : (omegaTake x n)[k]'hk₁ = (omegaTake y n)[k]'hk₂ := by simp [h]
    simpa using hget
  · intro h
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂
      simp only [getElem_omegaTake]
      exact h k (by simpa using hk₁)

/-- Two infinite words are equal whenever all of their finite prefixes `omegaTake · n` agree. -/
theorem ext_omegaTake {x y : ℕ → A} (h : ∀ n : ℕ, omegaTake x n = omegaTake y n) : x = y := by
  funext k
  exact omegaTake_eq_omegaTake_iff.mp (h (k + 1)) k (Nat.lt_succ_self k)

/-- Periodic infinite word $v^\omega = v v \cdots$ generated by repeating a nonempty finite word
$v \in A^+$. -/
def periodicOmega (v : List A) (hv : v ≠ []) : ℕ → A :=
  fun n ↦ v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv))

/-- Definitional unfolding of `WordInf.periodicOmega`. -/
theorem periodicOmega_def (v : List A) (hv : v ≠ []) :
    periodicOmega v hv =
      fun n ↦ v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv)) := rfl

/-- Evaluating `periodicOmega v hv` at index `n` reduces `n` modulo `v.length`. -/
@[simp, grind =]
theorem periodicOmega_apply (v : List A) (hv : v ≠ []) (n : ℕ) :
    periodicOmega v hv n = v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv)) := rfl

/-- Taking the first `v.length` letters of `periodicOmega v hv` recovers `v`. -/
@[simp, grind =]
theorem omegaTake_periodicOmega_length (v : List A) (hv : v ≠ []) :
    omegaTake (periodicOmega v hv) v.length = v := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    rw [getElem_omegaTake, periodicOmega_apply]
    simp [Nat.mod_eq_of_lt hi₂]

/-- The periodic infinite word $[a]^\omega$ of a single letter `a` is the constant sequence `a`. -/
@[simp, grind =]
theorem periodicOmega_singleton (a : A) :
    periodicOmega [a] (List.cons_ne_nil a []) = fun _ ↦ a := by
  funext n
  simp [periodicOmega]

/-- Prepending `v` to `periodicOmega v hv` leaves the periodic infinite word unchanged. -/
@[simp, grind =]
theorem omegaPrepend_periodicOmega (v : List A) (hv : v ≠ []) :
    omegaPrepend v (periodicOmega v hv) = periodicOmega v hv := by
  funext i
  by_cases hi : i < v.length
  · rw [omegaPrepend_apply_lt v _ hi, periodicOmega_apply]
    simp [Nat.mod_eq_of_lt hi]
  · have hle : v.length ≤ i := Nat.le_of_not_lt hi
    have heq : i = v.length + (i - v.length) := (Nat.add_sub_of_le hle).symm
    conv_lhs => rw [heq, omegaPrepend_apply_add]
    simp only [periodicOmega_apply]
    have hmod : (i - v.length) % v.length = i % v.length :=
      (Nat.mod_eq_sub_mod hle).symm
    simp [hmod]

end InfiniteWordHelpers

end WordInf

/-! ### 2. $\omega$-Sequential Functions, Remainders, Prefix Maps, and Bijections -/

namespace TreeAut

open _root_.TreeAut (MealyAutomaton)

section OmegaSequential

/-- A total mapping $\zeta : A^\omega \to B^\omega$ is $\omega$-sequential if whenever a finite
word $u$ is a common prefix of $x$ and $y$, the length-$|u|$ prefixes of $\zeta(x)$ and $\zeta(y)$
coincide. -/
def IsOmegaSequential {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) : Prop :=
  ∀ (u : List A) (x y : ℕ → A),
    u ∈ (WordInf.infinite x).prefixSet ∩ (WordInf.infinite y).prefixSet →
    WordInf.omegaTake (ζ x) u.length = WordInf.omegaTake (ζ y) u.length

/-- Definitional unfolding of `TreeAut.IsOmegaSequential`. -/
theorem isOmegaSequential_def {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) :
    IsOmegaSequential ζ =
      (∀ (u : List A) (x y : ℕ → A),
        u ∈ (WordInf.infinite x).prefixSet ∩ (WordInf.infinite y).prefixSet →
        WordInf.omegaTake (ζ x) u.length = WordInf.omegaTake (ζ y) u.length) := rfl

/-- Characterization of `TreeAut.IsOmegaSequential` directly by common finite prefixes. -/
@[grind =]
theorem isOmegaSequential_iff {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)} :
    IsOmegaSequential ζ ↔
      ∀ (u : List A) (x y : ℕ → A),
        u ∈ (WordInf.infinite x).prefixSet ∩ (WordInf.infinite y).prefixSet →
        WordInf.omegaTake (ζ x) u.length = WordInf.omegaTake (ζ y) u.length := Iff.rfl

/-- Pointwise index characterization of $\omega$-sequentiality: $\zeta$ is $\omega$-sequential if
and only if agreement of $x$ and $y$ below $n$ implies agreement of $\zeta(x)$ and $\zeta(y)$
below $n$ for every $n \in \mathbb{N}$. -/
theorem isOmegaSequential_iff_forall_nat {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)} :
    IsOmegaSequential ζ ↔
      ∀ (n : ℕ) (x y : ℕ → A), (∀ k < n, x k = y k) → ∀ k < n, ζ x k = ζ y k := by
  constructor
  · intro hζ n x y hxy
    have htake : WordInf.omegaTake y n = WordInf.omegaTake x n :=
      WordInf.omegaTake_eq_omegaTake_iff.mpr fun k hk ↦ (hxy k hk).symm
    have hmem : WordInf.omegaTake x n ∈
        (WordInf.infinite x).prefixSet ∩ (WordInf.infinite y).prefixSet := by
      simp [htake]
    have heq := hζ (WordInf.omegaTake x n) x y hmem
    rw [WordInf.length_omegaTake] at heq
    exact WordInf.omegaTake_eq_omegaTake_iff.mp heq
  · intro h u x y hu
    rw [Set.mem_inter_iff, WordInf.mem_prefixSet_infinite_iff,
      WordInf.mem_prefixSet_infinite_iff] at hu
    have hxy : ∀ k < u.length, x k = y k :=
      WordInf.omegaTake_eq_omegaTake_iff.mp (hu.1.trans hu.2.symm)
    exact WordInf.omegaTake_eq_omegaTake_iff.mpr (h u.length x y hxy)

/-- The identity mapping on infinite words is $\omega$-sequential. -/
theorem IsOmegaSequential.id {A : Type*} : IsOmegaSequential (fun x : ℕ → A ↦ x) := by
  rw [isOmegaSequential_iff_forall_nat]
  exact fun _ _ _ h ↦ h

/-- The left shift `fun x n ↦ x (n + 1)` on `ℕ → Fin 2` is not $\omega$-sequential, since two
words sharing the length-$1$ prefix `[0]` can differ at index $1$. -/
theorem not_isOmegaSequential_shift_fin2 :
    ¬ IsOmegaSequential (fun (x : ℕ → Fin 2) (n : ℕ) ↦ x (n + 1)) := by
  rw [isOmegaSequential_iff_forall_nat]
  intro h
  have h01 := h 1 (fun _ ↦ 0) (fun k ↦ if k = 0 then 0 else 1)
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      simp [hk0])
    0 (Nat.zero_lt_one)
  simp at h01

/-- For an $\omega$-sequential function $\zeta$, the first $|u|$ letters of $\zeta(u x)$ do not
depend on the infinite suffix $x$. -/
theorem IsOmegaSequential.omegaTake_prepend_eq {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)}
    (hζ : IsOmegaSequential ζ) (u : List A) (x y : ℕ → A) :
    WordInf.omegaTake (ζ (WordInf.omegaPrepend u x)) u.length =
      WordInf.omegaTake (ζ (WordInf.omegaPrepend u y)) u.length :=
  hζ u (WordInf.omegaPrepend u x) (WordInf.omegaPrepend u y) (by simp)

/-- Composition of two $\omega$-sequential functions is $\omega$-sequential. -/
theorem IsOmegaSequential.comp {A B C : Type*} {ζ : (ℕ → A) → (ℕ → B)}
    {ξ : (ℕ → B) → (ℕ → C)} (hζ : IsOmegaSequential ζ) (hξ : IsOmegaSequential ξ) :
    IsOmegaSequential (ξ ∘ ζ) := by
  rw [isOmegaSequential_iff_forall_nat] at hζ hξ ⊢
  exact fun n x y hxy ↦ hξ n (ζ x) (ζ y) (hζ n x y hxy)

/-- Remainder $\zeta_u : A^\omega \to B^\omega$ of a mapping $\zeta : A^\omega \to B^\omega$ for a
finite word $u \in A^*$, obtained by shifting $\zeta(u x)$ past the first $|u|$ output letters. -/
def omegaRemainder {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) (u : List A) (x : ℕ → A) : ℕ → B :=
  fun k ↦ ζ (WordInf.omegaPrepend u x) (u.length + k)

/-- Definitional unfolding of `TreeAut.omegaRemainder`. -/
theorem omegaRemainder_def {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) (u : List A) (x : ℕ → A) :
    omegaRemainder ζ u x = fun k ↦ ζ (WordInf.omegaPrepend u x) (u.length + k) := rfl

/-- Pointwise evaluation of `TreeAut.omegaRemainder`. -/
@[simp, grind =]
theorem omegaRemainder_apply {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) (u : List A) (x : ℕ → A)
    (k : ℕ) :
    omegaRemainder ζ u x k = ζ (WordInf.omegaPrepend u x) (u.length + k) := rfl

/-- The remainder of any infinite-word map at the empty prefix `[]` is the map itself. -/
@[simp, grind =]
theorem omegaRemainder_nil {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) :
    omegaRemainder ζ [] = ζ := by
  funext x k
  simp [omegaRemainder]

/-- Fixed-length prefix map $\epsilon : A^n \to B^n$ associated with $\zeta : A^\omega \to B^\omega$
at word length $n$. -/
noncomputable def omegaPrefixMap {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) (n : ℕ)
    (u : List.Vector A n) : List.Vector B n :=
  have := Classical.propDecidable (Nonempty A)
  if hA : Nonempty A then
    ⟨WordInf.omegaTake (ζ (WordInf.omegaPrepend u.1 (fun _ ↦ Classical.choice hA))) n,
      WordInf.length_omegaTake _ n⟩
  else
    ⟨[], by
      rcases u with ⟨_ | ⟨a, _⟩, hl⟩
      · exact hl
      · exact False.elim (hA ⟨a⟩)⟩

/-- Definitional unfolding of `TreeAut.omegaPrefixMap`. -/
theorem omegaPrefixMap_def {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) (n : ℕ)
    (u : List.Vector A n) :
    omegaPrefixMap ζ n u =
      @dite _ (Nonempty A) (Classical.propDecidable (Nonempty A))
        (fun hA ↦ ⟨WordInf.omegaTake
            (ζ (WordInf.omegaPrepend u.1 (fun _ ↦ Classical.choice hA))) n,
          WordInf.length_omegaTake _ n⟩)
        (fun hA ↦ ⟨[], by
          rcases u with ⟨_ | ⟨a, _⟩, hl⟩
          · exact hl
          · exact False.elim (hA ⟨a⟩)⟩) := rfl

/-- For an $\omega$-sequential function $\zeta$, the underlying list of
`omegaPrefixMap ζ u.length ⟨u, rfl⟩` equals the length-$|u|$ prefix of $\zeta(u x)$ for every
infinite suffix $x$. -/
theorem IsOmegaSequential.omegaPrefixMap_val_eq {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)}
    (hζ : IsOmegaSequential ζ) (u : List A) (x : ℕ → A) :
    (omegaPrefixMap ζ u.length ⟨u, rfl⟩).1 =
      WordInf.omegaTake (ζ (WordInf.omegaPrepend u x)) u.length := by
  have hA : Nonempty A := ⟨x 0⟩
  simp only [omegaPrefixMap, hA, ↓reduceDIte]
  exact hζ.omegaTake_prepend_eq u (fun _ ↦ Classical.choice hA) x

/-- Vector-indexed form of `IsOmegaSequential.omegaPrefixMap_val_eq` for `u : List.Vector A n`. -/
theorem IsOmegaSequential.omegaPrefixMap_val {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)}
    (hζ : IsOmegaSequential ζ) {n : ℕ} (u : List.Vector A n) (x : ℕ → A) :
    (omegaPrefixMap ζ n u).1 = WordInf.omegaTake (ζ (WordInf.omegaPrepend u.1 x)) n := by
  rcases u with ⟨u, rfl⟩
  exact hζ.omegaPrefixMap_val_eq u x

/-- Decomposition $\zeta(u x) = \epsilon(u) \# \zeta_u(x)$ of an $\omega$-sequential function into
its fixed-length prefix map and remainder. -/
theorem IsOmegaSequential.apply_omegaPrepend {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)}
    (hζ : IsOmegaSequential ζ) (u : List A) (x : ℕ → A) :
    ζ (WordInf.omegaPrepend u x) =
      WordInf.omegaPrepend (omegaPrefixMap ζ u.length ⟨u, rfl⟩).1
        (TreeAut.omegaRemainder ζ u x) := by
  rw [hζ.omegaPrefixMap_val_eq u x, omegaRemainder_def, WordInf.omegaPrepend_omegaTake_drop_add]

/-- Every remainder $\zeta_u$ of an $\omega$-sequential function $\zeta$ is $\omega$-sequential. -/
theorem IsOmegaSequential.omegaRemainder {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)}
    (hζ : IsOmegaSequential ζ) (u : List A) :
    IsOmegaSequential (TreeAut.omegaRemainder ζ u) := by
  rw [isOmegaSequential_iff_forall_nat] at hζ ⊢
  intro n x y hxy k hk
  simp only [omegaRemainder_apply]
  refine hζ (u.length + n) (WordInf.omegaPrepend u x) (WordInf.omegaPrepend u y) (fun j hj ↦ ?_)
    (u.length + k) (by omega)
  by_cases hju : j < u.length
  · simp [hju]
  · have hle : u.length ≤ j := Nat.le_of_not_lt hju
    have heq : j = u.length + (j - u.length) := (Nat.add_sub_of_le hle).symm
    rw [heq, WordInf.omegaPrepend_apply_add, WordInf.omegaPrepend_apply_add]
    exact hxy (j - u.length) (by omega)

/-- Cocycle identity $\zeta_{u v} = (\zeta_u)_v$ for remainders along concatenated finite words. -/
@[simp, grind =]
theorem omegaRemainder_append {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) (u v : List A) :
    omegaRemainder ζ (u ++ v) = omegaRemainder (omegaRemainder ζ u) v := by
  funext x k
  simp [omegaRemainder, Nat.add_assoc]

/-- For a bijective $\omega$-sequential self-map $\zeta : A^\omega \to A^\omega$ over a finite
alphabet $A$, the fixed-length prefix map $\epsilon : A^n \to A^n$ is bijective for every $n$. -/
theorem IsOmegaSequential.bijective_omegaPrefixMap {A : Type*} [Finite A]
    {ζ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hbij : Function.Bijective ζ)
    (n : ℕ) : Function.Bijective (omegaPrefixMap ζ n) := by
  classical
  cases nonempty_fintype A
  by_cases hA : Nonempty A
  · refine Finite.surjective_iff_bijective.mp fun w' ↦ ?_
    let c : ℕ → A := fun _ ↦ Classical.choice hA
    obtain ⟨x, hx⟩ := hbij.surjective (WordInf.omegaPrepend w'.1 c)
    let w : List.Vector A n := ⟨WordInf.omegaTake x n, WordInf.length_omegaTake x n⟩
    let x' : ℕ → A := fun k ↦ x (k + n)
    have hwx : WordInf.omegaPrepend w.1 x' = x := WordInf.omegaPrepend_omegaTake_drop x n
    refine ⟨w, Subtype.ext ?_⟩
    rw [hζ.omegaPrefixMap_val w x', hwx, hx]
    simpa [w'.2] using WordInf.omegaTake_omegaPrepend w'.1 c
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (List.Vector A 0) :=
        ⟨fun u v ↦ List.Vector.eq_of_length_zero rfl u v⟩
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun v ↦ ⟨v, Subsingleton.elim _ _⟩⟩
    · have : IsEmpty (List.Vector A n) := ⟨fun u ↦ by
        rcases u with ⟨_ | ⟨a, _⟩, hl⟩
        · simp at hl
          omega
        · exact hA ⟨a⟩⟩
      exact ⟨isEmptyElim, isEmptyElim⟩

/-- For a bijective $\omega$-sequential self-map $\zeta : A^\omega \to A^\omega$ over a finite
alphabet $A$, every remainder $\zeta_u$ is bijective. -/
theorem IsOmegaSequential.bijective_omegaRemainder {A : Type*} [Finite A]
    {ζ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hbij : Function.Bijective ζ)
    (u : List A) : Function.Bijective (TreeAut.omegaRemainder ζ u) := by
  refine ⟨fun x x' hxx' ↦ ?_, fun y ↦ ?_⟩
  · have hprep : WordInf.omegaPrepend u x = WordInf.omegaPrepend u x' := by
      apply hbij.injective
      rw [hζ.apply_omegaPrepend u x, hζ.apply_omegaPrepend u x', hxx']
    funext k
    have hk := congrFun hprep (u.length + k)
    simpa using hk
  · let vVec := omegaPrefixMap ζ u.length ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := hbij.surjective (WordInf.omegaPrepend vVec.1 y)
    let u'Vec : List.Vector A u.length :=
      ⟨WordInf.omegaTake z u.length, WordInf.length_omegaTake z u.length⟩
    let x : ℕ → A := fun k ↦ z (k + u.length)
    have hzx : WordInf.omegaPrepend u'Vec.1 x = z :=
      WordInf.omegaPrepend_omegaTake_drop z u.length
    have hu'eq : omegaPrefixMap ζ u.length u'Vec = vVec := by
      apply Subtype.ext
      rw [hζ.omegaPrefixMap_val u'Vec x, hzx, hz]
      simpa [vVec.2] using WordInf.omegaTake_omegaPrepend vVec.1 y
    have hu' : u'Vec = ⟨u, rfl⟩ :=
      (hζ.bijective_omegaPrefixMap hbij u.length).injective hu'eq
    have hux : WordInf.omegaPrepend u x = z := by
      simpa [hu'] using hzx
    have happ : WordInf.omegaPrepend vVec.1 (TreeAut.omegaRemainder ζ u x) =
        WordInf.omegaPrepend vVec.1 y := by
      rw [← hζ.apply_omegaPrepend u x, hux, hz]
    refine ⟨x, funext fun k ↦ ?_⟩
    have hk := congrFun happ (vVec.1.length + k)
    rwa [WordInf.omegaPrepend_apply_add, WordInf.omegaPrepend_apply_add] at hk

/-- The inverse bijection of a bijective $\omega$-sequential self-map over a finite alphabet is
again $\omega$-sequential and bijective. -/
theorem IsOmegaSequential.symm_of_bijective {A : Type*} [Finite A]
    {ζ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hbij : Function.Bijective ζ) :
    IsOmegaSequential (Equiv.ofBijective ζ hbij).symm ∧
      Function.Bijective (Equiv.ofBijective ζ hbij).symm := by
  let e := Equiv.ofBijective ζ hbij
  refine ⟨isOmegaSequential_iff_forall_nat.mpr fun n x y hxy ↦ ?_, e.symm.bijective⟩
  let u : List.Vector A n := ⟨WordInf.omegaTake (e.symm x) n, WordInf.length_omegaTake _ n⟩
  let x' : ℕ → A := fun k ↦ e.symm x (k + n)
  let v : List.Vector A n := ⟨WordInf.omegaTake (e.symm y) n, WordInf.length_omegaTake _ n⟩
  let y' : ℕ → A := fun k ↦ e.symm y (k + n)
  have hux : WordInf.omegaPrepend u.1 x' = e.symm x :=
    WordInf.omegaPrepend_omegaTake_drop (e.symm x) n
  have hvy : WordInf.omegaPrepend v.1 y' = e.symm y :=
    WordInf.omegaPrepend_omegaTake_drop (e.symm y) n
  have heq : omegaPrefixMap ζ n u = omegaPrefixMap ζ n v := by
    apply Subtype.ext
    have hzx : ζ (e.symm x) = x := e.apply_symm_apply x
    have hzy : ζ (e.symm y) = y := e.apply_symm_apply y
    rw [hζ.omegaPrefixMap_val u x', hux, hzx, hζ.omegaPrefixMap_val v y', hvy, hzy]
    exact WordInf.omegaTake_eq_omegaTake_iff.mpr hxy
  have huv : u.1 = v.1 :=
    congrArg Subtype.val ((hζ.bijective_omegaPrefixMap hbij n).injective heq)
  exact WordInf.omegaTake_eq_omegaTake_iff.mp huv

end OmegaSequential

/-! ### 3. Rooted Tree Endomorphisms/Automorphisms and $\omega$-Sequential Correspondence -/

section TreeEndomorphismsAndCorrespondence

/-- Arc set $\mathcal{E}_A = \{(u, u a) \mid u \in A^*, a \in A\}$ of the regular rooted tree
$\mathcal{T}_A$ with vertex set $A^*$ and root $[]$. -/
def treeArcSet (A : Type*) : Set (List A × List A) :=
  {p | ∃ (u : List A) (a : A), p = (u, u ++ [a])}

/-- Definitional unfolding of `TreeAut.treeArcSet`. -/
theorem treeArcSet_def (A : Type*) :
    treeArcSet A = {p | ∃ (u : List A) (a : A), p = (u, u ++ [a])} := rfl

/-- Membership in `TreeAut.treeArcSet A`. -/
@[simp, grind =]
theorem mem_treeArcSet_iff {A : Type*} {p : List A × List A} :
    p ∈ treeArcSet A ↔ ∃ (u : List A) (a : A), p = (u, u ++ [a]) := Iff.rfl

/-- An ordered pair `(u, v)` is an arc of $\mathcal{T}_A$ if and only if `v = u ++ [a]` for some
letter `a : A`. -/
theorem prod_mem_treeArcSet_iff {A : Type*} {u v : List A} :
    (u, v) ∈ treeArcSet A ↔ ∃ a : A, v = u ++ [a] := by
  simp

/-- A word map $f : A^* \to A^*$ is an endomorphism of the rooted tree $\mathcal{T}_A$ if it fixes
the root $[]$ and preserves directed tree arcs in `treeArcSet A`. -/
def IsTreeEnd {A : Type*} (f : List A → List A) : Prop :=
  f [] = [] ∧ ∀ ⦃u v : List A⦄, (u, v) ∈ treeArcSet A → (f u, f v) ∈ treeArcSet A

/-- Definitional unfolding of `TreeAut.IsTreeEnd`. -/
theorem isTreeEnd_def {A : Type*} (f : List A → List A) :
    IsTreeEnd f =
      (f [] = [] ∧ ∀ ⦃u v : List A⦄, (u, v) ∈ treeArcSet A → (f u, f v) ∈ treeArcSet A) := rfl

/-- Characterization of `TreeAut.IsTreeEnd` via root preservation and arc preservation. -/
@[simp, grind =]
theorem isTreeEnd_iff {A : Type*} {f : List A → List A} :
    IsTreeEnd f ↔
      f [] = [] ∧ ∀ ⦃u v : List A⦄, (u, v) ∈ treeArcSet A → (f u, f v) ∈ treeArcSet A :=
  Iff.rfl

/-- A word map $f : A^* \to A^*$ is an automorphism of the rooted tree $\mathcal{T}_A$ if it is a
bijective tree endomorphism. -/
def IsTreeAut {A : Type*} (f : List A → List A) : Prop :=
  IsTreeEnd f ∧ Function.Bijective f

/-- Definitional unfolding of `TreeAut.IsTreeAut`. -/
theorem isTreeAut_def {A : Type*} (f : List A → List A) :
    IsTreeAut f = (IsTreeEnd f ∧ Function.Bijective f) := rfl

/-- Characterization of `TreeAut.IsTreeAut` as a bijective tree endomorphism. -/
@[simp, grind =]
theorem isTreeAut_iff {A : Type*} {f : List A → List A} :
    IsTreeAut f ↔ IsTreeEnd f ∧ Function.Bijective f := Iff.rfl

/-- A mapping $f : A^* \to A^*$ is sequential if and only if it is an endomorphism of the rooted
tree $\mathcal{T}_A$. -/
theorem isSequential_iff_isTreeEnd {A : Type*} (f : List A → List A) :
    IsSequential f ↔ IsTreeEnd f := by
  constructor
  · intro hf
    refine ⟨hf.apply_nil, fun u v huv ↦ ?_⟩
    obtain ⟨a, rfl⟩ := prod_mem_treeArcSet_iff.mp huv
    have hlen1 : (sequentialRemainder f u [a]).length = 1 :=
      hf.length_sequentialRemainder u [a]
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen1
    refine prod_mem_treeArcSet_iff.mpr ⟨b, ?_⟩
    rw [hf.apply_append u [a], hb]
  · rintro ⟨hnil, harc⟩
    have hstep : ∀ (u : List A) (a : A), ∃ b : A, f (u ++ [a]) = f u ++ [b] := fun u a ↦
      prod_mem_treeArcSet_iff.mp (harc (prod_mem_treeArcSet_iff.mpr ⟨a, rfl⟩))
    rw [isSequential_iff]
    refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
    · induction u using List.reverseRecOn with
      | nil => simp [hnil]
      | append_singleton u a ih =>
        obtain ⟨b, hb⟩ := hstep u a
        simp [hb, ih]
    · obtain ⟨w, rfl⟩ := huv
      induction w using List.reverseRecOn with
      | nil => simp
      | append_singleton w a ih =>
        rw [← List.append_assoc]
        obtain ⟨b, hb⟩ := hstep (u ++ w) a
        rw [hb]
        exact ih.trans (List.prefix_append _ _)

/-- A permutation $g \in \mathrm{Sym}(A^*)$ satisfies `IsTreeAut g` if and only if it satisfies
`IsTreeAutPerm g`. -/
theorem isTreeAut_iff_isTreeAutPerm {A : Type*} {g : Equiv.Perm (List A)} :
    IsTreeAut g ↔ IsTreeAutPerm g := by
  rw [isTreeAut_iff, ← isSequential_iff_isTreeEnd, isSequential_iff, isTreeAutPerm_iff]
  exact ⟨fun ⟨⟨hlen, hpref⟩, _⟩ ↦ ⟨fun v ↦ (hlen v).symm, hpref⟩,
    fun ⟨hlen, hpref⟩ ↦ ⟨⟨fun v ↦ (hlen v).symm, hpref⟩, g.bijective⟩⟩

/-- Every remainder $f_u$ of a rooted tree automorphism $f \in \mathrm{Aut}(\mathcal{T}_A)$ is
again a rooted tree automorphism. -/
theorem IsTreeAut.sequentialRemainder {A : Type*} {f : List A → List A}
    (hf : IsTreeAut f) (u : List A) : IsTreeAut (TreeAut.sequentialRemainder f u) := by
  have hf_seq : IsSequential f := (isSequential_iff_isTreeEnd f).mpr hf.1
  have hf_bij : Function.Bijective f := hf.2
  refine ⟨(isSequential_iff_isTreeEnd _).mp (hf_seq.sequentialRemainder u), ?_, ?_⟩
  · intro w w' hww'
    have happ : f (u ++ w) = f (u ++ w') := by
      rw [hf_seq.apply_append u w, hf_seq.apply_append u w', hww']
    exact List.append_cancel_left (hf_bij.injective happ)
  · intro w
    obtain ⟨w', hw'⟩ := hf_bij.surjective (f u ++ w)
    have hlen_w' : w'.length = u.length + w.length := by
      rw [← hf_seq.length_apply w', hw', List.length_append, hf_seq.length_apply u]
    have hle : u.length ≤ w'.length := by omega
    let u' := w'.take u.length
    let w'' := w'.drop u.length
    have hw'_split : u' ++ w'' = w' := List.take_append_drop u.length w'
    have hlen_u' : u'.length = u.length := List.length_take_of_le hle
    have hfu' : f u' ++ TreeAut.sequentialRemainder f u' w'' = f u ++ w := by
      rw [← hf_seq.apply_append u' w'', hw'_split, hw']
    have hfu_eq : f u' = f u := by
      have htake := congrArg (List.take u.length) hfu'
      have hl₁ : (f u').length = u.length := (hf_seq.length_apply u').trans hlen_u'
      have hl₂ : (f u).length = u.length := hf_seq.length_apply u
      rwa [List.take_left' hl₁, List.take_left' hl₂] at htake
    have hu'_eq : u' = u := hf_bij.injective hfu_eq
    refine ⟨w'', ?_⟩
    rw [hu'_eq] at hfu'
    exact List.append_cancel_left hfu'

/-- Finite-word map $\breve\zeta : A^* \to B^*$ induced by $\zeta : A^\omega \to B^\omega$,
sending `[]` to `[]` and `a :: u` to the length-`|a :: u|` prefix of $\zeta((a :: u) a^\omega)$. -/
def inducedSeq {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) : List A → List B
  | [] => []
  | a :: u => WordInf.omegaTake (ζ (WordInf.omegaPrepend (a :: u) (fun _ ↦ a))) (a :: u).length

/-- `inducedSeq ζ` maps the empty word to the empty word. -/
@[simp, grind =]
theorem inducedSeq_nil {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) : inducedSeq ζ [] = [] := rfl

/-- Evaluation of `inducedSeq ζ` on a nonempty word `a :: u`. -/
theorem inducedSeq_cons {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) (a : A) (u : List A) :
    inducedSeq ζ (a :: u) =
      WordInf.omegaTake (ζ (WordInf.omegaPrepend (a :: u) (fun _ ↦ a))) (a :: u).length := rfl

/-- `inducedSeq ζ` preserves word length for every function `ζ`. -/
@[simp, grind =]
theorem length_inducedSeq {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) (u : List A) :
    (inducedSeq ζ u).length = u.length := by
  cases u with
  | nil => rfl
  | cons a u => exact WordInf.length_omegaTake _ _

/-- For an $\omega$-sequential function $\zeta$, `inducedSeq ζ u` equals the length-$|u|$ prefix
of $\zeta(u x)$ for every infinite word $x \in A^\omega$. -/
theorem IsOmegaSequential.inducedSeq_eq_omegaTake_prepend {A B : Type*}
    {ζ : (ℕ → A) → (ℕ → B)} (hζ : IsOmegaSequential ζ) (u : List A) (x : ℕ → A) :
    inducedSeq ζ u = WordInf.omegaTake (ζ (WordInf.omegaPrepend u x)) u.length := by
  cases u with
  | nil => simp
  | cons b u => exact hζ.omegaTake_prepend_eq (b :: u) (fun _ ↦ b) x

/-- For an $\omega$-sequential function $\zeta$, $\breve\zeta(u) = \zeta(u a^\omega)[0, |u|)$ for
every finite word $u \in A^*$ and letter $a \in A$. -/
theorem IsOmegaSequential.inducedSeq_eq_omegaTake_periodic {A B : Type*}
    {ζ : (ℕ → A) → (ℕ → B)} (hζ : IsOmegaSequential ζ) (u : List A) (a : A) :
    inducedSeq ζ u =
      WordInf.omegaTake
        (ζ (WordInf.omegaPrepend u (WordInf.periodicOmega [a] (List.cons_ne_nil a []))))
        u.length :=
  hζ.inducedSeq_eq_omegaTake_prepend u (WordInf.periodicOmega [a] (List.cons_ne_nil a []))

/-- `inducedSeq` of the identity mapping on infinite words is the identity mapping on finite
words. -/
@[simp, grind =]
theorem inducedSeq_id {A : Type*} :
    inducedSeq (fun x : ℕ → A ↦ x) = fun u : List A ↦ u := by
  funext u
  cases u with
  | nil => rfl
  | cons a u => exact WordInf.omegaTake_omegaPrepend (a :: u) (fun _ ↦ a)

/-- For an $\omega$-sequential function $\zeta$, `omegaPrefixMap ζ n u` agrees with `inducedSeq ζ`
on the underlying list `u.1`. -/
theorem IsOmegaSequential.omegaPrefixMap_val_eq_inducedSeq {A B : Type*}
    {ζ : (ℕ → A) → (ℕ → B)} (hζ : IsOmegaSequential ζ) {n : ℕ} (u : List.Vector A n) :
    (omegaPrefixMap ζ n u).1 = inducedSeq ζ u.1 := by
  by_cases hA : Nonempty A
  · rw [hζ.omegaPrefixMap_val u (fun _ ↦ Classical.choice hA),
      hζ.inducedSeq_eq_omegaTake_prepend u.1 (fun _ ↦ Classical.choice hA), u.2]
  · rcases u with ⟨_ | ⟨a, _⟩, rfl⟩
    · simp [omegaPrefixMap, hA]
    · exact False.elim (hA ⟨a⟩)

/-- Every $\omega$-sequential function $\zeta : A^\omega \to B^\omega$ induces a sequential
function $\breve\zeta : A^* \to B^*$. -/
theorem IsOmegaSequential.isSequential_inducedSeq {A B : Type*}
    {ζ : (ℕ → A) → (ℕ → B)} (hζ : IsOmegaSequential ζ) :
    IsSequential (inducedSeq ζ) := by
  rw [isSequential_iff]
  refine ⟨fun u ↦ (length_inducedSeq ζ u).symm, fun u v huv ↦ ?_⟩
  cases v with
  | nil =>
    rw [List.prefix_nil] at huv
    subst huv
    exact List.prefix_rfl
  | cons a v' =>
    have hle : u.length ≤ (a :: v').length := huv.length_le
    obtain ⟨w, hw⟩ := huv
    let c : ℕ → A := fun _ ↦ a
    have hprep : WordInf.omegaPrepend (a :: v') c =
        WordInf.omegaPrepend u (WordInf.omegaPrepend w c) := by
      rw [← hw, WordInf.omegaPrepend_append]
    rw [hζ.inducedSeq_eq_omegaTake_prepend u (WordInf.omegaPrepend w c),
      hζ.inducedSeq_eq_omegaTake_prepend (a :: v') c, hprep]
    exact WordInf.omegaTake_isPrefix_of_le _ hle

/-- If $\zeta : A^\omega \to A^\omega$ is a bijective $\omega$-sequential function over a finite
alphabet $A$, then the induced sequential function $\breve\zeta : A^* \to A^*$ is bijective. -/
theorem IsOmegaSequential.bijective_inducedSeq_of_bijective {A : Type*} [Finite A]
    {ζ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hbij : Function.Bijective ζ) :
    Function.Bijective (inducedSeq ζ) := by
  refine ⟨fun u v huv ↦ ?_, fun v ↦ ?_⟩
  · have hlen : v.length = u.length := by
      rw [← length_inducedSeq ζ v, ← huv, length_inducedSeq]
    have hvec : omegaPrefixMap ζ u.length ⟨u, rfl⟩ = omegaPrefixMap ζ u.length ⟨v, hlen⟩ := by
      apply Subtype.ext
      rw [hζ.omegaPrefixMap_val_eq_inducedSeq ⟨u, rfl⟩,
        hζ.omegaPrefixMap_val_eq_inducedSeq ⟨v, hlen⟩]
      exact huv
    exact congrArg Subtype.val ((hζ.bijective_omegaPrefixMap hbij u.length).injective hvec)
  · obtain ⟨u, hu⟩ := (hζ.bijective_omegaPrefixMap hbij v.length).surjective ⟨v, rfl⟩
    refine ⟨u.1, ?_⟩
    rw [← hζ.omegaPrefixMap_val_eq_inducedSeq u, hu]

/-- If $\zeta : A^\omega \to A^\omega$ is a bijective $\omega$-sequential function over a finite
alphabet $A$, then the induced function $\breve\zeta$ is an automorphism of $\mathcal{T}_A$. -/
theorem IsOmegaSequential.isTreeAut_inducedSeq_of_bijective {A : Type*} [Finite A]
    {ζ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hbij : Function.Bijective ζ) :
    IsTreeAut (inducedSeq ζ) :=
  ⟨(isSequential_iff_isTreeEnd _).mp hζ.isSequential_inducedSeq,
    hζ.bijective_inducedSeq_of_bijective hbij⟩

/-- Bundled rooted tree automorphism in `TreeAut A` induced by a bijective $\omega$-sequential
function $\zeta : A^\omega \to A^\omega$ over a finite alphabet $A$. -/
noncomputable def IsOmegaSequential.toTreeAut {A : Type*} [Finite A]
    {ζ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hbij : Function.Bijective ζ) :
    TreeAut A :=
  ⟨Equiv.ofBijective (inducedSeq ζ) (hζ.bijective_inducedSeq_of_bijective hbij),
    isTreeAut_iff_isTreeAutPerm.mp (hζ.isTreeAut_inducedSeq_of_bijective hbij)⟩

/-- Definitional unfolding of `IsOmegaSequential.toTreeAut`. -/
theorem IsOmegaSequential.toTreeAut_def {A : Type*} [Finite A]
    {ζ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hbij : Function.Bijective ζ) :
    hζ.toTreeAut hbij =
      ⟨Equiv.ofBijective (inducedSeq ζ) (hζ.bijective_inducedSeq_of_bijective hbij),
        isTreeAut_iff_isTreeAutPerm.mp (hζ.isTreeAut_inducedSeq_of_bijective hbij)⟩ := rfl

/-- Evaluating `hζ.toTreeAut hbij` on a finite word `u` gives `inducedSeq ζ u`. -/
@[simp, grind =]
theorem IsOmegaSequential.toTreeAut_apply {A : Type*} [Finite A]
    {ζ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hbij : Function.Bijective ζ)
    (u : List A) : hζ.toTreeAut hbij u = inducedSeq ζ u := rfl

/-- Remainder compatibility $(\breve\zeta)_u = \breve{\zeta_u}$ between `sequentialRemainder` and
`omegaRemainder` under `inducedSeq`. -/
theorem IsOmegaSequential.sequentialRemainder_inducedSeq {A B : Type*}
    {ζ : (ℕ → A) → (ℕ → B)} (hζ : IsOmegaSequential ζ) (u : List A) :
    sequentialRemainder (inducedSeq ζ) u = inducedSeq (TreeAut.omegaRemainder ζ u) := by
  funext v
  cases v with
  | nil =>
    rw [hζ.isSequential_inducedSeq.sequentialRemainder_apply_nil, inducedSeq_nil]
  | cons a v' =>
    let c : ℕ → A := fun _ ↦ a
    apply List.append_cancel_left (as := inducedSeq ζ u)
    rw [← hζ.isSequential_inducedSeq.apply_append u (a :: v'),
      hζ.inducedSeq_eq_omegaTake_prepend (u ++ (a :: v')) c, WordInf.omegaPrepend_append,
      hζ.apply_omegaPrepend u (WordInf.omegaPrepend (a :: v') c), List.length_append]
    have hadd := WordInf.omegaTake_omegaPrepend_add (omegaPrefixMap ζ u.length ⟨u, rfl⟩).1
      (TreeAut.omegaRemainder ζ u (WordInf.omegaPrepend (a :: v') c)) (a :: v').length
    rw [(omegaPrefixMap ζ u.length ⟨u, rfl⟩).2] at hadd
    rw [hadd, hζ.omegaPrefixMap_val_eq_inducedSeq ⟨u, rfl⟩,
      (hζ.omegaRemainder u).inducedSeq_eq_omegaTake_prepend (a :: v') c]

/-- Infinite-word map $\hat f : A^\omega \to B^\omega$ induced by a sequential function
$f : A^* \to B^*$, sending $x$ at index $n$ to the last letter of $f(x[0, n + 1))$. -/
def IsSequential.inducedOmegaSeq {A B : Type*} {f : List A → List B} (hf : IsSequential f)
    (x : ℕ → A) : ℕ → B :=
  fun n ↦ (f (WordInf.omegaTake x (n + 1)))[n]'(by
    rw [hf.length_apply, WordInf.length_omegaTake]
    omega)

/-- Definitional unfolding of `IsSequential.inducedOmegaSeq`. -/
theorem IsSequential.inducedOmegaSeq_def {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) (x : ℕ → A) :
    hf.inducedOmegaSeq x = fun n ↦ (f (WordInf.omegaTake x (n + 1)))[n]'(by
      rw [hf.length_apply, WordInf.length_omegaTake]
      omega) := rfl

/-- Pointwise evaluation of `IsSequential.inducedOmegaSeq`. -/
@[simp, grind =]
theorem IsSequential.inducedOmegaSeq_apply {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) (x : ℕ → A) (n : ℕ) :
    hf.inducedOmegaSeq x n = (f (WordInf.omegaTake x (n + 1)))[n]'(by
      rw [hf.length_apply, WordInf.length_omegaTake]
      omega) := rfl

private theorem list_take_append_getElem {B : Type*} (l : List B) (n : ℕ)
    (hl : l.length = n + 1) :
    l.take n ++ [l[n]'(by omega)] = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi₁ hi₂
    by_cases hin : i < n
    · rw [List.getElem_append_left (by simp [hl, hin])]
      simp
    · have hieq : i = n := by omega
      subst hieq
      simp

/-- Every length-$n$ prefix of $\hat f(x)$ equals $f(x[0, n))$. -/
@[simp, grind =]
theorem IsSequential.omegaTake_inducedOmegaSeq {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) (x : ℕ → A) (n : ℕ) :
    WordInf.omegaTake (hf.inducedOmegaSeq x) n = f (WordInf.omegaTake x n) := by
  induction n with
  | zero => simp [hf.apply_nil]
  | succ n ih =>
    rw [WordInf.omegaTake_succ, ih, hf.inducedOmegaSeq_apply]
    have hpref : f (WordInf.omegaTake x n) <+: f (WordInf.omegaTake x (n + 1)) :=
      hf.isPrefix (WordInf.omegaTake_isPrefix_of_le x (Nat.le_succ n))
    have hlen_n : (f (WordInf.omegaTake x n)).length = n := by
      rw [hf.length_apply, WordInf.length_omegaTake]
    rw [List.prefix_iff_eq_take, hlen_n] at hpref
    rw [hpref]
    exact list_take_append_getElem (f (WordInf.omegaTake x (n + 1))) n
      (by rw [hf.length_apply, WordInf.length_omegaTake])

/-- In the prefix ultrametric on `WordInf B`, the finite approximations `f (x[0, n))` converge to
`WordInf.infinite (hf.inducedOmegaSeq x)` as $n \to \infty$. -/
theorem IsSequential.tendsto_finite_inducedOmegaSeq {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) (x : ℕ → A) :
    Filter.Tendsto (fun n : ℕ ↦ WordInf.finite (f (WordInf.omegaTake x n)))
      Filter.atTop (nhds (WordInf.infinite (hf.inducedOmegaSeq x))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hne : WordInf.finite (f (WordInf.omegaTake x n)) ≠
      WordInf.infinite (hf.inducedOmegaSeq x) := by simp
  have hu : WordInf.omegaTake (hf.inducedOmegaSeq x) n ∈
      (WordInf.finite (f (WordInf.omegaTake x n))).prefixSet ∩
        (WordInf.infinite (hf.inducedOmegaSeq x)).prefixSet := by
    simp [hf.length_apply]
  have hlen_le : n ≤ WordInf.maxCommonPrefixLen _ _ hne := by
    have hmem : n ∈ WordInf.commonPrefixLenSet
        (WordInf.finite (f (WordInf.omegaTake x n)))
        (WordInf.infinite (hf.inducedOmegaSeq x)) := by
      rw [WordInf.commonPrefixLenSet_def]
      exact ⟨WordInf.omegaTake (hf.inducedOmegaSeq x) n, hu, WordInf.length_omegaTake _ _⟩
    exact (WordInf.isGreatest_maxCommonPrefixLen hne).2 hmem
  have hdist_le : dist (WordInf.finite (f (WordInf.omegaTake x n)))
      (WordInf.infinite (hf.inducedOmegaSeq x)) ≤ (1 / 2 : ℝ) ^ n := by
    rw [WordInf.dist_of_ne hne]
    have hpow : (2 : ℝ) ^ (-(WordInf.maxCommonPrefixLen _ _ hne : ℤ)) ≤
        (2 : ℝ) ^ (-((n : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    refine hpow.trans_eq ?_
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact hdist_le.trans_lt (hpow_le.trans_lt hN)

/-- Every sequential function $f : A^* \to B^*$ induces an $\omega$-sequential function
$\hat f : A^\omega \to B^\omega$. -/
theorem IsSequential.isOmegaSequential_inducedOmegaSeq {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) : IsOmegaSequential hf.inducedOmegaSeq := by
  intro u x y hu
  rw [Set.mem_inter_iff, WordInf.mem_prefixSet_infinite_iff,
    WordInf.mem_prefixSet_infinite_iff] at hu
  rw [hf.omegaTake_inducedOmegaSeq, hf.omegaTake_inducedOmegaSeq, hu.1, hu.2]

/-- Roundtrip identity $\breve{\hat f} = f$ for every sequential function $f : A^* \to B^*$. -/
@[simp, grind =]
theorem IsSequential.inducedSeq_inducedOmegaSeq {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) : inducedSeq hf.inducedOmegaSeq = f := by
  funext u
  cases u with
  | nil => simp [hf.apply_nil]
  | cons a u' => rw [inducedSeq_cons, hf.omegaTake_inducedOmegaSeq, WordInf.omegaTake_omegaPrepend]

/-- Roundtrip identity $\widehat{\breve\zeta} = \zeta$ for every $\omega$-sequential function
$\zeta : A^\omega \to B^\omega$. -/
@[simp, grind =]
theorem IsOmegaSequential.inducedOmegaSeq_inducedSeq {A B : Type*}
    {ζ : (ℕ → A) → (ℕ → B)} (hζ : IsOmegaSequential ζ) :
    hζ.isSequential_inducedSeq.inducedOmegaSeq = ζ := by
  funext x
  apply WordInf.ext_omegaTake
  intro n
  rw [IsSequential.omegaTake_inducedOmegaSeq,
    hζ.inducedSeq_eq_omegaTake_prepend (WordInf.omegaTake x n) (fun k ↦ x (k + n)),
    WordInf.omegaPrepend_omegaTake_drop, WordInf.length_omegaTake]

/-- `inducedOmegaSeq` commutes with composition of sequential functions. -/
theorem IsSequential.inducedOmegaSeq_comp {A B C : Type*} {f : List A → List B}
    {g : List B → List C} (hf : IsSequential f) (hg : IsSequential g) :
    (hg.comp hf).inducedOmegaSeq = hg.inducedOmegaSeq ∘ hf.inducedOmegaSeq := by
  funext x
  apply WordInf.ext_omegaTake
  intro n
  simp

/-- `inducedSeq` commutes with composition of $\omega$-sequential functions. -/
theorem IsOmegaSequential.inducedSeq_comp {A B C : Type*} {ζ : (ℕ → A) → (ℕ → B)}
    {ξ : (ℕ → B) → (ℕ → C)} (hζ : IsOmegaSequential ζ) (hξ : IsOmegaSequential ξ) :
    inducedSeq (ξ ∘ ζ) = inducedSeq ξ ∘ inducedSeq ζ := by
  conv_lhs => rw [← hζ.inducedOmegaSeq_inducedSeq, ← hξ.inducedOmegaSeq_inducedSeq,
    ← IsSequential.inducedOmegaSeq_comp]
  rw [IsSequential.inducedSeq_inducedOmegaSeq]

/-- `inducedOmegaSeq` intertwines `omegaRemainder` with `sequentialRemainder`. -/
theorem IsSequential.omegaRemainder_inducedOmegaSeq {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) (u : List A) :
    omegaRemainder hf.inducedOmegaSeq u = (hf.sequentialRemainder u).inducedOmegaSeq := by
  have h1 := (hf.isOmegaSequential_inducedOmegaSeq.omegaRemainder u).inducedOmegaSeq_inducedSeq
  have h2 := hf.isOmegaSequential_inducedOmegaSeq.sequentialRemainder_inducedSeq u
  simp only [hf.inducedSeq_inducedOmegaSeq] at h2
  rw [← h1]
  congr 1
  exact h2.symm

/-! ### 4. Mealy Machine Infinite-Word Agreement and Subgroup Isomorphisms -/

namespace MealyMachine

variable {Q A : Type*} [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]

/-- The $\omega$-sequential map induced by `M.evalWord q` equals `M.evalInf q`. -/
@[simp, grind =]
theorem inducedOmegaSeq_evalWord (M : MealyMachine Q A) (q : Q) :
    (M.isSequential_evalWord q).inducedOmegaSeq = M.evalInf q := by
  funext x
  apply WordInf.ext_omegaTake
  intro n
  rw [IsSequential.omegaTake_inducedOmegaSeq, M.omegaTake_evalInf]

/-- The sequential map induced by `M.evalInf q` equals `M.evalWord q`. -/
@[simp, grind =]
theorem inducedSeq_evalInf (M : MealyMachine Q A) (q : Q) :
    inducedSeq (M.evalInf q) = M.evalWord q := by
  rw [← M.inducedOmegaSeq_evalWord q, IsSequential.inducedSeq_inducedOmegaSeq]

/-- Every infinite-word evaluation `M.evalInf q` of a Mealy machine is $\omega$-sequential. -/
theorem isOmegaSequential_evalInf (M : MealyMachine Q A) (q : Q) :
    IsOmegaSequential (M.evalInf q) := by
  rw [← M.inducedOmegaSeq_evalWord q]
  exact (M.isSequential_evalWord q).isOmegaSequential_inducedOmegaSeq

/-- Remainder of `M.evalInf q` along a finite word `u` equals `M.evalInf (M.stepWord q u)`. -/
@[simp, grind =]
theorem omegaRemainder_evalInf (M : MealyMachine Q A) (q : Q) (u : List A) :
    omegaRemainder (M.evalInf q) u = M.evalInf (M.stepWord q u) := by
  have hseq : sequentialRemainder (M.evalWord q) u = M.evalWord (M.stepWord q u) := by
    funext v
    rw [sequentialRemainder_def, M.evalWord_append, List.drop_left' (M.length_evalWord q u)]
  rw [← M.inducedOmegaSeq_evalWord q, IsSequential.omegaRemainder_inducedOmegaSeq,
    ← M.inducedOmegaSeq_evalWord (M.stepWord q u)]
  congr 1

/-- Uniqueness of `M.evalInf`: any state-indexed family $\varphi : Q \to A^\omega \to A^\omega$
satisfying $\varphi_q(r x) = (q * r)\,\varphi_{q \circ r}(x)$ for all states $q$, letters $r$, and
infinite words $x$ agrees identically with `M.evalInf`. -/
theorem eq_evalInf_of_apply_singleton_prepend (M : MealyMachine Q A)
    {φ : Q → (ℕ → A) → (ℕ → A)}
    (hφ : ∀ (q : Q) (r : A) (x : ℕ → A),
      φ q (WordInf.omegaPrepend [r] x) =
        WordInf.omegaPrepend [M.out q r] (φ (M.step q r) x))
    (q : Q) (x : ℕ → A) : φ q x = M.evalInf q x := by
  apply WordInf.ext_omegaTake
  intro n
  rw [M.omegaTake_evalInf]
  induction n generalizing q x with
  | zero => simp
  | succ n ih =>
    have hx : WordInf.omegaPrepend [x 0] (fun k ↦ x (k + 1)) = x := by
      have h1 : WordInf.omegaTake x 1 = [x 0] := by simp
      simpa [h1] using WordInf.omegaPrepend_omegaTake_drop x 1
    have htake : WordInf.omegaTake x (n + 1) = x 0 :: WordInf.omegaTake (fun k ↦ x (k + 1)) n := by
      conv_lhs => rw [← hx]
      have h1n' : n + 1 = ([x 0]).length + n := Nat.add_comm n 1
      conv_lhs => rw [h1n', WordInf.omegaTake_omegaPrepend_add]
      rfl
    conv_lhs => rw [← hx, hφ q (x 0) (fun k ↦ x (k + 1))]
    have h1n : n + 1 = ([M.out q (x 0)]).length + n := Nat.add_comm n 1
    conv_lhs => rw [h1n, WordInf.omegaTake_omegaPrepend_add]
    rw [ih (M.step q (x 0)) (fun k ↦ x (k + 1)), htake, M.evalWord_cons, List.singleton_append]

end MealyMachine

/-- Subgroup of `Equiv.Perm (ℕ → A)` consisting of all $\omega$-sequential permutations of
$A^\omega$ over a finite alphabet $A$. -/
def omegaAutSubgroup (A : Type*) [Finite A] : Subgroup (Equiv.Perm (ℕ → A)) where
  carrier := {ζ : Equiv.Perm (ℕ → A) | IsOmegaSequential ζ}
  one_mem' := IsOmegaSequential.id
  mul_mem' {_ _} h₁ h₂ := h₂.comp h₁
  inv_mem' {ζ} hζ := by
    have hsymm := (hζ.symm_of_bijective ζ.bijective).1
    have heq : ⇑(Equiv.ofBijective (⇑ζ) ζ.bijective).symm = ⇑ζ⁻¹ := by
      funext x
      exact ζ.injective (by simp)
    rwa [heq] at hsymm

/-- Definitional unfolding of `TreeAut.omegaAutSubgroup`. -/
theorem omegaAutSubgroup_def (A : Type*) [Finite A] :
    (omegaAutSubgroup A : Set (Equiv.Perm (ℕ → A))) =
      {ζ : Equiv.Perm (ℕ → A) | IsOmegaSequential ζ} := rfl

/-- Membership in `TreeAut.omegaAutSubgroup A` holds iff the permutation is $\omega$-sequential. -/
@[simp, grind =]
theorem mem_omegaAutSubgroup_iff {A : Type*} [Finite A] {ζ : Equiv.Perm (ℕ → A)} :
    ζ ∈ omegaAutSubgroup A ↔ IsOmegaSequential ζ := Iff.rfl

/-- Every rooted tree automorphism permutation `IsTreeAutPerm g` is a sequential function. -/
theorem isSequential_of_isTreeAutPerm {A : Type*} {g : Equiv.Perm (List A)}
    (hg : IsTreeAutPerm g) : IsSequential g := by
  rw [isTreeAutPerm_iff] at hg
  rw [isSequential_iff]
  exact ⟨fun u ↦ (hg.1 u).symm, hg.2⟩

/-- Every bundled rooted tree automorphism `g : TreeAut A` is a sequential function. -/
theorem isSequential {A : Type*} (g : TreeAut A) : IsSequential g := by
  rw [isSequential_iff]
  exact ⟨fun u ↦ (g.length_apply u).symm, fun _ _ h ↦ g.isPrefix_apply h⟩

/-- Permutation of `ℕ → A` induced by a rooted tree automorphism permutation `g` of `List A`. -/
def toOmegaPermOfMemTreeAutSubgroup {A : Type*} (g : treeAutSubgroup A) :
    Equiv.Perm (ℕ → A) where
  toFun := (isSequential_of_isTreeAutPerm (mem_treeAutSubgroup_iff.mp g.2)).inducedOmegaSeq
  invFun :=
    (isSequential_of_isTreeAutPerm
      (mem_treeAutSubgroup_iff.mp ((treeAutSubgroup A).inv_mem g.2))).inducedOmegaSeq
  left_inv x := by
    apply WordInf.ext_omegaTake
    intro n
    simp
  right_inv x := by
    apply WordInf.ext_omegaTake
    intro n
    simp

/-- Evaluating `toOmegaPermOfMemTreeAutSubgroup g` agrees with `inducedOmegaSeq`. -/
@[simp, grind =]
theorem toOmegaPermOfMemTreeAutSubgroup_apply {A : Type*} (g : treeAutSubgroup A) (x : ℕ → A) :
    toOmegaPermOfMemTreeAutSubgroup g x =
      (isSequential_of_isTreeAutPerm (mem_treeAutSubgroup_iff.mp g.2)).inducedOmegaSeq x := rfl

/-- Permutation of `List A` induced by an $\omega$-sequential permutation of `ℕ → A` over a finite
alphabet $A$. -/
def toListPermOfMemOmegaAutSubgroup {A : Type*} [Finite A] (ζ : omegaAutSubgroup A) :
    Equiv.Perm (List A) where
  toFun := inducedSeq ζ.1
  invFun := inducedSeq (ζ.1⁻¹ : Equiv.Perm (ℕ → A))
  left_inv u := by
    have h := ζ.2.inducedSeq_comp ((omegaAutSubgroup A).inv_mem ζ.2)
    have h1 := congrFun h u
    simp only [Function.comp_apply] at h1
    rw [← h1]
    have hcomp : ((ζ.1⁻¹ : Equiv.Perm (ℕ → A)) ∘ ⇑ζ.1) = fun x ↦ x := by
      funext x
      simp
    rw [hcomp, inducedSeq_id]
  right_inv u := by
    have h := ((omegaAutSubgroup A).inv_mem ζ.2).inducedSeq_comp ζ.2
    have h1 := congrFun h u
    simp only [Function.comp_apply] at h1
    rw [← h1]
    have hcomp : (⇑ζ.1 ∘ (ζ.1⁻¹ : Equiv.Perm (ℕ → A))) = fun x ↦ x := by
      funext x
      simp
    rw [hcomp, inducedSeq_id]

/-- Evaluating `toListPermOfMemOmegaAutSubgroup ζ` on `u` gives `inducedSeq ζ.1 u`. -/
@[simp, grind =]
theorem toListPermOfMemOmegaAutSubgroup_apply {A : Type*} [Finite A]
    (ζ : omegaAutSubgroup A) (u : List A) :
    toListPermOfMemOmegaAutSubgroup ζ u = inducedSeq ζ.1 u := rfl

/-- Canonical group isomorphism `(treeAutSubgroup A)ᵐᵒᵖ ≃* (omegaAutSubgroup A)ᵐᵒᵖ` over a finite
alphabet $A$, transporting postfix tree automorphisms on $A^*$ to postfix $\omega$-sequential
permutations on $A^\omega$ via `inducedOmegaSeq` and `inducedSeq`. -/
def permListToOmegaSubgroupMulEquiv (A : Type*) [Finite A] :
    (treeAutSubgroup A)ᵐᵒᵖ ≃* (omegaAutSubgroup A)ᵐᵒᵖ where
  toFun x := MulOpposite.op
    ⟨toOmegaPermOfMemTreeAutSubgroup x.unop,
      (isSequential_of_isTreeAutPerm
        (mem_treeAutSubgroup_iff.mp x.unop.2)).isOmegaSequential_inducedOmegaSeq⟩
  invFun y := MulOpposite.op
    ⟨toListPermOfMemOmegaAutSubgroup y.unop, by
      rw [mem_treeAutSubgroup_iff, ← isTreeAut_iff_isTreeAutPerm]
      have hfun : ⇑(toListPermOfMemOmegaAutSubgroup y.unop) = inducedSeq y.unop.1 := rfl
      rw [isTreeAut_iff, hfun]
      exact ⟨(isSequential_iff_isTreeEnd _).mp y.unop.2.isSequential_inducedSeq,
        (toListPermOfMemOmegaAutSubgroup y.unop).bijective⟩⟩
  left_inv x := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply Equiv.ext
    intro u
    exact congrFun
      (isSequential_of_isTreeAutPerm
        (mem_treeAutSubgroup_iff.mp x.unop.2)).inducedSeq_inducedOmegaSeq
      u
  right_inv y := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact congrFun y.unop.2.inducedOmegaSeq_inducedSeq x
  map_mul' x₁ x₂ := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply Equiv.ext
    intro z
    apply WordInf.ext_omegaTake
    intro n
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, Subgroup.coe_mul, Equiv.Perm.coe_mul,
      Function.comp_apply, toOmegaPermOfMemTreeAutSubgroup_apply,
      IsSequential.omegaTake_inducedOmegaSeq]
    exact IsSequential.omegaTake_inducedOmegaSeq _ z n

/-- Forward evaluation of `permListToOmegaSubgroupMulEquiv A` acts by `inducedOmegaSeq`. -/
@[simp, grind =]
theorem unop_coe_permListToOmegaSubgroupMulEquiv_apply {A : Type*} [Finite A]
    (x : (treeAutSubgroup A)ᵐᵒᵖ) (z : ℕ → A) :
    ((permListToOmegaSubgroupMulEquiv A x).unop : Equiv.Perm (ℕ → A)) z =
      (isSequential_of_isTreeAutPerm (mem_treeAutSubgroup_iff.mp x.unop.2)).inducedOmegaSeq z :=
  rfl

/-- Inverse evaluation of `permListToOmegaSubgroupMulEquiv A` acts by `inducedSeq`. -/
@[simp, grind =]
theorem unop_coe_permListToOmegaSubgroupMulEquiv_symm_apply {A : Type*} [Finite A]
    (y : (omegaAutSubgroup A)ᵐᵒᵖ) (u : List A) :
    (((permListToOmegaSubgroupMulEquiv A).symm y).unop : Equiv.Perm (List A)) u =
      inducedSeq (y.unop : Equiv.Perm (ℕ → A)) u := rfl

/-- Permutation of `ℕ → A` induced by a bundled rooted tree automorphism `g : TreeAut A`. -/
def toOmegaPerm {A : Type*} (g : TreeAut A) : Equiv.Perm (ℕ → A) where
  toFun := (isSequential g).inducedOmegaSeq
  invFun := (isSequential g⁻¹).inducedOmegaSeq
  left_inv x := by
    apply WordInf.ext_omegaTake
    intro n
    simp
  right_inv x := by
    apply WordInf.ext_omegaTake
    intro n
    simp

/-- Evaluating `toOmegaPerm g` on `x` gives `(isSequential g).inducedOmegaSeq x`. -/
@[simp, grind =]
theorem toOmegaPerm_apply {A : Type*} (g : TreeAut A) (x : ℕ → A) :
    toOmegaPerm g x = (isSequential g).inducedOmegaSeq x := rfl

/-- Injective group homomorphism `(TreeAut A)ᵐᵒᵖ →* (Equiv.Perm (ℕ → A))ᵐᵒᵖ` transporting postfix
rooted tree automorphisms to postfix infinite-word permutations over a finite alphabet `A`. -/
def treeAutOppToOmegaPermHom (A : Type*) :
    (TreeAut A)ᵐᵒᵖ →* (Equiv.Perm (ℕ → A))ᵐᵒᵖ where
  toFun g := MulOpposite.op (toOmegaPerm g.unop)
  map_one' := by
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    apply WordInf.ext_omegaTake
    intro n
    simp
  map_mul' g₁ g₂ := by
    apply MulOpposite.unop_injective
    apply Equiv.ext
    intro x
    apply WordInf.ext_omegaTake
    intro n
    simp

/-- Evaluating `(treeAutOppToOmegaPermHom A g).unop` on `x` acts by `inducedOmegaSeq`. -/
@[simp, grind =]
theorem unop_treeAutOppToOmegaPermHom_apply {A : Type*}
    (g : (TreeAut A)ᵐᵒᵖ) (x : ℕ → A) :
    (treeAutOppToOmegaPermHom A g).unop x = (isSequential g.unop).inducedOmegaSeq x := rfl

/-- `treeAutOppToOmegaPermHom A` is injective. -/
theorem treeAutOppToOmegaPermHom_injective (A : Type*) :
    Function.Injective (treeAutOppToOmegaPermHom A) := by
  intro g₁ g₂ h
  apply MulOpposite.unop_injective
  refine _root_.TreeAut.ext fun u ↦ ?_
  have hunop : (treeAutOppToOmegaPermHom A g₁).unop = (treeAutOppToOmegaPermHom A g₂).unop :=
    congrArg MulOpposite.unop h
  have hfun : (isSequential g₁.unop).inducedOmegaSeq = (isSequential g₂.unop).inducedOmegaSeq :=
    funext fun x ↦ congrArg (fun p : Equiv.Perm (ℕ → A) ↦ p x) hunop
  have hseq : inducedSeq (isSequential g₁.unop).inducedOmegaSeq u =
      inducedSeq (isSequential g₂.unop).inducedOmegaSeq u := by
    rw [hfun]
  simpa using hseq

namespace MealyMachine

variable {Q A : Type*} [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]

/-- Permutation of `ℕ → A` induced by state `q : Q` of an invertible Mealy machine `M`. -/
noncomputable def stateOmegaPerm (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    Equiv.Perm (ℕ → A) :=
  toOmegaPerm ((M.toMealyAutomaton hM).toTreeAut q)

/-- Definitional unfolding of `MealyMachine.stateOmegaPerm`. -/
theorem stateOmegaPerm_def (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    M.stateOmegaPerm hM q = toOmegaPerm ((M.toMealyAutomaton hM).toTreeAut q) := rfl

/-- Evaluating `M.stateOmegaPerm hM q` on an infinite word `x` yields `M.evalInf q x`. -/
@[simp, grind =]
theorem stateOmegaPerm_apply (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (x : ℕ → A) :
    M.stateOmegaPerm hM q x = M.evalInf q x := by
  apply WordInf.ext_omegaTake
  intro n
  rw [stateOmegaPerm_def, toOmegaPerm_apply, IsSequential.omegaTake_inducedOmegaSeq,
    M.omegaTake_evalInf]
  exact M.toMealyAutomaton_evalFun hM q (WordInf.omegaTake x n)

/-- Postfix infinite-word automaton group generated by `M.stateOmegaPerm hM q` inside
`(Equiv.Perm (ℕ → A))ᵐᵒᵖ`. -/
noncomputable def omegaAutomatonGroup (M : MealyMachine Q A) (hM : M.IsInvertible) :
    Subgroup (Equiv.Perm (ℕ → A))ᵐᵒᵖ :=
  Subgroup.closure (Set.range fun q : Q ↦ MulOpposite.op (M.stateOmegaPerm hM q))

/-- Definitional unfolding of `MealyMachine.omegaAutomatonGroup`. -/
theorem omegaAutomatonGroup_def (M : MealyMachine Q A) (hM : M.IsInvertible) :
    M.omegaAutomatonGroup hM =
      Subgroup.closure (Set.range fun q : Q ↦ MulOpposite.op (M.stateOmegaPerm hM q)) := rfl

private theorem treeAutOppToOmegaPermHom_toTreeAut (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) :
    treeAutOppToOmegaPermHom A (MulOpposite.op ((M.toMealyAutomaton hM).toTreeAut q)) =
      MulOpposite.op (M.stateOmegaPerm hM q) := rfl

private theorem range_treeAutOpp_to_omegaAutomatonGroup (M : MealyMachine Q A)
    (hM : M.IsInvertible) :
    Set.range (fun y : ((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ ↦
        treeAutOppToOmegaPermHom A (MulOpposite.op y.unop.1)) =
      (M.omegaAutomatonGroup hM : Set (Equiv.Perm (ℕ → A))ᵐᵒᵖ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨⟨g, hg⟩⟩, rfl⟩
    change treeAutOppToOmegaPermHom A (MulOpposite.op g) ∈ M.omegaAutomatonGroup hM
    rw [MealyAutomaton.automatonGroup_def, MealyAutomaton.stateSet_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨q, rfl⟩ := hg
      exact Subgroup.subset_closure ⟨q, rfl⟩
    | one =>
      simp
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      have hop : MulOpposite.op (g₁ * g₂) = MulOpposite.op g₂ * MulOpposite.op g₁ := rfl
      rw [hop, map_mul]
      exact (M.omegaAutomatonGroup hM).mul_mem ih₂ ih₁
    | inv g _ ih =>
      have hop : MulOpposite.op g⁻¹ = (MulOpposite.op g)⁻¹ := rfl
      rw [hop, map_inv]
      exact (M.omegaAutomatonGroup hM).inv_mem ih
  · intro w hw
    change w ∈ M.omegaAutomatonGroup hM at hw
    rw [M.omegaAutomatonGroup_def] at hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨q, rfl⟩ := hw
      exact ⟨MulOpposite.op ⟨(M.toMealyAutomaton hM).toTreeAut q,
        (M.toMealyAutomaton hM).toTreeAut_mem_automatonGroup q⟩, rfl⟩
    | one =>
      exact ⟨1, map_one (treeAutOppToOmegaPermHom A)⟩
    | mul w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨y₁, rfl⟩ := ih₁
      obtain ⟨y₂, rfl⟩ := ih₂
      exact ⟨y₁ * y₂,
        map_mul (treeAutOppToOmegaPermHom A) (MulOpposite.op y₁.unop.1)
          (MulOpposite.op y₂.unop.1)⟩
    | inv w _ ih =>
      obtain ⟨y, rfl⟩ := ih
      exact ⟨y⁻¹, map_inv (treeAutOppToOmegaPermHom A) (MulOpposite.op y.unop.1)⟩

/-- Canonical group isomorphism between the finite-word automaton group `M.automatonGroup hM` and
the infinite-word automaton group `M.omegaAutomatonGroup hM`. -/
noncomputable def automatonGroupMulEquivOmega (M : MealyMachine Q A) (hM : M.IsInvertible) :
    M.automatonGroup hM ≃* M.omegaAutomatonGroup hM :=
  let toOmega : ((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ →* M.omegaAutomatonGroup hM :=
    { toFun := fun y ↦ ⟨treeAutOppToOmegaPermHom A (MulOpposite.op y.unop.1), by
        have hmem : treeAutOppToOmegaPermHom A (MulOpposite.op y.unop.1) ∈
            (M.omegaAutomatonGroup hM : Set (Equiv.Perm (ℕ → A))ᵐᵒᵖ) := by
          rw [← range_treeAutOpp_to_omegaAutomatonGroup M hM]
          exact ⟨y, rfl⟩
        exact hmem⟩
      map_one' := Subtype.ext (map_one (treeAutOppToOmegaPermHom A))
      map_mul' := fun y₁ y₂ ↦ Subtype.ext
        (map_mul (treeAutOppToOmegaPermHom A) (MulOpposite.op y₁.unop.1)
          (MulOpposite.op y₂.unop.1)) }
  (M.automatonGroupMulEquivTreeAutOpp hM).trans
    (MulEquiv.ofBijective toOmega ⟨fun y₁ y₂ hy ↦ by
      have h1 : treeAutOppToOmegaPermHom A (MulOpposite.op y₁.unop.1) =
          treeAutOppToOmegaPermHom A (MulOpposite.op y₂.unop.1) :=
        congrArg Subtype.val hy
      have h2 := treeAutOppToOmegaPermHom_injective A h1
      exact MulOpposite.unop_injective (Subtype.ext (MulOpposite.op_injective h2)),
      fun w ↦ by
        have hw : w.1 ∈ (M.omegaAutomatonGroup hM : Set (Equiv.Perm (ℕ → A))ᵐᵒᵖ) := w.2
        rw [← range_treeAutOpp_to_omegaAutomatonGroup M hM] at hw
        obtain ⟨y, hy⟩ := hw
        exact ⟨y, Subtype.ext hy⟩⟩)

/-- `M.automatonGroupMulEquivOmega hM` maps each finite-word state generator to the corresponding
infinite-word state generator. -/
@[simp]
theorem automatonGroupMulEquivOmega_gen (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    M.automatonGroupMulEquivOmega hM
        ⟨MulOpposite.op (M.statePerm hM q), Subgroup.subset_closure ⟨q, rfl⟩⟩ =
      ⟨MulOpposite.op (M.stateOmegaPerm hM q), Subgroup.subset_closure ⟨q, rfl⟩⟩ := by
  ext1
  change treeAutOppToOmegaPermHom A
      (MulOpposite.op ((M.automatonGroupMulEquivTreeAutOpp hM
        ⟨MulOpposite.op (M.statePerm hM q), Subgroup.subset_closure ⟨q, rfl⟩⟩).unop.1)) =
    MulOpposite.op (M.stateOmegaPerm hM q)
  rw [M.automatonGroupMulEquivTreeAutOpp_gen hM q]
  rfl

end MealyMachine

end TreeEndomorphismsAndCorrespondence

/-! ### 5. Finite-State $\omega$-Sequential Functions -/

section FiniteStateOmega

/-- The set $Q_\zeta = \{\zeta_u \mid u \in A^*\}$ of all remainders of an infinite-word map
$\zeta : A^\omega \to B^\omega$. -/
def omegaStateSet {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) : Set ((ℕ → A) → (ℕ → B)) :=
  Set.range (omegaRemainder ζ)

/-- Definitional unfolding of `TreeAut.omegaStateSet`. -/
theorem omegaStateSet_def {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) :
    omegaStateSet ζ = Set.range (omegaRemainder ζ) := rfl

/-- Membership in `TreeAut.omegaStateSet ζ`. -/
@[simp, grind =]
theorem mem_omegaStateSet_iff {A B : Type*} {ζ ξ : (ℕ → A) → (ℕ → B)} :
    ξ ∈ omegaStateSet ζ ↔ ∃ u : List A, omegaRemainder ζ u = ξ := Iff.rfl

/-- Every mapping $\zeta$ belongs to its own remainder set $Q_\zeta$ via the empty word `[]`. -/
theorem self_mem_omegaStateSet {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) :
    ζ ∈ omegaStateSet ζ :=
  ⟨[], omegaRemainder_nil ζ⟩

/-- Every remainder `omegaRemainder ζ u` belongs to `omegaStateSet ζ`. -/
theorem omegaRemainder_mem_omegaStateSet {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) (u : List A) :
    omegaRemainder ζ u ∈ omegaStateSet ζ :=
  ⟨u, rfl⟩

/-- A mapping $\zeta : A^\omega \to B^\omega$ is a finite-state $\omega$-sequential function if it
is $\omega$-sequential and its set of remainders `omegaStateSet ζ` is finite. -/
def IsFiniteStateOmega {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) : Prop :=
  IsOmegaSequential ζ ∧ (omegaStateSet ζ).Finite

/-- Definitional unfolding of `TreeAut.IsFiniteStateOmega`. -/
theorem isFiniteStateOmega_def {A B : Type*} (ζ : (ℕ → A) → (ℕ → B)) :
    IsFiniteStateOmega ζ = (IsOmegaSequential ζ ∧ (omegaStateSet ζ).Finite) := rfl

/-- Characterization of `TreeAut.IsFiniteStateOmega`. -/
@[simp, grind =]
theorem isFiniteStateOmega_iff {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)} :
    IsFiniteStateOmega ζ ↔ IsOmegaSequential ζ ∧ (omegaStateSet ζ).Finite := Iff.rfl

/-- Underlying $\omega$-sequentiality of a finite-state $\omega$-sequential function. -/
theorem IsFiniteStateOmega.isOmegaSequential {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)}
    (hζ : IsFiniteStateOmega ζ) : IsOmegaSequential ζ := hζ.1

/-- Finiteness of the remainder set of a finite-state $\omega$-sequential function. -/
theorem IsFiniteStateOmega.finite_omegaStateSet {A B : Type*} {ζ : (ℕ → A) → (ℕ → B)}
    (hζ : IsFiniteStateOmega ζ) : (omegaStateSet ζ).Finite := hζ.2

/-- An $\omega$-sequential function $\zeta$ is finite-state if and only if its induced sequential
function $\breve\zeta$ is a restricted sequential function. -/
theorem IsOmegaSequential.isRestrictedSequential_inducedSeq_iff {A B : Type*}
    {ζ : (ℕ → A) → (ℕ → B)} (hζ : IsOmegaSequential ζ) :
    IsRestrictedSequential (inducedSeq ζ) ↔ IsFiniteStateOmega ζ := by
  have himg : sequentialStateSet (inducedSeq ζ) = inducedSeq '' omegaStateSet ζ := by
    ext g
    simp only [mem_sequentialStateSet_iff, Set.mem_image, mem_omegaStateSet_iff]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨TreeAut.omegaRemainder ζ u, ⟨u, rfl⟩, (hζ.sequentialRemainder_inducedSeq u).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, hζ.sequentialRemainder_inducedSeq u⟩
  have hinj : Set.InjOn inducedSeq (omegaStateSet ζ) := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv
    rw [← (hζ.omegaRemainder u).inducedOmegaSeq_inducedSeq,
      ← (hζ.omegaRemainder v).inducedOmegaSeq_inducedSeq]
    congr 1
  rw [isRestrictedSequential_iff, isFiniteStateOmega_iff, himg, Set.finite_image_iff hinj]
  exact ⟨fun ⟨_, hfin⟩ ↦ ⟨hζ, hfin⟩, fun ⟨_, hfin⟩ ↦ ⟨hζ.isSequential_inducedSeq, hfin⟩⟩

/-- Closure criterion for the remainder set $Q_\zeta$: if $\zeta \in Q \subseteq Q_\zeta$ and $Q$
is closed under single-letter remainders $\xi \mapsto \xi_{[a]}$ for all $a \in A$, then
$Q = Q_\zeta$. -/
theorem eq_omegaStateSet_of_mem_of_forall_singleton {A B : Type*}
    {ζ : (ℕ → A) → (ℕ → B)} {Q : Set ((ℕ → A) → (ℕ → B))}
    (hζQ : ζ ∈ Q) (hQsub : Q ⊆ omegaStateSet ζ)
    (hstep : ∀ (a : A), ∀ ξ ∈ Q, omegaRemainder ξ [a] ∈ Q) :
    Q = omegaStateSet ζ := by
  refine Set.Subset.antisymm hQsub ?_
  rintro _ ⟨w, rfl⟩
  induction w using List.reverseRecOn with
  | nil => simpa using hζQ
  | append_singleton w a ih =>
    rw [omegaRemainder_append]
    exact hstep a (omegaRemainder ζ w) ih

/-- Every infinite-word state evaluation `M.evalInf q` of a Mealy machine is a finite-state
$\omega$-sequential function. -/
theorem MealyMachine.isFiniteStateOmega_evalInf {Q A : Type*} [Finite Q] [Nonempty Q]
    [Finite A] [Nonempty A] (M : MealyMachine Q A) (q : Q) :
    IsFiniteStateOmega (M.evalInf q) := by
  refine ⟨M.isOmegaSequential_evalInf q, (Set.finite_range M.evalInf).subset ?_⟩
  rintro _ ⟨u, rfl⟩
  exact ⟨M.stepWord q u, (M.omegaRemainder_evalInf q u).symm⟩

/-- The infinite-word permutation induced by the binary odometer `TreeAut.Fin2.odometer` is
non-identity and belongs to `omegaAutSubgroup (Fin 2)`. -/
theorem Fin2.toOmegaPerm_odometer_ne_one :
    toOmegaPerm _root_.TreeAut.Fin2.odometer ≠ 1 ∧
      toOmegaPerm _root_.TreeAut.Fin2.odometer ∈ omegaAutSubgroup (Fin 2) := by
  refine ⟨fun h ↦ _root_.TreeAut.Fin2.odometer_ne_one ?_,
    (isSequential _root_.TreeAut.Fin2.odometer).isOmegaSequential_inducedOmegaSeq⟩
  have hinj := treeAutOppToOmegaPermHom_injective (Fin 2)
    (a₁ := MulOpposite.op _root_.TreeAut.Fin2.odometer) (a₂ := 1)
  have hop : treeAutOppToOmegaPermHom (Fin 2) (MulOpposite.op _root_.TreeAut.Fin2.odometer) =
      treeAutOppToOmegaPermHom (Fin 2) 1 := by
    rw [map_one]
    exact congrArg MulOpposite.op h
  exact MulOpposite.op_injective (hinj hop)

end FiniteStateOmega

end TreeAut

end Papers.arxiv_2202_04107
