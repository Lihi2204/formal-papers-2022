module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Primitive ideals and
   Jacobson's structure spaces of noncommutative semigroups", arXiv:2209.12507,
   https://arxiv.org/abs/2209.12507. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12507.JacobsonTopology
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Non-Quasi-Sober Noetherian Monoid Counterexample (Section 2 Errata)

This module constructs a noncommutative Noetherian monoid
`TruncPermMonoid = TruncSet × Equiv.Perm (Fin 3)` whose Jacobson structure space is not
quasi-sober and has infinitely many minimal primitive ideals. This simultaneously refutes four
unconditional claims in Section 2 of Amartya Goswami, *Primitive ideals and Jacobson's structure
spaces of noncommutative semigroups* (`arXiv:2209.12507`):

- Lemma `\label{lemprime}` (lines 204–206)
- Proposition (lines 214–216)
- Proposition `\label{thmirre}` (lines 224–226, in both directions)
- Corollary (lines 244–246)

## Main declarations

- `Papers.arxiv_2209_12507.IsTruncSet`, `Papers.arxiv_2209_12507.TruncSet`
- `Papers.arxiv_2209_12507.TruncPermMonoid`
- `Papers.arxiv_2209_12507.truncPermMonoid_noncommutative`
- `Papers.arxiv_2209_12507.truncPermMonoid_isNoetherian`
- `Papers.arxiv_2209_12507.truncPermPrimeIdeal`, `Papers.arxiv_2209_12507.truncPermPrim`
- `Papers.arxiv_2209_12507.erratum_lemprime_and_genericPoint_false`
- `Papers.arxiv_2209_12507.erratum_thmirre_forward_false`
- `Papers.arxiv_2209_12507.erratum_thmirre_reverse_false`
- `Papers.arxiv_2209_12507.erratum_minimalPrimitive_infinite_noetherian`

## Source correspondence

- `main.tex` (`arXiv:2209.12507`), Section 2 (lines 204–253), and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_12507

open Set

/-! ### 1. The Monoid `TruncSet` and Noncommutative Product `TruncPermMonoid` -/

/-- A finite subset of $\mathbb{N}$ is a *truncated segment* if it is either an initial segment
$\{0, \dots, k - 1\}$ or an initial segment with a single element removed. -/
def IsTruncSet (A : Finset ℕ) : Prop :=
  (∃ k : ℕ, A = Finset.range k) ∨ (∃ k i : ℕ, i < k ∧ A = (Finset.range k).erase i)

/-- The commutative monoid of truncated segments of $\mathbb{N}$ under set union. -/
structure TruncSet where
  /-- Underlying finite set of natural numbers. -/
  carrier : Finset ℕ
  /-- Witness that `carrier` is an initial segment or a punctured initial segment. -/
  isTrunc : IsTruncSet carrier

@[ext]
theorem TruncSet.ext {A B : TruncSet} (h : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  congr

private theorem isTruncSet_union_range_erase {k m i : ℕ} (hi : i < m) :
    IsTruncSet (Finset.range k ∪ (Finset.range m).erase i) := by
  by_cases hik : i < k
  · left
    refine ⟨max k m, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_erase]
    omega
  · right
    refine ⟨m, i, hi, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_erase]
    omega

private theorem isTruncSet_union_erase_erase {k m i j : ℕ} (hi : i < k) (hj : j < m) :
    IsTruncSet ((Finset.range k).erase i ∪ (Finset.range m).erase j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hjk : j < k
    · left
      refine ⟨max k m, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_range]
      omega
    · right
      refine ⟨m, j, hj, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_range]
      omega
  · right
    refine ⟨max k m, i, lt_max_of_lt_left hi, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_range]
    omega
  · by_cases him : i < m
    · left
      refine ⟨max k m, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_range]
      omega
    · right
      refine ⟨k, i, hi, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_range]
      omega

private theorem isTruncSet_union {A B : Finset ℕ} (hA : IsTruncSet A) (hB : IsTruncSet B) :
    IsTruncSet (A ∪ B) := by
  rcases hA with ⟨k, rfl⟩ | ⟨k, i, hi, rfl⟩
  · rcases hB with ⟨m, rfl⟩ | ⟨m, j, hj, rfl⟩
    · left
      refine ⟨max k m, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_range]
      omega
    · exact isTruncSet_union_range_erase hj
  · rcases hB with ⟨m, rfl⟩ | ⟨m, j, hj, rfl⟩
    · rw [Finset.union_comm]
      exact isTruncSet_union_range_erase hi
    · exact isTruncSet_union_erase_erase hi hj

/-- Commutative monoid structure on `TruncSet` with multiplication given by union and identity
`∅ = Finset.range 0`. -/
instance TruncSet.instCommMonoid : CommMonoid TruncSet where
  mul A B := ⟨A.carrier ∪ B.carrier, by exact isTruncSet_union A.isTrunc B.isTrunc⟩
  mul_assoc A B C := TruncSet.ext (Finset.union_assoc A.carrier B.carrier C.carrier)
  one := ⟨∅, by exact Or.inl ⟨0, rfl⟩⟩
  one_mul A := TruncSet.ext (Finset.empty_union A.carrier)
  mul_one A := TruncSet.ext (Finset.union_empty A.carrier)
  mul_comm A B := TruncSet.ext (Finset.union_comm A.carrier B.carrier)

@[simp]
theorem TruncSet.mul_carrier (A B : TruncSet) : (A * B).carrier = A.carrier ∪ B.carrier := by rfl

@[simp]
theorem TruncSet.one_carrier : (1 : TruncSet).carrier = ∅ := by rfl

/-- The noncommutative Noetherian monoid $\mathrm{TruncSet} \times S_3$. -/
abbrev TruncPermMonoid : Type := TruncSet × Equiv.Perm (Fin 3)

/-- `TruncPermMonoid` is noncommutative. -/
theorem truncPermMonoid_noncommutative :
    ∃ a b : TruncPermMonoid, a * b ≠ b * a := by
  refine ⟨(1, Equiv.swap 0 1), (1, Equiv.swap 1 2), ?_⟩
  intro h
  have h2 := congrArg Prod.snd h
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
    Equiv.swap 1 2 * Equiv.swap 0 1) h2

/-! ### 2. Well-Quasi-Order on `TruncSet` and Noetherianity of `TruncPermMonoid` -/

private theorem exists_frequently_eq_of_lt {r : ℕ} {f : ℕ → ℕ} (hf : ∀ k, f k < r) :
    ∃ c < r, ∀ N, ∃ k ≥ N, f k = c := by
  by_contra h
  push Not at h
  let bound : ℕ → ℕ := fun c ↦ if hc : c < r then Classical.choose (h c hc) else 0
  let M : ℕ := (Finset.range r).sup bound
  have hMlt : f M < r := hf M
  have hge : bound (f M) ≤ M := Finset.le_sup (f := bound) (Finset.mem_range.mpr hMlt)
  have hbound : bound (f M) = Classical.choose (h (f M) hMlt) := by
    simp [bound, hMlt]
  have hne : f M ≠ f M := Classical.choose_spec (h (f M) hMlt) M (hbound ▸ hge)
  exact hne rfl

private theorem exists_lt_le_of_frequently {P : ℕ → Prop} (hP : ∀ N, ∃ k ≥ N, P k) (r : ℕ → ℕ) :
    ∃ m n, m < n ∧ P m ∧ P n ∧ r m ≤ r n := by
  classical
  have hex : ∃ d : ℕ, ∃ k : ℕ, P k ∧ r k = d := by
    obtain ⟨k, -, hk⟩ := hP 0
    exact ⟨r k, k, hk, rfl⟩
  let d := Nat.find hex
  obtain ⟨m, hmP, hmr⟩ := Nat.find_spec hex
  obtain ⟨n, hmn, hnP⟩ := hP (m + 1)
  refine ⟨m, n, by omega, hmP, hnP, ?_⟩
  rw [hmr]
  exact Nat.find_min' hex ⟨n, hnP, rfl⟩

private theorem truncSet_exists_lt_subset (A : ℕ → TruncSet) :
    ∃ m n, m < n ∧ (A m).carrier ⊆ (A n).carrier := by
  classical
  by_contra hbad
  push Not at hbad
  let IsFull : ℕ → Prop := fun n ↦ ∃ k : ℕ, (A n).carrier = Finset.range k
  by_cases hinf : ∀ N, ∃ n ≥ N, IsFull n
  · let r : ℕ → ℕ := fun n ↦ if hn : IsFull n then Classical.choose hn else 0
    obtain ⟨m, n, hmn, hmF, hnF, hle⟩ := exists_lt_le_of_frequently hinf r
    have hm_eq : (A m).carrier = Finset.range (r m) := by
      have hr : r m = Classical.choose hmF := by simp [r, hmF]
      rw [hr]
      exact Classical.choose_spec hmF
    have hn_eq : (A n).carrier = Finset.range (r n) := by
      have hr : r n = Classical.choose hnF := by simp [r, hnF]
      rw [hr]
      exact Classical.choose_spec hnF
    exact hbad m n hmn (by rw [hm_eq, hn_eq]; exact Finset.range_mono hle)
  · push Not at hinf
    obtain ⟨N₀, hN₀⟩ := hinf
    have hE : ∀ n ≥ N₀, ∃ k i : ℕ, i < k ∧ (A n).carrier = (Finset.range k).erase i := fun n hn ↦
      (A n).isTrunc.resolve_left (hN₀ n hn)
    let r : ℕ → ℕ := fun n ↦ if hn : n ≥ N₀ then Classical.choose (hE n hn) else 0
    let idx : ℕ → ℕ := fun n ↦
      if hn : n ≥ N₀ then Classical.choose (Classical.choose_spec (hE n hn)) else 0
    have hspec : ∀ n ≥ N₀, idx n < r n ∧ (A n).carrier = (Finset.range (r n)).erase (idx n) := by
      intro n hn
      have hr : r n = Classical.choose (hE n hn) := by simp [r, hn]
      have hi : idx n = Classical.choose (Classical.choose_spec (hE n hn)) := by simp [idx, hn]
      rw [hr, hi]
      exact Classical.choose_spec (Classical.choose_spec (hE n hn))
    have hidx_lt : ∀ k : ℕ, idx (N₀ + 1 + k) < r N₀ := by
      intro k
      by_contra hge
      push Not at hge
      have h0 := hspec N₀ le_rfl
      have hk := hspec (N₀ + 1 + k) (by omega)
      have hsub : (A N₀).carrier ⊆ (A (N₀ + 1 + k)).carrier := by
        rw [h0.2, hk.2]
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_range] at hx ⊢
        omega
      exact hbad N₀ (N₀ + 1 + k) (by omega) hsub
    obtain ⟨c, -, hfreq⟩ := exists_frequently_eq_of_lt hidx_lt
    obtain ⟨k₁, k₂, hklt, hk1, hk2, hrle⟩ :=
      exists_lt_le_of_frequently hfreq (fun k ↦ r (N₀ + 1 + k))
    have h1 := hspec (N₀ + 1 + k₁) (by omega)
    have h2 := hspec (N₀ + 1 + k₂) (by omega)
    have hsub : (A (N₀ + 1 + k₁)).carrier ⊆ (A (N₀ + 1 + k₂)).carrier := by
      rw [h1.2, h2.2, hk1, hk2]
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_range] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 hrle⟩
    exact hbad (N₀ + 1 + k₁) (N₀ + 1 + k₂) (by omega) hsub

/-- `TruncPermMonoid` is a Noetherian semigroup (its two-sided ideals satisfy ACC). -/
theorem truncPermMonoid_isNoetherian : IsNoetherianSemigroup TruncPermMonoid := by
  rw [isNoetherianSemigroup_iff_monotone_stabilizes]
  intro f
  by_contra hnot
  push Not at hnot
  have hstep : ∀ N : ℕ, ∃ k ≥ N, ∃ x : TruncPermMonoid, x ∈ f k ∧ x ∉ f N := by
    intro N
    obtain ⟨k, hNk, hne⟩ := hnot N
    have hnotle : ¬ f k ≤ f N := fun hle ↦ hne (le_antisymm hle (f.monotone hNk))
    obtain ⟨x, hxk, hxN⟩ : ∃ x, x ∈ f k ∧ x ∉ f N := by
      by_contra hall
      push Not at hall
      exact hnotle hall
    exact ⟨k, hNk, x, hxk, hxN⟩
  let seqIdx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hstep prev)
  have hseq_mono : ∀ n, seqIdx n ≤ seqIdx (n + 1) :=
    fun n ↦ (Classical.choose_spec (hstep (seqIdx n))).1
  have hseq_le : ∀ {m n}, m ≤ n → seqIdx m ≤ seqIdx n := fun hmn ↦
    monotone_nat_of_le_succ hseq_mono hmn
  let elem : ℕ → TruncPermMonoid :=
    fun n ↦ Classical.choose (Classical.choose_spec (hstep (seqIdx n))).2
  have helem_mem : ∀ n, elem n ∈ f (seqIdx (n + 1)) :=
    fun n ↦ (Classical.choose_spec (Classical.choose_spec (hstep (seqIdx n))).2).1
  have helem_not_mem : ∀ n, elem n ∉ f (seqIdx n) :=
    fun n ↦ (Classical.choose_spec (Classical.choose_spec (hstep (seqIdx n))).2).2
  obtain ⟨m, n, hmn, hsub⟩ := truncSet_exists_lt_subset (fun k ↦ (elem k).1)
  have hm_in_fn : elem m ∈ f (seqIdx n) :=
    f.monotone (hseq_le hmn) (helem_mem m)
  have hprod : elem m * ((elem n).1, (elem m).2⁻¹ * (elem n).2) = elem n := by
    apply Prod.ext
    · apply TruncSet.ext
      simp only [Prod.fst_mul, TruncSet.mul_carrier]
      exact Finset.union_eq_right.mpr hsub
    · simp only [Prod.snd_mul, mul_inv_cancel_left]
  have hn_in_fn : elem n ∈ f (seqIdx n) :=
    hprod ▸ (f (seqIdx n)).mul_right_mem hm_in_fn ((elem n).1, (elem m).2⁻¹ * (elem n).2)
  exact helem_not_mem n hn_in_fn

/-! ### 3. Minimal Primitive Ideals and Refutation of Section 2 Claims -/

/-- For each $n \in \mathbb{N}$, the two-sided ideal
$\mathfrak{p}_n = \{(A, \sigma) \in \mathrm{TruncPermMonoid} \mid n \in A\}$. -/
def truncPermPrimeIdeal (n : ℕ) : Semigroup.TwoSidedIdeal TruncPermMonoid where
  carrier := {x : TruncPermMonoid | n ∈ x.1.carrier}
  mul_mem' {a b} ha _ := by
    change n ∈ (a.1 * b.1).carrier
    rw [TruncSet.mul_carrier]
    exact Finset.mem_union_left b.1.carrier ha
  mul_left_mem' s {x} hx := by
    change n ∈ (s.1 * x.1).carrier
    rw [TruncSet.mul_carrier]
    exact Finset.mem_union_right s.1.carrier hx
  mul_right_mem' {x} s hx := by
    change n ∈ (x.1 * s.1).carrier
    rw [TruncSet.mul_carrier]
    exact Finset.mem_union_left s.1.carrier hx

@[simp]
theorem mem_truncPermPrimeIdeal_iff {n : ℕ} {x : TruncPermMonoid} :
    x ∈ truncPermPrimeIdeal n ↔ n ∈ x.1.carrier := by rfl

private theorem truncPermPrimeIdeal_isPrimitive (n : ℕ) :
    IsPrimitiveIdeal (truncPermPrimeIdeal n) := by
  refine isPrimitiveIdeal_of_completelyPrime ?_ ?_ ?_
  · exact ⟨(⟨Finset.range (n + 1), Or.inl ⟨n + 1, rfl⟩⟩, 1),
      Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
  · intro huniv
    have h1 : (1 : TruncPermMonoid) ∈ truncPermPrimeIdeal n :=
      SetLike.mem_coe.mp (huniv.symm ▸ Set.mem_univ 1)
    rw [mem_truncPermPrimeIdeal_iff] at h1
    change n ∈ (1 : TruncSet).carrier at h1
    rw [TruncSet.one_carrier] at h1
    exact Finset.notMem_empty n h1
  · intro a b hab
    rw [mem_truncPermPrimeIdeal_iff] at hab ⊢
    change n ∈ (a.1 * b.1).carrier at hab
    rw [TruncSet.mul_carrier] at hab
    exact Finset.mem_union.mp hab

/-- The point $\mathfrak{p}_n \in \mathrm{Prim}(\mathrm{TruncPermMonoid})$ for
$n \in \mathbb{N}$. -/
def truncPermPrim (n : ℕ) : Prim TruncPermMonoid :=
  ⟨truncPermPrimeIdeal n, truncPermPrimeIdeal_isPrimitive n⟩

private theorem truncPermPrim_injective : Function.Injective truncPermPrim := by
  intro m n hmn
  by_contra hne
  let k := max m n + 1
  have hnk : n < k := by omega
  let A : TruncSet := ⟨(Finset.range k).erase n, Or.inr ⟨k, n, hnk, rfl⟩⟩
  have hm_mem : (A, (1 : Equiv.Perm (Fin 3))) ∈ (truncPermPrim m).asIdeal := by
    change m ∈ (Finset.range k).erase n
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  rw [hmn] at hm_mem
  have hn_not : n ∉ (Finset.range k).erase n := Finset.notMem_erase n _
  exact hn_not hm_mem

private theorem truncPermPrim_isMinimalPrimitive (n : ℕ) :
    IsMinimalPrimitive (truncPermPrim n) := by
  rw [isMinimalPrimitive_iff]
  intro q hq
  change truncPermPrimeIdeal n ≤ q.asIdeal
  intro a ha
  rw [mem_truncPermPrimeIdeal_iff] at ha
  obtain ⟨b, hb⟩ := q.nonempty
  have hnb : n ∈ b.1.carrier := hq hb
  have hexk : ∃ k : ℕ, b.1.carrier ⊆ Finset.range k := by
    rcases b.1.isTrunc with ⟨k, hk⟩ | ⟨k, i, _, hk⟩
    · exact ⟨k, hk.le⟩
    · exact ⟨k, hk ▸ Finset.erase_subset i (Finset.range k)⟩
  obtain ⟨k, hbk⟩ := hexk
  have hnk : n < k := Finset.mem_range.mp (hbk hnb)
  let C : TruncSet := ⟨(Finset.range k).erase n, Or.inr ⟨k, n, hnk, rfl⟩⟩
  let c : TruncPermMonoid := (C, 1)
  have hc_not : c ∉ q.asIdeal := fun hcq ↦
    Finset.notMem_erase n (Finset.range k) (hq hcq)
  have hmul : ∀ s : TruncPermMonoid, a * s * c ∈ q.asIdeal := by
    intro s
    have hsub : b.1.carrier ⊆ (a * s * c).1.carrier := by
      intro x hx
      have hxk : x < k := Finset.mem_range.mp (hbk hx)
      simp only [Prod.fst_mul, TruncSet.mul_carrier]
      by_cases hxn : x = n
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hxn ▸ ha))
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxn, Finset.mem_range.mpr hxk⟩)
    have heq : b * ((a * s * c).1, b.2⁻¹ * (a * s * c).2) = a * s * c := by
      apply Prod.ext
      · apply TruncSet.ext
        simp only [Prod.fst_mul, TruncSet.mul_carrier]
        exact Finset.union_eq_right.mpr hsub
      · simp only [Prod.snd_mul, mul_inv_cancel_left]
    exact heq ▸ q.asIdeal.mul_right_mem hb ((a * s * c).1, b.2⁻¹ * (a * s * c).2)
  rcases (isPrimeIdeal_iff_forall_mul_mul.mp q.isPrimitive.isPrimeIdeal).2.2 a c hmul with
    haq | hcq
  · exact haq
  · exact False.elim (hc_not hcq)

private theorem truncPerm_idealKernel_univ :
    idealKernel (Set.univ : Set (Prim TruncPermMonoid)) = botIdeal TruncPermMonoid := by
  ext x
  rw [mem_idealKernel_iff, ← SetLike.mem_coe, coe_botIdeal, Set.mem_empty_iff_false, iff_false]
  intro hx
  rcases x.1.isTrunc with ⟨k, hk⟩ | ⟨k, _, _, hk⟩
  · have hmem : k ∈ x.1.carrier := hx (truncPermPrim k) trivial
    rw [hk, Finset.mem_range] at hmem
    exact Nat.lt_irrefl k hmem
  · have hmem : k ∈ x.1.carrier := hx (truncPermPrim k) trivial
    rw [hk, Finset.mem_erase, Finset.mem_range] at hmem
    exact Nat.lt_irrefl k hmem.2

private theorem truncPerm_isIrreducible_univ :
    IsIrreducible (Set.univ : Set (Prim TruncPermMonoid)) := by
  refine ⟨⟨truncPermPrim 0, trivial⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro K₁ K₂ hK₁ hK₂ hcov
  by_cases h1 : (idealKernel K₁ : Set TruncPermMonoid).Nonempty
  · by_cases h2 : (idealKernel K₂ : Set TruncPermMonoid).Nonempty
    · exfalso
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      let n : ℕ := (a.1.carrier ∪ b.1.carrier).sup id + 1
      have hna : n ∉ a.1.carrier := fun hmem ↦ by
        have hle : n ≤ (a.1.carrier ∪ b.1.carrier).sup id :=
          Finset.le_sup (f := id) (Finset.mem_union_left b.1.carrier hmem)
        omega
      have hnb : n ∉ b.1.carrier := fun hmem ↦ by
        have hle : n ≤ (a.1.carrier ∪ b.1.carrier).sup id :=
          Finset.le_sup (f := id) (Finset.mem_union_right a.1.carrier hmem)
        omega
      rcases hcov (Set.mem_univ (truncPermPrim n)) with hmem1 | hmem2
      · exact hna (mem_idealKernel_iff.mp ha (truncPermPrim n) hmem1)
      · exact hnb (mem_idealKernel_iff.mp hb (truncPermPrim n) hmem2)
    · right
      rw [Set.not_nonempty_iff_eq_empty] at h2
      rw [← Prim.zeroLocus_idealKernel_eq_of_isClosed hK₂, h2]
      intro p _
      rw [mem_zeroLocus_iff]
      exact Set.empty_subset _
  · left
    rw [Set.not_nonempty_iff_eq_empty] at h1
    rw [← Prim.zeroLocus_idealKernel_eq_of_isClosed hK₁, h1]
    intro p _
    rw [mem_zeroLocus_iff]
    exact Set.empty_subset _

/-- Counterexample to Lemma `\label{lemprime}` (lines 204–206) and Proposition (lines 214–216):
in the noncommutative Noetherian monoid `TruncPermMonoid`, the closed subset `Set.univ` of
`Prim TruncPermMonoid` is irreducible yet is not the closure of any single primitive ideal; hence
`Prim TruncPermMonoid` is not quasi-sober. -/
theorem erratum_lemprime_and_genericPoint_false :
    IsIrreducible (Set.univ : Set (Prim TruncPermMonoid)) ∧
      IsClosed (Set.univ : Set (Prim TruncPermMonoid)) ∧
      (¬ ∃ p : Prim TruncPermMonoid,
        (Set.univ : Set (Prim TruncPermMonoid)) = closure ({p} : Set (Prim TruncPermMonoid))) ∧
      ¬ QuasiSober (Prim TruncPermMonoid) := by
  have hno : ¬ ∃ p : Prim TruncPermMonoid,
      (Set.univ : Set (Prim TruncPermMonoid)) = closure ({p} : Set (Prim TruncPermMonoid)) := by
    rw [Prim.exists_closure_singleton_eq_iff_isPrimitive_idealKernel isClosed_univ,
      truncPerm_idealKernel_univ]
    intro hprim
    have hne := (isPrimeIdeal_iff.mp hprim.isPrimeIdeal).1
    rw [coe_botIdeal] at hne
    exact Set.not_nonempty_empty hne
  refine ⟨truncPerm_isIrreducible_univ, isClosed_univ, hno, fun hqs ↦ ?_⟩
  obtain ⟨p, hp⟩ := hqs.sober truncPerm_isIrreducible_univ isClosed_univ
  exact hno ⟨p, hp.def.symm⟩

/-- Counterexample to the forward direction of Proposition `\label{thmirre}` (lines 224–226):
`Set.univ` is an irreducible component of `Prim TruncPermMonoid` that is not of the form
$\mathcal{C}(\mathfrak{p})$ for any $\mathfrak{p} \in \mathrm{Prim}(\mathrm{TruncPermMonoid})$. -/
theorem erratum_thmirre_forward_false :
    (Set.univ : Set (Prim TruncPermMonoid)) ∈ irreducibleComponents (Prim TruncPermMonoid) ∧
      ¬ ∃ p : Prim TruncPermMonoid,
        (Set.univ : Set (Prim TruncPermMonoid)) = closure ({p} : Set (Prim TruncPermMonoid)) := by
  refine ⟨⟨truncPerm_isIrreducible_univ, fun _ _ _ ↦ Set.subset_univ _⟩,
    erratum_lemprime_and_genericPoint_false.2.2.1⟩

/-- Counterexample to the reverse direction of Proposition `\label{thmirre}` (lines 224–226):
for every $n \in \mathbb{N}$, $\mathfrak{p}_n$ is a minimal primitive ideal of `TruncPermMonoid`,
yet $\mathcal{C}(\mathfrak{p}_n)$ is not an irreducible component of `Prim TruncPermMonoid`. -/
theorem erratum_thmirre_reverse_false (n : ℕ) :
    IsMinimalPrimitive (truncPermPrim n) ∧
      closure ({truncPermPrim n} : Set (Prim TruncPermMonoid)) ∉
        irreducibleComponents (Prim TruncPermMonoid) := by
  refine ⟨truncPermPrim_isMinimalPrimitive n, fun hcomp ↦ ?_⟩
  have hle : Set.univ ⊆ closure ({truncPermPrim n} : Set (Prim TruncPermMonoid)) :=
    hcomp.2 truncPerm_isIrreducible_univ (Set.subset_univ _)
  have hmem : truncPermPrim (n + 1) ∈ closure ({truncPermPrim n} : Set (Prim TruncPermMonoid)) :=
    hle (Set.mem_univ _)
  rw [Prim.closure_singleton_eq] at hmem
  have hle' : truncPermPrim n ≤ truncPermPrim (n + 1) := hmem
  let A : TruncSet :=
    ⟨(Finset.range (n + 2)).erase (n + 1), Or.inr ⟨n + 2, n + 1, by omega, rfl⟩⟩
  have hin : (A, (1 : Equiv.Perm (Fin 3))) ∈ (truncPermPrim n).asIdeal := by
    change n ∈ (Finset.range (n + 2)).erase (n + 1)
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  exact Finset.notMem_erase (n + 1) (Finset.range (n + 2)) (hle' hin)

/-- Counterexample to Corollary (lines 244–246): `TruncPermMonoid` is a noncommutative Noetherian
monoid having infinitely many minimal primitive ideals. -/
theorem erratum_minimalPrimitive_infinite_noetherian :
    IsNoetherianSemigroup TruncPermMonoid ∧
      {p : Prim TruncPermMonoid | IsMinimalPrimitive p}.Infinite := by
  refine ⟨truncPermMonoid_isNoetherian, ?_⟩
  refine (Set.infinite_range_of_injective truncPermPrim_injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact truncPermPrim_isMinimalPrimitive n

end Papers.arxiv_2209_12507
