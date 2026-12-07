module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aqalmoun, "The $S$-flat topology",
   arXiv:2208.01986 (v1), https://arxiv.org/abs/2208.01986. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The $S$-Prime Spectrum and the $S$-Zariski Topology

This file formalizes the foundational carriers of `arXiv:2208.01986v2`: $S$-prime ideals of a
commutative ring $R$ with respect to a multiplicatively closed subset $S$, the $S$-prime spectrum
$\mathrm{Spec}_S R$, the canonical colon-prime map $\mathrm{Spec}_S R \to \mathrm{Spec} R$, the
$S$-variety operator $V_S$, the basic open subsets $D_S$, and the $S$-Zariski topology on
$\mathrm{Spec}_S R$.

## Main declarations

* `Papers.arxiv_2208_01986.IsSPrime`: predicate that an ideal $P$ of $R$ is disjoint from $S$ and
  admits $s \in S$ such that $a b \in P$ implies $s a \in P$ or $s b \in P$.
* `Papers.arxiv_2208_01986.SPrimeSpectrum`: the type $\mathrm{Spec}_S R$ of $S$-prime ideals of
  $R$.
* `Papers.arxiv_2208_01986.SPrimeSpectrum.toPrimeSpectrum`: canonical map sending an $S$-prime
  ideal $P$ to its unique prime colon ideal $(P : s_P) \in \mathrm{Spec} R$.
* `Papers.arxiv_2208_01986.sZeroLocus`: the $S$-variety $V_S(E) \subseteq \mathrm{Spec}_S R$.
* `Papers.arxiv_2208_01986.sZariskiTopology`: the $S$-Zariski topology on $\mathrm{Spec}_S R$.
* `Papers.arxiv_2208_01986.sBasicOpenIdeal` and `Papers.arxiv_2208_01986.sBasicOpen`: the open
  complements $D_S(I)$ and $D_S(f)$ in $\mathrm{Spec}_S R$.

## Source correspondence

* `main.tex`, Section 1 (lines 74–76): $S$-prime ideals, unit
  submonoid specialization $S \subseteq u(R)$, and $\mathrm{Spec}_S R$.
* `main.tex`, Section 2, first theorem and topological setup
  (lines 78–91): $V_S(E)$, basic properties of $V_S$, $S$-Zariski topology, $D_S(I)$, and basis
  $\{D_S(f)\}_{f \in R}$.
* `main.tex`, Section 3, first remark (lines 156–157): existence and
  uniqueness of the prime colon ideal $(P : s_P)$ for $P \in \mathrm{Spec}_S R$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01986

open Set TopologicalSpace

section SPrime

variable {R : Type*} [CommRing R]

/-- An ideal `P` of a commutative ring `R` is an `S`-prime ideal with respect to a submonoid `S`
if `P` is disjoint from `S` and there exists `s ∈ S` such that `a * b ∈ P` implies `s * a ∈ P` or
`s * b ∈ P` for all `a, b : R`. -/
def IsSPrime (S : Submonoid R) (P : Ideal R) : Prop :=
  Disjoint (P : Set R) (S : Set R) ∧
    ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P

theorem isSPrime_def (S : Submonoid R) (P : Ideal R) :
    IsSPrime S P ↔ Disjoint (P : Set R) (S : Set R) ∧
      ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P :=
  Iff.rfl

theorem IsSPrime.disjoint {S : Submonoid R} {P : Ideal R} (hP : IsSPrime S P) :
    Disjoint (P : Set R) (S : Set R) :=
  hP.1

theorem IsSPrime.notMem_of_mem {S : Submonoid R} {P : Ideal R} (hP : IsSPrime S P)
    {s : R} (hs : s ∈ S) : s ∉ P :=
  Set.disjoint_left.mp hP.1.symm hs

theorem IsSPrime.ne_top {S : Submonoid R} {P : Ideal R} (hP : IsSPrime S P) : P ≠ ⊤ := by
  intro htop
  exact hP.notMem_of_mem S.one_mem (htop ▸ Submodule.mem_top)

theorem IsSPrime.zero_notMem {S : Submonoid R} {P : Ideal R} (hP : IsSPrime S P) :
    (0 : R) ∉ S := fun h0 ↦ hP.notMem_of_mem h0 P.zero_mem

theorem IsSPrime.exists_mem {S : Submonoid R} {P : Ideal R} (hP : IsSPrime S P) :
    ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P :=
  hP.2

/-- Every prime ideal disjoint from `S` is an `S`-prime ideal (witnessed by `1 ∈ S`). -/
theorem isSPrime_of_isPrime {S : Submonoid R} {P : Ideal R} (hP : P.IsPrime)
    (hd : Disjoint (P : Set R) (S : Set R)) : IsSPrime S P := by
  refine ⟨hd, 1, S.one_mem, fun a b hab ↦ ?_⟩
  simpa only [one_mul] using hP.mem_or_mem hab

/-- When every element of `S` is a unit of `R`, `S`-prime ideals coincide with prime ideals. -/
theorem isSPrime_iff_isPrime_of_isUnit {S : Submonoid R} (hS : ∀ s ∈ S, IsUnit s)
    (P : Ideal R) : IsSPrime S P ↔ P.IsPrime := by
  constructor
  · intro hP
    refine ⟨hP.ne_top, fun {a b} hab ↦ ?_⟩
    obtain ⟨s, hs, hmul⟩ := hP.exists_mem
    obtain ⟨u, rfl⟩ := hS s hs
    rcases hmul hab with hsa | hsb
    · left
      simpa [← mul_assoc] using P.mul_mem_left (↑u⁻¹ : R) hsa
    · right
      simpa [← mul_assoc] using P.mul_mem_left (↑u⁻¹ : R) hsb
  · intro hP
    refine isSPrime_of_isPrime hP (Set.disjoint_left.mpr fun x hxP hxS ↦ ?_)
    exact hP.ne_top ((Ideal.eq_top_of_isUnit_mem P hxP (hS x hxS)))

/-- If `s ∈ S` witnesses `S`-primality of `P`, then the colon ideal `(P : {s})` is prime. -/
theorem IsSPrime.isPrime_colon_of_witness {S : Submonoid R} {P : Ideal R}
    (hd : Disjoint (P : Set R) (S : Set R)) {s : R} (hs : s ∈ S)
    (hmul : ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P) :
    (P.colon {s}).IsPrime := by
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · intro htop
    have hsP : s ∈ P := by
      have h1 : (1 : R) ∈ P.colon {s} := htop ▸ Submodule.mem_top
      simpa [Submodule.mem_colon_singleton] using h1
    exact Set.disjoint_left.mp hd hsP hs
  · have hsab : a * (s * b) ∈ P := by
      have hmem : (a * b) * s ∈ P := by simpa [Submodule.mem_colon_singleton] using hab
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmem
    rcases hmul hsab with hsa | hssb
    · left
      simpa [Submodule.mem_colon_singleton, mul_comm] using hsa
    · have hs2b : (s * s) * b ∈ P := by simpa [mul_assoc] using hssb
      rcases hmul hs2b with hs3 | hsb
      · exfalso
        exact Set.disjoint_left.mp hd hs3 (S.mul_mem hs (S.mul_mem hs hs))
      · right
        simpa [Submodule.mem_colon_singleton, mul_comm] using hsb

/-- Any colon ideal `(P : {s})` with `s ∈ S` and `P` disjoint from `S` remains disjoint from `S`. -/
theorem disjoint_colon_singleton_of_disjoint {S : Submonoid R} {P : Ideal R}
    (hd : Disjoint (P : Set R) (S : Set R)) {s : R} (hs : s ∈ S) :
    Disjoint ((P.colon {s} : Ideal R) : Set R) (S : Set R) := by
  refine Set.disjoint_left.mpr fun t htP htS ↦ ?_
  have hts : t * s ∈ P := by simpa [Submodule.mem_colon_singleton] using htP
  exact Set.disjoint_left.mp hd hts (S.mul_mem htS hs)

/-- Existence and uniqueness of a prime colon ideal `(P : {s})` with `s ∈ S` for an `S`-prime
ideal `P`: there exists `s ∈ S` with `(P : {s})` prime, and any two such elements of `S` determine
the same prime colon ideal. -/
theorem IsSPrime.exists_isPrime_colon_and_unique {S : Submonoid R} {P : Ideal R}
    (hP : IsSPrime S P) :
    (∃ s ∈ S, (P.colon {s}).IsPrime) ∧
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, (P.colon {s₁}).IsPrime → (P.colon {s₂}).IsPrime →
        P.colon {s₁} = P.colon {s₂} := by
  refine ⟨?_, fun s₁ hs₁ s₂ hs₂ hp₁ hp₂ ↦ ?_⟩
  · obtain ⟨s, hs, hmul⟩ := hP.exists_mem
    exact ⟨s, hs, IsSPrime.isPrime_colon_of_witness hP.disjoint hs hmul⟩
  · have hle : ∀ {u v : R}, u ∈ S → v ∈ S → (P.colon {v}).IsPrime →
        P.colon {u} ≤ P.colon {v} := by
      intro u v hu hv hpv x hx
      have hxu : x * u ∈ P := by simpa [Submodule.mem_colon_singleton] using hx
      have hxuv : (u * x) * v ∈ P := by
        simpa [mul_comm, mul_left_comm] using P.mul_mem_right v hxu
      have hmem : u * x ∈ P.colon {v} := by
        simpa [Submodule.mem_colon_singleton] using hxuv
      rcases hpv.mem_or_mem hmem with hu_mem | hx_mem
      · exfalso
        exact Set.disjoint_left.mp (disjoint_colon_singleton_of_disjoint hP.disjoint hv) hu_mem hu
      · exact hx_mem
    exact le_antisymm (hle hs₁ hs₂ hp₂) (hle hs₂ hs₁ hp₁)

end SPrime

/-- The `S`-prime spectrum `Spec_S R` of a commutative ring `R` with respect to a multiplicatively
closed submonoid `S`. -/
@[ext]
structure SPrimeSpectrum (R : Type*) [CommRing R] (S : Submonoid R) where
  /-- The underlying `S`-prime ideal of `R`. -/
  asIdeal : Ideal R
  /-- Proof that `asIdeal` is an `S`-prime ideal with respect to `S`. -/
  isSPrime : IsSPrime S asIdeal

section SPrime

variable {R : Type*} [CommRing R]

namespace SPrimeSpectrum

variable {S : Submonoid R}

/-- Coercion from `SPrimeSpectrum R S` to `Ideal R`. -/
instance instCoeOutIdeal : CoeOut (SPrimeSpectrum R S) (Ideal R) where
  coe P := P.asIdeal

/-- Specialization-style partial order on `SPrimeSpectrum R S` induced by ideal inclusion. -/
instance instPartialOrder : PartialOrder (SPrimeSpectrum R S) :=
  PartialOrder.lift asIdeal fun _ _ ↦ SPrimeSpectrum.ext

@[simp]
theorem asIdeal_le_asIdeal {P Q : SPrimeSpectrum R S} : P.asIdeal ≤ Q.asIdeal ↔ P ≤ Q :=
  Iff.rfl

@[simp]
theorem asIdeal_lt_asIdeal {P Q : SPrimeSpectrum R S} : P.asIdeal < Q.asIdeal ↔ P < Q :=
  Iff.rfl

/-- Construct an element of `SPrimeSpectrum R S` from a prime ideal disjoint from `S`. -/
def ofPrimeDisjoint (P : Ideal R) (hP : P.IsPrime)
    (hd : Disjoint (P : Set R) (S : Set R)) : SPrimeSpectrum R S where
  asIdeal := P
  isSPrime := isSPrime_of_isPrime hP hd

@[simp]
theorem ofPrimeDisjoint_asIdeal (P : Ideal R) (hP : P.IsPrime)
    (hd : Disjoint (P : Set R) (S : Set R)) :
    (ofPrimeDisjoint P hP hd).asIdeal = P := by
  rfl

/-- Whenever `0 ∉ S`, the `S`-prime spectrum `Spec_S R` is nonempty. -/
theorem nonempty_of_zero_notMem (hS : (0 : R) ∉ S) : Nonempty (SPrimeSpectrum R S) := by
  have hd : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
    refine Set.disjoint_left.mpr fun x hxI hxS ↦ hS ?_
    have hx0 : x = 0 := (Submodule.mem_bot R).mp hxI
    exact hx0 ▸ hxS
  obtain ⟨P, hPprime, _, hPdisj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S hd
  exact ⟨ofPrimeDisjoint P hPprime hPdisj⟩

private def assocIdeal (P : SPrimeSpectrum R S) : Ideal R where
  carrier := {x : R | ∃ s ∈ S, s * x ∈ P.asIdeal}
  zero_mem' := ⟨1, S.one_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨s₁, hs₁, ha⟩ ⟨s₂, hs₂, hb⟩
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, ?_⟩
    have h₁ : (s₁ * s₂) * a ∈ P.asIdeal := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using P.asIdeal.mul_mem_left s₂ ha
    have h₂ : (s₁ * s₂) * b ∈ P.asIdeal := by
      simpa [mul_assoc] using P.asIdeal.mul_mem_left s₁ hb
    simpa [mul_add] using P.asIdeal.add_mem h₁ h₂
  smul_mem' := by
    rintro r a ⟨s, hs, ha⟩
    refine ⟨s, hs, ?_⟩
    simpa [smul_eq_mul, mul_left_comm] using P.asIdeal.mul_mem_left r ha

private theorem assocIdeal_eq_colon {P : SPrimeSpectrum R S} {s : R} (hs : s ∈ S)
    (hp : (P.asIdeal.colon {s}).IsPrime) :
    assocIdeal P = P.asIdeal.colon {s} := by
  ext x
  change (∃ t ∈ S, t * x ∈ P.asIdeal) ↔ x ∈ P.asIdeal.colon {s}
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  constructor
  · rintro ⟨t, ht, htx⟩
    have hmem : t * x ∈ P.asIdeal.colon {s} := by
      simpa [Submodule.mem_colon_singleton] using P.asIdeal.mul_mem_right s htx
    rcases hp.mem_or_mem hmem with ht_mem | hx_mem
    · exfalso
      exact Set.disjoint_left.mp
        (disjoint_colon_singleton_of_disjoint P.isSPrime.disjoint hs) ht_mem ht
    · simpa [Submodule.mem_colon_singleton] using hx_mem
  · intro hxs
    exact ⟨s, hs, by simpa [mul_comm] using hxs⟩

/-- The canonical prime ideal `{x : R | ∃ s ∈ S, s * x ∈ P}` associated to `P ∈ Spec_S R`, which
coincides with `(P : {s})` for every `s ∈ S` such that `(P : {s})` is prime. -/
def toPrimeSpectrum (P : SPrimeSpectrum R S) : PrimeSpectrum R where
  asIdeal := assocIdeal P
  isPrime := by
    obtain ⟨s₀, hs₀, hp₀⟩ := P.isSPrime.exists_isPrime_colon_and_unique.1
    exact (assocIdeal_eq_colon hs₀ hp₀) ▸ hp₀

@[simp]
theorem mem_toPrimeSpectrum_asIdeal {P : SPrimeSpectrum R S} {x : R} :
    x ∈ (P.toPrimeSpectrum).asIdeal ↔ ∃ s ∈ S, s * x ∈ P.asIdeal := by
  rfl

/-- For any `s ∈ S` such that `(P : {s})` is prime, `(toPrimeSpectrum P).asIdeal = (P : {s})`. -/
theorem toPrimeSpectrum_asIdeal_eq_colon {P : SPrimeSpectrum R S} {s : R} (hs : s ∈ S)
    (hp : (P.asIdeal.colon {s}).IsPrime) :
    (P.toPrimeSpectrum).asIdeal = P.asIdeal.colon {s} := by
  ext x
  rw [mem_toPrimeSpectrum_asIdeal, Submodule.mem_colon_singleton, smul_eq_mul]
  constructor
  · rintro ⟨t, ht, htx⟩
    have hmem : t * x ∈ P.asIdeal.colon {s} := by
      simpa [Submodule.mem_colon_singleton] using P.asIdeal.mul_mem_right s htx
    rcases hp.mem_or_mem hmem with ht_mem | hx_mem
    · exfalso
      exact Set.disjoint_left.mp
        (disjoint_colon_singleton_of_disjoint P.isSPrime.disjoint hs) ht_mem ht
    · simpa [Submodule.mem_colon_singleton] using hx_mem
  · intro hxs
    exact ⟨s, hs, by simpa [mul_comm] using hxs⟩

theorem le_toPrimeSpectrum_asIdeal (P : SPrimeSpectrum R S) :
    P.asIdeal ≤ (P.toPrimeSpectrum).asIdeal := fun x hx ↦
  ⟨1, S.one_mem, by simpa using hx⟩

theorem disjoint_toPrimeSpectrum_asIdeal (P : SPrimeSpectrum R S) :
    Disjoint ((P.toPrimeSpectrum).asIdeal : Set R) (S : Set R) := by
  obtain ⟨s, hs, hp⟩ := P.isSPrime.exists_isPrime_colon_and_unique.1
  rw [toPrimeSpectrum_asIdeal_eq_colon hs hp]
  exact disjoint_colon_singleton_of_disjoint P.isSPrime.disjoint hs

/-- There exists `s ∈ S` such that `s • (toPrimeSpectrum P).asIdeal ⊆ P.asIdeal`. -/
theorem exists_mem_mul_toPrimeSpectrum_subset (P : SPrimeSpectrum R S) :
    ∃ s ∈ S, ∀ x ∈ (P.toPrimeSpectrum).asIdeal, s * x ∈ P.asIdeal := by
  obtain ⟨s, hs, hp⟩ := P.isSPrime.exists_isPrime_colon_and_unique.1
  refine ⟨s, hs, fun x hx ↦ ?_⟩
  rw [toPrimeSpectrum_asIdeal_eq_colon hs hp, Submodule.mem_colon_singleton, smul_eq_mul] at hx
  simpa [mul_comm] using hx

@[simp]
theorem toPrimeSpectrum_asIdeal_of_isPrime {P : SPrimeSpectrum R S} (hP : P.asIdeal.IsPrime) :
    (P.toPrimeSpectrum).asIdeal = P.asIdeal := by
  ext x
  rw [mem_toPrimeSpectrum_asIdeal]
  constructor
  · rintro ⟨s, hs, hsx⟩
    exact (hP.mem_or_mem hsx).resolve_left (P.isSPrime.notMem_of_mem hs)
  · intro hx
    exact ⟨1, S.one_mem, by simpa using hx⟩

@[simp]
theorem toPrimeSpectrum_ofPrimeDisjoint (P : Ideal R) (hP : P.IsPrime)
    (hd : Disjoint (P : Set R) (S : Set R)) :
    (ofPrimeDisjoint P hP hd).toPrimeSpectrum = ⟨P, hP⟩ := by
  ext1
  exact toPrimeSpectrum_asIdeal_of_isPrime hP

end SPrimeSpectrum

/-! ### The $S$-variety $V_S$, basic opens $D_S$, and the $S$-Zariski topology -/

/-- The `S`-variety `V_S(E)` of a subset `E ⊆ R`, consisting of all `P ∈ Spec_S R` such that
`s • E ⊆ P` for some `s ∈ S`. -/
def sZeroLocus (S : Submonoid R) (E : Set R) : Set (SPrimeSpectrum R S) :=
  {P : SPrimeSpectrum R S | ∃ s ∈ S, ∀ x ∈ E, s * x ∈ P.asIdeal}

@[simp]
theorem mem_sZeroLocus {S : Submonoid R} {E : Set R} {P : SPrimeSpectrum R S} :
    P ∈ sZeroLocus S E ↔ ∃ s ∈ S, ∀ x ∈ E, s * x ∈ P.asIdeal :=
  Iff.rfl

/-- Membership in `V_S(E)` is equivalent to `E ⊆ (toPrimeSpectrum P).asIdeal`, i.e.,
`V_S(E) = toPrimeSpectrum ⁻¹' PrimeSpectrum.zeroLocus E`. -/
theorem mem_sZeroLocus_iff_subset_toPrimeSpectrum {S : Submonoid R} {E : Set R}
    {P : SPrimeSpectrum R S} :
    P ∈ sZeroLocus S E ↔ E ⊆ (P.toPrimeSpectrum).asIdeal := by
  constructor
  · rintro ⟨s, hs, hE⟩ x hx
    exact SPrimeSpectrum.mem_toPrimeSpectrum_asIdeal.mpr ⟨s, hs, hE x hx⟩
  · intro hE
    obtain ⟨s, hs, hmul⟩ := P.exists_mem_mul_toPrimeSpectrum_subset
    exact ⟨s, hs, fun x hx ↦ hmul x (hE hx)⟩

theorem sZeroLocus_eq_preimage_zeroLocus (S : Submonoid R) (E : Set R) :
    sZeroLocus S E = SPrimeSpectrum.toPrimeSpectrum ⁻¹' PrimeSpectrum.zeroLocus E := by
  ext P
  exact mem_sZeroLocus_iff_subset_toPrimeSpectrum

theorem mem_sZeroLocus_singleton {S : Submonoid R} {f : R} {P : SPrimeSpectrum R S} :
    P ∈ sZeroLocus S ({f} : Set R) ↔ ∃ s ∈ S, s * f ∈ P.asIdeal := by
  simp [mem_sZeroLocus]

theorem sZeroLocus_anti_mono {S : Submonoid R} {E₁ E₂ : Set R} (h : E₁ ⊆ E₂) :
    sZeroLocus S E₂ ⊆ sZeroLocus S E₁ := by
  intro P hP
  rw [mem_sZeroLocus_iff_subset_toPrimeSpectrum] at hP ⊢
  exact h.trans hP

/-- The `S`-variety of a subset equals the `S`-variety of the ideal it generates:
`V_S(E) = V_S((E))`. -/
@[simp]
theorem sZeroLocus_span (S : Submonoid R) (E : Set R) :
    sZeroLocus S (Ideal.span E : Set R) = sZeroLocus S E := by
  simp [sZeroLocus_eq_preimage_zeroLocus]

/-- `V_S(R) = ∅`. -/
@[simp]
theorem sZeroLocus_univ (S : Submonoid R) :
    sZeroLocus S (Set.univ : Set R) = ∅ := by
  simp [sZeroLocus_eq_preimage_zeroLocus]

/-- `V_S(⊤) = ∅` for the unit ideal `⊤ = R`. -/
theorem sZeroLocus_top (S : Submonoid R) :
    sZeroLocus S ((⊤ : Ideal R) : Set R) = ∅ := by
  simp [sZeroLocus_eq_preimage_zeroLocus]

/-- `V_S(∅) = Spec_S R`. -/
@[simp]
theorem sZeroLocus_empty (S : Submonoid R) :
    sZeroLocus S (∅ : Set R) = Set.univ := by
  simp [sZeroLocus_eq_preimage_zeroLocus]

/-- `V_S((0)) = Spec_S R`. -/
theorem sZeroLocus_bot (S : Submonoid R) :
    sZeroLocus S ((⊥ : Ideal R) : Set R) = Set.univ := by
  simp [sZeroLocus_eq_preimage_zeroLocus]

@[simp]
theorem sZeroLocus_singleton_zero (S : Submonoid R) :
    sZeroLocus S ({(0 : R)} : Set R) = Set.univ := by
  simp [sZeroLocus_eq_preimage_zeroLocus]

@[simp]
theorem sZeroLocus_singleton_one (S : Submonoid R) :
    sZeroLocus S ({(1 : R)} : Set R) = ∅ := by
  simp [sZeroLocus_eq_preimage_zeroLocus]

/-- Arbitrary intersection of `S`-varieties of ideals:
`⋂ i, V_S(J_i) = V_S(⋃ i, J_i)`. -/
theorem iInter_sZeroLocus {ι : Sort*} (S : Submonoid R) (J : ι → Ideal R) :
    (⋂ i, sZeroLocus S (J i : Set R)) = sZeroLocus S (⋃ i, (J i : Set R)) := by
  ext P
  simp only [Set.mem_iInter, mem_sZeroLocus_iff_subset_toPrimeSpectrum, Set.iUnion_subset_iff]

theorem iInter_sZeroLocus_eq_iSup {ι : Sort*} (S : Submonoid R) (J : ι → Ideal R) :
    (⋂ i, sZeroLocus S (J i : Set R)) = sZeroLocus S ((⨆ i, J i : Ideal R) : Set R) := by
  rw [iInter_sZeroLocus, ← sZeroLocus_span, Ideal.span_iUnion]
  simp only [Ideal.span_eq]

theorem sZeroLocus_sup (S : Submonoid R) (I J : Ideal R) :
    sZeroLocus S ((I ⊔ J : Ideal R) : Set R) =
      sZeroLocus S (I : Set R) ∩ sZeroLocus S (J : Set R) := by
  rw [sZeroLocus_eq_preimage_zeroLocus, sZeroLocus_eq_preimage_zeroLocus,
    sZeroLocus_eq_preimage_zeroLocus, PrimeSpectrum.zeroLocus_sup]
  rfl

/-- Finite union of `S`-varieties: `V_S(I) ∪ V_S(J) = V_S(I ⊓ J)` and `V_S(I ⊓ J) = V_S(I * J)`. -/
theorem sZeroLocus_inf (S : Submonoid R) (I J : Ideal R) :
    sZeroLocus S ((I ⊓ J : Ideal R) : Set R) =
      sZeroLocus S (I : Set R) ∪ sZeroLocus S (J : Set R) := by
  rw [sZeroLocus_eq_preimage_zeroLocus, sZeroLocus_eq_preimage_zeroLocus,
    sZeroLocus_eq_preimage_zeroLocus, PrimeSpectrum.zeroLocus_inf]
  rfl

/-- Finite union of `S`-varieties in product form: `V_S(I * J) = V_S(I) ∪ V_S(J)`. -/
theorem sZeroLocus_mul (S : Submonoid R) (I J : Ideal R) :
    sZeroLocus S ((I * J : Ideal R) : Set R) =
      sZeroLocus S (I : Set R) ∪ sZeroLocus S (J : Set R) := by
  rw [sZeroLocus_eq_preimage_zeroLocus, sZeroLocus_eq_preimage_zeroLocus,
    sZeroLocus_eq_preimage_zeroLocus, PrimeSpectrum.zeroLocus_mul]
  rfl

/-- Bundled four-part basic theorem for `V_S`: generation invariance, `R` and `(0)`, arbitrary
intersections, and finite unions via intersection and product of ideals. -/
theorem sZeroLocus_properties (S : Submonoid R) :
    (∀ E : Set R, sZeroLocus S E = sZeroLocus S (Ideal.span E : Set R)) ∧
    (sZeroLocus S ((⊤ : Ideal R) : Set R) = ∅ ∧
      sZeroLocus S ((⊥ : Ideal R) : Set R) = Set.univ) ∧
    (∀ (Δ : Type*) (J : Δ → Ideal R),
      (⋂ i, sZeroLocus S (J i : Set R)) = sZeroLocus S (⋃ i, (J i : Set R))) ∧
    (∀ I J : Ideal R,
      sZeroLocus S (I : Set R) ∪ sZeroLocus S (J : Set R) =
        sZeroLocus S ((I ⊓ J : Ideal R) : Set R) ∧
      sZeroLocus S ((I ⊓ J : Ideal R) : Set R) =
        sZeroLocus S ((I * J : Ideal R) : Set R)) :=
  ⟨fun E ↦ (sZeroLocus_span S E).symm,
   ⟨sZeroLocus_top S, sZeroLocus_bot S⟩,
   fun _ J ↦ iInter_sZeroLocus S J,
   fun I J ↦ ⟨(sZeroLocus_inf S I J).symm,
     (sZeroLocus_inf S I J).trans (sZeroLocus_mul S I J).symm⟩⟩

/-- The `S`-Zariski open set `D_S(I) = Spec_S R \ V_S(I)` associated to an ideal `I` of `R`. -/
def sBasicOpenIdeal (S : Submonoid R) (I : Ideal R) : Set (SPrimeSpectrum R S) :=
  (sZeroLocus S (I : Set R))ᶜ

theorem sBasicOpenIdeal_eq_compl (S : Submonoid R) (I : Ideal R) :
    sBasicOpenIdeal S I = (sZeroLocus S (I : Set R))ᶜ := by
  rfl

@[simp]
theorem compl_sBasicOpenIdeal (S : Submonoid R) (I : Ideal R) :
    (sBasicOpenIdeal S I)ᶜ = sZeroLocus S (I : Set R) := by
  rw [sBasicOpenIdeal_eq_compl, compl_compl]

theorem mem_sBasicOpenIdeal {S : Submonoid R} {I : Ideal R} {P : SPrimeSpectrum R S} :
    P ∈ sBasicOpenIdeal S I ↔ ∀ s ∈ S, ¬ ∀ x ∈ I, s * x ∈ P.asIdeal := by
  simp [sBasicOpenIdeal]

/-- The principal `S`-Zariski open subset `D_S(f) = {P ∈ Spec_S R | ∀ s ∈ S, s * f ∉ P}`. -/
def sBasicOpen (S : Submonoid R) (f : R) : Set (SPrimeSpectrum R S) :=
  (sZeroLocus S ({f} : Set R))ᶜ

theorem sBasicOpen_eq_compl (S : Submonoid R) (f : R) :
    sBasicOpen S f = (sZeroLocus S ({f} : Set R))ᶜ := by
  rfl

@[simp]
theorem compl_sBasicOpen (S : Submonoid R) (f : R) :
    (sBasicOpen S f)ᶜ = sZeroLocus S ({f} : Set R) := by
  rw [sBasicOpen_eq_compl, compl_compl]

@[simp]
theorem mem_sBasicOpen {S : Submonoid R} {f : R} {P : SPrimeSpectrum R S} :
    P ∈ sBasicOpen S f ↔ ∀ s ∈ S, s * f ∉ P.asIdeal := by
  simp [sBasicOpen]

theorem mem_sBasicOpen_iff_notMem_toPrimeSpectrum {S : Submonoid R} {f : R}
    {P : SPrimeSpectrum R S} :
    P ∈ sBasicOpen S f ↔ f ∉ (P.toPrimeSpectrum).asIdeal := by
  rw [mem_sBasicOpen, SPrimeSpectrum.mem_toPrimeSpectrum_asIdeal]
  push Not
  rfl

theorem sBasicOpen_eq_sBasicOpenIdeal_span (S : Submonoid R) (f : R) :
    sBasicOpen S f = sBasicOpenIdeal S (Ideal.span {f}) := by
  simp [sBasicOpen, sBasicOpenIdeal]

@[simp]
theorem sBasicOpen_one (S : Submonoid R) : sBasicOpen S (1 : R) = Set.univ := by
  simp [sBasicOpen]

@[simp]
theorem sBasicOpen_zero (S : Submonoid R) : sBasicOpen S (0 : R) = ∅ := by
  simp [sBasicOpen]

theorem sBasicOpen_mul (S : Submonoid R) (f g : R) :
    sBasicOpen S (f * g) = sBasicOpen S f ∩ sBasicOpen S g := by
  ext P
  simp only [Set.mem_inter_iff, mem_sBasicOpen_iff_notMem_toPrimeSpectrum,
    (P.toPrimeSpectrum).isPrime.mul_mem_iff_mem_or_mem, not_or]

theorem sBasicOpenIdeal_eq_biUnion_sBasicOpen (S : Submonoid R) (I : Ideal R) :
    sBasicOpenIdeal S I = ⋃ a ∈ I, sBasicOpen S a := by
  ext P
  simp only [sBasicOpenIdeal_eq_compl, Set.mem_compl_iff, mem_sZeroLocus_iff_subset_toPrimeSpectrum,
    Set.not_subset, Set.mem_iUnion, exists_prop, mem_sBasicOpen_iff_notMem_toPrimeSpectrum]
  rfl

/-- The `S`-Zariski topology on `Spec_S R`, whose closed sets are `{V_S(E) | E ⊆ R}` (equivalently
induced from the Zariski topology on `Spec R` along `toPrimeSpectrum`). -/
instance sZariskiTopology (S : Submonoid R) : TopologicalSpace (SPrimeSpectrum R S) where
  IsOpen U := ∃ I : Ideal R, U = sBasicOpenIdeal S I
  isOpen_univ := ⟨⊤, by simp [sBasicOpenIdeal]⟩
  isOpen_inter := by
    rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩
    exact ⟨I * J, by rw [sBasicOpenIdeal_eq_compl, sBasicOpenIdeal_eq_compl,
      sBasicOpenIdeal_eq_compl, sZeroLocus_mul, Set.compl_union]⟩
  isOpen_sUnion := by
    intro 𝒰 h𝒰
    choose J hJ using fun U : 𝒰 ↦ h𝒰 U.1 U.2
    refine ⟨⨆ U : 𝒰, J U, ?_⟩
    rw [sBasicOpenIdeal_eq_compl, ← iInter_sZeroLocus_eq_iSup, compl_iInter, Set.sUnion_eq_iUnion]
    exact iUnion_congr fun U ↦ hJ U

theorem isOpen_iff_exists_sBasicOpenIdeal {S : Submonoid R} {U : Set (SPrimeSpectrum R S)} :
    IsOpen U ↔ ∃ I : Ideal R, U = sBasicOpenIdeal S I := by
  rfl

theorem isClosed_iff_exists_sZeroLocus_ideal {S : Submonoid R} {C : Set (SPrimeSpectrum R S)} :
    IsClosed C ↔ ∃ I : Ideal R, C = sZeroLocus S (I : Set R) := by
  rw [← isOpen_compl_iff, isOpen_iff_exists_sBasicOpenIdeal]
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨I, by simpa using congrArg compl hI⟩
  · rintro ⟨I, rfl⟩
    exact ⟨I, (sBasicOpenIdeal_eq_compl S I).symm⟩

theorem isClosed_iff_exists_sZeroLocus {S : Submonoid R} {C : Set (SPrimeSpectrum R S)} :
    IsClosed C ↔ ∃ E : Set R, C = sZeroLocus S E := by
  rw [isClosed_iff_exists_sZeroLocus_ideal]
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨(I : Set R), rfl⟩
  · rintro ⟨E, rfl⟩
    exact ⟨Ideal.span E, (sZeroLocus_span S E).symm⟩

theorem isClosed_sZeroLocus (S : Submonoid R) (E : Set R) :
    IsClosed (sZeroLocus S E) :=
  isClosed_iff_exists_sZeroLocus.mpr ⟨E, rfl⟩

theorem isOpen_sBasicOpenIdeal (S : Submonoid R) (I : Ideal R) :
    IsOpen (sBasicOpenIdeal S I) :=
  ⟨I, rfl⟩

theorem isOpen_sBasicOpen (S : Submonoid R) (f : R) :
    IsOpen (sBasicOpen S f) := by
  rw [sBasicOpen_eq_sBasicOpenIdeal_span]
  exact isOpen_sBasicOpenIdeal S _

/-- The collection `{D_S(f) | f ∈ R}` forms a topological basis of the `S`-Zariski topology on
`Spec_S R`. -/
theorem isTopologicalBasis_sBasicOpen (S : Submonoid R) :
    IsTopologicalBasis {U : Set (SPrimeSpectrum R S) | ∃ f : R, U = sBasicOpen S f} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨f, rfl⟩
    exact isOpen_sBasicOpen S f
  · rintro P U hPU ⟨I, rfl⟩
    rw [sBasicOpenIdeal_eq_biUnion_sBasicOpen, Set.mem_iUnion₂] at hPU
    obtain ⟨f, hfI, hPf⟩ := hPU
    refine ⟨sBasicOpen S f, ⟨f, rfl⟩, hPf, ?_⟩
    rw [sBasicOpenIdeal_eq_biUnion_sBasicOpen]
    exact Set.subset_biUnion_of_mem hfI

/-- `toPrimeSpectrum` is continuous with respect to the `S`-Zariski and Zariski topologies. -/
theorem continuous_toPrimeSpectrum_sZariski (S : Submonoid R) :
    Continuous (SPrimeSpectrum.toPrimeSpectrum (R := R) (S := S)) := by
  rw [continuous_iff_isClosed]
  intro C hC
  obtain ⟨E, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus C).mp hC
  rw [← sZeroLocus_eq_preimage_zeroLocus]
  exact isClosed_sZeroLocus S E

end SPrime

end Papers.arxiv_2208_01986
