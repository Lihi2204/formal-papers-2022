module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aqalmoun, "The $S$-flat topology",
   arXiv:2208.01986 (v1), https://arxiv.org/abs/2208.01986. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01986.Defs

/-!
# The $S$-Radical, $S$-Radically Finite Ideals, and $S$-Zariski Noetherianness

This file formalizes Section 2 (from the $S$-radical onward) and the multiplicative $S$-radical
identity from Section 4 of `arXiv:2208.01986v2`:

* the $S$-radical $\sqrt[S]{I}$ of an ideal $I$ and its characterization as the intersection of all
  prime ideals containing $I$ and disjoint from $S$;
* the Galois-type order correspondence between $S$-varieties $V_S(I)$ and $S$-radicals
  $\sqrt[S]{I}$, together with the multiplicative identity
  $\sqrt[S]{\sqrt[S]{I}\sqrt[S]{J}} = \sqrt[S]{IJ}$;
* $S$-radically finite ideals, quasi-compactness of $D_S(I)$ in the $S$-Zariski topology, and the
  characterizations of $S$-Zariski Noetherianness of $\mathrm{Spec}_S R$ via $S$-radically finite
  ideals, prime ideals disjoint from $S$, and the ascending chain condition on $S$-radical ideals.

## Main declarations

* `Papers.arxiv_2208_01986.sRadical`: the $S$-radical ideal $\sqrt[S]{I}$.
* `Papers.arxiv_2208_01986.sRadical_eq_sInf`: intersection formula
  $\sqrt[S]{I} = \bigcap_{I \subseteq P,\, P \cap S = \emptyset} P$.
* `Papers.arxiv_2208_01986.sZeroLocus_sRadical_correspondence`: correspondence between $V_S(I)$
  and $\sqrt[S]{I}$.
* `Papers.arxiv_2208_01986.sRadical_sRadical_mul`:
  $\sqrt[S]{\sqrt[S]{I}\sqrt[S]{J}} = \sqrt[S]{IJ}$.
* `Papers.arxiv_2208_01986.IsSRadicallyFinite` and
  `Papers.arxiv_2208_01986.isSRadicallyFinite_iff_exists_fg_le`: $S$-radically finite ideals.
* `Papers.arxiv_2208_01986.isCompact_sBasicOpenIdeal_iff`: $D_S(I)$ is $S$-Zariski quasi-compact
  iff $I$ is $S$-radically finite.
* `Papers.arxiv_2208_01986.sZariski_noetherianSpace_tfae` and
  `Papers.arxiv_2208_01986.sZariski_noetherianSpace_iff_acc_sRadical`: $S$-Zariski Noetherian
  characterizations.

## Source correspondence

* `main.tex`, Section 2 (lines 92–153): $S$-radical definition,
   (lines 96–98), $S$-variety correspondence proposition (lines 103–111),
  $S$-radically finite definition and sub-ideal lemma (lines 118–123), quasi-compactness of
  $D_S(I)$ (lines 128–130), and the two $S$-Zariski Noetherianness theorems (lines 134–150).
* `main.tex`, Section 4, first lemma (lines 176–178):
  $\sqrt[S]{\sqrt[S]{I}\sqrt[S]{J}} = \sqrt[S]{IJ}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01986

open Set TopologicalSpace

section SRadical

variable {R : Type*} [CommRing R]

private theorem exists_mem_pow_pos_of_exists_mem_pow {S : Submonoid R} {I : Ideal R} {a : R}
    (h : ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I) :
    ∃ s ∈ S, ∃ n : ℕ, 0 < n ∧ s * a ^ n ∈ I := by
  obtain ⟨s, hs, n, hsan⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsI : s ∈ I := by simpa using hsan
    exact ⟨s, hs, 1, Nat.one_pos, by simpa using I.mul_mem_right a hsI⟩
  · exact ⟨s, hs, n, hn, hsan⟩

/-- The `S`-radical `√_S(I)` of an ideal `I` of `R`, consisting of all `a : R` such that
`s * a ^ n ∈ I` for some `s ∈ S` and `n : ℕ`. -/
def sRadical (S : Submonoid R) (I : Ideal R) : Ideal R where
  carrier := {a : R | ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I}
  zero_mem' := ⟨1, S.one_mem, 1, by simp⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨s₁, hs₁, n₁, _, ha₁⟩ := exists_mem_pow_pos_of_exists_mem_pow ha
    obtain ⟨s₂, hs₂, n₂, _, hb₂⟩ := exists_mem_pow_pos_of_exists_mem_pow hb
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, n₁ + n₂, ?_⟩
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem I fun k _ ↦ ?_
    by_cases hkn : n₁ ≤ k
    · have hpow : a ^ k = a ^ n₁ * a ^ (k - n₁) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      have hterm : (s₁ * s₂) * (a ^ k * b ^ (n₁ + n₂ - k) * ↑((n₁ + n₂).choose k)) =
          (s₂ * a ^ (k - n₁) * b ^ (n₁ + n₂ - k) * ↑((n₁ + n₂).choose k)) * (s₁ * a ^ n₁) := by
        rw [hpow]
        ring
      rw [hterm]
      exact I.mul_mem_left _ ha₁
    · have hkn' : n₂ ≤ n₁ + n₂ - k := by omega
      have hpow : b ^ (n₁ + n₂ - k) = b ^ n₂ * b ^ (n₁ + n₂ - k - n₂) := by
        rw [← pow_add, Nat.add_sub_of_le hkn']
      have hterm : (s₁ * s₂) * (a ^ k * b ^ (n₁ + n₂ - k) * ↑((n₁ + n₂).choose k)) =
          (s₁ * a ^ k * b ^ (n₁ + n₂ - k - n₂) * ↑((n₁ + n₂).choose k)) * (s₂ * b ^ n₂) := by
        rw [hpow]
        ring
      rw [hterm]
      exact I.mul_mem_left _ hb₂
  smul_mem' := by
    rintro r a ⟨s, hs, n, hsan⟩
    refine ⟨s, hs, n, ?_⟩
    have hterm : s * (r • a) ^ n = r ^ n * (s * a ^ n) := by
      simp only [smul_eq_mul, mul_pow]
      ring
    rw [hterm]
    exact I.mul_mem_left (r ^ n) hsan

@[simp]
theorem mem_sRadical {S : Submonoid R} {I : Ideal R} {a : R} :
    a ∈ sRadical S I ↔ ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I := by
  rfl

theorem mem_sRadical_iff_exists_pos {S : Submonoid R} {I : Ideal R} {a : R} :
    a ∈ sRadical S I ↔ ∃ s ∈ S, ∃ n : ℕ, 0 < n ∧ s * a ^ n ∈ I :=
  ⟨exists_mem_pow_pos_of_exists_mem_pow, fun ⟨s, hs, n, _, h⟩ ↦ ⟨s, hs, n, h⟩⟩

theorem le_sRadical (S : Submonoid R) (I : Ideal R) : I ≤ sRadical S I := fun _ ha ↦
  ⟨1, S.one_mem, 1, by simpa using ha⟩

theorem sRadical_mono {S : Submonoid R} {I J : Ideal R} (h : I ≤ J) :
    sRadical S I ≤ sRadical S J := fun _ ⟨s, hs, n, hsan⟩ ↦ ⟨s, hs, n, h hsan⟩

/-- The `S`-radical of an ideal `I` equals the intersection of all prime ideals `P` containing `I`
and disjoint from `S`. -/
theorem sRadical_eq_sInf (S : Submonoid R) (I : Ideal R) :
    sRadical S I = sInf {P : Ideal R | I ≤ P ∧ P.IsPrime ∧ Disjoint (P : Set R) (S : Set R)} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf fun P ⟨hIP, hPprime, hPdisj⟩ x hx ↦ ?_
    obtain ⟨s, hs, n, hsan⟩ := mem_sRadical.mp hx
    have hsxn : s * x ^ n ∈ P := hIP hsan
    have hxn : x ^ n ∈ P :=
      (hPprime.mem_or_mem hsxn).resolve_left fun hsP ↦ Set.disjoint_left.mp hPdisj hsP hs
    exact hPprime.mem_of_pow_mem n hxn
  · intro y hy
    by_contra hy_not
    let S' : Submonoid R :=
      { carrier := {z : R | ∃ s ∈ S, ∃ n : ℕ, z = s * y ^ n}
        one_mem' := ⟨1, S.one_mem, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨s₁, hs₁, n₁, rfl⟩ ⟨s₂, hs₂, n₂, rfl⟩
          exact ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, n₁ + n₂, by rw [pow_add]; ring⟩ }
    have hd : Disjoint (I : Set R) (S' : Set R) := by
      refine Set.disjoint_left.mpr fun z hzI hzS' ↦ ?_
      obtain ⟨s, hs, n, rfl⟩ := hzS'
      exact hy_not ⟨s, hs, n, hzI⟩
    obtain ⟨Q, hQprime, hIQ, hQdisj⟩ := Ideal.exists_le_prime_disjoint I S' hd
    have hQdisjS : Disjoint (Q : Set R) (S : Set R) := by
      refine Set.disjoint_left.mpr fun s hsQ hsS ↦ ?_
      have hsS' : s ∈ S' := ⟨s, hsS, 0, by simp⟩
      exact Set.disjoint_left.mp hQdisj hsQ hsS'
    have hyQ : y ∈ Q := (Submodule.mem_sInf.mp hy) Q ⟨hIQ, hQprime, hQdisjS⟩
    have hyS' : y ∈ S' := ⟨1, S.one_mem, 1, by simp⟩
    exact Set.disjoint_left.mp hQdisj hyQ hyS'

/-- If `Q` is a prime ideal disjoint from `S`, then `√_S(Q) = Q`. -/
theorem sRadical_eq_self_of_isPrime {S : Submonoid R} {Q : Ideal R} (hQ : Q.IsPrime)
    (hd : Disjoint (Q : Set R) (S : Set R)) : sRadical S Q = Q := by
  refine le_antisymm ?_ (le_sRadical S Q)
  rw [sRadical_eq_sInf]
  exact sInf_le ⟨le_rfl, hQ, hd⟩

@[simp]
theorem sRadical_idem (S : Submonoid R) (I : Ideal R) :
    sRadical S (sRadical S I) = sRadical S I := by
  refine le_antisymm ?_ (le_sRadical S _)
  rw [sRadical_eq_sInf S (sRadical S I), sRadical_eq_sInf S I]
  refine le_sInf fun P ⟨hIP, hPprime, hPdisj⟩ ↦ sInf_le ⟨?_, hPprime, hPdisj⟩
  rw [← sRadical_eq_sInf S I]
  exact (sRadical_mono hIP).trans_eq (sRadical_eq_self_of_isPrime hPprime hPdisj)

theorem sRadical_le_iff {S : Submonoid R} {I J : Ideal R} :
    sRadical S I ≤ sRadical S J ↔ I ≤ sRadical S J :=
  ⟨fun h ↦ (le_sRadical S I).trans h, fun h ↦ (sRadical_mono h).trans_eq (sRadical_idem S J)⟩

/-- For every ideal `I` of `R`, `V_S(√_S(I)) = V_S(I)`. -/
@[simp]
theorem sZeroLocus_sRadical (S : Submonoid R) (I : Ideal R) :
    sZeroLocus S (sRadical S I : Set R) = sZeroLocus S (I : Set R) := by
  refine Subset.antisymm (sZeroLocus_anti_mono (le_sRadical S I)) ?_
  intro P hP
  rw [mem_sZeroLocus_iff_subset_toPrimeSpectrum] at hP ⊢
  have hdisj : Disjoint ((P.toPrimeSpectrum).asIdeal : Set R) (S : Set R) :=
    P.disjoint_toPrimeSpectrum_asIdeal
  calc
    (sRadical S I : Set R) ⊆ (sRadical S (P.toPrimeSpectrum).asIdeal : Set R) :=
      sRadical_mono hP
    _ = ((P.toPrimeSpectrum).asIdeal : Set R) := by
      rw [sRadical_eq_self_of_isPrime (P.toPrimeSpectrum).isPrime hdisj]

/-- Inclusion of `S`-varieties reverses `S`-radical inclusion:
`V_S(I) ⊆ V_S(J) ↔ √_S(J) ≤ √_S(I)`. -/
theorem sZeroLocus_subset_iff {S : Submonoid R} {I J : Ideal R} :
    sZeroLocus S (I : Set R) ⊆ sZeroLocus S (J : Set R) ↔ sRadical S J ≤ sRadical S I := by
  constructor
  · intro hsub
    rw [sRadical_eq_sInf S I]
    refine le_sInf fun P ⟨hIP, hPprime, hPdisj⟩ ↦ ?_
    let pS : SPrimeSpectrum R S := SPrimeSpectrum.ofPrimeDisjoint P hPprime hPdisj
    have hpI : pS ∈ sZeroLocus S (I : Set R) := by
      rw [mem_sZeroLocus_iff_subset_toPrimeSpectrum, SPrimeSpectrum.toPrimeSpectrum_ofPrimeDisjoint]
      exact hIP
    have hpJ : pS ∈ sZeroLocus S (J : Set R) := hsub hpI
    rw [mem_sZeroLocus_iff_subset_toPrimeSpectrum,
      SPrimeSpectrum.toPrimeSpectrum_ofPrimeDisjoint] at hpJ
    calc
      sRadical S J ≤ sRadical S P := sRadical_mono hpJ
      _ = P := sRadical_eq_self_of_isPrime hPprime hPdisj
  · intro hle
    rw [← sZeroLocus_sRadical S I, ← sZeroLocus_sRadical S J]
    exact sZeroLocus_anti_mono hle

/-- Equality of `S`-varieties characterizes equality of `S`-radicals:
`V_S(I) = V_S(J) ↔ √_S(I) = √_S(J)`. -/
theorem sZeroLocus_eq_iff {S : Submonoid R} {I J : Ideal R} :
    sZeroLocus S (I : Set R) = sZeroLocus S (J : Set R) ↔ sRadical S I = sRadical S J := by
  rw [Set.Subset.antisymm_iff, sZeroLocus_subset_iff, sZeroLocus_subset_iff, and_comm,
    ← le_antisymm_iff]

/-- `V_S(I) = Spec_S R ↔ √_S(I) = √_S(0)`. -/
theorem sZeroLocus_eq_univ_iff {S : Submonoid R} {I : Ideal R} :
    sZeroLocus S (I : Set R) = Set.univ ↔ sRadical S I = sRadical S ⊥ := by
  rw [← sZeroLocus_bot S, sZeroLocus_eq_iff]

@[simp]
theorem sRadical_top (S : Submonoid R) : sRadical S ⊤ = ⊤ :=
  top_unique (le_sRadical S ⊤)

/-- `√_S(I) = R` if and only if `I ∩ S ≠ ∅`. -/
theorem sRadical_eq_top_iff {S : Submonoid R} {I : Ideal R} :
    sRadical S I = ⊤ ↔ ((I : Set R) ∩ (S : Set R)).Nonempty := by
  constructor
  · intro htop
    have h1 : (1 : R) ∈ sRadical S I := htop ▸ Submodule.mem_top
    obtain ⟨s, hs, n, hsn⟩ := mem_sRadical.mp h1
    exact ⟨s, by simpa using hsn, hs⟩
  · rintro ⟨s, hsI, hsS⟩
    rw [Ideal.eq_top_iff_one]
    exact ⟨s, hsS, 1, by simpa using hsI⟩

/-- `V_S(I) = ∅ ↔ √_S(I) = R`. -/
theorem sZeroLocus_eq_empty_iff_sRadical_eq_top {S : Submonoid R} {I : Ideal R} :
    sZeroLocus S (I : Set R) = ∅ ↔ sRadical S I = ⊤ := by
  rw [← sZeroLocus_top S, sZeroLocus_eq_iff, sRadical_top]

theorem sZeroLocus_eq_empty_iff_inter_nonempty {S : Submonoid R} {I : Ideal R} :
    sZeroLocus S (I : Set R) = ∅ ↔ ((I : Set R) ∩ (S : Set R)).Nonempty :=
  sZeroLocus_eq_empty_iff_sRadical_eq_top.trans sRadical_eq_top_iff

/-- Bundled four-part correspondence between `S`-varieties `V_S(I)` and `S`-radicals `√_S(I)`. -/
theorem sZeroLocus_sRadical_correspondence (S : Submonoid R) (I J : Ideal R) :
    (sZeroLocus S (I : Set R) ⊆ sZeroLocus S (J : Set R) ↔ sRadical S J ≤ sRadical S I) ∧
    (sZeroLocus S (I : Set R) = sZeroLocus S (J : Set R) ↔ sRadical S I = sRadical S J) ∧
    (sZeroLocus S (I : Set R) = Set.univ ↔ sRadical S I = sRadical S ⊥) ∧
    ((sZeroLocus S (I : Set R) = ∅ ↔ sRadical S I = ⊤) ∧
      (sRadical S I = ⊤ ↔ ((I : Set R) ∩ (S : Set R)).Nonempty)) :=
  ⟨sZeroLocus_subset_iff, sZeroLocus_eq_iff, sZeroLocus_eq_univ_iff,
   ⟨sZeroLocus_eq_empty_iff_sRadical_eq_top, sRadical_eq_top_iff⟩⟩

/-- Multiplicative identity for `S`-radicals: `√_S(√_S(I) * √_S(J)) = √_S(I * J)`. -/
theorem sRadical_sRadical_mul (S : Submonoid R) (I J : Ideal R) :
    sRadical S (sRadical S I * sRadical S J) = sRadical S (I * J) := by
  refine le_antisymm ?_ (sRadical_mono (Ideal.mul_mono (le_sRadical S I) (le_sRadical S J)))
  have hmul_le : sRadical S I * sRadical S J ≤ sRadical S (I * J) := by
    rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨s₁, hs₁, n₁, _, ha₁⟩ := mem_sRadical_iff_exists_pos.mp ha
    obtain ⟨s₂, hs₂, n₂, _, hb₂⟩ := mem_sRadical_iff_exists_pos.mp hb
    refine mem_sRadical.mpr ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, n₁ + n₂, ?_⟩
    have hterm : (s₁ * s₂) * (a * b) ^ (n₁ + n₂) =
        ((s₁ * a ^ n₁) * a ^ n₂) * ((s₂ * b ^ n₂) * b ^ n₁) := by
      rw [mul_pow, pow_add, pow_add]
      ring
    rw [hterm]
    exact Ideal.mul_mem_mul (I.mul_mem_right _ ha₁) (J.mul_mem_right _ hb₂)
  exact (sRadical_mono hmul_le).trans_eq (sRadical_idem S (I * J))

/-! ### $S$-radically finite ideals and $S$-Zariski Noetherianness -/

/-- An ideal `I` of `R` is `S`-radically finite if `√_S(I) = √_S(J)` for some finitely generated
ideal `J` of `R`. -/
def IsSRadicallyFinite (S : Submonoid R) (I : Ideal R) : Prop :=
  ∃ J : Ideal R, J.FG ∧ sRadical S I = sRadical S J

theorem isSRadicallyFinite_def (S : Submonoid R) (I : Ideal R) :
    IsSRadicallyFinite S I ↔ ∃ J : Ideal R, J.FG ∧ sRadical S I = sRadical S J := by
  rfl

theorem IsSRadicallyFinite.of_fg {S : Submonoid R} {I : Ideal R} (hI : I.FG) :
    IsSRadicallyFinite S I :=
  ⟨I, hI, rfl⟩

/-- An ideal `I` is `S`-radically finite if and only if `I` contains a finitely generated sub-ideal
`J ≤ I` such that `√_S(I) = √_S(J)`. -/
theorem isSRadicallyFinite_iff_exists_fg_le {S : Submonoid R} {I : Ideal R} :
    IsSRadicallyFinite S I ↔ ∃ J : Ideal R, J ≤ I ∧ J.FG ∧ sRadical S I = sRadical S J := by
  constructor
  · rintro ⟨J₀, hJ₀fg, hrad⟩
    classical
    obtain ⟨F, hF⟩ := hJ₀fg
    have hmem : ∀ a ∈ F, ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I := by
      intro a ha
      have haJ₀ : a ∈ sRadical S I := hrad.symm ▸ le_sRadical S J₀ (hF ▸ Ideal.subset_span ha)
      exact mem_sRadical.mp haJ₀
    choose s hs n hsn using fun a : F ↦ hmem a.1 a.2
    let J : Ideal R := Ideal.span (Set.range fun a : F ↦ s a * (a : R) ^ n a)
    have hJle : J ≤ I := by
      rw [Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      exact hsn a
    have hJfg : J.FG := ⟨Finset.univ.image fun a : F ↦ s a * (a : R) ^ n a, by simp [J]⟩
    have hJ₀_le_J : J₀ ≤ sRadical S J := by
      rw [← hF, Ideal.span_le]
      intro a ha
      exact mem_sRadical.mpr ⟨s ⟨a, ha⟩, hs ⟨a, ha⟩, n ⟨a, ha⟩,
        Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩⟩
    have hrad_eq : sRadical S I = sRadical S J := by
      refine le_antisymm ?_ (sRadical_mono hJle)
      rw [hrad]
      exact sRadical_le_iff.mpr hJ₀_le_J
    exact ⟨J, hJle, hJfg, hrad_eq⟩
  · rintro ⟨J, _, hJfg, hrad⟩
    exact ⟨J, hJfg, hrad⟩

/-- Every principal `S`-Zariski open set `D_S(a)` is quasi-compact in the `S`-Zariski topology. -/
theorem isCompact_sBasicOpen (S : Submonoid R) (a : R) :
    IsCompact (sBasicOpen S a) := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hsub ↦ ?_
  choose J hJ using fun i : ι ↦ isOpen_iff_exists_sBasicOpenIdeal.mp (hUo i)
  have hiUnion : (⋃ i, U i) = sBasicOpenIdeal S (⨆ i, J i) := by
    rw [sBasicOpenIdeal_eq_compl, ← iInter_sZeroLocus_eq_iSup, compl_iInter]
    exact iUnion_congr fun i ↦ (hJ i).trans (sBasicOpenIdeal_eq_compl S (J i))
  have hzero : sZeroLocus S ((⨆ i, J i : Ideal R) : Set R) ⊆
      sZeroLocus S (Ideal.span ({a} : Set R) : Set R) := by
    rw [sZeroLocus_span S ({a} : Set R), ← compl_sBasicOpen S a, ← compl_sBasicOpenIdeal]
    exact Set.compl_subset_compl.mpr (hsub.trans_eq hiUnion)
  have ha_rad : a ∈ sRadical S (⨆ i, J i) :=
    (sZeroLocus_subset_iff.mp hzero) (le_sRadical S _ (Ideal.subset_span rfl))
  obtain ⟨s, hs, n, hsan⟩ := mem_sRadical.mp ha_rad
  obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hsan
  refine ⟨F, fun P hP ↦ ?_⟩
  have hnot : ¬ s * a ^ n ∈ (P.toPrimeSpectrum).asIdeal := by
    intro hmem
    have han : a ^ n ∈ (P.toPrimeSpectrum).asIdeal :=
      ((P.toPrimeSpectrum).isPrime.mem_or_mem hmem).resolve_left fun hsP ↦
        Set.disjoint_left.mp P.disjoint_toPrimeSpectrum_asIdeal hsP hs
    have haP : a ∈ (P.toPrimeSpectrum).asIdeal :=
      (P.toPrimeSpectrum).isPrime.mem_of_pow_mem n han
    exact (mem_sBasicOpen_iff_notMem_toPrimeSpectrum.mp hP) haP
  have hnot_iSup : ¬ (⨆ i ∈ F, J i : Ideal R) ≤ (P.toPrimeSpectrum).asIdeal :=
    fun hle ↦ hnot (hle hF)
  simp only [iSup_le_iff] at hnot_iSup
  push Not at hnot_iSup
  obtain ⟨i, hiF, hJi⟩ := hnot_iSup
  have hPJ : P ∈ sBasicOpenIdeal S (J i) := by
    rw [sBasicOpenIdeal_eq_compl, Set.mem_compl_iff, mem_sZeroLocus_iff_subset_toPrimeSpectrum]
    exact hJi
  exact Set.mem_biUnion hiF ((hJ i).symm ▸ hPJ)

/-- For any ideal `I` of `R`, the `S`-Zariski open set `D_S(I)` is quasi-compact with respect to
the `S`-Zariski topology if and only if `I` is `S`-radically finite. -/
theorem isCompact_sBasicOpenIdeal_iff {S : Submonoid R} {I : Ideal R} :
    IsCompact (sBasicOpenIdeal S I) ↔ IsSRadicallyFinite S I := by
  constructor
  · intro hcomp
    classical
    have hcov : sBasicOpenIdeal S I ⊆ ⋃ a : I, sBasicOpen S a.1 := by
      intro P hP
      rw [sBasicOpenIdeal_eq_biUnion_sBasicOpen] at hP
      obtain ⟨a, haI, hPa⟩ := Set.mem_iUnion₂.mp hP
      exact Set.mem_iUnion.mpr ⟨⟨a, haI⟩, hPa⟩
    obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun a : I ↦ sBasicOpen S a.1)
      (fun a ↦ isOpen_sBasicOpen S a.1) hcov
    let J : Ideal R := Ideal.span ((fun a : I ↦ a.1) '' (F : Set I))
    have hJfg : J.FG := ⟨F.image (fun a : I ↦ a.1), by simp [J]⟩
    have hJle : J ≤ I := by
      rw [Ideal.span_le]
      rintro _ ⟨a, _, rfl⟩
      exact a.2
    have hopen_eq : sBasicOpenIdeal S I = sBasicOpenIdeal S J := by
      refine Subset.antisymm ?_ ?_
      · refine hF.trans fun P hP ↦ ?_
        obtain ⟨a, haF, hPa⟩ := Set.mem_iUnion₂.mp hP
        rw [sBasicOpenIdeal_eq_biUnion_sBasicOpen]
        exact Set.mem_biUnion (Ideal.subset_span ⟨a, haF, rfl⟩) hPa
      · rw [sBasicOpenIdeal_eq_compl, sBasicOpenIdeal_eq_compl, Set.compl_subset_compl]
        exact sZeroLocus_anti_mono hJle
    have hzero_eq : sZeroLocus S (I : Set R) = sZeroLocus S (J : Set R) := by
      rw [← compl_sBasicOpenIdeal S I, ← compl_sBasicOpenIdeal S J, hopen_eq]
    exact ⟨J, hJfg, sZeroLocus_eq_iff.mp hzero_eq⟩
  · rintro ⟨J, hJfg, hrad⟩
    obtain ⟨F, hF⟩ := hJfg
    have hzero_eq : sZeroLocus S (I : Set R) = sZeroLocus S (J : Set R) :=
      sZeroLocus_eq_iff.mpr hrad
    have hopen_eq : sBasicOpenIdeal S I = ⋃ a ∈ F, sBasicOpen S a := by
      ext P
      rw [sBasicOpenIdeal_eq_compl, hzero_eq, ← hF, sZeroLocus_span]
      simp only [Set.mem_compl_iff, mem_sZeroLocus_iff_subset_toPrimeSpectrum,
        Set.mem_iUnion, exists_prop, mem_sBasicOpen_iff_notMem_toPrimeSpectrum]
      constructor
      · intro hnot
        by_contra! hall
        exact hnot fun x hx ↦ hall x hx
      · rintro ⟨a, haF, haP⟩ hsub
        exact haP (hsub haF)
    rw [hopen_eq]
    exact F.isCompact_biUnion fun a _ ↦ isCompact_sBasicOpen S a

/-- Equivalence of `S`-Zariski Noetherianness of `Spec_S R`, `S`-radical finiteness of every ideal
of `R`, and `S`-radical finiteness of every prime ideal of `R` disjoint from `S`. -/
theorem sZariski_noetherianSpace_tfae (S : Submonoid R) :
    List.TFAE
      [NoetherianSpace (SPrimeSpectrum R S),
       ∀ I : Ideal R, IsSRadicallyFinite S I,
       ∀ P : Ideal R, P.IsPrime → Disjoint (P : Set R) (S : Set R) →
         ∃ I₀ : Ideal R, I₀ ≤ P ∧ I₀.FG ∧ P = sRadical S I₀] := by
  tfae_have 1 → 2 := by
    intro hnoeth I
    have hcomp : IsCompact (sBasicOpenIdeal S I) :=
      (TopologicalSpace.noetherianSpace_iff_opens (SPrimeSpectrum R S)).mp hnoeth
        ⟨sBasicOpenIdeal S I, isOpen_sBasicOpenIdeal S I⟩
    exact isCompact_sBasicOpenIdeal_iff.mp hcomp
  tfae_have 2 → 3 := by
    intro hall P hPprime hPdisj
    obtain ⟨I₀, hI₀le, hI₀fg, hrad⟩ := isSRadicallyFinite_iff_exists_fg_le.mp (hall P)
    exact ⟨I₀, hI₀le, hI₀fg, (sRadical_eq_self_of_isPrime hPprime hPdisj).symm.trans hrad⟩
  tfae_have 3 → 2 := by
    intro hprime I
    by_contra hnot
    let Γ : Set (Ideal R) := {L : Ideal R | ¬ IsSRadicallyFinite S L}
    have htop_fg : (⊤ : Ideal R).FG := ⟨{1}, by simp⟩
    have hdisj_of_mem : ∀ {L : Ideal R}, L ∈ Γ → Disjoint (L : Set R) (S : Set R) := by
      intro L hL
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hinter
      have hne : ((L : Set R) ∩ (S : Set R)).Nonempty := Set.nonempty_iff_ne_empty.mpr hinter
      have htop : sRadical S L = ⊤ := sRadical_eq_top_iff.mpr hne
      exact hL ⟨⊤, htop_fg, htop.trans (sRadical_top S).symm⟩
    have hchain : ∀ c ⊆ Γ, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ Γ, ∀ z ∈ c, z ≤ ub := by
      intro c hcΓ hc y hy
      refine ⟨sSup c, ?_, fun z hz ↦ le_sSup hz⟩
      intro hub_fg
      obtain ⟨K, hKle, hKfg, hKrad⟩ := isSRadicallyFinite_iff_exists_fg_le.mp hub_fg
      have hKfg' : K.FG := hKfg
      obtain ⟨F, hF⟩ := hKfg
      have hFsub : (F : Set R) ⊆ ⋃ z ∈ c, (z : Set R) := by
        intro x hxF
        have hxSup : x ∈ sSup c := hKle (hF ▸ Ideal.subset_span hxF)
        obtain ⟨z, hzc, hxz⟩ :=
          (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp hxSup
        exact Set.mem_biUnion hzc hxz
      obtain ⟨z₀, hz₀c, hFz₀⟩ :=
        hc.directedOn.exists_mem_subset_of_finset_subset_biUnion ⟨y, hy⟩ hFsub
      have hKz₀ : K ≤ z₀ := by
        rw [← hF, Ideal.span_le]
        exact hFz₀
      have hz₀_rad : sRadical S z₀ = sRadical S K := by
        refine le_antisymm ?_ (sRadical_mono hKz₀)
        exact (sRadical_mono (le_sSup hz₀c)).trans_eq hKrad
      exact hcΓ hz₀c ⟨K, hKfg', hz₀_rad⟩
    obtain ⟨Q, _, hQmax⟩ := zorn_le_nonempty₀ Γ hchain I hnot
    have hQdisj : Disjoint (Q : Set R) (S : Set R) := hdisj_of_mem hQmax.prop
    have hQprime : Q.IsPrime := by
      refine ⟨?_, fun {a b} hab ↦ ?_⟩
      · intro hQtop
        exact Set.disjoint_left.mp hQdisj (hQtop ▸ Submodule.mem_top) S.one_mem
      · by_contra! hnor
        obtain ⟨haQ, hbQ⟩ := hnor
        have hQa_gt : ¬ (Q ⊔ Ideal.span {a} ≤ Q) := fun hle ↦
          haQ (hle (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        have hQb_gt : ¬ (Q ⊔ Ideal.span {b} ≤ Q) := fun hle ↦
          hbQ (hle (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        have hQa_fg : IsSRadicallyFinite S (Q ⊔ Ideal.span {a}) := by
          by_contra hmem
          exact hQa_gt (hQmax.le_of_ge hmem le_sup_left)
        have hQb_fg : IsSRadicallyFinite S (Q ⊔ Ideal.span {b}) := by
          by_contra hmem
          exact hQb_gt (hQmax.le_of_ge hmem le_sup_left)
        obtain ⟨A₀, hA₀fg, hArad⟩ := hQa_fg
        obtain ⟨B₀, hB₀fg, hBrad⟩ := hQb_fg
        have hprod_le : (Q ⊔ Ideal.span {a}) * (Q ⊔ Ideal.span {b}) ≤ Q := by
          rw [Ideal.mul_le]
          intro x hx y hy
          obtain ⟨q₁, hq₁, r₁, hr₁, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨q₂, hq₂, r₂, hr₂, rfl⟩ := Submodule.mem_sup.mp hy
          obtain ⟨c₁, rfl⟩ := Ideal.mem_span_singleton'.mp hr₁
          obtain ⟨c₂, rfl⟩ := Ideal.mem_span_singleton'.mp hr₂
          have hring : (q₁ + c₁ * a) * (q₂ + c₂ * b) =
              q₁ * (q₂ + c₂ * b) + c₁ * a * q₂ + (c₁ * c₂) * (a * b) := by ring
          rw [hring]
          exact Q.add_mem (Q.add_mem (Q.mul_mem_right _ hq₁) (Q.mul_mem_left _ hq₂))
            (Q.mul_mem_left _ hab)
        have hQ_le_rad : Q ≤ sRadical S ((Q ⊔ Ideal.span {a}) * (Q ⊔ Ideal.span {b})) := by
          intro q hq
          refine mem_sRadical.mpr ⟨1, S.one_mem, 2, ?_⟩
          simpa [sq] using Ideal.mul_mem_mul (Ideal.mem_sup_left hq) (Ideal.mem_sup_left hq)
        have hQrad_eq : sRadical S Q = sRadical S (A₀ * B₀) := by
          calc
            sRadical S Q = sRadical S ((Q ⊔ Ideal.span {a}) * (Q ⊔ Ideal.span {b})) :=
              le_antisymm (sRadical_le_iff.mpr hQ_le_rad) (sRadical_mono hprod_le)
            _ = sRadical S (sRadical S (Q ⊔ Ideal.span {a}) *
                  sRadical S (Q ⊔ Ideal.span {b})) := (sRadical_sRadical_mul S _ _).symm
            _ = sRadical S (sRadical S A₀ * sRadical S B₀) := by rw [hArad, hBrad]
            _ = sRadical S (A₀ * B₀) := sRadical_sRadical_mul S A₀ B₀
        exact hQmax.prop ⟨A₀ * B₀, Submodule.FG.mul hA₀fg hB₀fg, hQrad_eq⟩
    obtain ⟨I₀, _, hI₀fg, hPeq⟩ := hprime Q hQprime hQdisj
    have hQrad : sRadical S Q = sRadical S I₀ := by
      rw [sRadical_eq_self_of_isPrime hQprime hQdisj, hPeq]
    exact hQmax.prop ⟨I₀, hI₀fg, hQrad⟩
  tfae_have 2 → 1 := by
    intro hall
    rw [TopologicalSpace.noetherianSpace_iff_opens]
    rintro ⟨U, hU⟩
    obtain ⟨I, rfl⟩ := isOpen_iff_exists_sBasicOpenIdeal.mp hU
    exact isCompact_sBasicOpenIdeal_iff.mpr (hall I)
  tfae_finish

/-- An ideal `I` of `R` is an `S`-radical ideal if `√_S(I) = I`. -/
def IsSRadical (S : Submonoid R) (I : Ideal R) : Prop :=
  sRadical S I = I

@[simp]
theorem isSRadical_iff {S : Submonoid R} {I : Ideal R} :
    IsSRadical S I ↔ sRadical S I = I := by
  rfl

theorem isSRadical_sRadical (S : Submonoid R) (I : Ideal R) :
    IsSRadical S (sRadical S I) :=
  sRadical_idem S I

private def openToSRadicalCarrier (S : Submonoid R) (U : Opens (SPrimeSpectrum R S)) : Ideal R :=
  sInf {P : Ideal R | ∃ Q : SPrimeSpectrum R S,
    Q ∉ (U : Set (SPrimeSpectrum R S)) ∧ P = (Q.toPrimeSpectrum).asIdeal}

private theorem openToSRadicalCarrier_eq {S : Submonoid R} {U : Opens (SPrimeSpectrum R S)}
    {I : Ideal R} (hI : (U : Set (SPrimeSpectrum R S)) = sBasicOpenIdeal S I) :
    openToSRadicalCarrier S U = sRadical S I := by
  refine le_antisymm ?_ ?_
  · rw [sRadical_eq_sInf]
    refine le_sInf fun P ⟨hIP, hPprime, hPdisj⟩ ↦ sInf_le ?_
    let Q : SPrimeSpectrum R S := SPrimeSpectrum.ofPrimeDisjoint P hPprime hPdisj
    have hQeq : (Q.toPrimeSpectrum).asIdeal = P :=
      congrArg PrimeSpectrum.asIdeal
        (SPrimeSpectrum.toPrimeSpectrum_ofPrimeDisjoint P hPprime hPdisj)
    refine ⟨Q, ?_, hQeq.symm⟩
    rw [hI, sBasicOpenIdeal_eq_compl, Set.notMem_compl_iff,
      mem_sZeroLocus_iff_subset_toPrimeSpectrum, hQeq]
    exact hIP
  · refine le_sInf ?_
    rintro P ⟨Q, hQU, rfl⟩
    have hQI : Q ∈ sZeroLocus S (I : Set R) := by
      have hnot : Q ∉ sBasicOpenIdeal S I := hI ▸ hQU
      simpa [sBasicOpenIdeal_eq_compl] using hnot
    calc
      sRadical S I ≤ sRadical S (Q.toPrimeSpectrum).asIdeal :=
        sRadical_mono (mem_sZeroLocus_iff_subset_toPrimeSpectrum.mp hQI)
      _ = (Q.toPrimeSpectrum).asIdeal :=
        sRadical_eq_self_of_isPrime (Q.toPrimeSpectrum).isPrime
          Q.disjoint_toPrimeSpectrum_asIdeal

/-- Order isomorphism between the open subsets of `Spec_S R` (in the `S`-Zariski topology) and the
`S`-radical ideals of `R`: `D_S(I) ⊆ D_S(J) ↔ √_S(I) ≤ √_S(J)`. -/
def opensOrderIsoSRadicalIdeals (S : Submonoid R) :
    Opens (SPrimeSpectrum R S) ≃o {I : Ideal R // IsSRadical S I} where
  toFun U :=
    ⟨openToSRadicalCarrier S U, by
      obtain ⟨I, hI⟩ := isOpen_iff_exists_sBasicOpenIdeal.mp U.isOpen
      rw [openToSRadicalCarrier_eq hI]
      exact isSRadical_sRadical S I⟩
  invFun I := ⟨sBasicOpenIdeal S I.1, isOpen_sBasicOpenIdeal S I.1⟩
  left_inv U := by
    ext Q
    obtain ⟨I, hI⟩ := isOpen_iff_exists_sBasicOpenIdeal.mp U.isOpen
    change Q ∈ sBasicOpenIdeal S (openToSRadicalCarrier S U) ↔
      Q ∈ (U : Set (SPrimeSpectrum R S))
    rw [openToSRadicalCarrier_eq hI, sBasicOpenIdeal_eq_compl, sZeroLocus_sRadical,
      ← sBasicOpenIdeal_eq_compl, ← hI]
  right_inv I := by
    ext1
    change openToSRadicalCarrier S ⟨sBasicOpenIdeal S I.1, isOpen_sBasicOpenIdeal S I.1⟩ = I.1
    rw [openToSRadicalCarrier_eq (I := I.1) rfl, I.2]
  map_rel_iff' := by
    intro U V
    obtain ⟨I, hI⟩ := isOpen_iff_exists_sBasicOpenIdeal.mp U.isOpen
    obtain ⟨J, hJ⟩ := isOpen_iff_exists_sBasicOpenIdeal.mp V.isOpen
    change openToSRadicalCarrier S U ≤ openToSRadicalCarrier S V ↔ U ≤ V
    rw [openToSRadicalCarrier_eq hI, openToSRadicalCarrier_eq hJ, ← sZeroLocus_subset_iff,
      ← Set.compl_subset_compl, ← sBasicOpenIdeal_eq_compl, ← sBasicOpenIdeal_eq_compl, ← hI, ← hJ]
    rfl

/-- `Spec_S R` is Noetherian with respect to the `S`-Zariski topology if and only if `R` satisfies
the ascending chain condition (`WellFoundedGT`) on `S`-radical ideals. -/
theorem sZariski_noetherianSpace_iff_acc_sRadical (S : Submonoid R) :
    NoetherianSpace (SPrimeSpectrum R S) ↔ WellFoundedGT {I : Ideal R // IsSRadical S I} := by
  let e : (Opens (SPrimeSpectrum R S))ᵒᵈ ≃o {I : Ideal R // IsSRadical S I}ᵒᵈ :=
    (opensOrderIsoSRadicalIdeals S).dual
  exact ⟨fun _ ↦ OrderEmbedding.wellFoundedLT e.symm.toOrderEmbedding,
    fun _ ↦ OrderEmbedding.wellFoundedLT e.toOrderEmbedding⟩

/-- Sequential ascending-chain formulation: `Spec_S R` is `S`-Zariski Noetherian if and only if
every ascending chain of `S`-radical ideals of `R` stabilizes. -/
theorem sZariski_noetherianSpace_iff_forall_monotone_sRadical (S : Submonoid R) :
    NoetherianSpace (SPrimeSpectrum R S) ↔
      ∀ f : ℕ → Ideal R, (∀ n, IsSRadical S (f n)) → Monotone f →
        ∃ N : ℕ, ∀ n ≥ N, f n = f N := by
  rw [sZariski_noetherianSpace_iff_acc_sRadical, wellFoundedGT_iff_monotone_chain_condition]
  constructor
  · intro h f hf hmono
    obtain ⟨N, hN⟩ := h ⟨fun n ↦ ⟨f n, hf n⟩, fun a b hab ↦ hmono hab⟩
    exact ⟨N, fun n hn ↦ (congrArg Subtype.val (hN n hn)).symm⟩
  · intro h f
    obtain ⟨N, hN⟩ := h (fun n ↦ (f n).1) (fun n ↦ (f n).2) fun a b hab ↦ f.monotone hab
    exact ⟨N, fun n hn ↦ Subtype.ext (hN n hn).symm⟩

end SRadical

end Papers.arxiv_2208_01986
