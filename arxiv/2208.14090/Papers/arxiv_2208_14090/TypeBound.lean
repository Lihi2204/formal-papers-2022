module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco D'Anna and Alessio Moscariello, "Bounds for invariants of numerical semigroups and Wilf's
Conjecture", arXiv:2208.14090, https://arxiv.org/abs/2208.14090v1 (DOI: 10.1007/s00209-023-03295-6,
Mathematische Zeitschrift, 2023). Original paper copyright (c) 2022-2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2208_14090.MultiplicityBound

/-!
# Type Bound for Numerical Semigroups

This module formalizes the Apéry-set remark `t(S) ≤ m(S) - 1` and Theorem 3 (the upper bound on
the type `t(S)` in terms of embedding dimension `e(S)`, sporadic count `n(S)`, and
`q := ⌈(F(S) + 1) / m(S)⌉`) of D'Anna and Moscariello (arXiv:2208.14090, *Mathematische
Zeitschrift*, 2023) on `AddSubmonoid ℕ` (`IsNumericalSemigroup`):

1. **Multiplicity upper bound on the type**: for every proper numerical semigroup `S ≠ ⊤` and any
   positive element `m ∈ S`, `t(S) ≤ m - 1` via the injection `ω ↦ ω.toNat + m` from
   `S.pseudoFrobeniusSet` into `S.aperySet m \ {0}`, specializing to `t(S) ≤ m(S) - 1`.
2. **Type bound**: for every proper numerical semigroup `S ≠ ⊤` with
   `q := ⌈(F(S) + 1) / m(S)⌉`, `1 ≤ q` and
   `t(S) ≤ (e(S) - 2) * (n(S) - q + 1) + 2 ≤ (e(S) - 2) * n(S) + 2`, proved by enumerating
   `S.minimalGenerators` in strictly increasing order `g₀ < g₁ < ... < g_{e-1}`, excluding at
   most one pseudo-Frobenius number `f₂` satisfying `f₂ + g₀ = k * g₁` along with `F(S)`, and
   mapping each remaining `f ∈ PF'(S)` injectively to `(f.toNat + g₀ - gᵢ, i)` in
   `(S.sporadicSet \ {g₀, 2 g₀, ..., (q - 1) g₀}) × {i | 2 ≤ i}`, together with strictly
   increasing generating-tuple forms.

Intended-domain, boundary, and sharpness witnesses live in `Papers.arxiv_2208_14090.Witnesses`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2208_14090`:

- `numericalType_le_sub_one_of_mem`, `numericalType_le_numericalMultiplicity_sub_one`:
  Apéry-set injection bound `t(S) ≤ m - 1` for positive `m ∈ S` and `t(S) ≤ m(S) - 1`.
- `one_le_ceil_conductor_div_numericalMultiplicity`,
  `numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_sub_ceil_add_two`,
  `numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_add_two`:
  positivity `1 ≤ q` and intrinsic forms of the type bound.
- `numericalType_le_sub_two_mul_sporadicCount_sub_ceil_add_two_of_strictMono`,
  `numericalType_le_sub_two_mul_sporadicCount_add_two_of_strictMono`,
  `numericalType_bounds_of_strictMono`:
  strictly-increasing generating-tuple forms of the type bound.

## Source correspondence

Specification file: `main.tex` (`arXiv:2208.14090v1`); all
identifiers below are inside `Papers.arxiv_2208_14090`.

- Remark (`t \le g_1 - 1`, `main.tex:124–126`):
  `numericalType_le_sub_one_of_mem`, `numericalType_le_numericalMultiplicity_sub_one`.
- `\label{typebound}` (`main.tex:130–142`):
  `one_le_ceil_conductor_div_numericalMultiplicity`,
  `numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_sub_ceil_add_two`,
  `numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_add_two`,
  `numericalType_le_sub_two_mul_sporadicCount_sub_ceil_add_two_of_strictMono`,
  `numericalType_le_sub_two_mul_sporadicCount_add_two_of_strictMono`,
  `numericalType_bounds_of_strictMono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14090

open AddSubmonoid

section TypeRemark

/-- For any proper numerical semigroup `S ≠ ⊤` and positive element `m ∈ S`, the type satisfies
`S.numericalType ≤ m - 1`, proved via the injection `ω ↦ ω.toNat + m` from
`S.pseudoFrobeniusSet` into `S.aperySet m \ {0}`. -/
theorem numericalType_le_sub_one_of_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    S.numericalType ≤ m - 1 := by
  let φ : ℤ → ℕ := fun ω ↦ ω.toNat + m
  have hmaps : Set.MapsTo φ S.pseudoFrobeniusSet (S.aperySet m \ {0}) := by
    intro ω hω
    have hω_pos : 0 < ω := pos_of_mem_pseudoFrobeniusSet hS hne hω
    have hω_nat : (ω.toNat : ℤ) = ω := Int.toNat_of_nonneg hω_pos.le
    have hmem_info := (mem_pseudoFrobeniusSet_iff).mp hω
    obtain ⟨t, htS, hteq⟩ := hmem_info.2 m hm hm_pos.ne'
    have ht_eq : t = ω.toNat + m := by omega
    have hsumS : ω.toNat + m ∈ S := ht_eq ▸ htS
    have hap : ω.toNat + m ∈ S.aperySet m := by
      refine (mem_aperySet_iff_sub).mpr ⟨hsumS, fun _ hsub ↦ ?_⟩
      rw [Nat.add_sub_cancel] at hsub
      exact hmem_info.1 ω.toNat hsub hω_nat
    have hne0 : ω.toNat + m ≠ 0 := by omega
    exact ⟨hap, hne0⟩
  have hinj : Set.InjOn φ S.pseudoFrobeniusSet := by
    intro ω₁ hω₁ ω₂ hω₂ heq
    have h1 : (ω₁.toNat : ℤ) = ω₁ :=
      Int.toNat_of_nonneg (pos_of_mem_pseudoFrobeniusSet hS hne hω₁).le
    have h2 : (ω₂.toNat : ℤ) = ω₂ :=
      Int.toNat_of_nonneg (pos_of_mem_pseudoFrobeniusSet hS hne hω₂).le
    have hnat : ω₁.toNat = ω₂.toNat := by dsimp only [φ] at heq; omega
    omega
  have hfin : (S.aperySet m \ {0}).Finite :=
    (hS.finite_aperySet m).subset Set.sdiff_subset
  have hle := Set.ncard_le_ncard_of_injOn φ hmaps hinj hfin
  have hcard_ap : (S.aperySet m \ {0}).ncard = m - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem (zero_mem_aperySet S hm_pos), ← Nat.card_coe_set_eq,
      hS.natCard_aperySet hm]
  rwa [hcard_ap, ← numericalType_def] at hle

/-- For any proper numerical semigroup `S ≠ ⊤`, `S.numericalType ≤ S.numericalMultiplicity - 1`.
-/
theorem numericalType_le_numericalMultiplicity_sub_one {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalType ≤ S.numericalMultiplicity - 1 :=
  numericalType_le_sub_one_of_mem hS hne (numericalMultiplicity_mem hS)
    (numericalMultiplicity_pos hS)

end TypeRemark

section TypeBound

private lemma ne_top_of_forall_two_le {e : ℕ} {g : Fin e → ℕ} (hg2 : ∀ i : Fin e, 2 ≤ g i) :
    AddSubmonoid.closure (Set.range g) ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℕ) ∈ AddSubmonoid.closure (Set.range g) := htop ▸ trivial
  have hlow : ∀ x ∈ AddSubmonoid.closure (Set.range g), x = 0 ∨ 2 ≤ x := by
    intro x hx
    induction hx using closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      exact Or.inr (hg2 i)
    | zero => exact Or.inl rfl
    | add a b _ _ iha ihb =>
      rcases iha with rfl | ha <;> rcases ihb with rfl | hb <;> omega
  rcases hlow 1 h1 with h0 | hle <;> omega

private lemma sum_mul_mem {S : AddSubmonoid ℕ} {ι : Type*} (s : Finset ι) (u : ι → ℕ)
    {g : ι → ℕ} (hg : ∀ j, g j ∈ S) : (∑ j ∈ s, u j * g j) ∈ S :=
  S.sum_mem fun j _ ↦ by simpa [smul_eq_mul] using S.nsmul_mem (hg j) (u j)

private lemma subsingleton_pseudoFrobenius_secondGen {S : AddSubmonoid ℕ}
    {m g₁ : ℕ} (hg₁ : g₁ ∈ S) (hg₁_pos : 0 < g₁) :
    {f ∈ S.pseudoFrobeniusSet | ∃ k : ℕ, f + (m : ℤ) = ((k * g₁ : ℕ) : ℤ)}.Subsingleton := by
  rintro f₁ ⟨hf₁, k₁, hk₁⟩ f₂ ⟨hf₂, k₂, hk₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hs_mem : (k₂ - k₁) * g₁ ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem hg₁ (k₂ - k₁)
    have hs_ne0 : (k₂ - k₁) * g₁ ≠ 0 := Nat.mul_ne_zero (by omega) hg₁_pos.ne'
    obtain ⟨t, htS, hteq⟩ := (mem_pseudoFrobeniusSet_iff.mp hf₁).2 ((k₂ - k₁) * g₁) hs_mem hs_ne0
    have htf₂ : (t : ℤ) = f₂ := by
      have hmul : (((k₂ - k₁) * g₁ : ℕ) : ℤ) = ((k₂ * g₁ : ℕ) : ℤ) - ((k₁ * g₁ : ℕ) : ℤ) := by
        rw [Nat.sub_mul]
        exact_mod_cast (Int.ofNat_sub (Nat.mul_le_mul_right g₁ hlt.le))
      omega
    exact absurd htf₂ ((mem_pseudoFrobeniusSet_iff.mp hf₂).1 t htS)
  · omega
  · have hs_mem : (k₁ - k₂) * g₁ ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem hg₁ (k₁ - k₂)
    have hs_ne0 : (k₁ - k₂) * g₁ ≠ 0 := Nat.mul_ne_zero (by omega) hg₁_pos.ne'
    obtain ⟨t, htS, hteq⟩ := (mem_pseudoFrobeniusSet_iff.mp hf₂).2 ((k₁ - k₂) * g₁) hs_mem hs_ne0
    have htf₁ : (t : ℤ) = f₁ := by
      have hmul : (((k₁ - k₂) * g₁ : ℕ) : ℤ) = ((k₁ * g₁ : ℕ) : ℤ) - ((k₂ * g₁ : ℕ) : ℤ) := by
        rw [Nat.sub_mul]
        exact_mod_cast (Int.ofNat_sub (Nat.mul_le_mul_right g₁ hgt.le))
      omega
    exact absurd htf₁ ((mem_pseudoFrobeniusSet_iff.mp hf₁).1 t htS)

private lemma exists_sdiff_PF_card_ge {S : AddSubmonoid ℕ} {m g₁ : ℕ}
    (hg₁ : g₁ ∈ S) (hg₁_pos : 0 < g₁) :
    ∃ PF' : Set ℤ, PF' ⊆ S.pseudoFrobeniusSet ∧ S.numericalType - 2 ≤ PF'.ncard ∧
      ∀ f ∈ PF', ¬ ∃ k : ℕ, f + (m : ℤ) = ((k * g₁ : ℕ) : ℤ) := by
  classical
  by_cases hex : ∃ f₂ ∈ S.pseudoFrobeniusSet, ∃ k : ℕ, f₂ + (m : ℤ) = ((k * g₁ : ℕ) : ℤ)
  · obtain ⟨f₂, hf₂, k₂, hk₂⟩ := hex
    refine ⟨S.pseudoFrobeniusSet \ {S.numericalFrobenius, f₂}, Set.sdiff_subset, ?_, ?_⟩
    · have hfin : ({S.numericalFrobenius, f₂} : Set ℤ).Finite :=
        (Set.finite_singleton f₂).insert S.numericalFrobenius
      have hcard2 : ({S.numericalFrobenius, f₂} : Set ℤ).ncard ≤ 2 :=
        (Set.ncard_insert_le S.numericalFrobenius {f₂}).trans (by simp)
      have hle := Set.le_ncard_sdiff {S.numericalFrobenius, f₂} S.pseudoFrobeniusSet hfin
      rw [← numericalType_def] at hle
      omega
    · rintro f ⟨hfPF, hfnot⟩ ⟨k, hk⟩
      have heq : f = f₂ :=
        subsingleton_pseudoFrobenius_secondGen hg₁ hg₁_pos ⟨hfPF, k, hk⟩ ⟨hf₂, k₂, hk₂⟩
      exact hfnot (by simp [heq])
  · refine ⟨S.pseudoFrobeniusSet, Set.Subset.rfl, by rw [numericalType_def]; omega, ?_⟩
    intro f hf ⟨k, hk⟩
    exact hex ⟨f, hf, k, hk⟩

private lemma mul_mem_sporadicSet_of_lt_ceil {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {k : ℕ}
    (hk : k < Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) - 1) :
    (k + 1) * S.numericalMultiplicity ∈ S.sporadicSet := by
  set m := S.numericalMultiplicity
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hm_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have hk1_lt : ((k + 1 : ℕ) : ℚ) < ((S.numericalFrobenius + 1 : ℤ) : ℚ) / m :=
    Nat.lt_ceil.mp (by omega)
  rw [lt_div_iff₀ hm_q] at hk1_lt
  have hle : (((k + 1) * m : ℕ) : ℤ) ≤ S.numericalFrobenius := by
    have hlt_int : (((k + 1) * m : ℕ) : ℤ) < S.numericalFrobenius + 1 := by exact_mod_cast hk1_lt
    omega
  have hmem : (k + 1) * m ∈ S := by
    simpa [smul_eq_mul] using S.nsmul_mem hm_mem (k + 1)
  have hneF : (((k + 1) * m : ℕ) : ℤ) ≠ S.numericalFrobenius := by
    intro heq
    have hnat : (k + 1) * m = S.numericalFrobenius.toNat := by omega
    exact numericalFrobenius_toNat_notMem hS hne (hnat ▸ hmem)
  exact (mem_sporadicSet_iff_lt_numericalFrobenius hS).mpr ⟨hmem, lt_of_le_of_ne hle hneF⟩

private lemma sporadicSet_sdiff_mul_ncard {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) :
    let m := S.numericalMultiplicity
    let q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m)
    (S.sporadicSet \ ((fun k : ℕ ↦ (k + 1) * m) '' Set.Iio (q - 1))).ncard =
      S.sporadicCount - q + 1 := by
  intro m q
  let f : ℕ → ℕ := fun k ↦ (k + 1) * m
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hfinj : Function.Injective f := by
    intro a b hab
    have hmul : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_right hm_pos hab
    omega
  have hsub : f '' Set.Iio (q - 1) ⊆ S.sporadicSet := by
    rintro _ ⟨k, hk, rfl⟩
    rw [Set.mem_Iio] at hk
    exact mul_mem_sporadicSet_of_lt_ceil hS hne hk
  have hfin_Iio : (Set.Iio (q - 1)).Finite := Set.finite_lt_nat (q - 1)
  have hcard_Iio : (Set.Iio (q - 1)).ncard = q - 1 := by
    have hcoe : (Finset.range (q - 1) : Set ℕ) = Set.Iio (q - 1) := Finset.coe_range (q - 1)
    rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]
  have hcard_img : (f '' Set.Iio (q - 1)).ncard = q - 1 := by
    rw [Set.ncard_image_of_injective _ hfinj, hcard_Iio]
  have hq_ge : 1 ≤ q := by
    refine Nat.ceil_pos.mpr ?_
    have hc := numericalConductor_pos hS hne
    have hadd := numericalFrobenius_add_one S
    have hc_pos : (0 : ℚ) < ((S.numericalFrobenius + 1 : ℤ) : ℚ) := by
      exact_mod_cast (by omega : (0 : ℤ) < S.numericalFrobenius + 1)
    exact div_pos hc_pos (Nat.cast_pos.mpr hm_pos)
  have hq_le : q ≤ S.sporadicCount :=
    ceil_conductor_div_le_sporadicCount hS hne (numericalMultiplicity_mem hS) hm_pos
  rw [Set.ncard_sdiff hsub (hfin_Iio.image f), hcard_img, ← sporadicCount_def]
  omega

private lemma exists_witness_of_mem_PF_prime {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {e : ℕ} (he : 2 ≤ e) (g : Fin e → ℕ) (hg_inj : Function.Injective g)
    (hg_mono : StrictMono g) (hrange : Set.range g = S.minimalGenerators)
    (hg0 : g ⟨0, by omega⟩ = S.numericalMultiplicity) :
    let m := S.numericalMultiplicity
    let q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m)
    let M : Set ℕ := (fun k : ℕ ↦ (k + 1) * m) '' Set.Iio (q - 1)
    ∀ f ∈ S.pseudoFrobeniusSet,
      (¬ ∃ k : ℕ, f + (m : ℤ) = ((k * g ⟨1, by omega⟩ : ℕ) : ℤ)) →
      ∃ i : Fin e, 2 ≤ i.1 ∧ g i ≤ f.toNat + m ∧ f.toNat + m - g i ∈ S.sporadicSet \ M := by
  intro m q M f hf hno
  have hf_pos : 0 < f := pos_of_mem_pseudoFrobeniusSet hS hne hf
  have hf_nat : (f.toNat : ℤ) = f := Int.toNat_of_nonneg hf_pos.le
  have hf_le : f ≤ S.numericalFrobenius := le_numericalFrobenius_of_mem_pseudoFrobeniusSet hS hf
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hf_info := mem_pseudoFrobeniusSet_iff.mp hf
  obtain ⟨ω, hωS, hω_eq⟩ := hf_info.2 m hm_mem hm_pos.ne'
  have hω_nat : ω = f.toNat + m := by omega
  have hsumS : f.toNat + m ∈ S := hω_nat ▸ hωS
  have gj_mem : ∀ j : Fin e, g j ∈ S := fun j ↦
    minimalGenerators_subset S (hrange ▸ Set.mem_range_self j)
  obtain ⟨l, hl⟩ := S.lengthSet_nonempty_iff.mpr hsumS
  obtain ⟨u, -, hu_sum⟩ := (mem_lengthSet_iff_of_range_eq hg_inj hrange (f.toNat + m) l).mp hl
  have hm_eq : g ⟨0, by omega⟩ = m := hg0
  have hu0 : u ⟨0, by omega⟩ = 0 := by
    by_contra hne0
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin e ↦ u j * g j)
      (Finset.mem_univ ⟨0, by omega⟩)
    rw [hu_sum, hm_eq] at hsplit
    have hu_ge : 1 ≤ u ⟨0, by omega⟩ := Nat.pos_of_ne_zero hne0
    have hmul : u ⟨0, by omega⟩ * m = (u ⟨0, by omega⟩ - 1) * m + m := by
      conv_lhs => rw [← Nat.sub_add_cancel hu_ge, add_mul, one_mul]
    have hf_eq : f.toNat =
        (u ⟨0, by omega⟩ - 1) * m + ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, u j * g j := by
      omega
    have hf_mem : f.toNat ∈ S := by
      rw [hf_eq]
      exact S.add_mem (by simpa [smul_eq_mul] using S.nsmul_mem hm_mem (u ⟨0, by omega⟩ - 1))
        (sum_mul_mem _ u gj_mem)
    exact hf_info.1 f.toNat hf_mem hf_nat
  have hex_i : ∃ i : Fin e, 2 ≤ i.1 ∧ 0 < u i := by
    by_contra! hall
    have hsingle : ∑ j : Fin e, u j * g j = u ⟨1, by omega⟩ * g ⟨1, by omega⟩ := by
      refine Finset.sum_eq_single (⟨1, by omega⟩ : Fin e) (fun j _ hj ↦ ?_) (fun h ↦ ?_)
      · have hj0_or : j.1 = 0 ∨ 2 ≤ j.1 := by
          have hne1 : j.1 ≠ 1 := fun h1 ↦ hj (Fin.ext h1)
          omega
        rcases hj0_or with hj0 | hj2
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq, hu0, zero_mul]
        · rw [Nat.le_zero.mp (hall j hj2), zero_mul]
      · exact absurd (Finset.mem_univ _) h
    rw [hsingle] at hu_sum
    exact hno ⟨u ⟨1, by omega⟩, by omega⟩
  obtain ⟨i, hi2, hui_pos⟩ := hex_i
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin e ↦ u j * g j) (Finset.mem_univ i)
  rw [hu_sum] at hsplit
  have hui_ge : 1 ≤ u i := hui_pos
  have hmul : u i * g i = (u i - 1) * g i + g i := by
    conv_lhs => rw [← Nat.sub_add_cancel hui_ge, add_mul, one_mul]
  have hgi_le : g i ≤ f.toNat + m := by omega
  have hs_eq : f.toNat + m - g i =
      (u i - 1) * g i + ∑ j ∈ Finset.univ.erase i, u j * g j := by
    omega
  have hs_mem : f.toNat + m - g i ∈ S := by
    rw [hs_eq]
    exact S.add_mem (by simpa [smul_eq_mul] using S.nsmul_mem (gj_mem i) (u i - 1))
      (sum_mul_mem _ u gj_mem)
  have hm_lt_gi : m < g i := by
    rw [← hm_eq]
    exact hg_mono (show (⟨0, by omega⟩ : Fin e) < i from Fin.mk_lt_mk.mpr (by omega))
  have hs_lt_cond : f.toNat + m - g i < S.numericalConductor := by
    have hadd := numericalFrobenius_add_one S
    omega
  have hs_notM : f.toNat + m - g i ∉ M := by
    rintro ⟨k, -, hk_eq⟩
    dsimp only at hk_eq
    have hf_eq : f.toNat = k * m + g i := by
      have hkm : (k + 1) * m = k * m + m := by rw [add_mul, one_mul]
      omega
    have hf_mem : f.toNat ∈ S := by
      rw [hf_eq]
      exact S.add_mem (by simpa [smul_eq_mul] using S.nsmul_mem hm_mem k) (gj_mem i)
    exact hf_info.1 f.toNat hf_mem hf_nat
  exact ⟨i, hi2, hgi_le, (mem_sporadicSet_iff).mpr ⟨hs_mem, hs_lt_cond⟩, hs_notM⟩

private lemma ncard_ge_two_fin {e : ℕ} (he : 2 ≤ e) :
    {i : Fin e | 2 ≤ i.1}.ncard = e - 2 := by
  let eqv : {i : Fin e | 2 ≤ i.1} ≃ Fin (e - 2) :=
    { toFun := fun i ↦ ⟨i.1.1 - 2, by
        have hi := i.1.2
        have hi2 : 2 ≤ i.1.1 := i.2
        omega⟩
      invFun := fun j ↦ ⟨⟨j.1 + 2, by omega⟩, by simp⟩
      left_inv := fun ⟨⟨x, hx⟩, hx2⟩ ↦ by
        have hx2' : 2 ≤ x := hx2
        apply Subtype.ext
        ext
        dsimp only
        omega
      right_inv := fun ⟨y, hy⟩ ↦ by
        ext
        dsimp only
        omega }
  rw [← Nat.card_coe_set_eq, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every proper numerical semigroup `S ≠ ⊤`, the ceiling ratio
`q := ⌈(S.numericalFrobenius + 1) / S.numericalMultiplicity⌉` satisfies `1 ≤ q`. -/
theorem one_le_ceil_conductor_div_numericalMultiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    1 ≤ Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) := by
  refine Nat.ceil_pos.mpr ?_
  have hc := numericalConductor_pos hS hne
  have hadd := numericalFrobenius_add_one S
  have hm_pos := numericalMultiplicity_pos hS
  have hc_q : (0 : ℚ) < ((S.numericalFrobenius + 1 : ℤ) : ℚ) := by
    exact_mod_cast (by omega : (0 : ℤ) < S.numericalFrobenius + 1)
  exact div_pos hc_q (Nat.cast_pos.mpr hm_pos)

/-- **Type bound (sharp ceiling form, intrinsic)**: for every proper numerical semigroup `S ≠ ⊤`,
with `q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity)`,
`S.numericalType ≤ (S.embeddingDimension - 2) * (S.sporadicCount - q + 1) + 2`. -/
theorem numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_sub_ceil_add_two
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalType ≤
      (S.embeddingDimension - 2) *
          (S.sporadicCount -
            Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) + 1) +
        2 := by
  classical
  set e := S.embeddingDimension
  have he : 2 ≤ e := two_le_embeddingDimension hS hne
  let G : Finset ℕ := S.finite_minimalGenerators.toFinset
  have hG_card : G.card = e := by
    rw [← Set.ncard_eq_toFinset_card _ S.finite_minimalGenerators, ← embeddingDimension_def]
  let gEmb : Fin e ↪o ℕ := G.orderEmbOfFin hG_card
  let g : Fin e → ℕ := gEmb
  have hrange : Set.range g = S.minimalGenerators := by
    have h := Finset.range_orderEmbOfFin G hG_card
    simp [g, gEmb, G, h]
  have hclos : AddSubmonoid.closure (Set.range g) = S := by
    rw [hrange, closure_minimalGenerators]
  have hgcd : Nat.setGcd (Set.range g) = 1 :=
    (isNumericalSemigroup_closure_iff _).mp (hclos ▸ hS)
  have hg0_gen : S.IsMinimalGenerator (g ⟨0, by omega⟩) :=
    (mem_minimalGenerators_iff S).mp (hrange ▸ Set.mem_range_self (⟨0, by omega⟩ : Fin e))
  have hg0_pos : 0 < g ⟨0, by omega⟩ := ((isMinimalGenerator_iff S _).mp hg0_gen).2.1
  have hg0 : g ⟨0, by omega⟩ = S.numericalMultiplicity := by
    have h := numericalMultiplicity_closure_range_eq_zero (by omega) gEmb.strictMono hg0_pos hgcd
    rw [hclos] at h
    exact h.symm
  have hg₁_gen : g ⟨1, by omega⟩ ∈ S.minimalGenerators :=
    hrange ▸ Set.mem_range_self (⟨1, by omega⟩ : Fin e)
  have hg₁_mem : g ⟨1, by omega⟩ ∈ S := minimalGenerators_subset S hg₁_gen
  have hg₁_pos : 0 < g ⟨1, by omega⟩ :=
    ((isMinimalGenerator_iff S _).mp ((mem_minimalGenerators_iff S).mp hg₁_gen)).2.1
  set m := S.numericalMultiplicity
  set q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m)
  set M : Set ℕ := (fun k : ℕ ↦ (k + 1) * m) '' Set.Iio (q - 1)
  obtain ⟨PF', hPF'_sub, hPF'_card, hPF'_no⟩ :=
    exists_sdiff_PF_card_ge hg₁_mem hg₁_pos
  have hwit : ∀ f ∈ PF', ∃ i : Fin e,
      2 ≤ i.1 ∧ g i ≤ f.toNat + m ∧ f.toNat + m - g i ∈ S.sporadicSet \ M :=
    fun f hf ↦ exists_witness_of_mem_PF_prime hS hne he g gEmb.injective gEmb.strictMono
      hrange hg0 f (hPF'_sub hf) (hPF'_no f hf)
  let ψ : ℤ → ℕ × Fin e := fun f ↦
    if h : ∃ i : Fin e, 2 ≤ i.1 ∧ g i ≤ f.toNat + m ∧ f.toNat + m - g i ∈ S.sporadicSet \ M
    then (f.toNat + m - g h.choose, h.choose)
    else (0, ⟨0, by omega⟩)
  have hmaps : Set.MapsTo ψ PF' ((S.sporadicSet \ M) ×ˢ {i : Fin e | 2 ≤ i.1}) := by
    intro f hf
    have h := hwit f hf
    dsimp only [ψ]
    rw [dite_eq_left h]
    exact ⟨h.choose_spec.2.2, h.choose_spec.1⟩
  have hinj : Set.InjOn ψ PF' := by
    intro f₁ hf₁ f₂ hf₂ heq
    have h₁ := hwit f₁ hf₁
    have h₂ := hwit f₂ hf₂
    dsimp only [ψ] at heq
    rw [dite_eq_left h₁, dite_eq_left h₂] at heq
    have hi_eq : h₁.choose = h₂.choose := congrArg Prod.snd heq
    have hs_eq : f₁.toNat + m - g h₁.choose = f₂.toNat + m - g h₂.choose :=
      congrArg Prod.fst heq
    have hle₁ : g h₁.choose ≤ f₁.toNat + m := h₁.choose_spec.2.1
    have hle₂ : g h₂.choose ≤ f₂.toNat + m := h₂.choose_spec.2.1
    rw [hi_eq] at hs_eq hle₁
    have hnat : f₁.toNat = f₂.toNat := by omega
    have hpos₁ : 0 < f₁ := pos_of_mem_pseudoFrobeniusSet hS hne (hPF'_sub hf₁)
    have hpos₂ : 0 < f₂ := pos_of_mem_pseudoFrobeniusSet hS hne (hPF'_sub hf₂)
    have hz₁ : (f₁.toNat : ℤ) = f₁ := Int.toNat_of_nonneg hpos₁.le
    have hz₂ : (f₂.toNat : ℤ) = f₂ := Int.toNat_of_nonneg hpos₂.le
    omega
  have hle_ncard : PF'.ncard ≤ (e - 2) * (S.sporadicCount - q + 1) := by
    have hfin_target : ((S.sporadicSet \ M) ×ˢ {i : Fin e | 2 ≤ i.1}).Finite :=
      ((finite_sporadicSet S).subset Set.sdiff_subset).prod (Set.toFinite _)
    have hle := Set.ncard_le_ncard_of_injOn ψ hmaps hinj hfin_target
    have hcard_sdiff : (S.sporadicSet \ M).ncard = S.sporadicCount - q + 1 :=
      sporadicSet_sdiff_mul_ncard hS hne
    have hcard_ge2 := ncard_ge_two_fin he
    rwa [Set.ncard_prod, hcard_sdiff, hcard_ge2, mul_comm] at hle
  have hgoal : S.numericalType ≤ (e - 2) * (S.sporadicCount - q + 1) + 2 := by omega
  exact hgoal

/-- **Type bound (weakened form, intrinsic)**: for every proper numerical semigroup `S ≠ ⊤`,
`S.numericalType ≤ (S.embeddingDimension - 2) * S.sporadicCount + 2`. -/
theorem numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_add_two
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalType ≤ (S.embeddingDimension - 2) * S.sporadicCount + 2 := by
  have h1 := numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_sub_ceil_add_two hS hne
  have hq := one_le_ceil_conductor_div_numericalMultiplicity hS hne
  have hn := one_le_sporadicCount hS hne
  have hsub :
      S.sporadicCount -
          Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) + 1 ≤
        S.sporadicCount := by
    omega
  have hmul := Nat.mul_le_mul_left (S.embeddingDimension - 2) hsub
  omega

/-- Strictly-increasing generating-tuple form of the sharp type bound: for `2 ≤ e` and
`g : Fin e → ℕ` with `StrictMono g`, `2 ≤ g ⟨0, by omega⟩`, and `Nat.setGcd (Set.range g) = 1`,
setting `S := AddSubmonoid.closure (Set.range g)`,
`S.numericalType ≤ (e - 2) * (S.sporadicCount - ⌈(S.numericalFrobenius + 1) / g ⟨0, _⟩⌉ + 1) + 2`.
-/
theorem numericalType_le_sub_two_mul_sporadicCount_sub_ceil_add_two_of_strictMono
    {e : ℕ} (he : 2 ≤ e) {g : Fin e → ℕ} (hg_mono : StrictMono g)
    (hg0 : 2 ≤ g ⟨0, by omega⟩) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    let S := AddSubmonoid.closure (Set.range g)
    S.numericalType ≤
      (e - 2) *
          (S.sporadicCount -
            Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by omega⟩) + 1) +
        2 := by
  intro S
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hg_gcd
  have hne : S ≠ ⊤ := ne_top_of_forall_two_le fun i ↦
    le_trans hg0 (hg_mono.monotone (show (⟨0, by omega⟩ : Fin e) ≤ i from Nat.zero_le _))
  have hm_eq : S.numericalMultiplicity = g ⟨0, by omega⟩ :=
    numericalMultiplicity_closure_range_eq_zero (by omega) hg_mono (by omega) hg_gcd
  have he_le : S.embeddingDimension ≤ e := embeddingDimension_closure_range_le g
  have hbound :=
    numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_sub_ceil_add_two hS hne
  rw [hm_eq] at hbound
  have hmul :
      (S.embeddingDimension - 2) *
          (S.sporadicCount -
            Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by omega⟩) + 1) ≤
        (e - 2) *
          (S.sporadicCount -
            Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by omega⟩) + 1) :=
    Nat.mul_le_mul_right _ (Nat.sub_le_sub_right he_le 2)
  omega

/-- Strictly-increasing generating-tuple form of the weakened type bound: for `2 ≤ e` and
`g : Fin e → ℕ` with `StrictMono g`, `2 ≤ g ⟨0, by omega⟩`, and `Nat.setGcd (Set.range g) = 1`,
`(AddSubmonoid.closure (Set.range g)).numericalType ≤
  (e - 2) * (AddSubmonoid.closure (Set.range g)).sporadicCount + 2`. -/
theorem numericalType_le_sub_two_mul_sporadicCount_add_two_of_strictMono
    {e : ℕ} (he : 2 ≤ e) {g : Fin e → ℕ} (hg_mono : StrictMono g)
    (hg0 : 2 ≤ g ⟨0, by omega⟩) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    let S := AddSubmonoid.closure (Set.range g)
    S.numericalType ≤ (e - 2) * S.sporadicCount + 2 := by
  intro S
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hg_gcd
  have hne : S ≠ ⊤ := ne_top_of_forall_two_le fun i ↦
    le_trans hg0 (hg_mono.monotone (show (⟨0, by omega⟩ : Fin e) ≤ i from Nat.zero_le _))
  have he_le : S.embeddingDimension ≤ e := embeddingDimension_closure_range_le g
  have hbound := numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_add_two hS hne
  have hmul : (S.embeddingDimension - 2) * S.sporadicCount ≤ (e - 2) * S.sporadicCount :=
    Nat.mul_le_mul_right _ (Nat.sub_le_sub_right he_le 2)
  omega

/-- Combined strictly-increasing generating-tuple form of the type bound, pairing `1 ≤ q` with
the chain `t(S) ≤ (e - 2) * (n(S) - q + 1) + 2 ≤ (e - 2) * n(S) + 2`. -/
theorem numericalType_bounds_of_strictMono {e : ℕ} (he : 2 ≤ e) {g : Fin e → ℕ}
    (hg_mono : StrictMono g) (hg0 : 2 ≤ g ⟨0, by omega⟩) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    let S := AddSubmonoid.closure (Set.range g)
    let q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by omega⟩)
    1 ≤ q ∧
      S.numericalType ≤ (e - 2) * (S.sporadicCount - q + 1) + 2 ∧
      (e - 2) * (S.sporadicCount - q + 1) + 2 ≤ (e - 2) * S.sporadicCount + 2 ∧
      S.numericalType ≤ (e - 2) * S.sporadicCount + 2 := by
  intro S q
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hg_gcd
  have hne : S ≠ ⊤ := ne_top_of_forall_two_le fun i ↦
    le_trans hg0 (hg_mono.monotone (show (⟨0, by omega⟩ : Fin e) ≤ i from Nat.zero_le _))
  have hm_eq : S.numericalMultiplicity = g ⟨0, by omega⟩ :=
    numericalMultiplicity_closure_range_eq_zero (by omega) hg_mono (by omega) hg_gcd
  have hq : 1 ≤ q := by
    dsimp only [q]
    rw [← hm_eq]
    exact one_le_ceil_conductor_div_numericalMultiplicity hS hne
  have hq_le : q ≤ S.sporadicCount := by
    dsimp only [q]
    rw [← hm_eq]
    exact ceil_conductor_div_le_sporadicCount hS hne
      (numericalMultiplicity_mem hS) (numericalMultiplicity_pos hS)
  have h1 :=
    numericalType_le_sub_two_mul_sporadicCount_sub_ceil_add_two_of_strictMono he hg_mono hg0 hg_gcd
  have hmid : (e - 2) * (S.sporadicCount - q + 1) + 2 ≤ (e - 2) * S.sporadicCount + 2 := by
    have hmul := Nat.mul_le_mul_left (e - 2) (by omega : S.sporadicCount - q + 1 ≤ S.sporadicCount)
    omega
  exact ⟨hq, h1, hmid, h1.trans hmid⟩

end TypeBound

end Papers.arxiv_2208_14090
