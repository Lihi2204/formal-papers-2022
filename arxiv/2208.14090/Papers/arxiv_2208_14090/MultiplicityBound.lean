module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco D'Anna and Alessio Moscariello, "Bounds for invariants of numerical semigroups and Wilf's
Conjecture", arXiv:2208.14090, https://arxiv.org/abs/2208.14090v1 (DOI: 10.1007/s00209-023-03295-6,
Mathematische Zeitschrift, 2023). Original paper copyright (c) 2022-2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius

/-!
# Multiplicity Bound and Relaxed Wilf Inequalities for Numerical Semigroups

This module formalizes Theorems 1 and 2 of D'Anna and Moscariello (arXiv:2208.14090,
*Mathematische Zeitschrift*, 2023) on `AddSubmonoid ℕ` (`IsNumericalSemigroup`):

1. **Multiplicity bound**: for every numerical semigroup `S` (including `⊤`),
   `m(S) ≤ (e(S) - 1) * n(S) + 1`, proved via the Apéry-set partition map
   `φ(ω) = {(ω - g, g) | g ∈ 𝒢(S) \ {m(S)}, g ≤ ω ∧ ω - g ∈ S}` from
   `S.aperySet m(S) \ {0}` into `S.sporadicSet × (S.minimalGenerators \ {m(S)})`, together with
   generating-tuple specializations for minimal and strictly increasing generator tuples.
2. **Relaxed Wilf inequalities**: for every proper numerical semigroup `S ≠ ⊤` with
   `q := ⌈(F(S) + 1) / m(S)⌉`,
   `F(S) + 1 ≤ q * e(S) * n(S)`, and for every numerical semigroup `S` (including `⊤`),
   `F(S) + 1 ≤ e(S) * n(S)^2`, along with ordered and unordered generating-tuple forms.

Intended-domain, boundary, and sharpness witnesses live in `Papers.arxiv_2208_14090.Witnesses`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2208_14090`:

- `nat_ceil_numericalFrobenius_add_one_div`, `one_le_sporadicCount`,
  `ceil_conductor_div_le_sporadicCount`:
  ceiling division identity, nonemptiness of `S.sporadicSet` for `S ≠ ⊤`, and `q ≤ n(S)`.
- `numericalMultiplicity_le_embeddingDimension_sub_one_mul_sporadicCount_add_one`,
  `embeddingDimension_closure_range_le`, `numericalMultiplicity_closure_range_eq_of_min`,
  `numericalMultiplicity_closure_range_eq_zero`, `multiplicity_le_of_min`,
  `multiplicity_le_of_strictMono`:
  intrinsic and generating-tuple forms of the multiplicity bound.
- `numericalFrobenius_add_one_le_ceil_mul_embeddingDimension_mul_sporadicCount`,
  `numericalFrobenius_add_one_le_embeddingDimension_mul_sporadicCount_sq`,
  `numericalFrobenius_add_one_le_ceil_mul_of_strictMono`,
  `numericalFrobenius_add_one_le_mul_sporadicCount_sq_of_strictMono`,
  `numericalFrobenius_add_one_bounds_of_strictMono`,
  `numericalFrobenius_add_one_le_mul_sporadicCount_sq`:
  intrinsic, ordered, and unordered forms of the relaxed Wilf inequalities.

## Source correspondence

Specification file: `main.tex` (`arXiv:2208.14090v1`);
all identifiers below are inside `Papers.arxiv_2208_14090`.

- `\label{bound}` (`main.tex:104–115`):
  `numericalMultiplicity_le_embeddingDimension_sub_one_mul_sporadicCount_add_one`,
  `multiplicity_le_of_min`, `multiplicity_le_of_strictMono`.
- `\label{Wilf}` (`main.tex:83–89`, proof at `main.tex:117–122`):
  `one_le_sporadicCount`, `ceil_conductor_div_le_sporadicCount`,
  `numericalFrobenius_add_one_le_ceil_mul_embeddingDimension_mul_sporadicCount`,
  `numericalFrobenius_add_one_le_embeddingDimension_mul_sporadicCount_sq`,
  `numericalFrobenius_add_one_le_ceil_mul_of_strictMono`,
  `numericalFrobenius_add_one_le_mul_sporadicCount_sq_of_strictMono`,
  `numericalFrobenius_add_one_bounds_of_strictMono`,
  `numericalFrobenius_add_one_le_mul_sporadicCount_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14090

open AddSubmonoid

section ProofStepHelpers

/-- Exact integer-division expression for `Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m)`
whenever `0 < m`: it equals the ceiling division `(S.numericalConductor + m - 1) / m`. -/
theorem nat_ceil_numericalFrobenius_add_one_div (S : AddSubmonoid ℕ) {m : ℕ} (hm : 0 < m) :
    Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m) =
      (S.numericalConductor + m - 1) / m := by
  have hadd := numericalFrobenius_add_one S
  have hm_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hcast : ((S.numericalFrobenius + 1 : ℤ) : ℚ) = (S.numericalConductor : ℚ) := by
    exact_mod_cast hadd
  rw [hcast]
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hm_q]
    have hlt := Nat.lt_div_mul_add (a := S.numericalConductor + m - 1) hm
    have hnat : S.numericalConductor ≤ (S.numericalConductor + m - 1) / m * m := by omega
    exact_mod_cast hnat
  · have hle : (S.numericalConductor : ℚ) / m ≤
        (Nat.ceil ((S.numericalConductor : ℚ) / m) : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ hm_q] at hle
    have hnat : S.numericalConductor ≤ Nat.ceil ((S.numericalConductor : ℚ) / m) * m := by
      exact_mod_cast hle
    have hlt : S.numericalConductor + m - 1 <
        (Nat.ceil ((S.numericalConductor : ℚ) / m) + 1) * m := by
      rw [add_mul, one_mul]
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr hlt)

/-- Every proper numerical semigroup `S ≠ ⊤` has at least one sporadic element (`0 < c(S)` so
`0 ∈ S.sporadicSet`). -/
theorem one_le_sporadicCount {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    1 ≤ S.sporadicCount := by
  rw [sporadicCount_def]
  refine Set.ncard_pos (finite_sporadicSet S) |>.mpr ⟨0, ?_⟩
  rw [mem_sporadicSet_iff]
  exact ⟨S.zero_mem, numericalConductor_pos hS hne⟩

/-- For a proper numerical semigroup `S ≠ ⊤` and any positive element `m ∈ S`, the ceiling
`q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m)` satisfies `q ≤ S.sporadicCount`,
witnessed by the injection `k ↦ k * m` from `{0, ..., q - 1}` into `S.sporadicSet`. -/
theorem ceil_conductor_div_le_sporadicCount {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m) ≤ S.sporadicCount := by
  classical
  set q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m)
  have hm_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have hnf_nonneg := numericalFrobenius_nonneg hS hne
  have hmaps : Set.MapsTo (fun k : ℕ ↦ k * m) (Set.Iio q) S.sporadicSet := by
    intro k hk
    rw [Set.mem_Iio] at hk
    have hk_lt : (k : ℚ) < ((S.numericalFrobenius + 1 : ℤ) : ℚ) / m := Nat.lt_ceil.mp hk
    rw [lt_div_iff₀ hm_q] at hk_lt
    have hkm_le : ((k * m : ℕ) : ℤ) ≤ S.numericalFrobenius := by
      have hlt_int : ((k * m : ℕ) : ℤ) < S.numericalFrobenius + 1 := by exact_mod_cast hk_lt
      omega
    have hkm_mem : k * m ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem hm k
    have hkm_ne : ((k * m : ℕ) : ℤ) ≠ S.numericalFrobenius := by
      intro heq
      have hnat : k * m = S.numericalFrobenius.toNat := by omega
      exact numericalFrobenius_toNat_notMem hS hne (hnat ▸ hkm_mem)
    exact (mem_sporadicSet_iff_lt_numericalFrobenius hS).mpr
      ⟨hkm_mem, lt_of_le_of_ne hkm_le hkm_ne⟩
  have hinj : Set.InjOn (fun k : ℕ ↦ k * m) (Set.Iio q) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hm_pos hab
  have hle := Set.ncard_le_ncard_of_injOn (fun k : ℕ ↦ k * m) hmaps hinj (finite_sporadicSet S)
  have hcard_Iio : (Set.Iio q).ncard = q := by
    have hcoe : (Finset.range q : Set ℕ) = Set.Iio q := Finset.coe_range q
    rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]
  rwa [hcard_Iio, ← sporadicCount_def] at hle

end ProofStepHelpers

section MultiplicityBound

private lemma exists_minimalGenerator_sub_mem {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S)
    (hx0 : x ≠ 0) : ∃ g ∈ S.minimalGenerators, g ≤ x ∧ x - g ∈ S := by
  rw [← closure_minimalGenerators S] at hx
  induction hx using closure_induction with
  | mem y hy =>
    refine ⟨y, hy, le_rfl, ?_⟩
    rw [Nat.sub_self]
    exact S.zero_mem
  | zero => exact absurd rfl hx0
  | add a b ha hb iha ihb =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using ihb (by omega)
    · obtain ⟨g, hg, hga, hsub⟩ := iha ha0
      have hbS : b ∈ S := closure_minimalGenerators S ▸ hb
      refine ⟨g, hg, hga.trans (Nat.le_add_right _ _), ?_⟩
      rw [Nat.sub_add_comm hga]
      exact S.add_mem hsub hbS

private lemma numericalMultiplicity_mem_minimalGenerators' {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.numericalMultiplicity ∈ S.minimalGenerators := by
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨numericalMultiplicity_mem hS, numericalMultiplicity_pos hS,
    fun a ha b hb hap hbpos _ ↦ ?_⟩
  have := numericalMultiplicity_le ha hap
  have := numericalMultiplicity_le hb hbpos
  have := numericalMultiplicity_pos hS
  omega

/-- **Multiplicity bound** for any numerical semigroup `S` (including `⊤`):
`S.numericalMultiplicity ≤ (S.embeddingDimension - 1) * S.sporadicCount + 1`.
Proved by partitioning a subset of `S.sporadicSet × (S.minimalGenerators \ {m(S)})` via
`φ(ω) = {(ω - g, g) | g ∈ S.minimalGenerators \ {m(S)}, g ≤ ω ∧ ω - g ∈ S}` over
`ω ∈ S.aperySet m(S) \ {0}`. -/
theorem numericalMultiplicity_le_embeddingDimension_sub_one_mul_sporadicCount_add_one
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.numericalMultiplicity ≤ (S.embeddingDimension - 1) * S.sporadicCount + 1 := by
  classical
  set m := S.numericalMultiplicity
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  let A : Finset ℕ := (hS.finite_aperySet m).toFinset.erase 0
  let N : Finset ℕ := (finite_sporadicSet S).toFinset
  let G' : Finset ℕ := S.finite_minimalGenerators.toFinset.erase m
  let φ : ℕ → Finset (ℕ × ℕ) := fun ω ↦
    (G'.filter (fun g ↦ g ≤ ω ∧ ω - g ∈ S)).image (fun g ↦ (ω - g, g))
  have hφ_sub : ∀ ω ∈ A, φ ω ⊆ N ×ˢ G' := by
    intro ω hω p hp
    have hω_mem : ω ∈ S.aperySet m ∧ ω ≠ 0 := by
      rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hω
      exact ⟨hω.2, hω.1⟩
    rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
    rcases Finset.mem_filter.mp hg with ⟨hgG', hg_le, hsubS⟩
    have hg_min : g ∈ S.minimalGenerators ∧ g ≠ m := by
      rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hgG'
      exact ⟨hgG'.2, hgG'.1⟩
    have hg_info := (isMinimalGenerator_iff S g).mp ((mem_minimalGenerators_iff S).mp hg_min.1)
    have hm_lt_g : m < g :=
      lt_of_le_of_ne (numericalMultiplicity_le hg_info.1 hg_info.2.1) hg_min.2.symm
    have hω_pos : 0 < ω := Nat.pos_of_ne_zero hω_mem.2
    have hm_le_ω : m ≤ ω := numericalMultiplicity_le (aperySet_subset S m hω_mem.1) hω_pos
    have hω_sub_not : ω - m ∉ S := (mem_aperySet_iff_sub.mp hω_mem.1).2 hm_le_ω
    have hω_sub_lt : ω - m < S.numericalConductor := by
      by_contra! hge
      exact hω_sub_not (mem_of_numericalConductor_le hS hge)
    have hsub_spor : ω - g ∈ S.sporadicSet :=
      (mem_sporadicSet_iff).mpr ⟨hsubS, by omega⟩
    exact Finset.mem_product.mpr ⟨(finite_sporadicSet S).mem_toFinset.mpr hsub_spor, hgG'⟩
  have hφ_ne : ∀ ω ∈ A, 1 ≤ (φ ω).card := by
    intro ω hω
    have hω_mem : ω ∈ S.aperySet m ∧ ω ≠ 0 := by
      rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hω
      exact ⟨hω.2, hω.1⟩
    obtain ⟨g, hg_min, hg_le, hsubS⟩ :=
      exists_minimalGenerator_sub_mem (aperySet_subset S m hω_mem.1) hω_mem.2
    have hg_ne : g ≠ m := by
      rintro rfl
      exact (mem_aperySet_iff.mp hω_mem.1).2 (ω - m) hsubS (Nat.sub_add_cancel hg_le)
    have hgG' : g ∈ G' := by
      rw [Finset.mem_erase, Set.Finite.mem_toFinset]
      exact ⟨hg_ne, hg_min⟩
    refine Finset.card_pos.mpr ⟨(ω - g, g), Finset.mem_image.mpr ⟨g, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨hgG', hg_le, hsubS⟩
  have hφ_disj : Set.PairwiseDisjoint (A : Set ℕ) φ := by
    intro ω₁ hω₁ ω₂ hω₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨g₁, hg₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨g₂, hg₂, hp_eq⟩
    have hle₁ := (Finset.mem_filter.mp hg₁).2.1
    have hle₂ := (Finset.mem_filter.mp hg₂).2.1
    have hg_eq : g₁ = g₂ := (congrArg Prod.snd hp_eq).symm
    have hs_eq : ω₁ - g₁ = ω₂ - g₂ := (congrArg Prod.fst hp_eq).symm
    exact hne (by omega)
  have hA_card : A.card = m - 1 := by
    have h0 : (0 : ℕ) ∈ (hS.finite_aperySet m).toFinset :=
      (hS.finite_aperySet m).mem_toFinset.mpr (zero_mem_aperySet S hm_pos)
    rw [show A.card = (hS.finite_aperySet m).toFinset.card - 1 from Finset.card_erase_of_mem h0,
      hS.card_toFinset_aperySet hm_mem]
  have hG'_card : G'.card = S.embeddingDimension - 1 := by
    have hm_gen : m ∈ S.finite_minimalGenerators.toFinset :=
      S.finite_minimalGenerators.mem_toFinset.mpr (numericalMultiplicity_mem_minimalGenerators' hS)
    rw [show G'.card = S.finite_minimalGenerators.toFinset.card - 1 from
        Finset.card_erase_of_mem hm_gen,
      ← Set.ncard_eq_toFinset_card _ S.finite_minimalGenerators, ← embeddingDimension_def]
  have hN_card : N.card = S.sporadicCount := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_sporadicSet S), ← sporadicCount_def]
  have hchain : m - 1 ≤ (S.embeddingDimension - 1) * S.sporadicCount := by
    calc
      m - 1 = A.card := hA_card.symm
      _ = ∑ _ω ∈ A, 1 := Finset.card_eq_sum_ones A
      _ ≤ ∑ ω ∈ A, (φ ω).card := Finset.sum_le_sum hφ_ne
      _ = (A.biUnion φ).card := (Finset.card_biUnion hφ_disj).symm
      _ ≤ (N ×ˢ G').card := Finset.card_le_card (Finset.biUnion_subset.mpr hφ_sub)
      _ = N.card * G'.card := Finset.card_product N G'
      _ = (S.embeddingDimension - 1) * S.sporadicCount := by
        rw [hN_card, hG'_card, mul_comm]
  omega

/-- The embedding dimension of the submonoid generated by `g : Fin e → ℕ` is at most `e`. -/
theorem embeddingDimension_closure_range_le {e : ℕ} (g : Fin e → ℕ) :
    (AddSubmonoid.closure (Set.range g)).embeddingDimension ≤ e := by
  rw [embeddingDimension_def]
  have hrange : (Set.range g).ncard ≤ e := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  exact (Set.ncard_le_ncard (minimalGenerators_subset_of_closure_eq rfl)
    (Set.finite_range g)).trans hrange

/-- If `g i₀` is a positive minimum entry of `g : Fin e → ℕ` and `Nat.setGcd (Set.range g) = 1`,
then `(AddSubmonoid.closure (Set.range g)).numericalMultiplicity = g i₀`. -/
theorem numericalMultiplicity_closure_range_eq_of_min {e : ℕ} {g : Fin e → ℕ} {i₀ : Fin e}
    (hg_min : ∀ i, g i₀ ≤ g i) (hg0 : 0 < g i₀) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    (AddSubmonoid.closure (Set.range g)).numericalMultiplicity = g i₀ := by
  have hS : (AddSubmonoid.closure (Set.range g)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr hg_gcd
  apply le_antisymm
  · exact numericalMultiplicity_le (AddSubmonoid.subset_closure ⟨i₀, rfl⟩) hg0
  · have hm_mem := numericalMultiplicity_mem hS
    have hm_pos := numericalMultiplicity_pos hS
    have hlow : ∀ x ∈ AddSubmonoid.closure (Set.range g), x = 0 ∨ g i₀ ≤ x := by
      intro x hx
      induction hx using closure_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        exact Or.inr (hg_min i)
      | zero => exact Or.inl rfl
      | add a b _ _ iha ihb =>
        rcases iha with rfl | ha <;> rcases ihb with rfl | hb <;> omega
    rcases hlow _ hm_mem with h0 | hle
    · omega
    · exact hle

/-- For a strictly increasing tuple `g : Fin e → ℕ` (`0 < e`) with `0 < g ⟨0, he⟩` and
`Nat.setGcd (Set.range g) = 1`, the multiplicity of `AddSubmonoid.closure (Set.range g)` equals
`g ⟨0, he⟩`. -/
theorem numericalMultiplicity_closure_range_eq_zero {e : ℕ} (he : 0 < e) {g : Fin e → ℕ}
    (hg_mono : StrictMono g) (hg0 : 0 < g ⟨0, he⟩) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    (AddSubmonoid.closure (Set.range g)).numericalMultiplicity = g ⟨0, he⟩ :=
  numericalMultiplicity_closure_range_eq_of_min
    (fun i ↦ hg_mono.monotone (show (⟨0, he⟩ : Fin e) ≤ i from Nat.zero_le _)) hg0 hg_gcd

/-- Minimum-entry generating-tuple form of the multiplicity bound: if `g i₀` is a minimum entry of
`g : Fin e → ℕ` with `2 ≤ g i₀` and `Nat.setGcd (Set.range g) = 1`, then
`g i₀ ≤ (e - 1) * (AddSubmonoid.closure (Set.range g)).sporadicCount + 1`. -/
theorem multiplicity_le_of_min {e : ℕ} {g : Fin e → ℕ} {i₀ : Fin e}
    (hg_min : ∀ i, g i₀ ≤ g i) (hg0 : 2 ≤ g i₀) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    g i₀ ≤ (e - 1) * (AddSubmonoid.closure (Set.range g)).sporadicCount + 1 := by
  set S := AddSubmonoid.closure (Set.range g)
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hg_gcd
  have hm_eq : S.numericalMultiplicity = g i₀ :=
    numericalMultiplicity_closure_range_eq_of_min hg_min (by omega) hg_gcd
  have he_le : S.embeddingDimension ≤ e := embeddingDimension_closure_range_le g
  have hbound := numericalMultiplicity_le_embeddingDimension_sub_one_mul_sporadicCount_add_one hS
  have hsub_le : S.embeddingDimension - 1 ≤ e - 1 := Nat.sub_le_sub_right he_le 1
  have hmul_le : (S.embeddingDimension - 1) * S.sporadicCount ≤ (e - 1) * S.sporadicCount :=
    Nat.mul_le_mul_right _ hsub_le
  omega

/-- Strictly-increasing generating-tuple form of the multiplicity bound: for `0 < e` and
`g : Fin e → ℕ` with `StrictMono g`, `2 ≤ g ⟨0, he⟩`, and `Nat.setGcd (Set.range g) = 1`,
`g ⟨0, he⟩ ≤ (e - 1) * (AddSubmonoid.closure (Set.range g)).sporadicCount + 1`. -/
theorem multiplicity_le_of_strictMono {e : ℕ} (he : 0 < e) {g : Fin e → ℕ}
    (hg_mono : StrictMono g) (hg0 : 2 ≤ g ⟨0, he⟩) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    g ⟨0, he⟩ ≤ (e - 1) * (AddSubmonoid.closure (Set.range g)).sporadicCount + 1 :=
  multiplicity_le_of_min (i₀ := ⟨0, he⟩)
    (fun i ↦ hg_mono.monotone (show (⟨0, he⟩ : Fin e) ≤ i from Nat.zero_le _)) hg0 hg_gcd

end MultiplicityBound

section WilfRelaxedBounds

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

/-- **First relaxed Wilf inequality** (intrinsic semigroup form): for every proper numerical
semigroup `S ≠ ⊤`, with `q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) /
S.numericalMultiplicity)`, `S.numericalFrobenius + 1 ≤ (q : ℤ) * S.embeddingDimension *
S.sporadicCount`. -/
theorem numericalFrobenius_add_one_le_ceil_mul_embeddingDimension_mul_sporadicCount
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalFrobenius + 1 ≤
      (Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) : ℤ) *
        S.embeddingDimension * S.sporadicCount := by
  set m := S.numericalMultiplicity
  set q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m)
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hm_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have hceil : (((S.numericalFrobenius + 1 : ℤ) : ℚ) / m) ≤ (q : ℚ) := Nat.le_ceil _
  rw [div_le_iff₀ hm_q] at hceil
  have hcond_le : S.numericalConductor ≤ q * m := by
    have hadd := numericalFrobenius_add_one S
    have hint : S.numericalFrobenius + 1 ≤ (q : ℤ) * (m : ℤ) := by exact_mod_cast hceil
    omega
  have hm_le := numericalMultiplicity_le_embeddingDimension_sub_one_mul_sporadicCount_add_one hS
  have hn_pos : 1 ≤ S.sporadicCount := one_le_sporadicCount hS hne
  have he_pos : 1 ≤ S.embeddingDimension := le_trans (by decide) (two_le_embeddingDimension hS hne)
  have hstep : (S.embeddingDimension - 1) * S.sporadicCount + 1 ≤
      S.embeddingDimension * S.sporadicCount := by
    calc
      (S.embeddingDimension - 1) * S.sporadicCount + 1
        ≤ (S.embeddingDimension - 1) * S.sporadicCount + S.sporadicCount :=
          Nat.add_le_add_left hn_pos _
      _ = (S.embeddingDimension - 1 + 1) * S.sporadicCount := by rw [add_one_mul]
      _ = S.embeddingDimension * S.sporadicCount := by rw [Nat.sub_add_cancel he_pos]
  have hnat : S.numericalConductor ≤ q * S.embeddingDimension * S.sporadicCount := by
    calc
      S.numericalConductor ≤ q * m := hcond_le
      _ ≤ q * ((S.embeddingDimension - 1) * S.sporadicCount + 1) := Nat.mul_le_mul_left q hm_le
      _ ≤ q * (S.embeddingDimension * S.sporadicCount) := Nat.mul_le_mul_left q hstep
      _ = q * S.embeddingDimension * S.sporadicCount := (mul_assoc _ _ _).symm
  have hadd := numericalFrobenius_add_one S
  have hint : (S.numericalConductor : ℤ) ≤
      (q : ℤ) * (S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ) := by exact_mod_cast hnat
  linarith

/-- **Second relaxed Wilf inequality** (intrinsic semigroup form): for every numerical semigroup `S`
(including `⊤`), `S.numericalFrobenius + 1 ≤ (S.embeddingDimension : ℤ) * S.sporadicCount ^ 2`. -/
theorem numericalFrobenius_add_one_le_embeddingDimension_mul_sporadicCount_sq
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.numericalFrobenius + 1 ≤ (S.embeddingDimension : ℤ) * S.sporadicCount ^ 2 := by
  by_cases htop : S = ⊤
  · subst htop
    rw [numericalFrobenius_top, embeddingDimension_top, sporadicCount_top]
    norm_num
  · have h1 := numericalFrobenius_add_one_le_ceil_mul_embeddingDimension_mul_sporadicCount hS htop
    have hq := ceil_conductor_div_le_sporadicCount hS htop
      (numericalMultiplicity_mem hS) (numericalMultiplicity_pos hS)
    have hq_int :
        (Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) : ℤ) ≤
          (S.sporadicCount : ℤ) := Int.ofNat_le.mpr hq
    have hnonneg : (0 : ℤ) ≤ (S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ) := by positivity
    calc
      S.numericalFrobenius + 1
        ≤ (Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) : ℤ) *
            ((S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ)) := by
          simpa [mul_assoc] using h1
      _ ≤ (S.sporadicCount : ℤ) * ((S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ)) :=
          mul_le_mul_of_nonneg_right hq_int hnonneg
      _ = (S.embeddingDimension : ℤ) * S.sporadicCount ^ 2 := by ring

/-- Ordered generating-tuple form of the first relaxed Wilf inequality: for `0 < e` and
`g : Fin e → ℕ` with `StrictMono g`, `2 ≤ g ⟨0, he⟩`, and `Nat.setGcd (Set.range g) = 1`, setting
`S := AddSubmonoid.closure (Set.range g)` and
`q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, he⟩)`,
we have `S.numericalFrobenius + 1 ≤ (q : ℤ) * e * S.sporadicCount`. -/
theorem numericalFrobenius_add_one_le_ceil_mul_of_strictMono {e : ℕ} (he : 0 < e) {g : Fin e → ℕ}
    (hg_mono : StrictMono g) (hg0 : 2 ≤ g ⟨0, he⟩) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    let S := AddSubmonoid.closure (Set.range g)
    S.numericalFrobenius + 1 ≤
      (Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, he⟩) : ℤ) * e *
        S.sporadicCount := by
  intro S
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hg_gcd
  have hne : S ≠ ⊤ :=
    ne_top_of_forall_two_le (fun i ↦
      le_trans hg0 (hg_mono.monotone (show (⟨0, he⟩ : Fin e) ≤ i from Nat.zero_le _)))
  have hm_eq : S.numericalMultiplicity = g ⟨0, he⟩ :=
    numericalMultiplicity_closure_range_eq_zero he hg_mono (by omega) hg_gcd
  have he_le : (S.embeddingDimension : ℤ) ≤ e :=
    Int.ofNat_le.mpr (embeddingDimension_closure_range_le g)
  have h1 := numericalFrobenius_add_one_le_ceil_mul_embeddingDimension_mul_sporadicCount hS hne
  rw [hm_eq] at h1
  set q : ℕ := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, he⟩)
  have hq_nonneg : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have hn_nonneg : (0 : ℤ) ≤ S.sporadicCount := Int.natCast_nonneg _
  have hmul : (q : ℤ) * (S.embeddingDimension : ℤ) * S.sporadicCount ≤
      (q : ℤ) * (e : ℤ) * S.sporadicCount :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_le hq_nonneg) hn_nonneg
  exact h1.trans hmul

/-- Unordered generating-tuple form of the second relaxed Wilf inequality: for any tuple
`g : Fin e → ℕ` with `∀ i, 2 ≤ g i` and `Nat.setGcd (Set.range g) = 1` (with no ordering
assumption on `g`), `S.numericalFrobenius + 1 ≤ (e : ℤ) * S.sporadicCount ^ 2` where
`S := AddSubmonoid.closure (Set.range g)`. -/
theorem numericalFrobenius_add_one_le_mul_sporadicCount_sq {e : ℕ} {g : Fin e → ℕ}
    (hg2 : ∀ i : Fin e, 2 ≤ g i) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    let S := AddSubmonoid.closure (Set.range g)
    S.numericalFrobenius + 1 ≤ (e : ℤ) * S.sporadicCount ^ 2 := by
  intro S
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hg_gcd
  have hne : S ≠ ⊤ := ne_top_of_forall_two_le hg2
  have h1 := numericalFrobenius_add_one_le_ceil_mul_embeddingDimension_mul_sporadicCount hS hne
  have hq := ceil_conductor_div_le_sporadicCount hS hne
    (numericalMultiplicity_mem hS) (numericalMultiplicity_pos hS)
  have hq_int :
      (Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) : ℤ) ≤
        (S.sporadicCount : ℤ) := Int.ofNat_le.mpr hq
  have he_le : (S.embeddingDimension : ℤ) ≤ e :=
    Int.ofNat_le.mpr (embeddingDimension_closure_range_le g)
  have hnonneg_en : (0 : ℤ) ≤ (S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ) := by positivity
  have hnonneg_sq : (0 : ℤ) ≤ (S.sporadicCount : ℤ) ^ 2 := by positivity
  calc
    S.numericalFrobenius + 1
      ≤ (Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) : ℤ) *
          ((S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ)) := by
        simpa [mul_assoc] using h1
    _ ≤ (S.sporadicCount : ℤ) * ((S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ)) :=
        mul_le_mul_of_nonneg_right hq_int hnonneg_en
    _ = (S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ) ^ 2 := by ring
    _ ≤ (e : ℤ) * (S.sporadicCount : ℤ) ^ 2 := mul_le_mul_of_nonneg_right he_le hnonneg_sq

/-- Ordered generating-tuple form of the second relaxed Wilf inequality: for `0 < e` and
`g : Fin e → ℕ` with `StrictMono g`, `2 ≤ g ⟨0, he⟩`, and `Nat.setGcd (Set.range g) = 1`,
`(AddSubmonoid.closure (Set.range g)).numericalFrobenius + 1 ≤
  (e : ℤ) * (AddSubmonoid.closure (Set.range g)).sporadicCount ^ 2`. -/
theorem numericalFrobenius_add_one_le_mul_sporadicCount_sq_of_strictMono {e : ℕ} (he : 0 < e)
    {g : Fin e → ℕ} (hg_mono : StrictMono g) (hg0 : 2 ≤ g ⟨0, he⟩)
    (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    let S := AddSubmonoid.closure (Set.range g)
    S.numericalFrobenius + 1 ≤ (e : ℤ) * S.sporadicCount ^ 2 :=
  numericalFrobenius_add_one_le_mul_sporadicCount_sq
    (fun i ↦ le_trans hg0 (hg_mono.monotone (show (⟨0, he⟩ : Fin e) ≤ i from Nat.zero_le _))) hg_gcd

/-- Combined ordered generating-tuple form of both relaxed Wilf inequalities: for `0 < e` and
`g : Fin e → ℕ` with `StrictMono g`, `2 ≤ g ⟨0, he⟩`, and `Nat.setGcd (Set.range g) = 1`,
setting `S := AddSubmonoid.closure (Set.range g)` and
`q := Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, he⟩)`,
both `S.numericalFrobenius + 1 ≤ (q : ℤ) * e * S.sporadicCount` and
`S.numericalFrobenius + 1 ≤ (e : ℤ) * S.sporadicCount ^ 2` hold. -/
theorem numericalFrobenius_add_one_bounds_of_strictMono {e : ℕ} (he : 0 < e) {g : Fin e → ℕ}
    (hg_mono : StrictMono g) (hg0 : 2 ≤ g ⟨0, he⟩) (hg_gcd : Nat.setGcd (Set.range g) = 1) :
    let S := AddSubmonoid.closure (Set.range g)
    S.numericalFrobenius + 1 ≤
        (Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, he⟩) : ℤ) * e *
          S.sporadicCount ∧
      S.numericalFrobenius + 1 ≤ (e : ℤ) * S.sporadicCount ^ 2 :=
  ⟨numericalFrobenius_add_one_le_ceil_mul_of_strictMono he hg_mono hg0 hg_gcd,
    numericalFrobenius_add_one_le_mul_sporadicCount_sq_of_strictMono he hg_mono hg0 hg_gcd⟩

end WilfRelaxedBounds

end Papers.arxiv_2208_14090
