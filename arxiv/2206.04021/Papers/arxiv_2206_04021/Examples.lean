module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Arithmetic functions
   and fixed points of powers of permutations", arXiv:2206.04021,
   https://arxiv.org/abs/2206.04021, DOI: https://doi.org/10.1007/s00013-023-01855-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04021.Sigmas

/-!
# Section 1–2 Examples, Properties, and Sum-of-Divisors Identities

This module formalizes the concrete examples, general characterizations, and Section 2 divisor-sum
applications from Melvyn B. Nathanson, *Arithmetic functions and fixed points of powers of
permutations* (`arXiv:2206.04021`, `main.tex`), built over
`Papers.arxiv_2206_04021.Sigmas` and `PaperLib.GroupTheory.Perm.CycleCount`:

1. **Section 1 prose characterizations (`main.tex:246–253, 282–340`)**:
   - Conjugacy via cycle counting functions and fixed-point characterization as cycles of length one
     (`Papers.arxiv_2206_04021.isConj_iff_cycleEncard_eq_countable`,
     `Papers.arxiv_2206_04021.isConj_iff_cardinalCycleCount_eq_general`,
     `Papers.arxiv_2206_04021.isFixedPt_iff_minimalPeriod_eq_one`).
   - Global finiteness and finite-order characterizations
     (`Papers.arxiv_2206_04021.finite_iff_forall_perm_properties`,
     `Papers.arxiv_2206_04021.isOfFinOrder_iff_isFiniteType_and_bounded`).
   - Existence and uniqueness up to conjugacy for nonzero arithmetic cycle counts
     (`Papers.arxiv_2206_04021.exists_unique_isFiniteType_of_nonzero_cycleCount`).
   - Fixed-point triviality, single-cycle fixed-point counts, divisibility monotonicity, infinite
     fixed-point and finite-multiplicity criteria, and vanishing / nonvanishing equivalence with
     infinite type (`Papers.arxiv_2206_04021.forall_fixed_iff_eq_one`,
     `Papers.arxiv_2206_04021.fixedPointEncard_cycleAtom_some`,
     `Papers.arxiv_2206_04021.fixedPointEncard_natFinCycle_block`,
     `Papers.arxiv_2206_04021.fixedPointNatCount_natFinCycle_fin`,
     `Papers.arxiv_2206_04021.fixedPointEncard_natFinCycle`,
     `Papers.arxiv_2206_04021.fixedPointEncard_mul_le`,
     `Papers.arxiv_2206_04021.fixedPointEncard_eq_top_of_cycleEncard_eq_top`,
     `Papers.arxiv_2206_04021.fixedPointEncard_eq_top_iff_dvd`,
     `Papers.arxiv_2206_04021.hasFiniteMultiplicity_iff_fixedPointEncard_lt_top`,
     `Papers.arxiv_2206_04021.fixedPointEncard_eq_zero_forall_iff_infiniteType`,
     `Papers.arxiv_2206_04021.exists_fixedPointEncard_ne_zero_iff_exists_finite_cycle`).
2. **Concrete cycle and permutation examples (`main.tex:235–240, 359–419`)**:
   - The two-sided infinite cycle $\Gamma_{3,3}$
     (`Papers.arxiv_2206_04021.natInfCycle_three_three_values`,
     `Papers.arxiv_2206_04021.natInfCycle_cycleEncard_none`).
   - Exact cycle counts, `IsFiniteType` / `IsCycleBounded` / `HasFiniteMultiplicity`
     classifications, and the 2-cycle `(7,9)` of $\sigma_0^2$
     (`Papers.arxiv_2206_04021.sigma0_cycleEncard_some`,
     `Papers.arxiv_2206_04021.sigma0_cycleEncard_none`,
     `Papers.arxiv_2206_04021.sigma0_isFiniteType`,
     `Papers.arxiv_2206_04021.sigma0_not_isCycleBounded`,
     `Papers.arxiv_2206_04021.sigma0_hasFiniteMultiplicity`,
     `Papers.arxiv_2206_04021.sigma0_sq_seven_nine`).
   - Exact cycle counts and classifications for $\sigma_1, \sigma_2, \sigma_3, \sigma_4$, pairwise
     non-conjugacy, and identical fixed-point counting functions (`⊤` for even `k`, `0` for odd
     `k`).
3. **Section 2 $\sigma_0$ / sum-of-divisors identities (`main.tex:599–612`)**:
   - `Papers.arxiv_2206_04021.sigma0_fixedPointEncard_eq_sigma`,
     `Papers.arxiv_2206_04021.sigma0_fixedPointNatCount_eq_sigma`,
     and `Papers.arxiv_2206_04021.sum_moebius_sigma_one_eq`.

## Main declarations

- `Papers.arxiv_2206_04021.isConj_iff_cycleEncard_eq_countable`,
  `Papers.arxiv_2206_04021.isConj_iff_cardinalCycleCount_eq_general`,
  `Papers.arxiv_2206_04021.isFixedPt_iff_minimalPeriod_eq_one`,
  `Papers.arxiv_2206_04021.finite_iff_forall_perm_properties`,
  `Papers.arxiv_2206_04021.isOfFinOrder_iff_isFiniteType_and_bounded`,
  `Papers.arxiv_2206_04021.exists_unique_isFiniteType_of_nonzero_cycleCount`,
  `Papers.arxiv_2206_04021.forall_fixed_iff_eq_one`,
  `Papers.arxiv_2206_04021.fixedPointEncard_cycleAtom_some`,
  `Papers.arxiv_2206_04021.fixedPointEncard_natFinCycle_block`,
  `Papers.arxiv_2206_04021.fixedPointNatCount_natFinCycle_fin`,
  `Papers.arxiv_2206_04021.fixedPointEncard_natFinCycle`,
  `Papers.arxiv_2206_04021.fixedPointEncard_mul_le`,
  `Papers.arxiv_2206_04021.fixedPointEncard_eq_top_of_cycleEncard_eq_top`,
  `Papers.arxiv_2206_04021.fixedPointEncard_eq_top_iff_dvd`,
  `Papers.arxiv_2206_04021.hasFiniteMultiplicity_iff_fixedPointEncard_lt_top`,
  `Papers.arxiv_2206_04021.fixedPointEncard_eq_zero_forall_iff_infiniteType`,
  `Papers.arxiv_2206_04021.exists_fixedPointEncard_ne_zero_iff_exists_finite_cycle`.
- `Papers.arxiv_2206_04021.natInfCycle_three_three_values`,
  `Papers.arxiv_2206_04021.natInfCycle_cycleEncard_none`,
  `Papers.arxiv_2206_04021.sigma0_cycleEncard_some`,
  `Papers.arxiv_2206_04021.sigma0_cycleEncard_none`,
  `Papers.arxiv_2206_04021.sigma0_isFiniteType`,
  `Papers.arxiv_2206_04021.sigma0_not_isCycleBounded`,
  `Papers.arxiv_2206_04021.sigma0_hasFiniteMultiplicity`,
  `Papers.arxiv_2206_04021.sigma0_sq_seven_nine`.
- `Papers.arxiv_2206_04021.sigma1_cycleEncard_two`,
  `Papers.arxiv_2206_04021.sigma1_cycleEncard_ne_two`,
  `Papers.arxiv_2206_04021.sigma1_isFiniteType`,
  `Papers.arxiv_2206_04021.sigma1_isCycleBounded`,
  `Papers.arxiv_2206_04021.sigma1_not_hasFiniteMultiplicity`,
  `Papers.arxiv_2206_04021.sigma2_cycleEncard_two`,
  `Papers.arxiv_2206_04021.sigma2_cycleEncard_four`,
  `Papers.arxiv_2206_04021.sigma2_cycleEncard_ne`,
  `Papers.arxiv_2206_04021.sigma2_isFiniteType`,
  `Papers.arxiv_2206_04021.sigma2_isCycleBounded`,
  `Papers.arxiv_2206_04021.sigma2_not_hasFiniteMultiplicity`,
  `Papers.arxiv_2206_04021.sigma3_cycleEncard_two`,
  `Papers.arxiv_2206_04021.sigma3_cycleEncard_four`,
  `Papers.arxiv_2206_04021.sigma3_cycleEncard_ne`,
  `Papers.arxiv_2206_04021.sigma3_isFiniteType`,
  `Papers.arxiv_2206_04021.sigma3_isCycleBounded`,
  `Papers.arxiv_2206_04021.sigma3_not_hasFiniteMultiplicity`,
  `Papers.arxiv_2206_04021.sigma4_cycleEncard_none`,
  `Papers.arxiv_2206_04021.sigma4_cycleEncard_two`,
  `Papers.arxiv_2206_04021.sigma4_cycleEncard_ne`,
  `Papers.arxiv_2206_04021.sigma4_not_isFiniteType`,
  `Papers.arxiv_2206_04021.sigma4_isCycleBounded`,
  `Papers.arxiv_2206_04021.sigma4_not_hasFiniteMultiplicity`.
- `Papers.arxiv_2206_04021.not_isConj_sigma1_sigma2`,
  `Papers.arxiv_2206_04021.not_isConj_sigma1_sigma3`,
  `Papers.arxiv_2206_04021.not_isConj_sigma1_sigma4`,
  `Papers.arxiv_2206_04021.not_isConj_sigma2_sigma3`,
  `Papers.arxiv_2206_04021.not_isConj_sigma2_sigma4`,
  `Papers.arxiv_2206_04021.not_isConj_sigma3_sigma4`,
  `Papers.arxiv_2206_04021.sigma1_fixedPointEncard`,
  `Papers.arxiv_2206_04021.sigma2_fixedPointEncard`,
  `Papers.arxiv_2206_04021.sigma3_fixedPointEncard`,
  `Papers.arxiv_2206_04021.sigma4_fixedPointEncard`,
  `Papers.arxiv_2206_04021.exists_not_isConj_fixedPointEncard_eq_pnat`.
- `Papers.arxiv_2206_04021.sigma0_fixedPointEncard_eq_sigma`,
  `Papers.arxiv_2206_04021.sigma0_fixedPointNatCount_eq_sigma`,
  `Papers.arxiv_2206_04021.sum_moebius_sigma_one_eq`.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 235–240`): `Papers.arxiv_2206_04021.sigma0_cycleEncard_some`,
    `Papers.arxiv_2206_04021.sigma0_sq_seven_nine`.
  - Section 1 (`lines 246–253`):
    `Papers.arxiv_2206_04021.isConj_iff_cycleEncard_eq_countable`,
    `Papers.arxiv_2206_04021.isConj_iff_cardinalCycleCount_eq_general`.
  - Section 1 (`lines 282–284`): `Papers.arxiv_2206_04021.finite_iff_forall_perm_properties`,
    `Papers.arxiv_2206_04021.isOfFinOrder_iff_isFiniteType_and_bounded`.
  - Section 1 (`lines 297–299`):
    `Papers.arxiv_2206_04021.exists_unique_isFiniteType_of_nonzero_cycleCount`.
  - Section 1 (`lines 302–303`): `Papers.arxiv_2206_04021.isFixedPt_iff_minimalPeriod_eq_one`.
  - Section 1 (`lines 304–340`): `Papers.arxiv_2206_04021.forall_fixed_iff_eq_one`,
    `Papers.arxiv_2206_04021.fixedPointEncard_cycleAtom_some`,
    `Papers.arxiv_2206_04021.fixedPointEncard_natFinCycle_block`,
    `Papers.arxiv_2206_04021.fixedPointNatCount_natFinCycle_fin`,
    `Papers.arxiv_2206_04021.fixedPointEncard_natFinCycle`,
    `Papers.arxiv_2206_04021.fixedPointEncard_mul_le`,
    `Papers.arxiv_2206_04021.fixedPointEncard_eq_top_of_cycleEncard_eq_top`,
    `Papers.arxiv_2206_04021.fixedPointEncard_eq_top_iff_dvd`,
    `Papers.arxiv_2206_04021.hasFiniteMultiplicity_iff_fixedPointEncard_lt_top`,
    `Papers.arxiv_2206_04021.fixedPointEncard_eq_zero_forall_iff_infiniteType`,
    `Papers.arxiv_2206_04021.exists_fixedPointEncard_ne_zero_iff_exists_finite_cycle`.
  - Section 1 (`lines 359–362`): `Papers.arxiv_2206_04021.natInfCycle_three_three_values`,
    `Papers.arxiv_2206_04021.natInfCycle_cycleEncard_none`.
  - Section 1 (`lines 379–419`): `Papers.arxiv_2206_04021.sigma0_*`,
    `Papers.arxiv_2206_04021.sigma1_*`, `Papers.arxiv_2206_04021.sigma2_*`,
    `Papers.arxiv_2206_04021.sigma3_*`, `Papers.arxiv_2206_04021.sigma4_*`,
    `Papers.arxiv_2206_04021.not_isConj_*`,
    `Papers.arxiv_2206_04021.exists_not_isConj_fixedPointEncard_eq_pnat`.
  - Section 2 (`lines 599–612`): `Papers.arxiv_2206_04021.sigma0_fixedPointEncard_eq_sigma`,
    `Papers.arxiv_2206_04021.sigma0_fixedPointNatCount_eq_sigma`,
    `Papers.arxiv_2206_04021.sum_moebius_sigma_one_eq`.

## Formalization Notes

- In `main.tex` (Section 1, lines 311–317), the formula
  $F_X(\gamma^k) = \ell$ for $\ell \mid k$ and $0$ otherwise for a cycle $\gamma$ of length $\ell$
  holds when $X$ is the $\ell$-element cycle carrier
  (`Papers.arxiv_2206_04021.fixedPointEncard_cycleAtom_some`)
  or when $\gamma$ is restricted to its $\ell$-element support block
  (`Papers.arxiv_2206_04021.fixedPointEncard_natFinCycle_block`,
  `Papers.arxiv_2206_04021.fixedPointNatCount_natFinCycle_fin`);
  on the full infinite carrier $\mathbb{N}_+$, `Papers.arxiv_2206_04021.natFinCycle i ℓ` fixes all
  elements outside $\{i, \dots, i + \ell - 1\}$ and therefore has `fixedPointEncard = ⊤`
  (`Papers.arxiv_2206_04021.fixedPointEncard_natFinCycle`).
- In `main.tex` (Section 2, lines 605–606), the displayed formula
  $F_X(\sigma^\ell) = \sum_{k \mid \ell} k C_\sigma(k) = \sum_{k \mid \ell} k = s(k)$
  writes $\sigma$ and $s(k)$ as typographical slips for $\sigma_0$ and $s(\ell)$;
  `Papers.arxiv_2206_04021.sigma0_fixedPointEncard_eq_sigma` and
  `Papers.arxiv_2206_04021.sigma0_fixedPointNatCount_eq_sigma`
  evaluate at $\sigma_0$ and $\ell$.
-/

public section

namespace Papers.arxiv_2206_04021

open Equiv Equiv.Perm

section Helpers

private lemma cycleEncard_eq_zero_of_forall_minimalPeriod_ne {α : Type*} (σ : Perm α)
    (L : Option ℕ+) (h : ∀ x : α, Function.minimalPeriod σ x ≠ Option.elim L 0 PNat.val) :
    σ.cycleEncard L = 0 := by
  rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
  intro o ho
  obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective σ o
  rw [mem_orbitClassSet_iff] at ho
  cases L with
  | none =>
    rw [orbitLength_mkOrbitQuotient_eq_none_iff] at ho
    exact h x ho
  | some ℓ =>
    rw [orbitLength_mkOrbitQuotient_eq_some_iff] at ho
    exact h x ho

private lemma cycleEncard_eq_one_of_unique {α : Type*} (σ : Perm α) (L : Option ℕ+)
    (x₀ : α) (hx₀ : Function.minimalPeriod σ x₀ = Option.elim L 0 PNat.val)
    (huniq : ∀ x : α, Function.minimalPeriod σ x = Option.elim L 0 PNat.val → σ.SameCycle x₀ x) :
    σ.cycleEncard L = 1 := by
  have horb : ∀ x : α, orbitLength σ (mkOrbitQuotient σ x) = L ↔
      Function.minimalPeriod σ x = Option.elim L 0 PNat.val := fun x ↦ by
    cases L with
    | none => exact orbitLength_mkOrbitQuotient_eq_none_iff
    | some ℓ => exact orbitLength_mkOrbitQuotient_eq_some_iff
  rw [cycleEncard_def, _root_.Set.encard_eq_one]
  refine ⟨mkOrbitQuotient σ x₀, _root_.Set.ext fun o ↦ ?_⟩
  obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective σ o
  rw [_root_.Set.mem_singleton_iff, mem_orbitClassSet_iff, mkOrbitQuotient_eq_iff]
  constructor
  · intro ho
    exact (huniq x ((horb x).mp ho)).symm
  · intro hsame
    rw [(mkOrbitQuotient_eq_iff σ x x₀).mpr hsame]
    exact (horb x₀).mpr hx₀

private lemma cycleEncard_eq_top_of_seq {α : Type*} (σ : Perm α) (L : Option ℕ+) (f : ℕ → α)
    (hper : ∀ k : ℕ, Function.minimalPeriod σ (f k) = Option.elim L 0 PNat.val)
    (hdisj : ∀ k₁ k₂ : ℕ, σ.SameCycle (f k₁) (f k₂) → k₁ = k₂) :
    σ.cycleEncard L = ⊤ := by
  rw [cycleEncard_def, _root_.Set.encard_eq_top_iff]
  have horb (k : ℕ) : mkOrbitQuotient σ (f k) ∈ σ.orbitClassSet L := by
    rw [mem_orbitClassSet_iff]
    cases L with
    | none => exact orbitLength_mkOrbitQuotient_eq_none_iff.mpr (hper k)
    | some ℓ => exact orbitLength_mkOrbitQuotient_eq_some_iff.mpr (hper k)
  let g : ℕ → σ.orbitClassSet L := fun k ↦ ⟨mkOrbitQuotient σ (f k), horb k⟩
  have hg : Function.Injective g := fun k₁ k₂ h ↦
    hdisj k₁ k₂ ((mkOrbitQuotient_eq_iff σ (f k₁) (f k₂)).mp (congrArg Subtype.val h))
  exact _root_.Set.infinite_coe_iff.mp (Infinite.of_injective g hg)

private lemma fixedPointEncard_eq_if_even {α : Type*} {σ : Perm α}
    (h2 : σ.cycleEncard (some 2) = ⊤)
    (hodd : ∀ ℓ : ℕ+, ¬ Even (ℓ : ℕ) → σ.cycleEncard (some ℓ) = 0)
    (k : ℕ+) :
    σ.fixedPointEncard k = if Even (k : ℕ) then ⊤ else 0 := by
  by_cases hk : Even (k : ℕ)
  · rw [ite_eq_left hk, fixedPointEncard_eq_top_iff]
    exact ⟨2, even_iff_two_dvd.mp hk, h2⟩
  · rw [ite_eq_right hk, fixedPointEncard_eq_zero_iff]
    intro ℓ hdvd
    refine hodd ℓ fun h2ℓ ↦ hk (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h2ℓ).trans hdvd))

private lemma not_isConj_of_cycleEncard_ne {α : Type*} [Countable α] {σ τ : Perm α}
    (L : Option ℕ+) (h : σ.cycleEncard L ≠ τ.cycleEncard L) : ¬ IsConj σ τ :=
  fun hc ↦ h ((isConj_iff_cycleEncard_eq σ τ).mp hc L)

private def natFinCycleBlockEquiv (i ℓ : ℕ+) :
    Fin (ℓ : ℕ) ≃ {n : ℕ+ // (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ} where
  toFun r := ⟨⟨(i : ℕ) + r.1, by have := i.pos; omega⟩,
    ⟨by change (i : ℕ) ≤ (i : ℕ) + r.1; omega,
     by change (i : ℕ) + r.1 < (i : ℕ) + (ℓ : ℕ); omega⟩⟩
  invFun n := ⟨(n.1 : ℕ) - i, by
    have h1 := n.2.1; have h2 := n.2.2
    change (i : ℕ) ≤ (n.1 : ℕ) at h1
    change (n.1 : ℕ) < (i : ℕ) + (ℓ : ℕ) at h2
    omega⟩
  left_inv r := Fin.ext (by dsimp; omega)
  right_inv n := Subtype.ext (PNat.coe_inj.mp (by
    have h1 := n.2.1; change (i : ℕ) ≤ (n.1 : ℕ) at h1; dsimp; omega))

end Helpers

section SectionOneCharacterizations

/-- Two permutations on a countable type `α` are conjugate if and only if they have the same
extended-natural cycle counts for every length `L : Option ℕ+`. -/
theorem isConj_iff_cycleEncard_eq_countable {α : Type*} [Countable α] (σ τ : Perm α) :
    IsConj σ τ ↔ ∀ L : Option ℕ+, σ.cycleEncard L = τ.cycleEncard L :=
  Equiv.Perm.isConj_iff_cycleEncard_eq σ τ

/-- Two permutations on an arbitrary type `α` are conjugate if and only if they have the same
cardinal cycle counts for every length `L : Option ℕ+`. -/
theorem isConj_iff_cardinalCycleCount_eq_general {α : Type*} (σ τ : Perm α) :
    IsConj σ τ ↔ ∀ L : Option ℕ+, σ.cardinalCycleCount L = τ.cardinalCycleCount L :=
  Equiv.Perm.isConj_iff_cardinalCycleCount_eq σ τ

/-- A type `α` is finite if and only if every permutation on `α` is of finite type,
has finite multiplicity, and has bounded finite cycle lengths. -/
theorem finite_iff_forall_perm_properties {α : Type*} :
    Finite α ↔ ∀ σ : Perm α, σ.IsFiniteType ∧ σ.HasFiniteMultiplicity ∧ σ.IsCycleBounded :=
  finite_iff_forall_perm_finiteType_finiteMult_bounded α

/-- A permutation `σ : Perm α` has finite order in `Perm α` if and only if it is of finite type
and has bounded finite cycle lengths. -/
theorem isOfFinOrder_iff_isFiniteType_and_bounded {α : Type*} (σ : Perm α) :
    IsOfFinOrder σ ↔ σ.IsFiniteType ∧ σ.IsCycleBounded :=
  isOfFinOrder_iff_isFiniteType_and_isCycleBounded σ

/-- Every nonzero arithmetic multiplicity function `C : ℕ+ → ℕ∞` is realized by a finite-type
permutation on a nonempty countable type,
  uniquely up to permutation conjugation across universes. -/
theorem exists_unique_isFiniteType_of_nonzero_cycleCount.{u, v} (C : ℕ+ → ℕ∞)
    (hC : ∃ ℓ : ℕ+, 0 < C ℓ) :
    (∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
      σ.IsFiniteType ∧ ∀ ℓ : ℕ+, σ.cycleEncard (some ℓ) = C ℓ) ∧
    (∀ {α₁ : Type u} {α₂ : Type v} [Countable α₁] [Countable α₂] (σ₁ : Perm α₁) (σ₂ : Perm α₂),
      σ₁.IsFiniteType → (∀ ℓ : ℕ+, σ₁.cycleEncard (some ℓ) = C ℓ) →
      σ₂.IsFiniteType → (∀ ℓ : ℕ+, σ₂.cycleEncard (some ℓ) = C ℓ) →
      ∃ e : α₁ ≃ α₂, e.permCongr σ₁ = σ₂) := by
  constructor
  · let C' : Option ℕ+ → ℕ∞ := fun L ↦ match L with | none => 0 | some ℓ => C ℓ
    have hC' : ∃ L : Option ℕ+, 0 < C' L := let ⟨ℓ, hℓ⟩ := hC; ⟨some ℓ, hℓ⟩
    obtain ⟨α, _, _, σ, hσ⟩ := exists_nonempty_countable_perm_cycleEncard_eq C' hC'
    exact ⟨α, inferInstance, inferInstance, σ, isFiniteType_iff.mpr (hσ none), fun ℓ ↦ hσ (some ℓ)⟩
  · intro α₁ α₂ _ _ σ₁ σ₂ hft₁ h₁ hft₂ h₂
    refine exists_equiv_permCongr_eq_of_lift_cardinalCycleCount_eq σ₁ σ₂ fun L ↦ ?_
    rw [cardinalCycleCount_eq_ofENat, cardinalCycleCount_eq_ofENat]
    have hL : σ₁.cycleEncard L = σ₂.cycleEncard L := by
      cases L with
      | none => exact (isFiniteType_iff.mp hft₁).trans (isFiniteType_iff.mp hft₂).symm
      | some ℓ => exact (h₁ ℓ).trans (h₂ ℓ).symm
    rw [hL]
    cases σ₂.cycleEncard L with
    | top => simp
    | coe n => simp

/-- An element `x : α` is a fixed point of `σ` if and only if `(x)` is a cycle of length `1`. -/
theorem isFixedPt_iff_minimalPeriod_eq_one {α : Type*} (σ : Perm α) (x : α) :
    σ x = x ↔ Function.minimalPeriod σ x = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.symm

/-- Every element of `α` is fixed by `σ` if and only if `σ = 1`. -/
theorem forall_fixed_iff_eq_one {α : Type*} (σ : Perm α) :
    (∀ x : α, σ x = x) ↔ σ = 1 :=
  ⟨fun h ↦ Perm.ext h, fun h _ ↦ h ▸ rfl⟩

/-- Fixed-point counting function for a single finite cycle atom `cycleAtomPerm (some ℓ)`. -/
theorem fixedPointEncard_cycleAtom_some (ℓ k : ℕ+) :
    (cycleAtomPerm (some ℓ)).fixedPointEncard k =
      if (ℓ : ℕ) ∣ (k : ℕ) then (ℓ : ℕ∞) else 0 :=
  fixedPointEncard_cycleAtomPerm_some ℓ k

/-- Fixed-point counting function of `natFinCycle i ℓ` restricted to its `ℓ`-element support
block `{n : ℕ+ | (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ}`. -/
theorem fixedPointEncard_natFinCycle_block (i ℓ k : ℕ+) :
    ((natFinCycle i ℓ).subtypePerm (p := fun n : ℕ+ ↦ (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ)
      (fun _ ↦ natFinCycle_mem_iff)).fixedPointEncard k =
      if (ℓ : ℕ) ∣ (k : ℕ) then (ℓ : ℕ∞) else 0 := by
  let τ := (natFinCycle i ℓ).subtypePerm
    (p := fun n : ℕ+ ↦ (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ) (fun _ ↦ natFinCycle_mem_iff)
  have hmem : ∀ x : {n : ℕ+ // (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ},
      (τ ^ (k : ℕ)) x = x ↔ (ℓ : ℕ) ∣ (k : ℕ) := fun x ↦ by
    have hsub : (τ ^ (k : ℕ)) x = x ↔ (natFinCycle i ℓ ^ (k : ℕ)) x.1 = x.1 := by
      simp [τ, subtypePerm_pow, Subtype.ext_iff]
    rw [hsub]
    change Function.IsPeriodicPt (natFinCycle i ℓ) (k : ℕ) x.1 ↔ (ℓ : ℕ) ∣ (k : ℕ)
    rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, minimalPeriod_natFinCycle_of_mem x.2.1 x.2.2]
  by_cases hdvd : (ℓ : ℕ) ∣ (k : ℕ)
  · rw [ite_eq_left hdvd, fixedPointEncard_def,
      show τ.fixedPointSet k = _root_.Set.univ from
        _root_.Set.eq_univ_iff_forall.mpr fun x ↦ (hmem x).mpr hdvd,
      _root_.Set.encard_univ, ENat.card_congr (natFinCycleBlockEquiv i ℓ).symm,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · rw [ite_eq_right hdvd, fixedPointEncard_def, _root_.Set.encard_eq_zero,
      _root_.Set.eq_empty_iff_forall_notMem]
    exact fun x hx ↦ hdvd ((hmem x).mp hx)

/-- Natural-number fixed-point count of `natFinCycle i ℓ` restricted to its finite `ℓ`-element
support block. -/
theorem fixedPointNatCount_natFinCycle_fin (i ℓ k : ℕ+) :
    ((natFinCycle i ℓ).subtypePerm (p := fun n : ℕ+ ↦ (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ)
      (fun _ ↦ natFinCycle_mem_iff)).fixedPointNatCount k =
      if (ℓ : ℕ) ∣ (k : ℕ) then (ℓ : ℕ) else 0 := by
  rw [fixedPointNatCount_def, fixedPointEncard_natFinCycle_block]
  split_ifs <;> simp

/-- On the full infinite type `ℕ+`, `natFinCycle i ℓ` fixes all points outside `[i, i + ℓ)` and
therefore has `fixedPointEncard = ⊤` for every `k : ℕ+`. -/
theorem fixedPointEncard_natFinCycle (i ℓ k : ℕ+) :
    (natFinCycle i ℓ).fixedPointEncard k = ⊤ := by
  rw [fixedPointEncard_def, _root_.Set.encard_eq_top_iff]
  let f : ℕ → ℕ+ := fun m ↦ ⟨(i : ℕ) + ℓ + m, by have := i.pos; omega⟩
  have hmem (m : ℕ) : f m ∈ (natFinCycle i ℓ).fixedPointSet k := by
    rw [mem_fixedPointSet_iff]
    exact natFinCycle_pow_apply_of_notMem i ℓ (k : ℕ) (by dsimp [f]; omega)
  let g : ℕ → (natFinCycle i ℓ).fixedPointSet k := fun m ↦ ⟨f m, hmem m⟩
  have hg : Function.Injective g := fun a b h ↦ by
    have := congrArg (fun p : (natFinCycle i ℓ).fixedPointSet k ↦ (p.1 : ℕ)) h
    dsimp [g, f] at this; omega
  exact _root_.Set.infinite_coe_iff.mp (Infinite.of_injective g hg)

/-- Divisibility monotonicity: `σ.fixedPointEncard ℓ ≤ σ.fixedPointEncard (d * ℓ)` for all
`d ℓ : ℕ+`. -/
theorem fixedPointEncard_mul_le {α : Type*} (σ : Perm α) (d ℓ : ℕ+) :
    σ.fixedPointEncard ℓ ≤ σ.fixedPointEncard (d * ℓ) :=
  fixedPointEncard_dvd_le σ ⟨d, mul_comm d ℓ⟩

/-- If `σ` has infinitely many cycles of length `k`, then `σ.fixedPointEncard k = ⊤`. -/
theorem fixedPointEncard_eq_top_of_cycleEncard_eq_top {α : Type*} {σ : Perm α} {k : ℕ+}
    (hk : σ.cycleEncard (some k) = ⊤) : σ.fixedPointEncard k = ⊤ :=
  (fixedPointEncard_eq_top_iff σ k).mpr ⟨k, dvd_rfl, hk⟩

/-- `σ.fixedPointEncard k = ⊤` if and only if `σ` has infinitely many cycles of some length `ℓ`
dividing `k`. -/
theorem fixedPointEncard_eq_top_iff_dvd {α : Type*} (σ : Perm α) (k : ℕ+) :
    σ.fixedPointEncard k = ⊤ ↔ ∃ ℓ : ℕ+, (ℓ : ℕ) ∣ (k : ℕ) ∧ σ.cycleEncard (some ℓ) = ⊤ :=
  fixedPointEncard_eq_top_iff σ k

/-- `σ` has finite multiplicity if and only if `σ.fixedPointEncard k < ⊤` for all `k : ℕ+`. -/
theorem hasFiniteMultiplicity_iff_fixedPointEncard_lt_top {α : Type*} (σ : Perm α) :
    σ.HasFiniteMultiplicity ↔ ∀ k : ℕ+, σ.fixedPointEncard k < ⊤ :=
  hasFiniteMultiplicity_iff_forall_fixedPointEncard_lt_top σ

/-- On a nonempty type `α`, `σ.fixedPointEncard k = 0` for all `k : ℕ+` if and only if `σ` is of
infinite type. -/
theorem fixedPointEncard_eq_zero_forall_iff_infiniteType {α : Type*} [Nonempty α] (σ : Perm α) :
    (∀ k : ℕ+, σ.fixedPointEncard k = 0) ↔ σ.IsInfiniteType :=
  fixedPointEncard_eq_zero_forall_iff_isInfiniteType σ

/-- `σ.fixedPointEncard k ≠ 0` for some `k : ℕ+` if and only if `σ` contains at least one cycle
of finite length. -/
theorem exists_fixedPointEncard_ne_zero_iff_exists_finite_cycle {α : Type*} (σ : Perm α) :
    (∃ k : ℕ+, σ.fixedPointEncard k ≠ 0) ↔ ∃ ℓ : ℕ+, 0 < σ.cycleEncard (some ℓ) := by
  have h := not_congr (fixedPointEncard_eq_zero_forall_iff σ)
  push Not at h
  simpa only [pos_iff_ne_zero] using h

end SectionOneCharacterizations

section ConcreteExamples

/-- Explicit values of Nathanson's infinite cycle $\Gamma_{3,3} = (\dots, 15, 9, 3, 6, 12, 18,
\dots)$ on `ℕ+`. -/
theorem natInfCycle_three_three_values :
    natInfCycleSeq 3 3 (-2) = 15 ∧ natInfCycleSeq 3 3 (-1) = 9 ∧
      natInfCycleSeq 3 3 0 = 3 ∧ natInfCycleSeq 3 3 1 = 6 ∧
      natInfCycleSeq 3 3 2 = 12 ∧ natInfCycleSeq 3 3 3 = 18 ∧
      natInfCycle 3 3 15 = 9 ∧ natInfCycle 3 3 9 = 3 ∧
      natInfCycle 3 3 3 = 6 ∧ natInfCycle 3 3 6 = 12 ∧
      natInfCycle 3 3 12 = 18 := by
  have hm2 : natInfCycleSeq 3 3 (-2) = 15 := PNat.coe_inj.mp (Int.ofNat.inj (by
    simp only [Int.ofNat_eq_natCast]; rw [natInfCycleSeq_nonpos (by decide)]; norm_num))
  have hm1 : natInfCycleSeq 3 3 (-1) = 9 := PNat.coe_inj.mp (Int.ofNat.inj (by
    simp only [Int.ofNat_eq_natCast]; rw [natInfCycleSeq_nonpos (by decide)]; norm_num))
  have h0 : natInfCycleSeq 3 3 0 = 3 := natInfCycleSeq_zero 3 3
  have h1 : natInfCycleSeq 3 3 1 = 6 := natInfCycleSeq_one 3 3
  have h2 : natInfCycleSeq 3 3 2 = 12 := PNat.coe_inj.mp (Int.ofNat.inj (by
    simp only [Int.ofNat_eq_natCast]; rw [natInfCycleSeq_pos (by decide)]; norm_num))
  have h3 : natInfCycleSeq 3 3 3 = 18 := PNat.coe_inj.mp (Int.ofNat.inj (by
    simp only [Int.ofNat_eq_natCast]; rw [natInfCycleSeq_pos (by decide)]; norm_num))
  refine ⟨hm2, hm1, h0, h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hm2, natInfCycle_apply_seq]; exact hm1
  · rw [← hm1, natInfCycle_apply_seq]; exact h0
  · rw [show natInfCycle 3 3 3 = natInfCycle 3 3 (natInfCycleSeq 3 3 0) from congrArg _ h0.symm,
      natInfCycle_apply_seq]; exact h1
  · rw [← h1, natInfCycle_apply_seq]; exact h2
  · rw [← h2, natInfCycle_apply_seq]; exact h3

/-- Every `natInfCycle a d` has exactly one infinite cycle (`cycleEncard none = 1`). -/
theorem natInfCycle_cycleEncard_none (a d : ℕ+) :
    (natInfCycle a d).cycleEncard none = 1 := by
  refine cycleEncard_eq_one_of_unique (natInfCycle a d) none a
    (minimalPeriod_natInfCycle_of_mem ⟨0, natInfCycleSeq_zero a d⟩) fun x hx ↦ ?_
  have hmem : x ∈ Set.range (natInfCycleSeq a d) := by
    by_contra hnot
    have h1 := minimalPeriod_natInfCycle_of_notMem hnot
    rw [Option.elim_none] at hx
    rw [hx] at h1
    exact zero_ne_one h1
  exact sameCycle_natInfCycle_of_mem ⟨0, natInfCycleSeq_zero a d⟩ hmem

/-- `nathansonSigma0` has exactly one cycle of length `ℓ` for every `ℓ : ℕ+`. -/
theorem sigma0_cycleEncard_some (ℓ : ℕ+) :
    nathansonSigma0.cycleEncard (some ℓ) = 1 := by
  let x₀ : ℕ+ := (triangularNumber ((ℓ : ℕ) - 1)).succPNat
  have hidx0 : triBlockIndex x₀ = ℓ := triBlockIndex_add_offset ℓ ℓ.pos
  refine cycleEncard_eq_one_of_unique nathansonSigma0 (some ℓ) x₀ ?_ fun x hx ↦ ?_
  · rw [Option.elim_some, minimalPeriod_nathansonSigma0, hidx0]
  · rw [Option.elim_some, minimalPeriod_nathansonSigma0] at hx
    exact (sameCycle_nathansonSigma0_iff x₀ x).mpr (hidx0.trans (PNat.coe_inj.mp hx).symm)

/-- `nathansonSigma0` has no infinite cycles (`cycleEncard none = 0`). -/
theorem sigma0_cycleEncard_none : nathansonSigma0.cycleEncard none = 0 :=
  cycleEncard_eq_zero_of_forall_minimalPeriod_ne nathansonSigma0 none fun x ↦ by
    rw [Option.elim_none, minimalPeriod_nathansonSigma0]
    exact (triBlockIndex x).ne_zero

/-- `nathansonSigma0` is of finite type. -/
theorem sigma0_isFiniteType : nathansonSigma0.IsFiniteType :=
  isFiniteType_iff.mpr sigma0_cycleEncard_none

/-- `nathansonSigma0` has unbounded finite cycle lengths. -/
theorem sigma0_not_isCycleBounded : ¬ nathansonSigma0.IsCycleBounded := by
  rw [isCycleBounded_iff]
  rintro ⟨lStar, hlStar⟩
  have hlt : lStar < lStar + 1 := by
    rw [← PNat.coe_lt_coe, PNat.add_coe, PNat.one_coe]; omega
  have h0 := hlStar (lStar + 1) hlt
  rw [sigma0_cycleEncard_some] at h0
  exact one_ne_zero h0

/-- `nathansonSigma0` has finite multiplicity. -/
theorem sigma0_hasFiniteMultiplicity : nathansonSigma0.HasFiniteMultiplicity :=
  hasFiniteMultiplicity_iff.mpr fun ℓ ↦ by
    rw [sigma0_cycleEncard_some ℓ]
    exact ENat.natCast_lt_top 1

/-- The transposition `(7, 9)` appears in `nathansonSigma0 ^ 2` (since `7` and `9` alternate under
`nathansonSigma0 ^ 2` with minimal period `2`), while `nathansonSigma0 7 = 8`. -/
theorem sigma0_sq_seven_nine :
    (nathansonSigma0 ^ 2) 7 = 9 ∧ (nathansonSigma0 ^ 2) 9 = 7 ∧
      Function.minimalPeriod (⇑(nathansonSigma0 ^ 2)) 7 = 2 ∧ nathansonSigma0 7 = 8 := by
  have ht3 : triangularNumber 3 = 6 := by
    rw [triangularNumber_succ, triangularNumber_succ, triangularNumber_succ, triangularNumber_zero]
  have hj : ((4 : ℕ+) : ℕ) - 1 = 3 := rfl
  have h7 : triBlockIndex 7 = 4 ∧ triBlockOffset 7 = 0 :=
    triBlock_unique (n := 7) (j := 4) (r := 0) (by rw [PNat.val_ofNat]; decide)
      (by rw [hj, ht3]; rfl)
  have h9 : triBlockIndex 9 = 4 ∧ triBlockOffset 9 = 2 :=
    triBlock_unique (n := 9) (j := 4) (r := 2) (by rw [PNat.val_ofNat]; decide)
      (by rw [hj, ht3]; rfl)
  have h72 : (nathansonSigma0 ^ 2) 7 = 9 := PNat.coe_inj.mp (by
    rw [nathansonSigma0_pow_apply_block, h7.1, h7.2, hj, ht3]; rfl)
  have h92 : (nathansonSigma0 ^ 2) 9 = 7 := PNat.coe_inj.mp (by
    rw [nathansonSigma0_pow_apply_block, h9.1, h9.2, hj, ht3]; rfl)
  have h71 : nathansonSigma0 7 = 8 := PNat.coe_inj.mp (by
    have hp := nathansonSigma0_pow_apply_block 1 7
    rw [pow_one, h7.1, h7.2, hj, ht3] at hp
    exact hp)
  have hp : Function.IsPeriodicPt (⇑(nathansonSigma0 ^ 2)) 2 7 := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, pow_two, mul_apply, h72, h92]
  have hmin : Function.minimalPeriod (⇑(nathansonSigma0 ^ 2)) 7 = 2 := by
    refine le_antisymm (hp.minimalPeriod_le Nat.two_pos) ?_
    have hpos := hp.minimalPeriod_pos Nat.two_pos
    by_contra hlt
    have h1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mp
      (show Function.minimalPeriod (⇑(nathansonSigma0 ^ 2)) 7 = 1 by omega)
    change (nathansonSigma0 ^ 2) 7 = 7 at h1
    rw [h72] at h1
    exact absurd h1 (by decide)
  exact ⟨h72, h92, hmin, h71⟩

/-- `nathansonSigma1` has infinitely many cycles of length `2`. -/
theorem sigma1_cycleEncard_two : nathansonSigma1.cycleEncard (some 2) = ⊤ :=
  cycleEncard_eq_top_of_seq nathansonSigma1 (some 2) (fun k ↦ (2 * k).succPNat)
    (fun k ↦ by rw [Option.elim_some, minimalPeriod_nathansonSigma1]; rfl)
    fun k₁ k₂ hsc ↦ by
      rw [sameCycle_nathansonSigma1_iff, Nat.succPNat_coe, Nat.succPNat_coe] at hsc
      omega

/-- `nathansonSigma1` has no cycles of any length `L ≠ some 2`. -/
theorem sigma1_cycleEncard_ne_two {L : Option ℕ+} (hL : L ≠ some 2) :
    nathansonSigma1.cycleEncard L = 0 :=
  cycleEncard_eq_zero_of_forall_minimalPeriod_ne nathansonSigma1 L fun x ↦ by
    rw [minimalPeriod_nathansonSigma1]
    cases L with
    | none => rw [Option.elim_none]; decide
    | some ℓ => exact fun h ↦ hL (congrArg some (PNat.coe_inj.mp h.symm))

/-- `nathansonSigma1` is of finite type. -/
theorem sigma1_isFiniteType : nathansonSigma1.IsFiniteType :=
  isFiniteType_iff.mpr (sigma1_cycleEncard_ne_two (by decide))

/-- `nathansonSigma1` has bounded finite cycle length. -/
theorem sigma1_isCycleBounded : nathansonSigma1.IsCycleBounded :=
  isCycleBounded_iff.mpr ⟨2, fun _ hℓ ↦
    sigma1_cycleEncard_ne_two fun h ↦ absurd (Option.some.inj h) hℓ.ne'⟩

/-- `nathansonSigma1` does not have finite multiplicity. -/
theorem sigma1_not_hasFiniteMultiplicity : ¬ nathansonSigma1.HasFiniteMultiplicity := by
  rw [hasFiniteMultiplicity_iff]
  push Not
  exact ⟨2, by rw [sigma1_cycleEncard_two]⟩

/-- `nathansonSigma2` has infinitely many cycles of length `2`. -/
theorem sigma2_cycleEncard_two : nathansonSigma2.cycleEncard (some 2) = ⊤ :=
  cycleEncard_eq_top_of_seq nathansonSigma2 (some 2) (fun k ↦ (2 * (k + 2)).succPNat)
    (fun k ↦ by
      rw [Option.elim_some, minimalPeriod_nathansonSigma2,
        ite_eq_right (by rw [Nat.succPNat_coe]; omega)]; rfl)
    fun k₁ k₂ hsc ↦ by
      rw [sameCycle_nathansonSigma2_iff, Nat.succPNat_coe, Nat.succPNat_coe] at hsc
      omega

/-- `nathansonSigma2` has exactly one cycle of length `4`. -/
theorem sigma2_cycleEncard_four : nathansonSigma2.cycleEncard (some 4) = 1 :=
  cycleEncard_eq_one_of_unique nathansonSigma2 (some 4) 1
    (by rw [Option.elim_some, minimalPeriod_nathansonSigma2, ite_eq_left (by decide)]; rfl)
    fun x hx ↦ by
      rw [Option.elim_some, minimalPeriod_nathansonSigma2] at hx
      have hx4 : (x : ℕ) ≤ 4 := by
        by_contra hgt; rw [ite_eq_right hgt, PNat.val_ofNat] at hx; omega
      exact (sameCycle_nathansonSigma2_iff 1 x).mpr (Or.inl ⟨by decide, hx4⟩)

/-- `nathansonSigma2` has no cycles of any length `L ∉ {some 2, some 4}`. -/
theorem sigma2_cycleEncard_ne {L : Option ℕ+} (h2 : L ≠ some 2) (h4 : L ≠ some 4) :
    nathansonSigma2.cycleEncard L = 0 :=
  cycleEncard_eq_zero_of_forall_minimalPeriod_ne nathansonSigma2 L fun x ↦ by
    rw [minimalPeriod_nathansonSigma2]
    cases L with
    | none => split_ifs <;> decide
    | some ℓ =>
      split_ifs
      · exact fun h ↦ h4 (congrArg some (PNat.coe_inj.mp h.symm))
      · exact fun h ↦ h2 (congrArg some (PNat.coe_inj.mp h.symm))

/-- `nathansonSigma2` is of finite type. -/
theorem sigma2_isFiniteType : nathansonSigma2.IsFiniteType :=
  isFiniteType_iff.mpr (sigma2_cycleEncard_ne (by decide) (by decide))

/-- `nathansonSigma2` has bounded finite cycle length. -/
theorem sigma2_isCycleBounded : nathansonSigma2.IsCycleBounded :=
  isCycleBounded_iff.mpr ⟨4, fun _ hℓ ↦
    sigma2_cycleEncard_ne
      (fun h ↦ by rcases Option.some.inj h with rfl; exact absurd hℓ (by decide))
      (fun h ↦ absurd (Option.some.inj h) hℓ.ne')⟩

/-- `nathansonSigma2` does not have finite multiplicity. -/
theorem sigma2_not_hasFiniteMultiplicity : ¬ nathansonSigma2.HasFiniteMultiplicity := by
  rw [hasFiniteMultiplicity_iff]
  push Not
  exact ⟨2, by rw [sigma2_cycleEncard_two]⟩

/-- `nathansonSigma3` has infinitely many cycles of length `2`. -/
theorem sigma3_cycleEncard_two : nathansonSigma3.cycleEncard (some 2) = ⊤ :=
  cycleEncard_eq_top_of_seq nathansonSigma3 (some 2) (fun k ↦ (6 * k).succPNat)
    (fun k ↦ by
      rw [Option.elim_some, minimalPeriod_nathansonSigma3, Nat.succPNat_coe,
        ite_eq_left (by omega)]; rfl)
    fun k₁ k₂ hsc ↦ by
      rw [sameCycle_nathansonSigma3_iff, Nat.succPNat_coe, Nat.succPNat_coe] at hsc
      omega

/-- `nathansonSigma3` has infinitely many cycles of length `4`. -/
theorem sigma3_cycleEncard_four : nathansonSigma3.cycleEncard (some 4) = ⊤ :=
  cycleEncard_eq_top_of_seq nathansonSigma3 (some 4) (fun k ↦ (6 * k + 2).succPNat)
    (fun k ↦ by
      rw [Option.elim_some, minimalPeriod_nathansonSigma3, Nat.succPNat_coe,
        ite_eq_right (by omega)]; rfl)
    fun k₁ k₂ hsc ↦ by
      rw [sameCycle_nathansonSigma3_iff, Nat.succPNat_coe, Nat.succPNat_coe] at hsc
      omega

/-- `nathansonSigma3` has no cycles of any length `L ∉ {some 2, some 4}`. -/
theorem sigma3_cycleEncard_ne {L : Option ℕ+} (h2 : L ≠ some 2) (h4 : L ≠ some 4) :
    nathansonSigma3.cycleEncard L = 0 :=
  cycleEncard_eq_zero_of_forall_minimalPeriod_ne nathansonSigma3 L fun x ↦ by
    rw [minimalPeriod_nathansonSigma3]
    cases L with
    | none => split_ifs <;> decide
    | some ℓ =>
      split_ifs
      · exact fun h ↦ h2 (congrArg some (PNat.coe_inj.mp h.symm))
      · exact fun h ↦ h4 (congrArg some (PNat.coe_inj.mp h.symm))

/-- `nathansonSigma3` is of finite type. -/
theorem sigma3_isFiniteType : nathansonSigma3.IsFiniteType :=
  isFiniteType_iff.mpr (sigma3_cycleEncard_ne (by decide) (by decide))

/-- `nathansonSigma3` has bounded finite cycle length. -/
theorem sigma3_isCycleBounded : nathansonSigma3.IsCycleBounded :=
  isCycleBounded_iff.mpr ⟨4, fun _ hℓ ↦
    sigma3_cycleEncard_ne
      (fun h ↦ by rcases Option.some.inj h with rfl; exact absurd hℓ (by decide))
      (fun h ↦ absurd (Option.some.inj h) hℓ.ne')⟩

/-- `nathansonSigma3` does not have finite multiplicity. -/
theorem sigma3_not_hasFiniteMultiplicity : ¬ nathansonSigma3.HasFiniteMultiplicity := by
  rw [hasFiniteMultiplicity_iff]
  push Not
  exact ⟨2, by rw [sigma3_cycleEncard_two]⟩

/-- `nathansonSigma4` has exactly one infinite cycle (`cycleEncard none = 1`). -/
theorem sigma4_cycleEncard_none : nathansonSigma4.cycleEncard none = 1 :=
  cycleEncard_eq_one_of_unique nathansonSigma4 none 3
    (by rw [Option.elim_none, minimalPeriod_nathansonSigma4,
      ite_eq_left (by rw [PNat.val_ofNat])])
    fun x hx ↦ by
      rw [Option.elim_none, minimalPeriod_nathansonSigma4] at hx
      have hx3 : 3 ∣ (x : ℕ) := by by_contra hnot; rw [ite_eq_right hnot] at hx; omega
      exact (sameCycle_nathansonSigma4_iff 3 x).mpr (Or.inl ⟨by rw [PNat.val_ofNat], hx3⟩)

/-- `nathansonSigma4` has infinitely many cycles of length `2`. -/
theorem sigma4_cycleEncard_two : nathansonSigma4.cycleEncard (some 2) = ⊤ :=
  cycleEncard_eq_top_of_seq nathansonSigma4 (some 2) (fun k ↦ (3 * k).succPNat)
    (fun k ↦ by
      rw [Option.elim_some, minimalPeriod_nathansonSigma4, Nat.succPNat_coe,
        ite_eq_right (by omega)]; rfl)
    fun k₁ k₂ hsc ↦ by
      rw [sameCycle_nathansonSigma4_iff, Nat.succPNat_coe, Nat.succPNat_coe] at hsc
      rcases hsc with ⟨h1, _⟩ | ⟨_, _, hdiv⟩ <;> omega

/-- `nathansonSigma4` has no cycles of any length `L ∉ {none, some 2}`. -/
theorem sigma4_cycleEncard_ne {L : Option ℕ+} (hn : L ≠ none) (h2 : L ≠ some 2) :
    nathansonSigma4.cycleEncard L = 0 :=
  cycleEncard_eq_zero_of_forall_minimalPeriod_ne nathansonSigma4 L fun x ↦ by
    rw [minimalPeriod_nathansonSigma4]
    cases L with
    | none => exact absurd rfl hn
    | some ℓ =>
      split_ifs
      · exact ℓ.ne_zero.symm
      · exact fun h ↦ h2 (congrArg some (PNat.coe_inj.mp h.symm))

/-- `nathansonSigma4` does not have finite type. -/
theorem sigma4_not_isFiniteType : ¬ nathansonSigma4.IsFiniteType := by
  rw [isFiniteType_iff, sigma4_cycleEncard_none]
  exact one_ne_zero

/-- `nathansonSigma4` has bounded finite cycle length. -/
theorem sigma4_isCycleBounded : nathansonSigma4.IsCycleBounded :=
  isCycleBounded_iff.mpr ⟨2, fun _ hℓ ↦
    sigma4_cycleEncard_ne (by simp) fun h ↦ absurd (Option.some.inj h) hℓ.ne'⟩

/-- `nathansonSigma4` does not have finite multiplicity. -/
theorem sigma4_not_hasFiniteMultiplicity : ¬ nathansonSigma4.HasFiniteMultiplicity := by
  rw [hasFiniteMultiplicity_iff]
  push Not
  exact ⟨2, by rw [sigma4_cycleEncard_two]⟩

/-- `nathansonSigma1` and `nathansonSigma2` are not conjugate in `Perm ℕ+`. -/
theorem not_isConj_sigma1_sigma2 : ¬ IsConj nathansonSigma1 nathansonSigma2 :=
  not_isConj_of_cycleEncard_ne (some 4) (by
    rw [sigma1_cycleEncard_ne_two (by decide), sigma2_cycleEncard_four]; exact zero_ne_one)

/-- `nathansonSigma1` and `nathansonSigma3` are not conjugate in `Perm ℕ+`. -/
theorem not_isConj_sigma1_sigma3 : ¬ IsConj nathansonSigma1 nathansonSigma3 :=
  not_isConj_of_cycleEncard_ne (some 4) (by
    rw [sigma1_cycleEncard_ne_two (by decide), sigma3_cycleEncard_four]; simp)

/-- `nathansonSigma1` and `nathansonSigma4` are not conjugate in `Perm ℕ+`. -/
theorem not_isConj_sigma1_sigma4 : ¬ IsConj nathansonSigma1 nathansonSigma4 :=
  not_isConj_of_cycleEncard_ne none (by
    rw [sigma1_cycleEncard_ne_two (by simp), sigma4_cycleEncard_none]; exact zero_ne_one)

/-- `nathansonSigma2` and `nathansonSigma3` are not conjugate in `Perm ℕ+`. -/
theorem not_isConj_sigma2_sigma3 : ¬ IsConj nathansonSigma2 nathansonSigma3 :=
  not_isConj_of_cycleEncard_ne (some 4) (by
    rw [sigma2_cycleEncard_four, sigma3_cycleEncard_four]; exact ENat.one_ne_top)

/-- `nathansonSigma2` and `nathansonSigma4` are not conjugate in `Perm ℕ+`. -/
theorem not_isConj_sigma2_sigma4 : ¬ IsConj nathansonSigma2 nathansonSigma4 :=
  not_isConj_of_cycleEncard_ne none (by
    rw [sigma2_cycleEncard_ne (by simp) (by simp), sigma4_cycleEncard_none]; exact zero_ne_one)

/-- `nathansonSigma3` and `nathansonSigma4` are not conjugate in `Perm ℕ+`. -/
theorem not_isConj_sigma3_sigma4 : ¬ IsConj nathansonSigma3 nathansonSigma4 :=
  not_isConj_of_cycleEncard_ne none (by
    rw [sigma3_cycleEncard_ne (by simp) (by simp), sigma4_cycleEncard_none]; exact zero_ne_one)

/-- Fixed-point counting function of `nathansonSigma1` (`⊤` for even `k`, `0` for odd `k`). -/
theorem sigma1_fixedPointEncard (k : ℕ+) :
    nathansonSigma1.fixedPointEncard k = if Even (k : ℕ) then ⊤ else 0 :=
  fixedPointEncard_eq_if_even sigma1_cycleEncard_two
    (fun _ hℓ ↦ sigma1_cycleEncard_ne_two fun h ↦ by
      rcases Option.some.inj h with rfl; exact hℓ even_two) k

/-- Fixed-point counting function of `nathansonSigma2` (`⊤` for even `k`, `0` for odd `k`). -/
theorem sigma2_fixedPointEncard (k : ℕ+) :
    nathansonSigma2.fixedPointEncard k = if Even (k : ℕ) then ⊤ else 0 :=
  fixedPointEncard_eq_if_even sigma2_cycleEncard_two
    (fun _ hℓ ↦ sigma2_cycleEncard_ne
      (fun h ↦ by rcases Option.some.inj h with rfl; exact hℓ even_two)
      (fun h ↦ by rcases Option.some.inj h with rfl; exact hℓ ⟨2, rfl⟩)) k

/-- Fixed-point counting function of `nathansonSigma3` (`⊤` for even `k`, `0` for odd `k`). -/
theorem sigma3_fixedPointEncard (k : ℕ+) :
    nathansonSigma3.fixedPointEncard k = if Even (k : ℕ) then ⊤ else 0 :=
  fixedPointEncard_eq_if_even sigma3_cycleEncard_two
    (fun _ hℓ ↦ sigma3_cycleEncard_ne
      (fun h ↦ by rcases Option.some.inj h with rfl; exact hℓ even_two)
      (fun h ↦ by rcases Option.some.inj h with rfl; exact hℓ ⟨2, rfl⟩)) k

/-- Fixed-point counting function of `nathansonSigma4` (`⊤` for even `k`, `0` for odd `k`). -/
theorem sigma4_fixedPointEncard (k : ℕ+) :
    nathansonSigma4.fixedPointEncard k = if Even (k : ℕ) then ⊤ else 0 :=
  fixedPointEncard_eq_if_even sigma4_cycleEncard_two
    (fun _ hℓ ↦ sigma4_cycleEncard_ne (by simp) fun h ↦ by
      rcases Option.some.inj h with rfl; exact hℓ even_two) k

/-- On the infinite set `ℕ+`, the fixed-point counting function does not determine conjugacy. -/
theorem exists_not_isConj_fixedPointEncard_eq_pnat :
    ∃ σ τ : Perm ℕ+,
      (∀ k : ℕ+, σ.fixedPointEncard k = τ.fixedPointEncard k) ∧ ¬ IsConj σ τ :=
  ⟨nathansonSigma1, nathansonSigma2,
    fun k ↦ (sigma1_fixedPointEncard k).trans (sigma2_fixedPointEncard k).symm,
    not_isConj_sigma1_sigma2⟩

end ConcreteExamples

section DivisorSumApplications

/-- Extended-natural fixed-point count of `nathansonSigma0` equals the sum of divisors `σ₁(ℓ)`. -/
theorem sigma0_fixedPointEncard_eq_sigma (ℓ : ℕ+) :
    nathansonSigma0.fixedPointEncard ℓ = (ArithmeticFunction.sigma 1 (ℓ : ℕ) : ℕ∞) := by
  rw [fixedPointEncard_eq_sum_divisors, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d hdmem ↦ ?_
  have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
  rw [dite_eq_left hd, sigma0_cycleEncard_some ⟨d, hd⟩, mul_one]

/-- Natural-number fixed-point count of `nathansonSigma0` equals the sum of divisors `σ₁(ℓ)`. -/
theorem sigma0_fixedPointNatCount_eq_sigma (ℓ : ℕ+) :
    nathansonSigma0.fixedPointNatCount ℓ = ArithmeticFunction.sigma 1 (ℓ : ℕ) := by
  rw [fixedPointNatCount_def, sigma0_fixedPointEncard_eq_sigma, ENat.toNat_natCast]

/-- Möbius inversion identity for the sum-of-divisors function:
`∑ k ∣ ℓ, μ(ℓ / k) * σ₁(k) = ℓ`. -/
theorem sum_moebius_sigma_one_eq (ℓ : ℕ+) :
    ∑ k ∈ (ℓ : ℕ).divisors,
      ArithmeticFunction.moebius ((ℓ : ℕ) / k) * (ArithmeticFunction.sigma 1 k : ℤ) =
      (ℓ : ℤ) := by
  have hinv := pnat_mul_cycleNatCount_eq_sum_moebius sigma0_hasFiniteMultiplicity ℓ
  have hc1 : nathansonSigma0.cycleNatCount ℓ = 1 := by
    rw [cycleNatCount_def, sigma0_cycleEncard_some, ENat.toNat_one]
  rw [hc1, Nat.cast_one, mul_one] at hinv
  symm
  refine hinv.trans (Finset.sum_congr rfl fun k hkmem ↦ ?_)
  have hk : 0 < k := Nat.pos_of_mem_divisors hkmem
  rw [dite_eq_left hk, sigma0_fixedPointNatCount_eq_sigma ⟨k, hk⟩, PNat.mk_coe]

end DivisorSumApplications

end Papers.arxiv_2206_04021
