module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio, "The complexity of
a numerical semigroup", arXiv:2202.00920, https://arxiv.org/abs/2202.00920. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2202_00920.IdealExtensions

/-!
# Complexity of Numerical Semigroups and i-Chains

Formalization of the general theory in Sections 2–3 of J. I. García-García, M. A. Moreno-Frías,
J. C. Rosales, and A. Vigneron-Tenorio, *The complexity of a numerical semigroup*
(`main.tex`, arXiv:2202.00920), on canonical `AddSubmonoid ℕ`
numerical semigroups.

## Main declarations

- `iterIdealExtensions`, `IsIChain`, `proposition12_mem_iterIdealExtensions_iff`, `IsIPertinentMap`,
  `proposition13_one`–`six`, `isLeast_min_pseudoFrobenius_half`, `iChainSeq`, `muChain`,
  `theorem14_exists_strictMono_iChainSeq`, `corollary15_exists_mem_iterIdealExtensions`.
- `numericalComplexity`, `proposition16_numericalComplexity_eq_sInf_iChain`,
  `corollary17_numericalComplexity_le_muChain`, `IsOrdinaryNumerical`,
  `proposition18_numericalComplexity_eq_one_iff`, `IsElementaryNumerical`, `elementarySubmonoid`,
  `lemma19_isElementaryNumerical_and_not_ordinary_iff`,
  `proposition20_numericalComplexity_eq_two_iff`.
- `theorem21_numericalComplexity_eq_iff`, `corollary22_numericalComplexity_eq_floor_add_one`,
  `gammaSet`, `isIPertinentMap_gammaSet`, `proposition24_gammaSet_step`,
  `corollary25_numericalComplexity_eq_muChain_gammaSet`.

## Source correspondence

Source: `main.tex` (arXiv:2202.00920, lines 336–510),
–.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_00920

open AddSubmonoid

section BasicHelpers
private lemma ne_top_of_one_notMem {S : AddSubmonoid ℕ} (h : 1 ∉ S) : S ≠ ⊤ :=
  fun htop ↦ h (htop ▸ trivial)
private lemma one_notMem_of_ne_top {S : AddSubmonoid ℕ} (hSne : S ≠ ⊤) : 1 ∉ S := fun h1 ↦
  hSne (eq_top_iff.mpr fun k _ ↦ by simpa using S.nsmul_mem h1 k)
private lemma two_le_numericalMultiplicity {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) : 2 ≤ S.numericalMultiplicity := by
  have := numericalMultiplicity_pos hS; have : S.numericalMultiplicity ≠ 1 := fun h1 ↦
    one_notMem_of_ne_top hSne (h1 ▸ numericalMultiplicity_mem hS); omega
private lemma one_le_numericalFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) : 1 ≤ S.numericalFrobenius := by
  by_contra! hlt; exact one_notMem_of_ne_top hSne (mem_of_numericalFrobenius_lt hS (by omega))
private lemma pred_mul_add {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : (k - 1) * m + m = k * m := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, add_mul, one_mul]
private lemma isISemigroup_self {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    IsISemigroup S S := by
  rw [isISemigroup_iff, isSemigroupIdeal_iff]; obtain ⟨p, hpS, hp_pos⟩ := hS.exists_pos
  refine ⟨hS, hS, ⟨p, hpS, hp_pos.ne'⟩, Set.sdiff_subset, fun a ha b hb ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ ha.2 (by simp [h0])
  exact ⟨S.add_mem ha.1 hb, by simp only [Set.mem_singleton_iff]; omega⟩
private lemma numericalConductor_le_add_of_isISemigroup {S Δ : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hIS : IsISemigroup S Δ) {c : ℕ} (hc : ∀ n ≥ c, n ∈ Δ) :
    S.numericalConductor ≤ S.numericalMultiplicity + c := by
  rw [numericalConductor_le_iff hS]; intro n hn
  have hmem := (hIS.2.2.2.2 S.numericalMultiplicity
    ⟨numericalMultiplicity_mem hS, (numericalMultiplicity_pos hS).ne'⟩
    (n - S.numericalMultiplicity) (hc _ (by omega))).1
  rwa [Nat.add_sub_cancel' (by omega)] at hmem
private lemma floor_div_nat_eq_iff {F : ℤ} {m : ℕ} (hm : 0 < m) {q : ℤ} :
    ⌊(F : ℚ) / (m : ℚ)⌋ = q ↔ q * m ≤ F ∧ F < (q + 1) * m := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  rw [Int.floor_eq_iff, le_div_iff₀ hm_pos, div_lt_iff₀ hm_pos]; norm_cast
private def ordinarySubmonoid (m : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n = 0 ∨ m ≤ n}; zero_mem' := Or.inl rfl
  add_mem' := by rintro a b (rfl | ha) (rfl | hb) <;>
    [exact Or.inl rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega)]
private lemma isISemigroup_ordinarySubmonoid_top (m : ℕ) :
    IsISemigroup (ordinarySubmonoid m) ⊤ := by
  rw [isISemigroup_iff, isSemigroupIdeal_iff]
  refine ⟨(isNumericalSemigroup_iff_exists_bound _).mpr ⟨m, fun _ hn ↦ Or.inr hn⟩,
    isNumericalSemigroup_top, ⟨m + 1, Or.inr (by omega), by simp⟩, fun _ _ ↦ trivial,
    fun a ha b _ ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ ha.2 (by simp [h0]); have ha_ge : m ≤ a := ha.1.resolve_left ha0
  exact ⟨Or.inr (by omega), by simp only [Set.mem_singleton_iff]; omega⟩
end BasicHelpers
section IteratedIdealExtensions
/-- The `k`-th iterated ideal-extension family `J^k(ℕ)`. -/
def iterIdealExtensions : ℕ → Set (AddSubmonoid ℕ)
  | 0 => {⊤}
  | k + 1 => idealExtensionsFamily (iterIdealExtensions k)
/-- Definitional characterization of `AddSubmonoid.iterIdealExtensions`. -/
theorem iterIdealExtensions_def : iterIdealExtensions 0 = {⊤} ∧
    ∀ k, iterIdealExtensions (k + 1) = idealExtensionsFamily (iterIdealExtensions k) :=
  ⟨rfl, fun _ ↦ rfl⟩
/-- Base case `J^0(ℕ) = {⊤}` of iterated ideal extensions. -/
@[simp] theorem iterIdealExtensions_zero : iterIdealExtensions 0 = {⊤} := rfl
/-- Inductive step `J^{k+1}(ℕ) = J(J^k(ℕ))` of iterated ideal extensions. -/
theorem iterIdealExtensions_succ (k : ℕ) :
    iterIdealExtensions (k + 1) = idealExtensionsFamily (iterIdealExtensions k) := rfl
/-- Membership characterization of `iterIdealExtensions (k + 1)`. -/
@[simp, grind =] theorem mem_iterIdealExtensions_succ_iff {k : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ iterIdealExtensions (k + 1) ↔ ∃ Δ ∈ iterIdealExtensions k, IsISemigroup S Δ := by
  rw [iterIdealExtensions_succ, mem_idealExtensionsFamily_iff]
/-- Every member of `iterIdealExtensions k` is a numerical semigroup. -/
theorem isNumericalSemigroup_of_mem_iterIdealExtensions {k : ℕ} {S : AddSubmonoid ℕ}
    (h : S ∈ iterIdealExtensions k) : S.IsNumericalSemigroup := by
  cases k with
  | zero =>
    rw [iterIdealExtensions_zero, Set.mem_singleton_iff] at h; exact h ▸ isNumericalSemigroup_top
  | succ k => obtain ⟨_, _, hIS⟩ := mem_iterIdealExtensions_succ_iff.mp h; exact hIS.1
private lemma mem_iterIdealExtensions_mono {k m : ℕ} (hkm : k ≤ m) {S : AddSubmonoid ℕ}
    (h : S ∈ iterIdealExtensions k) : S ∈ iterIdealExtensions m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← add_assoc, mem_iterIdealExtensions_succ_iff]; have hmem := ih (Nat.le_add_right k d)
    exact ⟨S, hmem, isISemigroup_self (isNumericalSemigroup_of_mem_iterIdealExtensions hmem)⟩

/-- A list `L` is an `i`-chain from `S` to `T` if `L` is nonempty with `head? = some S`,
`getLast? = some T`, numerical semigroup entries, and `IsISemigroup A B` along adjacent pairs. -/
def IsIChain (L : List (AddSubmonoid ℕ)) (S T : AddSubmonoid ℕ) : Prop :=
  L ≠ [] ∧ L.head? = some S ∧ L.getLast? = some T ∧
    (∀ X ∈ L, X.IsNumericalSemigroup) ∧ L.IsChain (fun A B ↦ IsISemigroup A B)
/-- Definitional unfolding of `AddSubmonoid.IsIChain`. -/
theorem isIChain_def (L : List (AddSubmonoid ℕ)) (S T : AddSubmonoid ℕ) :
    IsIChain L S T ↔ L ≠ [] ∧ L.head? = some S ∧ L.getLast? = some T ∧
      (∀ X ∈ L, X.IsNumericalSemigroup) ∧ L.IsChain (fun A B ↦ IsISemigroup A B) := Iff.rfl
/-- Equivalence characterization of `AddSubmonoid.IsIChain`. -/
@[simp, grind =] theorem isIChain_iff {L : List (AddSubmonoid ℕ)} {S T : AddSubmonoid ℕ} :
    IsIChain L S T ↔ L ≠ [] ∧ L.head? = some S ∧ L.getLast? = some T ∧
      (∀ X ∈ L, X.IsNumericalSemigroup) ∧ L.IsChain (fun A B ↦ IsISemigroup A B) := Iff.rfl
/-- Every `i`-chain is monotone under inclusion `≤`. -/
theorem IsIChain.chain_le {L : List (AddSubmonoid ℕ)} {S T : AddSubmonoid ℕ}
    (h : IsIChain L S T) : L.IsChain (· ≤ ·) := h.2.2.2.2.imp fun _ _ hAB ↦ hAB.le
/-- Any numerical semigroup `S` forms a length-`0` `i`-chain `[S]` connecting `S` to `S`. -/
theorem IsIChain.singleton {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) : IsIChain [S] S S :=
  ⟨List.cons_ne_nil _ _, rfl, rfl, fun _ hX ↦ (List.mem_singleton.mp hX) ▸ hS,
    List.isChain_singleton S⟩
/-- Prepending `S` to an `i`-chain from `S'` to `T` yields an `i`-chain from `S` to `T`. -/
theorem IsIChain.cons {L : List (AddSubmonoid ℕ)} {S S' T : AddSubmonoid ℕ}
    (hL : IsIChain L S' T) (hSS' : IsISemigroup S S') : IsIChain (S :: L) S T := by
  rcases hL with ⟨hne, hhead, hlast, hnum, hchain⟩
  have hlast' : (S :: L).getLast? = some T := by
    cases L with | nil => exact absurd rfl hne | cons _ _ => exact hlast
  refine ⟨List.cons_ne_nil _ _, rfl, hlast', fun X hX ↦ ?_, hchain.cons fun y hy ↦ ?_⟩
  · rcases List.mem_cons.mp hX with rfl | hX' <;> [exact hSS'.1; exact hnum X hX']
  · exact (Option.some.inj (hhead ▸ hy)) ▸ hSS'
/-- Taking the tail of an `i`-chain of length at least `1` yields an `i`-chain. -/
theorem IsIChain.tail {A B : AddSubmonoid ℕ} {L : List (AddSubmonoid ℕ)} {S T : AddSubmonoid ℕ}
    (h : IsIChain (A :: B :: L) S T) : IsIChain (B :: L) B T :=
  ⟨List.cons_ne_nil _ _, rfl, h.2.2.1, fun X hX ↦ h.2.2.2.1 X (List.mem_cons_of_mem A hX),
    h.2.2.2.2.tail⟩
/-- `S ∈ iterIdealExtensions k` iff there exists an `i`-chain of length `k` from `S` to `⊤`. -/
theorem proposition12_mem_iterIdealExtensions_iff {S : AddSubmonoid ℕ} {k : ℕ} :
    S ∈ iterIdealExtensions k ↔ ∃ L : List (AddSubmonoid ℕ), IsIChain L S ⊤ ∧ L.length - 1 = k := by
  induction k generalizing S with
  | zero => refine ⟨fun h ↦ ?_, fun ⟨L, hL, hlen⟩ ↦ ?_⟩
            · rw [iterIdealExtensions_zero, Set.mem_singleton_iff] at h
              subst h; exact ⟨[⊤], IsIChain.singleton isNumericalSemigroup_top, rfl⟩
            · rcases L with _ | ⟨A, _ | ⟨B, L''⟩⟩; · exact absurd rfl hL.1
              · have hA : A = S := Option.some.inj hL.2.1
                have hT : A = ⊤ := Option.some.inj hL.2.2.1
                rw [iterIdealExtensions_zero, Set.mem_singleton_iff, ← hA, hT]
              · simp only [List.length_cons] at hlen; omega
  | succ k ih => refine ⟨fun h ↦ ?_, fun ⟨L, hL, hlen⟩ ↦ ?_⟩
                 · obtain ⟨Δ, hΔ, hSΔ⟩ := mem_iterIdealExtensions_succ_iff.mp h
                   obtain ⟨L, hL, hlen⟩ := ih.mp hΔ; have := List.length_pos_of_ne_nil hL.1
                   exact ⟨S :: L, hL.cons hSΔ, by simp only [List.length_cons]; omega⟩
                 · rcases L with _ | ⟨A, _ | ⟨B, L''⟩⟩; · exact absurd rfl hL.1
                   · simp only [List.length_cons, List.length_nil] at hlen; omega
                   · have hAS : A = S := Option.some.inj hL.2.1
                     have hlen' : (B :: L'').length - 1 = k := by
                       simp only [List.length_cons] at hlen ⊢; omega
                     exact mem_iterIdealExtensions_succ_iff.mpr
                       ⟨B, ih.mpr ⟨B :: L'', hL.tail, hlen'⟩, hAS ▸ hL.2.2.2.2.rel⟩
end IteratedIdealExtensions
section IPertinentMapsAndSequences
/-- `θ : AddSubmonoid ℕ → Set ℤ` is an `i`-pertinent map if `θ S` is nonempty and
`i(S)`-pertinent for every proper numerical semigroup `S ≠ ⊤`. -/
def IsIPertinentMap (θ : AddSubmonoid ℕ → Set ℤ) : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → S ≠ ⊤ → (θ S).Nonempty ∧ IsIPertinentSet S (θ S)
/-- Definitional unfolding of `AddSubmonoid.IsIPertinentMap`. -/
theorem isIPertinentMap_def (θ : AddSubmonoid ℕ → Set ℤ) : IsIPertinentMap θ ↔ ∀ S : AddSubmonoid ℕ,
    S.IsNumericalSemigroup → S ≠ ⊤ → (θ S).Nonempty ∧ IsIPertinentSet S (θ S) := Iff.rfl
/-- Equivalence characterization of `AddSubmonoid.IsIPertinentMap`. -/
@[simp, grind =] theorem isIPertinentMap_iff {θ : AddSubmonoid ℕ → Set ℤ} :
    IsIPertinentMap θ ↔ ∀ S : AddSubmonoid ℕ,
      S.IsNumericalSemigroup → S ≠ ⊤ → (θ S).Nonempty ∧ IsIPertinentSet S (θ S) := Iff.rfl
private lemma isIPertinentSet_singleton_of_lt {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℤ} (hx : x ∈ S.pseudoFrobeniusSet) (hlt : S.numericalFrobenius < 2 * x) :
    IsIPertinentSet S {x} := by
  refine isIPertinentSet_iff.mpr ⟨Set.singleton_subset_iff.mpr hx, ?_⟩
  rintro a rfl b rfl hab; have := le_numericalFrobenius_of_mem_pseudoFrobeniusSet hS hab; omega
/-- The map `S ↦ S.pseudoFrobeniusSet` is an `i`-pertinent map. -/
theorem proposition13_one : IsIPertinentMap (fun S ↦ S.pseudoFrobeniusSet) := fun S hS _ ↦
  ⟨⟨S.numericalFrobenius, (numericalFrobenius_mem_pseudoFrobeniusSet hS)⟩,
    ⟨Set.Subset.rfl, fun _ _ _ _ h ↦ h⟩⟩
/-- The map `S ↦ {S.numericalFrobenius}` is an `i`-pertinent map. -/
theorem proposition13_two : IsIPertinentMap (fun S ↦ {S.numericalFrobenius}) := fun S hS hSne ↦ by
  have := one_le_numericalFrobenius hS hSne; exact ⟨⟨S.numericalFrobenius, rfl⟩,
    isIPertinentSet_singleton_of_lt hS (numericalFrobenius_mem_pseudoFrobeniusSet hS) (by omega)⟩
/-- Rational equivalence `F(S) / 2 ≤ x ↔ F(S) ≤ 2 * x` for Proposition 13(3). -/
theorem rat_div_two_le_iff {S : AddSubmonoid ℕ} {x : ℤ} :
    (S.numericalFrobenius : ℚ) / 2 ≤ (x : ℚ) ↔ S.numericalFrobenius ≤ 2 * x := by
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]; norm_cast; omega
/-- The map `S ↦ {x ∈ S.pseudoFrobeniusSet | S.numericalFrobenius ≤ 2 * x}` is `i`-pertinent. -/
theorem proposition13_three :
    IsIPertinentMap (fun S ↦ {x ∈ S.pseudoFrobeniusSet | S.numericalFrobenius ≤ 2 * x}) := by
  intro S hS hSne; have := one_le_numericalFrobenius hS hSne
  refine ⟨⟨S.numericalFrobenius, (numericalFrobenius_mem_pseudoFrobeniusSet hS), by omega⟩,
    ⟨fun _ hx ↦ hx.1, fun a ha b hb hab ↦ ⟨hab, ?_⟩⟩⟩; have := ha.2; have := hb.2; omega
/-- The map `S ↦ {x ∈ S.pseudoFrobeniusSet | S.numericalFrobenius - m(S) < x}` is `i`-pertinent. -/
theorem proposition13_four : IsIPertinentMap (fun S ↦
    {x ∈ S.pseudoFrobeniusSet | S.numericalFrobenius - (S.numericalMultiplicity : ℤ) < x}) := by
  intro S hS hSne; have := numericalMultiplicity_pos hS
  refine ⟨⟨S.numericalFrobenius, (numericalFrobenius_mem_pseudoFrobeniusSet hS), by omega⟩,
    ⟨fun _ hx ↦ hx.1, fun a ha b hb hab ↦ ⟨hab, ?_⟩⟩⟩
  have := pos_of_mem_pseudoFrobeniusSet hS hSne hb.1; have := ha.2; omega
/-- The map `S ↦ {x ∈ S.pseudoFrobeniusSet | S.numericalFrobenius - g(S) < x}` is `i`-pertinent. -/
theorem proposition13_five : IsIPertinentMap (fun S ↦
    {x ∈ S.pseudoFrobeniusSet | S.numericalFrobenius - (S.numericalGenus : ℤ) < x}) := by
  intro S hS hSne; have : 1 ≤ S.numericalGenus := by
    have := (numericalGenus_eq_zero_iff hS).not.mpr hSne; omega
  refine ⟨⟨S.numericalFrobenius, (numericalFrobenius_mem_pseudoFrobeniusSet hS), by omega⟩,
    ⟨fun _ hx ↦ hx.1, fun a ha b hb hab ↦ ⟨hab, ?_⟩⟩⟩
  have := pos_of_mem_pseudoFrobeniusSet hS hSne hb.1; have := ha.2; omega
/-- Leastness of `min {x ∈ PF(S) | F(S) < 2 * x}` for any proper numerical semigroup `S ≠ ⊤`. -/
theorem isLeast_min_pseudoFrobenius_half {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) : IsLeast {x ∈ S.pseudoFrobeniusSet | S.numericalFrobenius < 2 * x}
      ((sInf {n : ℕ | (n : ℤ) ∈ S.pseudoFrobeniusSet ∧
        S.numericalFrobenius < 2 * (n : ℤ)} : ℕ) : ℤ) := by
  have := one_le_numericalFrobenius hS hSne
  have htoF : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (by omega)
  have hF_mem : S.numericalFrobenius.toNat ∈ {n : ℕ | (n : ℤ) ∈ S.pseudoFrobeniusSet ∧
      S.numericalFrobenius < 2 * (n : ℤ)} :=
    ⟨htoF.symm ▸ (numericalFrobenius_mem_pseudoFrobeniusSet hS), by omega⟩
  refine ⟨Nat.sInf_mem ⟨_, hF_mem⟩, fun x hx ↦ ?_⟩
  have hto : (x.toNat : ℤ) = x :=
    Int.toNat_of_nonneg (pos_of_mem_pseudoFrobeniusSet hS hSne hx.1).le
  have := Nat.sInf_le (s := {n : ℕ | (n : ℤ) ∈ S.pseudoFrobeniusSet ∧
    S.numericalFrobenius < 2 * (n : ℤ)}) ⟨hto.symm ▸ hx.1, hto.symm ▸ hx.2⟩; omega
/-- The map `S ↦ {min {x ∈ S.pseudoFrobeniusSet | S.numericalFrobenius < 2 * x}}` is
`i`-pertinent. -/
theorem proposition13_six :
    IsIPertinentMap (fun S ↦ {((sInf {n : ℕ | (n : ℤ) ∈ S.pseudoFrobeniusSet ∧
      S.numericalFrobenius < 2 * (n : ℤ)} : ℕ) : ℤ)}) := fun _ hS hSne ↦
  let h := isLeast_min_pseudoFrobenius_half hS hSne
  ⟨⟨_, rfl⟩, isIPertinentSet_singleton_of_lt hS h.1.1 h.1.2⟩

/-- The `θ`-chain sequence starting at `S`. -/
noncomputable def iChainSeq (θ : AddSubmonoid ℕ → Set ℤ) (S : AddSubmonoid ℕ) : ℕ → AddSubmonoid ℕ
  | 0 => S
  | n + 1 => @ite _ (iChainSeq θ S n = ⊤) (Classical.propDecidable _) ⊤
      (unionIntSubset (iChainSeq θ S n) (θ (iChainSeq θ S n)))
/-- Base case `iChainSeq θ S 0 = S`. -/
@[simp] theorem iChainSeq_zero (θ : AddSubmonoid ℕ → Set ℤ) (S : AddSubmonoid ℕ) :
    iChainSeq θ S 0 = S := rfl
/-- Step formula for `iChainSeq θ S (n + 1)`. -/
theorem iChainSeq_succ (θ : AddSubmonoid ℕ → Set ℤ) (S : AddSubmonoid ℕ) (n : ℕ) :
    iChainSeq θ S (n + 1) = @ite _ (iChainSeq θ S n = ⊤) (Classical.propDecidable _) ⊤
      (unionIntSubset (iChainSeq θ S n) (θ (iChainSeq θ S n))) := rfl
/-- Step formula when `iChainSeq θ S n = ⊤`. -/
theorem iChainSeq_succ_of_eq_top {θ : AddSubmonoid ℕ → Set ℤ} {S : AddSubmonoid ℕ} {n : ℕ}
    (h : iChainSeq θ S n = ⊤) : iChainSeq θ S (n + 1) = ⊤ := by
  rw [iChainSeq_succ]
  exact (@ite_eq_left_iff _ (iChainSeq θ S n = ⊤) (Classical.propDecidable _) _ _).mpr (absurd h)
/-- Step formula when `iChainSeq θ S n ≠ ⊤`. -/
theorem iChainSeq_succ_of_ne_top {θ : AddSubmonoid ℕ → Set ℤ} {S : AddSubmonoid ℕ} {n : ℕ}
    (h : iChainSeq θ S n ≠ ⊤) :
    iChainSeq θ S (n + 1) = unionIntSubset (iChainSeq θ S n) (θ (iChainSeq θ S n)) := by
  rw [iChainSeq_succ]; exact (@ite_eq_right_iff _ (iChainSeq θ S n = ⊤)
    (Classical.propDecidable _) _ _).mpr fun heq ↦ absurd heq h
private lemma iChainSeq_one_of_ne_top {θ : AddSubmonoid ℕ → Set ℤ} {S : AddSubmonoid ℕ}
    (h : S ≠ ⊤) : iChainSeq θ S 1 = unionIntSubset S (θ S) := iChainSeq_succ_of_ne_top (n := 0) h
private lemma iChainSeq_add_one (θ : AddSubmonoid ℕ → Set ℤ) (S : AddSubmonoid ℕ) (k : ℕ) :
    iChainSeq θ S (k + 1) = iChainSeq θ (iChainSeq θ S 1) k := by
  induction k with | zero => rfl | succ k ih => rw [iChainSeq_succ, ih, ← iChainSeq_succ]
/-- Base case `iChainSeq θ ⊤ k = ⊤`. -/
@[simp] theorem iChainSeq_top (θ : AddSubmonoid ℕ → Set ℤ) (k : ℕ) : iChainSeq θ ⊤ k = ⊤ := by
  induction k with | zero => rfl | succ k ih => exact iChainSeq_succ_of_eq_top ih
/-- Stabilization index `μ(θ, S) = min {n : ℕ | iChainSeq θ S n = ⊤}`. -/
noncomputable def muChain (θ : AddSubmonoid ℕ → Set ℤ) (S : AddSubmonoid ℕ) : ℕ :=
  sInf {n : ℕ | iChainSeq θ S n = ⊤}
/-- Definitional unfolding of `AddSubmonoid.muChain`. -/
theorem muChain_def (θ : AddSubmonoid ℕ → Set ℤ) (S : AddSubmonoid ℕ) :
    muChain θ S = sInf {n : ℕ | iChainSeq θ S n = ⊤} := rfl
/-- The full semigroup `⊤` stabilizes immediately: `muChain θ ⊤ = 0`. -/
@[simp] theorem muChain_top (θ : AddSubmonoid ℕ → Set ℤ) : muChain θ ⊤ = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (iChainSeq_top θ 0))
/-- Every term of `iChainSeq θ S` is a numerical semigroup whenever `S` is. -/
theorem isNumericalSemigroup_iChainSeq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (θ : AddSubmonoid ℕ → Set ℤ) (n : ℕ) : (iChainSeq θ S n).IsNumericalSemigroup := by
  induction n with
  | zero => exact hS
  | succ n ih => by_cases htop : iChainSeq θ S n = ⊤
                 · rw [iChainSeq_succ_of_eq_top htop]; exact isNumericalSemigroup_top
                 · rw [iChainSeq_succ_of_ne_top htop]
                   exact isNumericalSemigroup_unionIntSubset ih _
private lemma iChainSeq_step_props {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {θ : AddSubmonoid ℕ → Set ℤ} (hθ : IsIPertinentMap θ) {n : ℕ} (hne : iChainSeq θ S n ≠ ⊤) :
    iChainSeq θ S n < iChainSeq θ S (n + 1) ∧
      IsISemigroup (iChainSeq θ S n) (iChainSeq θ S (n + 1)) ∧
      (iChainSeq θ S (n + 1)).numericalGenus < (iChainSeq θ S n).numericalGenus := by
  have hSn := isNumericalSemigroup_iChainSeq hS θ n; obtain ⟨⟨x, hx⟩, hIP⟩ := hθ _ hSn hne
  have hto : (x.toNat : ℤ) = x :=
    Int.toNat_of_nonneg (pos_of_mem_pseudoFrobeniusSet hSn hne (hIP.1 hx)).le
  have hnot : x.toNat ∉ iChainSeq θ S n :=
    fun hm ↦ (mem_pseudoFrobeniusSet_iff.mp (hIP.1 hx)).1 x.toNat hm hto
  have hmem : x.toNat ∈ iChainSeq θ S (n + 1) := by
    rw [iChainSeq_succ_of_ne_top hne]; exact mem_unionIntSubset_of_mem (hto ▸ hx)
  have hle : iChainSeq θ S n ≤ iChainSeq θ S (n + 1) := by
    rw [iChainSeq_succ_of_ne_top hne]; exact le_unionIntSubset _ _
  refine ⟨lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ hmem), ?_, ?_⟩
  · rw [iChainSeq_succ_of_ne_top hne]; exact isIdealExtension_unionIntSubset hSn hne hIP
  · rw [numericalGenus_def, numericalGenus_def]
    refine Set.ncard_lt_ncard ?_ hSn.finite_numericalGaps
    rw [Set.ssubset_iff_of_subset fun k hk ↦ (mem_numericalGaps _).mpr fun hm ↦
      (mem_numericalGaps _).mp hk (hle hm)]
    exact ⟨x.toNat, (mem_numericalGaps _).mpr hnot, fun hm ↦ (mem_numericalGaps _).mp hm hmem⟩
/-- `iChainSeq θ S` stabilizes at `⊤` in `muChain θ S` steps, is strictly increasing up to
`muChain θ S`, and yields an `i`-chain of length `muChain θ S` from `S` to `⊤`. -/
theorem theorem14_exists_strictMono_iChainSeq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {θ : AddSubmonoid ℕ → Set ℤ} (hθ : IsIPertinentMap θ) :
    {n : ℕ | iChainSeq θ S n = ⊤}.Nonempty ∧ iChainSeq θ S (muChain θ S) = ⊤ ∧
      (∀ i < muChain θ S, iChainSeq θ S i < iChainSeq θ S (i + 1)) ∧
      IsIChain (List.ofFn fun i : Fin (muChain θ S + 1) ↦ iChainSeq θ S i) S ⊤ ∧
      (List.ofFn fun i : Fin (muChain θ S + 1) ↦ iChainSeq θ S i).length - 1 = muChain θ S := by
  have hbound : ∀ n, iChainSeq θ S n = ⊤ ∨
      (iChainSeq θ S n).numericalGenus + n ≤ S.numericalGenus := by
    intro n; induction n with
    | zero => exact Or.inr le_rfl
    | succ n ih =>
      rcases ih with htop | hle; · exact Or.inl (iChainSeq_succ_of_eq_top htop)
      · by_cases htop : iChainSeq θ S n = ⊤
        · exact Or.inl (iChainSeq_succ_of_eq_top htop)
        · have := (iChainSeq_step_props hS hθ htop).2.2; exact Or.inr (by omega)
  have hne : {n : ℕ | iChainSeq θ S n = ⊤}.Nonempty := ⟨S.numericalGenus + 1, by
    rcases hbound (S.numericalGenus + 1) with htop | hle <;> [exact htop; omega]⟩
  have htop_mu : iChainSeq θ S (muChain θ S) = ⊤ := Nat.sInf_mem hne
  have hnot_top : ∀ i < muChain θ S, iChainSeq θ S i ≠ ⊤ := fun i hi heq ↦
    Nat.lt_irrefl _ ((Nat.sInf_le heq).trans_lt hi)
  have hchain : (List.ofFn fun i : Fin (muChain θ S + 1) ↦ iChainSeq θ S i).IsChain
      (fun A B ↦ IsISemigroup A B) := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
    exact (iChainSeq_step_props hS hθ (hnot_top i (by omega))).2.1
  have hne_nil : (List.ofFn fun i : Fin (muChain θ S + 1) ↦ iChainSeq θ S i) ≠ [] :=
    mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _)
  have hlast : (List.ofFn fun i : Fin (muChain θ S + 1) ↦ iChainSeq θ S i).getLast? = some ⊤ := by
    rw [List.getLast?_eq_some_getLast hne_nil, List.getLast_ofFn]; exact congrArg some htop_mu
  refine ⟨hne, htop_mu, fun i hi ↦ (iChainSeq_step_props hS hθ (hnot_top i hi)).1,
    ⟨hne_nil, by rw [List.ofFn_succ]; rfl, hlast, fun X hX ↦ ?_, hchain⟩, by simp⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX; exact isNumericalSemigroup_iChainSeq hS θ i
private lemma muChain_eq_succ_of_ne_top {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) {θ : AddSubmonoid ℕ → Set ℤ} (hθ : IsIPertinentMap θ) :
    muChain θ S = muChain θ (iChainSeq θ S 1) + 1 := by
  have hT := isNumericalSemigroup_iChainSeq hS θ 1
  have htop_S : iChainSeq θ S (muChain θ (iChainSeq θ S 1) + 1) = ⊤ := by
    rw [iChainSeq_add_one (k := muChain θ (iChainSeq θ S 1))]
    exact (theorem14_exists_strictMono_iChainSeq hT hθ).2.1
  have hle : muChain θ S ≤ muChain θ (iChainSeq θ S 1) + 1 := Nat.sInf_le htop_S
  have htop_muS := (theorem14_exists_strictMono_iChainSeq hS hθ).2.1
  have hpos : 0 < muChain θ S := by
    by_contra! h0; have hmu0 : muChain θ S = 0 := by omega
    rw [hmu0, iChainSeq_zero] at htop_muS; exact hSne htop_muS
  have htop_pred : iChainSeq θ (iChainSeq θ S 1) (muChain θ S - 1) = ⊤ := by
    rw [← iChainSeq_add_one (k := muChain θ S - 1), Nat.sub_add_cancel hpos]; exact htop_muS
  have hle' : muChain θ (iChainSeq θ S 1) ≤ muChain θ S - 1 := Nat.sInf_le htop_pred; omega
/-- Every numerical semigroup belongs to `iterIdealExtensions k` for some `k : ℕ`. -/
theorem corollary15_exists_mem_iterIdealExtensions {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : ∃ k : ℕ, S ∈ iterIdealExtensions k := by
  obtain ⟨_, _, _, hIC, hlen⟩ := theorem14_exists_strictMono_iChainSeq hS proposition13_one
  exact ⟨_, proposition12_mem_iterIdealExtensions_iff.mpr ⟨_, hIC, hlen⟩⟩
end IPertinentMapsAndSequences
section ComplexityAndSmallCases
/-- The complexity `C(S) = min {k : ℕ | S ∈ J^k(ℕ)}` of a submonoid `S : AddSubmonoid ℕ`. -/
noncomputable def numericalComplexity (S : AddSubmonoid ℕ) : ℕ :=
  sInf {k : ℕ | S ∈ iterIdealExtensions k}
/-- Definitional unfolding of `(numericalComplexity AddSubmonoid)`. -/
theorem numericalComplexity_def (S : AddSubmonoid ℕ) :
    numericalComplexity S = sInf {k : ℕ | S ∈ iterIdealExtensions k} := rfl
/-- The full semigroup `⊤ : AddSubmonoid ℕ` has complexity `0`. -/
@[simp] theorem numericalComplexity_top : numericalComplexity (⊤ : AddSubmonoid ℕ) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (by simp))
/-- Any numerical semigroup `S` belongs to `iterIdealExtensions (numericalComplexity S)`. -/
theorem mem_iterIdealExtensions_numericalComplexity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S ∈ iterIdealExtensions (numericalComplexity S) := by
  obtain ⟨k, hk⟩ := corollary15_exists_mem_iterIdealExtensions hS
  exact Nat.sInf_mem (s := {k : ℕ | S ∈ iterIdealExtensions k}) ⟨k, hk⟩
/-- If `S ∈ iterIdealExtensions k`, then `numericalComplexity S ≤ k`. -/
theorem numericalComplexity_le_of_mem_iterIdealExtensions {S : AddSubmonoid ℕ} {k : ℕ}
    (hk : S ∈ iterIdealExtensions k) : numericalComplexity S ≤ k := Nat.sInf_le hk
private lemma numericalComplexity_le_iff_mem_iterIdealExtensions {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {k : ℕ} :
    numericalComplexity S ≤ k ↔ S ∈ iterIdealExtensions k :=
  ⟨fun h ↦ mem_iterIdealExtensions_mono h (mem_iterIdealExtensions_numericalComplexity hS),
    numericalComplexity_le_of_mem_iterIdealExtensions⟩
/-- Among numerical semigroups, `numericalComplexity S = 0` holds if and only if `S = ⊤`. -/
theorem numericalComplexity_eq_zero_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    numericalComplexity S = 0 ↔ S = ⊤ := by
  refine ⟨fun h0 ↦ ?_, fun htop ↦ htop ▸ numericalComplexity_top⟩
  have hmem := mem_iterIdealExtensions_numericalComplexity hS
  rw [h0, iterIdealExtensions_zero, Set.mem_singleton_iff] at hmem; exact hmem
/-- `numericalComplexity S` equals the minimum length of an `i`-chain connecting `S` with `⊤`. -/
theorem proposition16_numericalComplexity_eq_sInf_iChain {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    numericalComplexity S =
        sInf {k : ℕ | ∃ L : List (AddSubmonoid ℕ), IsIChain L S ⊤ ∧ L.length - 1 = k} ∧
      (∃ L : List (AddSubmonoid ℕ), IsIChain L S ⊤ ∧ L.length - 1 = numericalComplexity S) ∧
      ∀ L : List (AddSubmonoid ℕ), IsIChain L S ⊤ → numericalComplexity S ≤ L.length - 1 := by
  have hset : {k : ℕ | S ∈ iterIdealExtensions k} =
      {k : ℕ | ∃ L : List (AddSubmonoid ℕ), IsIChain L S ⊤ ∧ L.length - 1 = k} := by
    ext k; exact proposition12_mem_iterIdealExtensions_iff
  refine ⟨by rw [numericalComplexity_def, hset],
    proposition12_mem_iterIdealExtensions_iff.mp (mem_iterIdealExtensions_numericalComplexity hS),
    fun L hL ↦ numericalComplexity_le_of_mem_iterIdealExtensions
      (proposition12_mem_iterIdealExtensions_iff.mpr ⟨L, hL, rfl⟩)⟩
/-- For any numerical semigroup `S` and `i`-pertinent map `θ`,
`numericalComplexity S ≤ muChain θ S`. -/
theorem corollary17_numericalComplexity_le_muChain {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {θ : AddSubmonoid ℕ → Set ℤ} (hθ : IsIPertinentMap θ) :
    numericalComplexity S ≤ muChain θ S := by
  obtain ⟨_, _, _, hIC, hlen⟩ := theorem14_exists_strictMono_iChainSeq hS hθ
  exact hlen ▸ (proposition16_numericalComplexity_eq_sInf_iChain hS).2.2 _ hIC

/-- A numerical semigroup `S` is ordinary if `(S : Set ℕ) = {0, m(S), →}`. -/
def IsOrdinaryNumerical (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ (S : Set ℕ) = {n : ℕ | n = 0 ∨ S.numericalMultiplicity ≤ n}
/-- Definitional unfolding of `AddSubmonoid.IsOrdinaryNumerical`. -/
theorem isOrdinaryNumerical_def (S : AddSubmonoid ℕ) : IsOrdinaryNumerical S ↔
    S.IsNumericalSemigroup ∧ (S : Set ℕ) = {n : ℕ | n = 0 ∨ S.numericalMultiplicity ≤ n} := Iff.rfl
/-- Equivalence characterization of `AddSubmonoid.IsOrdinaryNumerical`. -/
@[grind =] theorem isOrdinaryNumerical_iff {S : AddSubmonoid ℕ} : IsOrdinaryNumerical S ↔
    S.IsNumericalSemigroup ∧ (S : Set ℕ) = {n : ℕ | n = 0 ∨ S.numericalMultiplicity ≤ n} := Iff.rfl
/-- The full semigroup `⊤ : AddSubmonoid ℕ` is ordinary. -/
@[simp] theorem isOrdinaryNumerical_top : IsOrdinaryNumerical (⊤ : AddSubmonoid ℕ) := by
  refine ⟨isNumericalSemigroup_top, ?_⟩; ext n
  simp only [SetLike.mem_coe, mem_top, Set.mem_ofPred_eq, numericalMultiplicity_top, true_iff]
  omega
private lemma isOrdinaryNumerical_iff_frobenius_lt_multiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) :
    IsOrdinaryNumerical S ↔ S.numericalFrobenius < (S.numericalMultiplicity : ℤ) := by
  rw [isOrdinaryNumerical_iff]; constructor
  · rintro ⟨_, hset⟩; by_contra! hle; have := one_le_numericalFrobenius hS hSne
    have hmem : S.numericalFrobenius.toNat ∈ {n : ℕ | n = 0 ∨ S.numericalMultiplicity ≤ n} :=
      Or.inr (by omega); rw [← hset] at hmem; exact numericalFrobenius_toNat_notMem hS hSne hmem
  · intro hlt; refine ⟨hS, ?_⟩; ext n; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hn ↦ ?_, ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn0 <;>
        [exact Or.inl rfl; exact Or.inr (numericalMultiplicity_le hn (Nat.pos_of_ne_zero hn0))]
    · rintro (rfl | hle) <;> [exact S.zero_mem; exact mem_of_numericalFrobenius_lt hS (by omega)]
/-- A numerical semigroup `S` has complexity `1` if and only if `S` is ordinary and `S ≠ ⊤`. -/
theorem proposition18_numericalComplexity_eq_one_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : numericalComplexity S = 1 ↔ IsOrdinaryNumerical S ∧ S ≠ ⊤ := by
  constructor
  · intro h1; have hSne : S ≠ ⊤ := fun htop ↦ by simp [htop] at h1
    obtain ⟨Δ, hΔ, hIS⟩ := mem_iterIdealExtensions_succ_iff.mp
      (h1 ▸ mem_iterIdealExtensions_numericalComplexity hS)
    rw [iterIdealExtensions_zero, Set.mem_singleton_iff] at hΔ; subst hΔ
    refine ⟨⟨hS, ?_⟩, hSne⟩; ext n; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hn ↦ ?_, ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn0 <;>
        [exact Or.inl rfl; exact Or.inr (numericalMultiplicity_le hn (Nat.pos_of_ne_zero hn0))]
    · rintro (rfl | hle); · exact S.zero_mem
      have hmem := (hIS.2.2.2.2 S.numericalMultiplicity ⟨numericalMultiplicity_mem hS,
        (numericalMultiplicity_pos hS).ne'⟩ (n - S.numericalMultiplicity) trivial).1
      rwa [Nat.add_sub_cancel' hle] at hmem
  · rintro ⟨hord, hSne⟩; have := (numericalComplexity_eq_zero_iff hS).not.mpr hSne
    obtain ⟨p, hpS, hp_pos⟩ := hS.exists_pos; have hIS : IsISemigroup S ⊤ := by
      rw [isISemigroup_iff, isSemigroupIdeal_iff]; refine ⟨hS, isNumericalSemigroup_top,
        ⟨p, hpS, hp_pos.ne'⟩, fun _ _ ↦ trivial, fun a ha b _ ↦ ?_⟩
      have ha0 : a ≠ 0 := fun h0 ↦ ha.2 (by simp [h0])
      have ha' : a ∈ (S : Set ℕ) := ha.1; rw [hord.2] at ha'; have hm_le := ha'.resolve_left ha0
      exact ⟨by rw [hord.2]; exact Or.inr (by omega), by simp only [Set.mem_singleton_iff]; omega⟩
    have := numericalComplexity_le_of_mem_iterIdealExtensions
      ((mem_iterIdealExtensions_succ_iff (k := 0)).mpr ⟨⊤, rfl, hIS⟩); omega
/-- A numerical semigroup `S` is elementary if `F(S) < 2 * m(S)`. -/
def IsElementaryNumerical (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ S.numericalFrobenius < 2 * (S.numericalMultiplicity : ℤ)
/-- Definitional unfolding of `AddSubmonoid.IsElementaryNumerical`. -/
theorem isElementaryNumerical_def (S : AddSubmonoid ℕ) : IsElementaryNumerical S ↔
    S.IsNumericalSemigroup ∧ S.numericalFrobenius < 2 * (S.numericalMultiplicity : ℤ) := Iff.rfl
/-- Equivalence characterization of `AddSubmonoid.IsElementaryNumerical`. -/
@[grind =] theorem isElementaryNumerical_iff {S : AddSubmonoid ℕ} : IsElementaryNumerical S ↔
    S.IsNumericalSemigroup ∧ S.numericalFrobenius < 2 * (S.numericalMultiplicity : ℤ) := Iff.rfl
/-- The elementary numerical semigroup `{0, m} ∪ A ∪ {2m, →}` associated to any `A ⊆ (m, 2m)`. -/
def elementarySubmonoid (m : ℕ) (A : Set ℕ) (hA : A ⊆ Set.Ioo m (2 * m)) : AddSubmonoid ℕ where
  carrier := ({0, m} : Set ℕ) ∪ A ∪ Set.Ici (2 * m); zero_mem' := Or.inl (Or.inl (by simp))
  add_mem' := by
    intro a b ha hb; rcases eq_or_ne a 0 with rfl | ha0; · simpa using hb
    rcases eq_or_ne b 0 with rfl | hb0; · simpa using ha
    have hge : ∀ x ∈ ({0, m} : Set ℕ) ∪ A ∪ Set.Ici (2 * m), x ≠ 0 → m ≤ x := by
      rintro x (((rfl | rfl) | hxA) | hxI) hx0 <;> [exact absurd rfl hx0; exact le_rfl;
        exact (hA hxA).1.le; exact le_trans (by omega) (hxI : 2 * m ≤ x)]
    have := hge a ha ha0; have := hge b hb hb0; exact Or.inr (by change 2 * m ≤ a + b; omega)
/-- Underlying-set identity for `elementarySubmonoid`. -/
theorem coe_elementarySubmonoid (m : ℕ) (A : Set ℕ) (hA : A ⊆ Set.Ioo m (2 * m)) :
    (elementarySubmonoid m A hA : Set ℕ) = ({0, m} : Set ℕ) ∪ A ∪ Set.Ici (2 * m) := rfl
/-- Any `elementarySubmonoid m A hA` is a numerical semigroup. -/
theorem isNumericalSemigroup_elementarySubmonoid (m : ℕ) (A : Set ℕ)
    (hA : A ⊆ Set.Ioo m (2 * m)) : (elementarySubmonoid m A hA).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr ⟨2 * m, fun _ hn ↦ Or.inr hn⟩
/-- A numerical semigroup `S` is elementary and not ordinary iff
`S = {0, m} ∪ A ∪ {2m, →}` for some `m ≥ 2` and `A ⊂ (m, 2m)`. -/
theorem lemma19_isElementaryNumerical_and_not_ordinary_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : IsElementaryNumerical S ∧ ¬ IsOrdinaryNumerical S ↔
      ∃ m : ℕ, 2 ≤ m ∧ ∃ A : Set ℕ,
        A ⊂ Set.Ioo m (2 * m) ∧ (S : Set ℕ) = ({0, m} : Set ℕ) ∪ A ∪ Set.Ici (2 * m) := by
  constructor
  · rintro ⟨helem, hnot_ord⟩; have hSne : S ≠ ⊤ := fun h ↦ hnot_ord (h ▸ isOrdinaryNumerical_top)
    let A : Set ℕ := (S : Set ℕ) ∩ Set.Ioo S.numericalMultiplicity (2 * S.numericalMultiplicity)
    have hset : (S : Set ℕ) =
        ({0, S.numericalMultiplicity} : Set ℕ) ∪ A ∪ Set.Ici (2 * S.numericalMultiplicity) := by
      ext n; simp only [SetLike.mem_coe, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, A]
      refine ⟨fun hn ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne n 0 with rfl | hn0; · exact Or.inl (Or.inl (Or.inl rfl))
        have hm_le := numericalMultiplicity_le hn (Nat.pos_of_ne_zero hn0)
        rcases lt_or_ge n (2 * S.numericalMultiplicity) with hlt | hge
        · rcases eq_or_lt_of_le hm_le with rfl | hgt <;>
            [exact Or.inl (Or.inl (Or.inr rfl)); exact Or.inl (Or.inr ⟨hn, hgt, hlt⟩)]
        · exact Or.inr hge
      · rcases h with (((rfl | rfl) | ⟨hn, _⟩) | hge) <;>
          [exact S.zero_mem; exact numericalMultiplicity_mem hS; exact hn;
           exact mem_of_numericalFrobenius_lt hS (by have := helem.2; omega)]
    refine ⟨S.numericalMultiplicity, two_le_numericalMultiplicity hS hSne, A,
      ⟨Set.inter_subset_right, fun hsub ↦ hnot_ord ⟨hS, ?_⟩⟩, hset⟩
    ext n; rw [hset]; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Ici, Set.mem_ofPred_eq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (((rfl | rfl) | hnA) | hge) <;> [exact Or.inl rfl; exact Or.inr le_rfl;
        exact Or.inr (Set.inter_subset_right hnA).1.le; exact Or.inr (by omega)]
    · rcases h with rfl | hle; · exact Or.inl (Or.inl (Or.inl rfl))
      rcases lt_or_ge n (2 * S.numericalMultiplicity) with hlt | hge
      · rcases eq_or_lt_of_le hle with rfl | hgt <;>
          [exact Or.inl (Or.inl (Or.inr rfl)); exact Or.inl (Or.inr (hsub ⟨hgt, hlt⟩))]
      · exact Or.inr hge
  · rintro ⟨m, hm2, A, hAssub, hset⟩; have hm_eq : S.numericalMultiplicity = m := by
      refine le_antisymm (numericalMultiplicity_le ?_ (by omega)) ?_
      · rw [← SetLike.mem_coe, hset]; exact Or.inl (Or.inl (Or.inr rfl))
      · have hmem := numericalMultiplicity_mem hS; have := numericalMultiplicity_pos hS
        rw [← SetLike.mem_coe, hset] at hmem; rcases hmem with ((h0 | hm') | hmA) | hmI <;>
          [omega; exact hm'.symm.le; exact (hAssub.1 hmA).1.le;
           exact le_trans (by omega) (hmI : 2 * m ≤ S.numericalMultiplicity)]
    have := (numericalConductor_le_iff hS).mpr fun n hn ↦ by
      rw [← SetLike.mem_coe, hset]; exact Or.inr hn
    have := S.numericalFrobenius_add_one; obtain ⟨g, hgIoo, hgnotA⟩ := Set.exists_of_ssubset hAssub
    have hgnotS : g ∉ S := by
      rw [← SetLike.mem_coe, hset]; rintro (((rfl | rfl) | hgA) | hge) <;>
        [exact absurd hgIoo.1 (by omega); exact absurd hgIoo.1 (by omega);
         exact hgnotA hgA; exact absurd hgIoo.2 (by have : 2 * m ≤ g := hge; omega)]
    refine ⟨⟨hS, by rw [hm_eq]; omega⟩, fun hord ↦ hgnotS ?_⟩
    rw [← SetLike.mem_coe, hord.2]; exact Or.inr (hm_eq ▸ hgIoo.1.le)
/-- A numerical semigroup `S` has complexity `2` iff `S` is elementary and not ordinary. -/
theorem proposition20_numericalComplexity_eq_two_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    numericalComplexity S = 2 ↔ IsElementaryNumerical S ∧ ¬ IsOrdinaryNumerical S := by
  constructor
  · intro h2; have hnot_ord : ¬ IsOrdinaryNumerical S := fun hord ↦ by
      by_cases htop : S = ⊤; · subst htop; simp at h2
      · have := (proposition18_numericalComplexity_eq_one_iff hS).mpr ⟨hord, htop⟩; omega
    obtain ⟨S₁, hS₁_mem, hIS₁⟩ :=
      mem_iterIdealExtensions_succ_iff.mp (h2 ▸ mem_iterIdealExtensions_numericalComplexity hS)
    have hS₁_ne : S₁ ≠ ⊤ := fun htop ↦ by
      have := numericalComplexity_le_of_mem_iterIdealExtensions
        ((mem_iterIdealExtensions_succ_iff (k := 0)).mpr ⟨⊤, rfl, show IsISemigroup S ⊤ from
    htop ▸ hIS₁⟩); omega
    have := numericalComplexity_le_of_mem_iterIdealExtensions hS₁_mem
    have := (numericalComplexity_eq_zero_iff hIS₁.2.1).not.mpr hS₁_ne
    have hS₁_ord := ((proposition18_numericalComplexity_eq_one_iff hIS₁.2.1).mp (by omega)).1
    have := numericalMultiplicity_le (hIS₁.le (numericalMultiplicity_mem hS))
      (numericalMultiplicity_pos hS)
    have := numericalConductor_le_add_of_isISemigroup hS hIS₁ fun n hn ↦ by
      rw [← SetLike.mem_coe, hS₁_ord.2]; exact Or.inr hn
    have := S.numericalFrobenius_add_one; exact ⟨⟨hS, by omega⟩, hnot_ord⟩
  · rintro ⟨helem, hnot_ord⟩; obtain ⟨m, hm2, A, hAssub, hset⟩ :=
      (lemma19_isElementaryNumerical_and_not_ordinary_iff hS).mp ⟨helem, hnot_ord⟩
    have hge_m : ∀ x ∈ S, x ≠ 0 → m ≤ x := fun x hx hx0 ↦ by
      rw [← SetLike.mem_coe, hset] at hx; rcases hx with ((rfl | rfl) | hxA) | hxI <;>
        [exact absurd rfl hx0; exact le_rfl; exact (hAssub.1 hxA).1.le;
         exact le_trans (by omega) (hxI : 2 * m ≤ x)]
    obtain ⟨p, hpS, hp_pos⟩ := hS.exists_pos; have hST : IsISemigroup S (ordinarySubmonoid m) := by
      rw [isISemigroup_iff, isSemigroupIdeal_iff]
      refine ⟨hS, (isNumericalSemigroup_iff_exists_bound _).mpr ⟨m, fun _ hn ↦ Or.inr hn⟩,
        ⟨p, hpS, hp_pos.ne'⟩,
        fun x hx ↦ Or.inr (hge_m x hx.1 (fun h0 ↦ hx.2 (by simp [h0]))), fun a ha b hb ↦ ?_⟩
      have ha0 : a ≠ 0 := fun h0 ↦ ha.2 (by simp [h0]); have := hge_m a ha.1 ha0
      rcases (hb : b = 0 ∨ m ≤ b) with rfl | hb_ge; · simpa using ha
      · exact ⟨by rw [hset]; exact Or.inr (by change 2 * m ≤ a + b; omega),
          by simp only [Set.mem_singleton_iff]; omega⟩
    have := numericalComplexity_le_of_mem_iterIdealExtensions (mem_iterIdealExtensions_succ_iff.mpr
      ⟨ordinarySubmonoid m, (mem_iterIdealExtensions_succ_iff (k := 0)).mpr
        ⟨⊤, rfl, isISemigroup_ordinarySubmonoid_top m⟩, hST⟩)
    have hSne : S ≠ ⊤ := fun htop ↦ hnot_ord (htop ▸ isOrdinaryNumerical_top)
    have := (numericalComplexity_eq_zero_iff hS).not.mpr hSne; have : numericalComplexity S ≠ 1 :=
      fun h1 ↦ hnot_ord ((proposition18_numericalComplexity_eq_one_iff hS).mp h1).1; omega
end ComplexityAndSmallCases
section ComplexityFormulaAndGamma
private def tailAddSubmonoid (S : AddSubmonoid ℕ) (c : ℕ) : AddSubmonoid ℕ where
  carrier := (S : Set ℕ) ∪ Set.Ici c; zero_mem' := Or.inl S.zero_mem
  add_mem' := by
    rintro a b (haS | haI) (hbS | hbI) <;> [exact Or.inl (S.add_mem haS hbS);
      exact Or.inr (by have : c ≤ b := hbI; change c ≤ a + b; omega);
      exact Or.inr (by have : c ≤ a := haI; change c ≤ a + b; omega);
      exact Or.inr (by have : c ≤ a := haI; change c ≤ a + b; omega)]
private lemma numericalComplexity_le_iff_frobenius_lt (k : ℕ) :
    ∀ {S : AddSubmonoid ℕ}, S.IsNumericalSemigroup → S ≠ ⊤ →
      (numericalComplexity S ≤ k ↔ S.numericalFrobenius < (k : ℤ) * S.numericalMultiplicity) := by
  induction k with
  | zero => intro S hS hSne; have hne0 := (numericalComplexity_eq_zero_iff hS).not.mpr hSne
            have := one_le_numericalFrobenius hS hSne
            simp only [Nat.le_zero, hne0, Nat.cast_zero, zero_mul, false_iff, not_lt]; omega
  | succ k ih =>
    intro S hS hSne; rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨fun hle1 ↦ ?_, fun hlt ↦ ?_⟩
      · have := (numericalComplexity_eq_zero_iff hS).not.mpr hSne
        have hord := ((proposition18_numericalComplexity_eq_one_iff hS).mp (by omega)).1
        simpa using (isOrdinaryNumerical_iff_frobenius_lt_multiplicity hS hSne).mp hord
      · have hord :=
          (isOrdinaryNumerical_iff_frobenius_lt_multiplicity hS hSne).mpr (by simpa using hlt)
        rw [(proposition18_numericalComplexity_eq_one_iff hS).mpr ⟨hord, hSne⟩]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0; constructor
      · intro hle
        rw [numericalComplexity_le_iff_mem_iterIdealExtensions hS, mem_iterIdealExtensions_succ_iff]
          at hle; obtain ⟨Δ, hΔ_mem, hIS⟩ := hle; have hΔ := hIS.2.1; by_cases hΔ_top : Δ = ⊤
        · subst hΔ_top; have := numericalComplexity_le_of_mem_iterIdealExtensions
            ((mem_iterIdealExtensions_succ_iff (k := 0)).mpr ⟨⊤, rfl, hIS⟩)
          have := (numericalComplexity_eq_zero_iff hS).not.mpr hSne
          have hord := ((proposition18_numericalComplexity_eq_one_iff hS).mp (by omega)).1
          have := (isOrdinaryNumerical_iff_frobenius_lt_multiplicity hS hSne).mp hord
          have : (1 : ℤ) * S.numericalMultiplicity ≤ (k : ℤ) * S.numericalMultiplicity :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) (Nat.cast_nonneg _)
          push_cast; linarith
        · have := (ih hΔ hΔ_top).mp (numericalComplexity_le_of_mem_iterIdealExtensions hΔ_mem)
          have hm_le := numericalMultiplicity_le (hIS.le (numericalMultiplicity_mem hS))
            (numericalMultiplicity_pos hS)
          have hΔ_cond : (Δ.numericalConductor : ℤ) ≤ (k : ℤ) * S.numericalMultiplicity := by
            have := Δ.numericalFrobenius_add_one
            have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hm_le) (Int.natCast_nonneg k); omega
          have hS_cond := numericalConductor_le_add_of_isISemigroup hS hIS
            (fun n hn ↦ mem_of_numericalConductor_le hΔ hn)
          have : (S.numericalConductor : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * S.numericalMultiplicity := by
            have : S.numericalMultiplicity + Δ.numericalConductor ≤
                (k + 1) * S.numericalMultiplicity := by rw [add_mul, one_mul]; omega
            exact_mod_cast hS_cond.trans this
          have := S.numericalFrobenius_add_one; omega
      · intro hlt; let T := tailAddSubmonoid S (k * S.numericalMultiplicity)
        have hT : T.IsNumericalSemigroup :=
          (isNumericalSemigroup_iff_exists_bound _).mpr ⟨_, fun _ hn ↦ Or.inr hn⟩
        obtain ⟨p, hpS, hp_pos⟩ := hS.exists_pos; have hST : IsISemigroup S T := by
          rw [isISemigroup_iff, isSemigroupIdeal_iff]
          refine ⟨hS, hT, ⟨p, hpS, hp_pos.ne'⟩, fun _ hx ↦ Or.inl hx.1, fun a ha b hb ↦ ?_⟩
          have ha0 : a ≠ 0 := fun h0 ↦ ha.2 (by simp [h0])
          have := numericalMultiplicity_le ha.1 (Nat.pos_of_ne_zero ha0)
          rcases (hb : b ∈ S ∨ b ∈ Set.Ici (k * S.numericalMultiplicity)) with hbS | hbk
          · exact ⟨S.add_mem ha.1 hbS, by simp only [Set.mem_singleton_iff]; omega⟩
          · have hbk' : k * S.numericalMultiplicity ≤ b := hbk
            have : ((k + 1 : ℕ) : ℤ) * S.numericalMultiplicity ≤ ((a + b : ℕ) : ℤ) := by
              exact_mod_cast (by rw [add_mul, one_mul]; omega :
                (k + 1) * S.numericalMultiplicity ≤ a + b)
            exact ⟨mem_of_numericalFrobenius_lt hS (by omega),
              by simp only [Set.mem_singleton_iff]; omega⟩
        have hT_le : numericalComplexity T ≤ k := by
          by_cases hT_top : T = ⊤; · rw [hT_top, numericalComplexity_top]; exact Nat.zero_le k
          · have hm_T : T.numericalMultiplicity = S.numericalMultiplicity := by
              refine le_antisymm (numericalMultiplicity_le (Or.inl (numericalMultiplicity_mem hS))
                (numericalMultiplicity_pos hS)) ?_
              have hmem := numericalMultiplicity_mem hT; have hpos := numericalMultiplicity_pos hT
              rcases (hmem : _ ∈ S ∨ _ ∈ Set.Ici (k * S.numericalMultiplicity)) with
                hmemS | hge <;> [exact numericalMultiplicity_le hmemS hpos;
                  exact le_trans (Nat.le_mul_of_pos_left _ hk1) hge]
            have hT_cond := (numericalConductor_le_iff (c := k * S.numericalMultiplicity) hT).mpr
              fun _ hn ↦ Or.inr hn
            have := T.numericalFrobenius_add_one; have : (T.numericalConductor : ℤ) ≤
                (k : ℤ) * T.numericalMultiplicity := by rw [hm_T]; exact_mod_cast hT_cond
            exact (ih hT hT_top).mpr (by omega)
        rw [numericalComplexity_le_iff_mem_iterIdealExtensions hS, mem_iterIdealExtensions_succ_iff]
        exact ⟨T, (numericalComplexity_le_iff_mem_iterIdealExtensions hT).mp hT_le, hST⟩
/-- Characterization of complexity `k` for proper numerical semigroups `S ≠ ⊤`:
`numericalComplexity S = k ↔ (k - 1) * m(S) < F(S) < k * m(S)`. -/
theorem theorem21_numericalComplexity_eq_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) (k : ℕ) : numericalComplexity S = k ↔
      ((k : ℤ) - 1) * S.numericalMultiplicity < S.numericalFrobenius ∧
        S.numericalFrobenius < (k : ℤ) * S.numericalMultiplicity := by
  cases k with
  | zero => have hne0 := (numericalComplexity_eq_zero_iff hS).not.mpr hSne
            have := one_le_numericalFrobenius hS hSne
            simp only [hne0, Nat.cast_zero, zero_sub, zero_mul, false_iff, not_and, not_lt]; omega
  | succ k => have hle_succ := numericalComplexity_le_iff_frobenius_lt (k + 1) hS hSne
              have hle_k := numericalComplexity_le_iff_frobenius_lt k hS hSne
              have hne_mul : S.numericalFrobenius ≠ (k : ℤ) * S.numericalMultiplicity :=
                fun heq ↦ by
                  have hmem : k * S.numericalMultiplicity ∈ S := by
                    simpa [smul_eq_mul] using S.nsmul_mem (numericalMultiplicity_mem hS) k
                  have := one_le_numericalFrobenius hS hSne; exact numericalFrobenius_toNat_notMem
                    hS hSne ((by omega : S.numericalFrobenius.toNat =
                      k * S.numericalMultiplicity) ▸ hmem)
              rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by push_cast; ring]
              refine ⟨fun hEq ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
              · have := (not_iff_not.mpr hle_k).mp (by omega : ¬ numericalComplexity S ≤ k)
                exact ⟨by omega, hle_succ.mp (le_of_eq hEq)⟩
              · have := hle_succ.mpr hhi; have := (not_iff_not.mpr hle_k).mpr (by omega); omega
/-- Formula for the complexity of any numerical semigroup `S`: `C(S) = ⌊F(S) / m(S)⌋ + 1`. -/
theorem corollary22_numericalComplexity_eq_floor_add_one {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : (numericalComplexity S : ℤ) =
      ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ + 1 := by
  by_cases htop : S = ⊤; · subst htop; simp; norm_num
  · obtain ⟨hlo, hhi⟩ :=
      (theorem21_numericalComplexity_eq_iff hS htop (numericalComplexity S)).mp rfl
    have hfl : ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ =
        (numericalComplexity S : ℤ) - 1 :=
      (floor_div_nat_eq_iff (numericalMultiplicity_pos hS)).mpr ⟨by omega, by simpa using hhi⟩
    omega
/-- The `γ`-map `γ(S) = {x ∈ ℕ \ S | ⌊F(S)/m(S)⌋ * m(S) ≤ x ≤ F(S)}` embedded in `ℤ`. -/
noncomputable def gammaSet (S : AddSubmonoid ℕ) : Set ℤ :=
  {x : ℤ | (∀ s ∈ S, (s : ℤ) ≠ x) ∧ 0 ≤ x ∧
    ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ *
      (S.numericalMultiplicity : ℤ) ≤ x ∧ x ≤ S.numericalFrobenius}
/-- Definitional unfolding of `gammaSet`. -/
theorem gammaSet_def (S : AddSubmonoid ℕ) : gammaSet S = {x : ℤ | (∀ s ∈ S, (s : ℤ) ≠ x) ∧
    0 ≤ x ∧ ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ *
      (S.numericalMultiplicity : ℤ) ≤ x ∧ x ≤ S.numericalFrobenius} := rfl
/-- Membership characterization of `gammaSet`. -/
@[simp, grind =] theorem mem_gammaSet_iff {S : AddSubmonoid ℕ} {x : ℤ} :
    x ∈ gammaSet S ↔ (∀ s ∈ S, (s : ℤ) ≠ x) ∧ 0 ≤ x ∧
      ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ *
        (S.numericalMultiplicity : ℤ) ≤ x ∧ x ≤ S.numericalFrobenius := Iff.rfl
/-- The map `gammaSet` is an `i`-pertinent map. -/
theorem isIPertinentMap_gammaSet : IsIPertinentMap gammaSet := by
  intro S hS hSne; have hm_pos := numericalMultiplicity_pos hS
  have hF_nn := numericalFrobenius_nonneg hS hSne
  have hfl := (floor_div_nat_eq_iff (F := S.numericalFrobenius) hm_pos).mp rfl
  refine ⟨⟨S.numericalFrobenius, fun s hs heq ↦ (isGreatest_numericalFrobenius hS).1 s hs heq,
      hF_nn, hfl.1, le_rfl⟩, isIPertinentSet_iff.mpr ⟨fun x hx ↦ ?_, fun a ha b hb hab ↦ ?_⟩⟩
  · rw [mem_pseudoFrobeniusSet_iff]; refine ⟨hx.1, fun s hs hs0 ↦ ?_⟩
    have := numericalMultiplicity_le hs (Nat.pos_of_ne_zero hs0)
    have : (⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ + 1) *
        S.numericalMultiplicity = ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ *
          S.numericalMultiplicity + S.numericalMultiplicity := by ring
    have := hx.2.2.1; have := hx.2.1
    exact ⟨(x + (s : ℤ)).toNat, mem_of_numericalFrobenius_lt hS (by omega),
      Int.toNat_of_nonneg (by omega)⟩
  · rw [mem_gammaSet_iff]; exact ⟨fun s hs hseq ↦ (mem_pseudoFrobeniusSet_iff.mp hab).1 s hs hseq,
      add_nonneg ha.2.1 hb.2.1, le_add_of_le_of_nonneg ha.2.2.1 hb.2.1,
      le_numericalFrobenius_of_mem_pseudoFrobeniusSet hS hab⟩

/-- One step of the `γ`-chain on a non-ordinary numerical semigroup `S`:
`T := unionIntSubset S (gammaSet S)` is a numerical semigroup, an ideal extension of `S`, preserves
multiplicity, and decreases complexity by `1`. -/
theorem proposition24_gammaSet_step {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hnot : ¬ IsOrdinaryNumerical S) : let T := unionIntSubset S (gammaSet S)
    T.IsNumericalSemigroup ∧ IsIdealExtension T S ∧
      T.numericalMultiplicity = S.numericalMultiplicity ∧
      numericalComplexity T = numericalComplexity S - 1 := by
  intro T; have hSne : S ≠ ⊤ := fun htop ↦ hnot (htop ▸ isOrdinaryNumerical_top)
  obtain ⟨_, hIP⟩ := isIPertinentMap_gammaSet S hS hSne
  have hT : T.IsNumericalSemigroup := isNumericalSemigroup_unionIntSubset hS (gammaSet S)
  have hm_pos := numericalMultiplicity_pos hS
  have := corollary22_numericalComplexity_eq_floor_add_one hS
  have : 2 ≤ numericalComplexity S := by
    have := (numericalComplexity_eq_zero_iff hS).not.mpr hSne
    have : numericalComplexity S ≠ 1 :=
      fun h1 ↦ hnot ((proposition18_numericalComplexity_eq_one_iff hS).mp h1).1; omega
  have hq_ge1 : 1 ≤ ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ := by omega
  have hto : (⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋.toNat : ℤ) =
      ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ := Int.toNat_of_nonneg (by omega)
  have hF_to : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hSne)
  have hfl := (floor_div_nat_eq_iff (F := S.numericalFrobenius) hm_pos).mp rfl
  have hfl2 : S.numericalFrobenius < ⌊(S.numericalFrobenius : ℚ) /
      (S.numericalMultiplicity : ℚ)⌋ * S.numericalMultiplicity + S.numericalMultiplicity := by
    linarith [hfl.2]
  have hmq_le : (S.numericalMultiplicity : ℤ) ≤ ⌊(S.numericalFrobenius : ℚ) /
      (S.numericalMultiplicity : ℚ)⌋ * S.numericalMultiplicity :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hq_ge1
  have hm_eq : T.numericalMultiplicity = S.numericalMultiplicity := by
    refine le_antisymm (numericalMultiplicity_le
      (le_unionIntSubset S (gammaSet S) (numericalMultiplicity_mem hS)) hm_pos) ?_
    have hmem := numericalMultiplicity_mem hT; have hpos := numericalMultiplicity_pos hT
    rw [mem_unionIntSubset_iff_of_isIPertinentSet hS hSne hIP] at hmem
    rcases hmem with hS_mem | hG_mem; · exact numericalMultiplicity_le hS_mem hpos
    · have := hmq_le.trans hG_mem.2.2.1; omega
  have hT_ne : T ≠ ⊤ := fun htop ↦ by
    have := two_le_numericalMultiplicity hS hSne; rw [htop, numericalMultiplicity_top] at hm_eq
    omega
  have hqm_lt : ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ *
      S.numericalMultiplicity < S.numericalFrobenius := by
    refine lt_of_le_of_ne hfl.1 fun heq ↦ ?_
    have hmem : ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋.toNat *
        S.numericalMultiplicity ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem (numericalMultiplicity_mem hS) _
    have : (⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋.toNat : ℤ) *
        S.numericalMultiplicity = S.numericalFrobenius := by rw [hto]; exact heq
    exact numericalFrobenius_toNat_notMem hS hSne ((by omega : S.numericalFrobenius.toNat =
      ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋.toNat *
        S.numericalMultiplicity) ▸ hmem)
  have hg_not_T : S.numericalFrobenius.toNat - S.numericalMultiplicity ∉ T := by
    rw [mem_unionIntSubset_iff_of_isIPertinentSet hS hSne hIP]; rintro (hS_mem | hG_mem)
    · have hsum := S.add_mem hS_mem (numericalMultiplicity_mem hS)
      rw [Nat.sub_add_cancel (by omega)] at hsum; exact numericalFrobenius_toNat_notMem hS hSne hsum
    · have := hG_mem.2.2.1; omega
  have : ((S.numericalFrobenius.toNat - S.numericalMultiplicity : ℕ) : ℤ) ≤
      T.numericalFrobenius := by
    by_contra! hlt; exact hg_not_T (mem_of_numericalFrobenius_lt hT hlt)
  have hT_cond : T.numericalConductor ≤ ⌊(S.numericalFrobenius : ℚ) /
      (S.numericalMultiplicity : ℚ)⌋.toNat * S.numericalMultiplicity := by
    rw [numericalConductor_le_iff hT]; intro n hn
    rw [mem_unionIntSubset_iff_of_isIPertinentSet hS hSne hIP]
    by_cases hnS : n ∈ S; · exact Or.inl hnS
    refine Or.inr ⟨fun s hs heq ↦ hnS (Nat.cast_injective heq ▸ hs), Int.natCast_nonneg n, ?_, ?_⟩
    · have hn_z : (⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋.toNat : ℤ) *
          S.numericalMultiplicity ≤ n := (by exact_mod_cast hn)
      rwa [hto] at hn_z
    · by_contra! hgt; exact hnS (mem_of_numericalFrobenius_lt hS hgt)
  have hq_to : ((numericalComplexity S - 1 : ℕ) : ℤ) =
      ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ := by omega
  have hlo' : (((numericalComplexity S - 1 : ℕ) : ℤ) - 1) * T.numericalMultiplicity <
      T.numericalFrobenius := by
    rw [hm_eq, hq_to]
    have : (⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ - 1) *
        S.numericalMultiplicity = ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ *
          S.numericalMultiplicity - S.numericalMultiplicity := (by ring)
    omega
  have hhi' : T.numericalFrobenius <
      ((numericalComplexity S - 1 : ℕ) : ℤ) * T.numericalMultiplicity := by
    have := T.numericalFrobenius_add_one; have : (T.numericalConductor : ℤ) ≤
        ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ *
          S.numericalMultiplicity := by rw [← hto]; exact_mod_cast hT_cond
    rw [hm_eq, hq_to]; omega
  exact ⟨hT, isIdealExtension_unionIntSubset hS hSne hIP, hm_eq,
    (theorem21_numericalComplexity_eq_iff hT hT_ne (numericalComplexity S - 1)).mpr ⟨hlo', hhi'⟩⟩
/-- For every numerical semigroup `S`, `numericalComplexity S = muChain gammaSet S`. -/
theorem corollary25_numericalComplexity_eq_muChain_gammaSet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : numericalComplexity S = muChain gammaSet S := by
  suffices h : ∀ k : ℕ, ∀ {S : AddSubmonoid ℕ}, S.IsNumericalSemigroup →
      numericalComplexity S = k → muChain gammaSet S = k from
    (h (numericalComplexity S) hS rfl).symm
  intro k; induction k with
  | zero =>
    intro S hS hC0; rw [(numericalComplexity_eq_zero_iff hS).mp hC0]; exact muChain_top gammaSet
  | succ k ih =>
    intro S hS hCk; have hSne : S ≠ ⊤ := fun htop ↦ by simp [htop] at hCk
    rcases eq_or_ne k 0 with rfl | hk0
    · have hT_top : iChainSeq gammaSet S 1 = ⊤ := by
        rw [iChainSeq_one_of_ne_top hSne]; obtain ⟨_, hIP⟩ := isIPertinentMap_gammaSet S hS hSne
        refine top_unique fun n _ ↦ ?_; rw [mem_unionIntSubset_iff_of_isIPertinentSet hS hSne hIP]
        by_cases hnS : n ∈ S; · exact Or.inl hnS
        have := corollary22_numericalComplexity_eq_floor_add_one hS
        have hfl : ⌊(S.numericalFrobenius : ℚ) / (S.numericalMultiplicity : ℚ)⌋ = 0 := by omega
        refine Or.inr ⟨fun s hs heq ↦ hnS (Nat.cast_injective heq ▸ hs),
          Int.natCast_nonneg n, by rw [hfl, zero_mul]; exact Int.natCast_nonneg n, ?_⟩
        by_contra! hgt; exact hnS (mem_of_numericalFrobenius_lt hS hgt)
      rw [muChain_eq_succ_of_ne_top hS hSne isIPertinentMap_gammaSet, hT_top, muChain_top]
    · have hnot_ord : ¬ IsOrdinaryNumerical S := fun hord ↦ by
        have := (proposition18_numericalComplexity_eq_one_iff hS).mpr ⟨hord, hSne⟩; omega
      obtain ⟨hT, _, _, hCT⟩ := proposition24_gammaSet_step hS hnot_ord
      rw [muChain_eq_succ_of_ne_top hS hSne isIPertinentMap_gammaSet]
      have hCTk : (numericalComplexity (iChainSeq gammaSet S 1)) = k := by
        rw [iChainSeq_one_of_ne_top hSne, hCT, hCk]; simp
      rw [ih (iChainSeq_one_of_ne_top hSne ▸ hT) hCTk]
end ComplexityFormulaAndGamma
end Papers.arxiv_2202_00920
