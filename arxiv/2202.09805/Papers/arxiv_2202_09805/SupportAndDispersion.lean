module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v5),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09805.Basic
public import Papers.arxiv_2202_09805.Decomposition
public import Papers.arxiv_2202_09805.TrajectoriesAndTrees
public import Papers.arxiv_2202_09805.MahlerCoefficients

/-!
# Mahler Support, Tree Projections, and Dispersion

Formalization of Mahler supports `supp(f) ⊆ 𝒯_M ∪ {∞}`, singular supports `sing(f, τ)`,
stability of Mahler supports (`lem:stable-support`), `τ`-subspaces `K(x)_τ` and `τ`-component
projections `f_τ` (`defn:tree-projection`, `lem:tree-decomposition`), Mahler dispersion
`disp(f, τ) ∈ ℕ ∪ {∞}` (`defn:dispersion`, `lem:infinite-dispersion`), and the dispersion shift
under the Mahler difference operator `Δ = σ - id` (`prop:summable-dispersion`,
`cor:summable-dispersion`), proved under standard Lean axioms.

## Main declarations

* `MahlerPoint`: `Option (MahlerTree K p hp)` representing `𝒯_M ∪ {∞}` (`none` = `∞`,
  `some τ` = `τ`).
* `singSupp` and `mahlerSupp`: singular support `sing(f, τ)` and Mahler support `supp(f)`.
* `mahlerSupp_eq_empty_iff`, `mahlerSupp_mahlerOp`, `mahlerSupp_smul`,
  `mahlerSupp_add_subset`: stability of Mahler supports (`lem:stable-support`).
* `treeSubspace` and `treeProj`: the `τ`-subspace `K(x)_τ` and the `K`-linear projection `f_τ`.
* `treePart_mahlerDelta_eq_iff_treeProj`: tree-by-tree splitting of `f_T = Δ(g_T)`
  (`lem:tree-decomposition`).
* `treeDisp`, `laurentPointDisp`, and `mahlerDisp`: Mahler dispersion `disp(f, τ)` at trees
  and at `∞` (`defn:dispersion`).
* `mahlerDisp_some_eq_top_iff`: infinite dispersion iff `sing(f, τ) ∩ 𝒞(τ) ≠ ∅`
  (`lem:infinite-dispersion`).
* `mahlerSupp_subset_of_mahlerDelta_eq` and `mahlerDisp_eq_add_one_of_mahlerDelta_eq`: support
  inclusion and dispersion increment `disp(Δ(g), pt) = disp(g, pt) + 1`
  (`prop:summable-dispersion`).
* `mahlerDisp_ne_zero_of_isMahlerSummable`: every Mahler dispersion of a Mahler summable
  rational function is nonzero (`cor:summable-dispersion`).

## Source correspondence

* Section 2.2 (`arXiv:2202.09805v5`, `sec:forest-support`):
  `defn:supp`, `lem:stable-support`, `defn:tree-projection`, `eq:tree-subspace`,
  `lem:tree-decomposition`.
* Section 2.3 (`arXiv:2202.09805v5`): `defn:dispersion`, `lem:infinite-dispersion`.
* Section 3 (`arXiv:2202.09805v5`, `sec:summable-dispersion`):
  `prop:summable-dispersion`, `cor:summable-dispersion`.
-/

public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc LaurentPolynomial

/-- Classical decidable equality on `MahlerTree K p hp` for finite-set operations. -/
noncomputable scoped instance instDecidableEqMahlerTree (K : Type*) [Field K] (p : ℕ) (hp : 1 ≤ p) :
    DecidableEq (MahlerTree K p hp) :=
  Classical.typeDecidableEq _

/-- Classical decidable equality on `Kˣ` for finite-set and partial-fraction operations. -/
noncomputable scoped instance instDecidableEqUnits (K : Type*) [Field K] :
    DecidableEq Kˣ :=
  Classical.typeDecidableEq _

section Helpers

private lemma le_prime_pow {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc k + 1 ≤ p ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ p ^ k + p ^ k := Nat.add_le_add_left (Nat.one_le_pow k p (by omega)) _
      _ = p ^ k * 2 := by ring
      _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
      _ = p ^ (k + 1) := (pow_succ p k).symm

private lemma exists_unit_pow_eq {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} (hp : 1 ≤ p)
    (β : Kˣ) : ∃ α : Kˣ, α ^ p = β := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (β : K) (by omega : 0 < p)
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hc
    exact β.ne_zero hc.symm
  exact ⟨Units.mk0 c hc_ne, Units.ext hc⟩

end Helpers

section MahlerSupport

/-- A point in `𝒯_M ∪ {∞}`, where `none` represents `∞` and `some τ` represents `τ ∈ 𝒯_M`. -/
abbrev MahlerPoint (K : Type*) [Field K] (p : ℕ) (hp : 1 ≤ p) :=
  Option (MahlerTree K p hp)

/-- The singular support `sing(f, τ)` of `f ∈ K(x)` in the Mahler tree `τ`: the finite set of
nonzero poles of `f` lying in `τ` (`defn:supp`). -/
noncomputable def singSupp {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p hp) : Finset Kˣ :=
  @Finset.filter _ (fun α ↦ mahlerTreeOf p hp α = τ) (Classical.decPred _) (poleSet f)

@[simp]
lemma mem_singSupp_iff {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p hp) (α : Kˣ) :
    α ∈ singSupp hp f τ ↔ α ∈ poleSet f ∧ mahlerTreeOf p hp α = τ :=
  Finset.mem_filter

lemma singSupp_subset_poleSet {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p hp) :
    singSupp hp f τ ⊆ poleSet f :=
  Finset.filter_subset _ _

@[simp]
lemma singSupp_zero {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    (τ : MahlerTree K p hp) :
    singSupp hp (0 : RatFunc K) τ = ∅ := by
  ext α
  simp

/-- The Mahler support `supp(f) ⊆ 𝒯_M ∪ {∞}` of `f ∈ K(x)`: `none ∈ supp(f)` iff
`laurentPart f ≠ 0`, and `some τ ∈ supp(f)` iff `singSupp hp f τ` is nonempty (`defn:supp`). -/
noncomputable def mahlerSupp {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    (f : RatFunc K) : Finset (MahlerPoint K p hp) := by
  classical
  exact (if laurentPart f ≠ 0 then {none} else ∅) ∪
    ((poleSet f).image (fun α ↦ some (mahlerTreeOf p hp α)))

@[simp]
lemma mem_mahlerSupp_none_iff {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    (f : RatFunc K) :
    none ∈ mahlerSupp hp f ↔ laurentPart f ≠ 0 := by
  classical
  simp only [mahlerSupp, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
    or_false]
  split_ifs with h <;> simp [h]

@[simp]
lemma mem_mahlerSupp_some_iff {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p hp) :
    some τ ∈ mahlerSupp hp f ↔ (singSupp hp f τ).Nonempty := by
  classical
  simp only [mahlerSupp, Finset.mem_union, Finset.mem_image, Option.some.injEq, Finset.Nonempty,
    mem_singSupp_iff]
  constructor
  · rintro (hnone | ⟨α, hα, hτ⟩)
    · split_ifs at hnone <;> simp at hnone
    · exact ⟨α, hα, hτ⟩
  · rintro ⟨α, hα, hτ⟩
    exact Or.inr ⟨α, hα, hτ⟩

lemma mem_mahlerSupp_some_iff_mem_image {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p hp) :
    some τ ∈ mahlerSupp hp f ↔ τ ∈ (poleSet f).image (mahlerTreeOf p hp) := by
  classical
  rw [mem_mahlerSupp_some_iff, Finset.Nonempty, Finset.mem_image]
  simp only [mem_singSupp_iff]

@[simp]
lemma mahlerSupp_zero {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p) :
    mahlerSupp hp (0 : RatFunc K) = ∅ := by
  ext pt
  cases pt with
  | none => simp
  | some τ => simp

section PoleHelpers

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- An element `α ∈ Kˣ` is a pole of `f` iff at least one `pfCoeff f α k` is nonzero. -/
lemma mem_poleSet_iff_exists_pfCoeff_ne_zero (f : RatFunc K) (α : Kˣ) :
    α ∈ poleSet f ↔ ∃ k : ℕ, pfCoeff f α k ≠ 0 := by
  refine ⟨fun hα ↦ ⟨poleOrder f α, pfCoeff_poleOrder_ne_zero_of_mem_poleSet hα⟩, ?_⟩
  rintro ⟨k, hk⟩
  by_contra hnot
  exact hk (pfCoeff_eq_zero_of_notMem_poleSet hnot k)

lemma poleSet_smul {c : K} (hc : c ≠ 0) (f : RatFunc K) :
    poleSet (c • f) = poleSet f := by
  ext α
  rw [mem_poleSet_iff_exists_pfCoeff_ne_zero, mem_poleSet_iff_exists_pfCoeff_ne_zero]
  simp only [pfCoeff_smul, mul_ne_zero_iff, ne_eq, hc, not_false_eq_true, true_and]

lemma mem_poleSet_add {f g : RatFunc K} {α : Kˣ} (hα : α ∈ poleSet (f + g)) :
    α ∈ poleSet f ∨ α ∈ poleSet g := by
  obtain ⟨k, hk⟩ := (mem_poleSet_iff_exists_pfCoeff_ne_zero (f + g) α).mp hα
  rw [pfCoeff_add] at hk
  rw [mem_poleSet_iff_exists_pfCoeff_ne_zero, mem_poleSet_iff_exists_pfCoeff_ne_zero]
  by_contra hnot
  push Not at hnot
  rw [hnot.1 k, hnot.2 k, add_zero] at hk
  exact hk rfl

/-- Two rational functions with identical partial fraction coefficients at `α` have the same
pole order at `α`. -/
lemma poleOrder_eq_of_pfCoeff_eq {f g : RatFunc K} {α : Kˣ}
    (h : ∀ k : ℕ, pfCoeff f α k = pfCoeff g α k) :
    poleOrder f α = poleOrder g α := by
  have hpole : α ∈ poleSet f ↔ α ∈ poleSet g := by
    simp only [mem_poleSet_iff_exists_pfCoeff_ne_zero, h]
  by_cases hαf : α ∈ poleSet f
  · have hαg : α ∈ poleSet g := hpole.mp hαf
    have hle1 : poleOrder f α ≤ poleOrder g α := by
      by_contra hgt
      have h0 : pfCoeff g α (poleOrder f α) = 0 := pfCoeff_eq_zero_of_poleOrder_lt (by omega)
      rw [← h] at h0
      exact pfCoeff_poleOrder_ne_zero_of_mem_poleSet hαf h0
    have hle2 : poleOrder g α ≤ poleOrder f α := by
      by_contra hgt
      have h0 : pfCoeff f α (poleOrder g α) = 0 := pfCoeff_eq_zero_of_poleOrder_lt (by omega)
      rw [h] at h0
      exact pfCoeff_poleOrder_ne_zero_of_mem_poleSet hαg h0
    omega
  · have hαg : α ∉ poleSet g := fun hg ↦ hαf (hpole.mpr hg)
    rw [(poleOrder_eq_zero_iff f α).mpr hαf, (poleOrder_eq_zero_iff g α).mpr hαg]

lemma pfCoeff_sum {ι : Type*} (s : Finset ι) (g : ι → RatFunc K) (α : Kˣ) (k : ℕ) :
    pfCoeff (∑ i ∈ s, g i) α k = ∑ i ∈ s, pfCoeff (g i) α k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pfCoeff_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, pfCoeff_add, ih]

lemma pfCoeff_C_mul_X_sub_C_inv_pow (c : K) (β : Kˣ) {r : ℕ} (hr : 1 ≤ r) (α : Kˣ) (k : ℕ) :
    pfCoeff (RatFunc.C c * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ r) α k =
      if α = β ∧ k = r then c else 0 := by
  have htree : treePart (RatFunc.C c * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ r) =
      ∑ γ ∈ ({β} : Finset Kˣ), ∑ j ∈ Finset.Icc 1 r,
        RatFunc.C (if j = r then c else 0) * (RatFunc.X - RatFunc.C (γ : K))⁻¹ ^ j := by
    rw [treePart_of_isTreeRatFunc (isTreeRatFunc_C_mul_X_sub_C_inv_pow c β hr),
      Finset.sum_singleton, Finset.sum_eq_single r]
    · simp
    · intro j _ hne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), map_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩) hnot
  rw [pfCoeff_unique htree α k]
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hkr : k = r
    · subst hkr
      simp [hr]
    · simp [hkr]
  · simp [hαβ]

lemma pfCoeff_sum_filter_poleSet (P : Kˣ → Prop) [DecidablePred P] (f : RatFunc K) (α : Kˣ)
    (k : ℕ) :
    pfCoeff (∑ β ∈ (poleSet f).filter P, ∑ r ∈ Finset.Icc 1 (poleOrder f β),
      RatFunc.C (pfCoeff f β r) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ r) α k =
      if P α then pfCoeff f α k else 0 := by
  rw [pfCoeff_sum]
  simp_rw [pfCoeff_sum]
  by_cases hα : α ∈ (poleSet f).filter P
  · have hP : P α := (Finset.mem_filter.mp hα).2
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hP hnot), Finset.sum_eq_single α]
    · by_cases hk : k ∈ Finset.Icc 1 (poleOrder f α)
      · rw [Finset.sum_eq_single k]
        · rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hk).1,
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
        · intro r hr hne
          rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hr).1,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hne.symm)]
        · intro hnot; exact absurd hk hnot
      · rw [Finset.sum_eq_zero]
        · rw [Finset.mem_Icc, not_and_or] at hk
          rcases hk with hk1 | hk2
          · have hk0 : k = 0 := by omega
            subst hk0; simp
          · exact (pfCoeff_eq_zero_of_poleOrder_lt (by omega)).symm
        · intro r hr
          rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hr).1]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd (h.2 ▸ hr) hk)
    · intro β _ hne
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hr).1,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne.symm)]
    · intro hnot; exact absurd hα hnot
  · have hsum0 : (∑ β ∈ (poleSet f).filter P, ∑ r ∈ Finset.Icc 1 (poleOrder f β),
        pfCoeff (RatFunc.C (pfCoeff f β r) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ r) α k) = 0 := by
      refine Finset.sum_eq_zero fun β hβ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
      rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hr).1]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd (h.1 ▸ hβ) hα)
    rw [hsum0]
    by_cases hP : P α
    · have hnot_pole : α ∉ poleSet f :=
        fun hpole ↦ hα (Finset.mem_filter.mpr ⟨hpole, hP⟩)
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hP hnot),
        pfCoeff_eq_zero_of_notMem_poleSet hnot_pole k]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]

@[simp]
lemma pfCoeff_treePart (f : RatFunc K) (α : Kˣ) (k : ℕ) :
    pfCoeff (treePart f) α k = pfCoeff f α k := by
  have heq : treePart f = ∑ β ∈ (poleSet f).filter (fun _ ↦ True),
      ∑ r ∈ Finset.Icc 1 (poleOrder f β),
        RatFunc.C (pfCoeff f β r) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ r := by
    rw [Finset.filter_true, eq_sum_pfCoeff f]
  rw [heq, pfCoeff_sum_filter_poleSet]
  simp

lemma eq_of_isTreeRatFunc_of_pfCoeff_eq {f g : RatFunc K}
    (hf : IsTreeRatFunc f) (hg : IsTreeRatFunc g)
    (h : ∀ α k, pfCoeff f α k = pfCoeff g α k) :
    f = g := by
  have hpole : poleSet f = poleSet g := by
    ext α
    simp only [mem_poleSet_iff_exists_pfCoeff_ne_zero, h]
  calc f = treePart f := (treePart_of_isTreeRatFunc hf).symm
    _ = ∑ α ∈ poleSet f, ∑ k ∈ Finset.Icc 1 (poleOrder f α),
          RatFunc.C (pfCoeff f α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := eq_sum_pfCoeff f
    _ = ∑ α ∈ poleSet g, ∑ k ∈ Finset.Icc 1 (poleOrder g α),
          RatFunc.C (pfCoeff g α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
        rw [hpole]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [poleOrder_eq_of_pfCoeff_eq (h α)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [h α k]
    _ = treePart g := (eq_sum_pfCoeff g).symm
    _ = g := treePart_of_isTreeRatFunc hg

end PoleHelpers

section StableSupport

variable {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} (hp : 1 ≤ p)

/-- A rational function `f ∈ K(x)` has empty Mahler support if and only if `f = 0`
(`lem:stable-support` (1)). -/
theorem mahlerSupp_eq_empty_iff (f : RatFunc K) :
    mahlerSupp hp f = ∅ ↔ f = 0 := by
  refine ⟨fun hemp ↦ ?_, fun h ↦ h ▸ mahlerSupp_zero hp⟩
  have hL : laurentPart f = 0 := by
    by_contra hne
    have hmem : none ∈ mahlerSupp hp f := (mem_mahlerSupp_none_iff hp f).mpr hne
    rw [hemp] at hmem
    exact Finset.notMem_empty none hmem
  have hpole : poleSet f = ∅ := by
    ext α
    simp only [Finset.notMem_empty, iff_false]
    intro hα
    have hmem : some (mahlerTreeOf p hp α) ∈ mahlerSupp hp f :=
      (mem_mahlerSupp_some_iff hp f _).mpr ⟨α, (mem_singSupp_iff hp f _ α).mpr ⟨hα, rfl⟩⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  calc f = laurentToRatFunc (laurentPart f) + treePart f :=
        (laurentToRatFunc_laurentPart_add_treePart f).symm
    _ = laurentToRatFunc 0 + 0 := by rw [hL, (poleSet_eq_empty_iff f).mp hpole]
    _ = 0 := by simp

/-- The Mahler operator `σ` preserves the Mahler support (`lem:stable-support` (2)). -/
theorem mahlerSupp_mahlerOp (f : RatFunc K) :
    mahlerSupp hp (mahlerOp p hp f) = mahlerSupp hp f := by
  ext pt
  cases pt with
  | none =>
    simp only [mem_mahlerSupp_none_iff, laurentPart_mahlerOp, ne_eq]
    exact ⟨fun h h0 ↦ h (by rw [h0, map_zero]),
      fun h h0 ↦ h (laurentMahlerOp_injective p hp (h0.trans (map_zero _).symm))⟩
  | some τ =>
    simp only [mem_mahlerSupp_some_iff, Finset.Nonempty, mem_singSupp_iff,
      mem_poleSet_mahlerOp_iff]
    refine ⟨fun ⟨α, hαp, hτ⟩ ↦ ⟨α ^ p, hαp, by rw [mahlerTreeOf_pow_prime, hτ]⟩, ?_⟩
    rintro ⟨β, hβ, hτ⟩
    obtain ⟨α, hαp⟩ := exists_unit_pow_eq hp β
    exact ⟨α, hαp ▸ hβ, by rw [← mahlerTreeOf_pow_prime p hp α, hαp, hτ]⟩

/-- Scaling by a nonzero scalar `c ∈ Kˣ` preserves the Mahler support
(`lem:stable-support` (2)). -/
theorem mahlerSupp_smul {c : K} (hc : c ≠ 0) (f : RatFunc K) :
    mahlerSupp hp (c • f) = mahlerSupp hp f := by
  ext pt
  cases pt with
  | none => simp [hc]
  | some τ =>
    simp only [mem_mahlerSupp_some_iff, Finset.Nonempty, mem_singSupp_iff, poleSet_smul hc]

/-- Subadditivity of Mahler supports (`lem:stable-support` (3)). -/
theorem mahlerSupp_add_subset (f g : RatFunc K) :
    mahlerSupp hp (f + g) ⊆ mahlerSupp hp f ∪ mahlerSupp hp g := by
  classical
  intro pt hpt
  rw [Finset.mem_union]
  cases pt with
  | none =>
    rw [mem_mahlerSupp_none_iff, map_add] at hpt
    rw [mem_mahlerSupp_none_iff, mem_mahlerSupp_none_iff]
    by_contra hnot
    push Not at hnot
    rw [hnot.1, hnot.2, add_zero] at hpt
    exact hpt rfl
  | some τ =>
    obtain ⟨α, hα⟩ := (mem_mahlerSupp_some_iff hp (f + g) τ).mp hpt
    rw [mem_singSupp_iff] at hα
    rcases mem_poleSet_add hα.1 with h1 | h2
    · exact Or.inl ((mem_mahlerSupp_some_iff hp f τ).mpr
        ⟨α, (mem_singSupp_iff hp f τ α).mpr ⟨h1, hα.2⟩⟩)
    · exact Or.inr ((mem_mahlerSupp_some_iff hp g τ).mpr
        ⟨α, (mem_singSupp_iff hp g τ α).mpr ⟨h2, hα.2⟩⟩)

end StableSupport

end MahlerSupport

section TreeProjection

variable {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} (hp : 1 ≤ p)

/-- The `τ`-subspace `K(x)_τ = {g ∈ K(x)_T | supp(g) ⊆ {τ}}` (`eq:tree-subspace`). -/
def treeSubspace (τ : MahlerTree K p hp) : Submodule K (RatFunc K) where
  carrier := {g : RatFunc K | IsTreeRatFunc g ∧ ∀ α ∈ poleSet g, mahlerTreeOf p hp α = τ}
  zero_mem' := ⟨isTreeRatFunc_zero, by simp⟩
  add_mem' {f g} hf hg := by
    refine ⟨hf.1.add hg.1, fun α hα ↦ ?_⟩
    rcases mem_poleSet_add hα with h1 | h2
    · exact hf.2 α h1
    · exact hg.2 α h2
  smul_mem' c {f} hf := by
    refine ⟨hf.1.smul c, fun α hα ↦ ?_⟩
    by_cases hc : c = 0
    · simp [hc] at hα
    · rw [poleSet_smul hc] at hα
      exact hf.2 α hα

lemma mem_treeSubspace_iff (τ : MahlerTree K p hp) (g : RatFunc K) :
    g ∈ treeSubspace hp τ ↔ IsTreeRatFunc g ∧ ∀ α ∈ poleSet g, mahlerTreeOf p hp α = τ :=
  Iff.rfl

/-- Underlying function of the `τ`-component projection `f ↦ f_τ`. -/
@[expose]
noncomputable def treeProjFun (τ : MahlerTree K p hp) (f : RatFunc K) : RatFunc K :=
  ∑ α ∈ singSupp hp f τ, ∑ k ∈ Finset.Icc 1 (poleOrder f α),
    RatFunc.C (pfCoeff f α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k

private lemma isTreeRatFunc_treeProjFun (τ : MahlerTree K p hp) (f : RatFunc K) :
    IsTreeRatFunc (treeProjFun hp τ f) := by
  refine Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) isTreeRatFunc_zero fun α _ ↦ ?_
  refine Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) isTreeRatFunc_zero fun k hk ↦ ?_
  exact isTreeRatFunc_C_mul_X_sub_C_inv_pow _ α (Finset.mem_Icc.mp hk).1

private lemma pfCoeff_treeProjFun (τ : MahlerTree K p hp) (f : RatFunc K) (α : Kˣ) (k : ℕ) :
    pfCoeff (treeProjFun hp τ f) α k =
      if mahlerTreeOf p hp α = τ then pfCoeff f α k else 0 := by
  convert @pfCoeff_sum_filter_poleSet _ _ _ (fun β ↦ mahlerTreeOf p hp β = τ)
    (Classical.decPred _) f α k
  rfl

/-- The `K`-linear `τ`-component projection `f ↦ f_τ : RatFunc K →ₗ[K] RatFunc K` onto
`treeSubspace hp τ` (`defn:tree-projection`). -/
@[expose]
noncomputable def treeProj (τ : MahlerTree K p hp) : RatFunc K →ₗ[K] RatFunc K where
  toFun := treeProjFun hp τ
  map_add' f g := by
    classical
    refine eq_of_isTreeRatFunc_of_pfCoeff_eq (isTreeRatFunc_treeProjFun hp τ (f + g))
      ((isTreeRatFunc_treeProjFun hp τ f).add (isTreeRatFunc_treeProjFun hp τ g)) fun α k ↦ ?_
    simp only [pfCoeff_treeProjFun, pfCoeff_add]
    split_ifs <;> simp
  map_smul' c f := by
    classical
    refine eq_of_isTreeRatFunc_of_pfCoeff_eq (isTreeRatFunc_treeProjFun hp τ (c • f))
      ((isTreeRatFunc_treeProjFun hp τ f).smul c) fun α k ↦ ?_
    simp only [pfCoeff_treeProjFun, pfCoeff_smul, RingHom.id_apply]
    split_ifs <;> simp

lemma treeProj_apply (τ : MahlerTree K p hp) (f : RatFunc K) :
    treeProj hp τ f = ∑ α ∈ singSupp hp f τ, ∑ k ∈ Finset.Icc 1 (poleOrder f α),
      RatFunc.C (pfCoeff f α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k :=
  rfl

/-- `treeProj hp τ f` always lies in `K(x)_T`. -/
lemma isTreeRatFunc_treeProj (τ : MahlerTree K p hp) (f : RatFunc K) :
    IsTreeRatFunc (treeProj hp τ f) :=
  isTreeRatFunc_treeProjFun hp τ f

/-- Partial fraction coefficients of `treeProj hp τ f` equal those of `f` on `τ` and vanish
elsewhere. -/
@[simp]
theorem pfCoeff_treeProj (τ : MahlerTree K p hp) (f : RatFunc K) (α : Kˣ) (k : ℕ) :
    pfCoeff (treeProj hp τ f) α k =
      if mahlerTreeOf p hp α = τ then pfCoeff f α k else 0 :=
  pfCoeff_treeProjFun hp τ f α k

/-- The pole set of `treeProj hp τ f` is `singSupp hp f τ`. -/
@[simp]
theorem poleSet_treeProj (τ : MahlerTree K p hp) (f : RatFunc K) :
    poleSet (treeProj hp τ f) = singSupp hp f τ := by
  classical
  ext α
  rw [mem_poleSet_iff_exists_pfCoeff_ne_zero, mem_singSupp_iff,
    mem_poleSet_iff_exists_pfCoeff_ne_zero]
  simp only [pfCoeff_treeProj]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨⟨k, hk⟩, htree⟩ ↦ ⟨k, by split_ifs; exact hk⟩⟩
  split_ifs at hk with htree
  · exact ⟨⟨k, hk⟩, htree⟩
  · exact absurd rfl hk

/-- The pole order of `treeProj hp τ f` at `α` is `poleOrder f α` if `α ∈ τ` and `0`
otherwise. -/
@[simp]
theorem poleOrder_treeProj (τ : MahlerTree K p hp) (f : RatFunc K) (α : Kˣ) :
    poleOrder (treeProj hp τ f) α =
      if mahlerTreeOf p hp α = τ then poleOrder f α else 0 := by
  classical
  by_cases htree : mahlerTreeOf p hp α = τ
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd htree hnot)]
    refine poleOrder_eq_of_pfCoeff_eq fun k ↦ ?_
    rw [pfCoeff_treeProj, ite_eq_left_iff.mpr (fun hnot ↦ absurd htree hnot)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htree), poleOrder_eq_zero_iff, poleSet_treeProj,
      mem_singSupp_iff]
    exact fun h ↦ htree h.2

/-- The image of `treeProj hp τ` lies in `treeSubspace hp τ`. -/
theorem treeProj_mem_treeSubspace (τ : MahlerTree K p hp) (f : RatFunc K) :
    treeProj hp τ f ∈ treeSubspace hp τ := by
  refine ⟨isTreeRatFunc_treeProj hp τ f, fun α hα ↦ ?_⟩
  rw [poleSet_treeProj, mem_singSupp_iff] at hα
  exact hα.2

/-- `g ∈ treeSubspace hp τ` if and only if `treeProj hp τ g = g`. -/
theorem mem_treeSubspace_iff_treeProj_eq (τ : MahlerTree K p hp) (g : RatFunc K) :
    g ∈ treeSubspace hp τ ↔ treeProj hp τ g = g := by
  constructor
  · rintro ⟨hT, hpole⟩
    have hsing : singSupp hp g τ = poleSet g := by
      ext α
      simp only [mem_singSupp_iff, and_iff_left_iff_imp]
      exact hpole α
    rw [treeProj_apply, hsing, ← eq_sum_pfCoeff g, treePart_of_isTreeRatFunc hT]
  · intro h
    rw [← h]
    exact treeProj_mem_treeSubspace hp τ g

@[simp]
lemma treeProj_treePart (τ : MahlerTree K p hp) (f : RatFunc K) :
    treeProj hp τ (treePart f) = treeProj hp τ f := by
  refine eq_of_isTreeRatFunc_of_pfCoeff_eq (isTreeRatFunc_treeProj hp τ _)
    (isTreeRatFunc_treeProj hp τ _) fun α k ↦ ?_
  simp only [pfCoeff_treeProj, pfCoeff_treePart]

/-- Summing `treeProj hp τ f` over all Mahler trees meeting `poleSet f` recovers `treePart f`. -/
theorem sum_treeProj_eq_treePart (f : RatFunc K) :
    ∑ τ ∈ (poleSet f).image (mahlerTreeOf p hp), treeProj hp τ f = treePart f := by
  classical
  rw [eq_sum_pfCoeff f, ← Finset.sum_fiberwise_of_maps_to
    (g := mahlerTreeOf p hp) (t := (poleSet f).image (mahlerTreeOf p hp))
    (fun α hα ↦ Finset.mem_image_of_mem _ hα)]
  rfl

/-- `treeSubspace hp τ` is stable under `mahlerOp p hp`. -/
lemma mahlerOp_mem_treeSubspace {τ : MahlerTree K p hp} {g : RatFunc K}
    (hg : g ∈ treeSubspace hp τ) :
    mahlerOp p hp g ∈ treeSubspace hp τ := by
  rw [mem_treeSubspace_iff] at hg ⊢
  refine ⟨hg.1.mahlerOp hp, fun α hα ↦ ?_⟩
  rw [mem_poleSet_mahlerOp_iff] at hα
  rw [← mahlerTreeOf_pow_prime p hp α]
  exact hg.2 (α ^ p) hα

/-- `treeProj hp τ` commutes with `mahlerOp p hp`. -/
theorem treeProj_mahlerOp (τ : MahlerTree K p hp) (f : RatFunc K) :
    treeProj hp τ (mahlerOp p hp f) = mahlerOp p hp (treeProj hp τ f) := by
  classical
  let S : Finset (MahlerTree K p hp) := insert τ ((poleSet f).image (mahlerTreeOf p hp))
  have hsum_f : ∑ τ' ∈ S, treeProj hp τ' f = treePart f := by
    rw [← sum_treeProj_eq_treePart hp f]
    symm
    refine Finset.sum_subset (Finset.subset_insert _ _) fun τ' _ hτ' ↦ ?_
    have hsing : singSupp hp f τ' = ∅ := by
      ext α
      simp only [mem_singSupp_iff, Finset.notMem_empty, iff_false, not_and]
      intro hα htree
      exact hτ' (htree ▸ Finset.mem_image_of_mem _ hα)
    rw [treeProj_apply, hsing, Finset.sum_empty]
  have hrewrite : treePart (mahlerOp p hp f) = ∑ τ' ∈ S, mahlerOp p hp (treeProj hp τ' f) := by
    rw [treePart_mahlerOp, ← hsum_f, map_sum]
  rw [← treeProj_treePart hp τ (mahlerOp p hp f), hrewrite, map_sum,
    Finset.sum_eq_single τ]
  · exact (mem_treeSubspace_iff_treeProj_eq hp τ _).mp
      (mahlerOp_mem_treeSubspace hp (treeProj_mem_treeSubspace hp τ f))
  · intro τ' _ hne
    have hmem := (mem_treeSubspace_iff hp τ' _).mp
      (mahlerOp_mem_treeSubspace hp (treeProj_mem_treeSubspace hp τ' f))
    have hsing : singSupp hp (mahlerOp p hp (treeProj hp τ' f)) τ = ∅ := by
      ext α
      simp only [mem_singSupp_iff, Finset.notMem_empty, iff_false, not_and]
      intro hα
      rw [hmem.2 α hα]
      exact hne
    rw [treeProj_apply, hsing, Finset.sum_empty]
  · intro hnot
    exact absurd (Finset.mem_insert_self τ _) hnot

/-- `treeProj hp τ` commutes with `mahlerDelta p hp`. -/
theorem treeProj_mahlerDelta (τ : MahlerTree K p hp) (f : RatFunc K) :
    treeProj hp τ (mahlerDelta p hp f) = mahlerDelta p hp (treeProj hp τ f) := by
  rw [mahlerDelta_apply, mahlerDelta_apply, map_sub, treeProj_mahlerOp]

/-- Tree-by-tree characterization of `treePart f = mahlerDelta p hp (treePart g)`
(`lem:tree-decomposition`). -/
theorem treePart_mahlerDelta_eq_iff_treeProj (f g : RatFunc K) :
    treePart f = mahlerDelta p hp (treePart g) ↔
      ∀ τ : MahlerTree K p hp, treeProj hp τ f = mahlerDelta p hp (treeProj hp τ g) := by
  classical
  constructor
  · intro h τ
    have h1 := congrArg (treeProj hp τ) h
    rwa [treeProj_treePart, treeProj_mahlerDelta, treeProj_treePart] at h1
  · intro h
    let S : Finset (MahlerTree K p hp) :=
      (poleSet f).image (mahlerTreeOf p hp) ∪ (poleSet g).image (mahlerTreeOf p hp)
    have hsum_zero : ∀ (h0 : RatFunc K) (τ : MahlerTree K p hp),
        τ ∉ (poleSet h0).image (mahlerTreeOf p hp) → treeProj hp τ h0 = 0 := by
      intro h0 τ hτ
      have hsing : singSupp hp h0 τ = ∅ := by
        ext α
        simp only [mem_singSupp_iff, Finset.notMem_empty, iff_false, not_and]
        exact fun hα ht ↦ hτ (ht ▸ Finset.mem_image_of_mem _ hα)
      rw [treeProj_apply, hsing, Finset.sum_empty]
    have hsum_f : ∑ τ ∈ S, treeProj hp τ f = treePart f := by
      rw [← sum_treeProj_eq_treePart hp f]
      symm
      exact Finset.sum_subset Finset.subset_union_left fun τ _ hτ ↦ hsum_zero f τ hτ
    have hsum_g : ∑ τ ∈ S, treeProj hp τ g = treePart g := by
      rw [← sum_treeProj_eq_treePart hp g]
      symm
      exact Finset.sum_subset Finset.subset_union_right fun τ _ hτ ↦ hsum_zero g τ hτ
    calc treePart f = ∑ τ ∈ S, treeProj hp τ f := hsum_f.symm
      _ = ∑ τ ∈ S, mahlerDelta p hp (treeProj hp τ g) := Finset.sum_congr rfl fun τ _ ↦ h τ
      _ = mahlerDelta p hp (∑ τ ∈ S, treeProj hp τ g) := (map_sum _ _ _).symm
      _ = mahlerDelta p hp (treePart g) := by rw [hsum_g]

end TreeProjection

section MahlerDispersion

/-- The Mahler dispersion `disp(f, τ) ∈ ℕ ∪ {∞}` at a Mahler tree `τ ∈ 𝒯_M` (`2 ≤ p`):
the supremum in `WithTop ℕ` of all `d : ℕ` such that `α, α^{p^d} ∈ sing(f, τ)` for some
`α` (`defn:dispersion`). -/
noncomputable def treeDisp {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : WithTop ℕ :=
  ⨆ (α ∈ singSupp (by omega) f τ) (d : ℕ) (_ : α ^ (p ^ d) ∈ singSupp (by omega) f τ),
    (d : WithTop ℕ)

/-- If `sing(f, τ)` is disjoint from `mahlerCycle τ` and nonempty (`2 ≤ p`), then the set of
dispersion exponents `{d : ℕ | ∃ α ∈ sing(f, τ), α^{p^d} ∈ sing(f, τ)}` attains a finite maximum
`d_max : ℕ` with `treeDisp hp f τ = (d_max : WithTop ℕ)`. -/
lemma exists_max_treeDisp_of_disjoint_mahlerCycle {K : Type*} [Field K]
    {p : ℕ} (hp : 2 ≤ p) {f : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hnonempty : (singSupp (by omega) f τ).Nonempty)
    (hdisj : ¬ ((singSupp (by omega) f τ : Set Kˣ) ∩ mahlerCycle τ).Nonempty) :
    ∃ d_max : ℕ,
      (∃ α ∈ singSupp (by omega) f τ, α ^ (p ^ d_max) ∈ singSupp (by omega) f τ) ∧
      (∀ α ∈ singSupp (by omega) f τ, ∀ d : ℕ, α ^ (p ^ d) ∈ singSupp (by omega) f τ →
        d ≤ d_max) ∧
      treeDisp hp f τ = (d_max : WithTop ℕ) := by
  classical
  have hp1 : 1 ≤ p := by omega
  let S : Set ℕ := {d : ℕ | ∃ α ∈ singSupp hp1 f τ, α ^ (p ^ d) ∈ singSupp hp1 f τ}
  have hS_ne : S.Nonempty := by
    obtain ⟨α, hα⟩ := hnonempty
    exact ⟨0, α, hα, by simpa using hα⟩
  have hS_fin : S.Finite := by
    have hex : ∀ d : S, ∃ pair : singSupp hp1 f τ × singSupp hp1 f τ,
        (pair.1 : Kˣ) ^ (p ^ (d : ℕ)) = (pair.2 : Kˣ) := by
      rintro ⟨d, α, hα, hαd⟩
      exact ⟨(⟨α, hα⟩, ⟨α ^ (p ^ d), hαd⟩), rfl⟩
    choose g hg using hex
    refine Finite.of_injective g ?_
    rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ hgeq
    suffices h_eq : d₁ = d₂ from Subtype.ext h_eq
    by_contra hne
    wlog hlt : d₁ < d₂ generalizing d₁ hd₁ d₂ hd₂ with H
    · exact H d₂ hd₂ d₁ hd₁ hgeq.symm (Ne.symm hne) (by omega)
    let pair := g ⟨d₁, hd₁⟩
    let γ : Kˣ := (pair.2 : Kˣ)
    have h1 : γ = (pair.1 : Kˣ) ^ (p ^ d₁) := (hg ⟨d₁, hd₁⟩).symm
    have h2 : (pair.1 : Kˣ) ^ (p ^ d₂) = γ := by
      have h2' := hg ⟨d₂, hd₂⟩
      rw [← hgeq] at h2'
      exact h2'
    let r : ℕ := d₂ - d₁
    have hr_pos : 1 ≤ r := by omega
    have hγ_pow : γ ^ (p ^ r) = γ := by
      dsimp only [r]
      conv_lhs => rw [h1]
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (by omega), h2]
    have hpr_ge : 2 ≤ p ^ r := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega) hr_pos)
    have hγ_pow1 : γ ^ (p ^ r - 1) = 1 := by
      have hmul : γ ^ (p ^ r - 1) * γ = 1 * γ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hγ_pow, one_mul]
      exact mul_right_cancel hmul
    have hfin : IsOfFinOrder γ := isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ r - 1, by omega, hγ_pow1⟩
    have hcop : Nat.Coprime (orderOf γ) p := by
      refine Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hγ_pow1) ?_
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd_one : Nat.gcd (p ^ r - 1) p ∣ p ^ r - (p ^ r - 1) :=
        Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self p (by omega)))
          (Nat.gcd_dvd_left _ _)
      rw [Nat.sub_sub_self (by omega)] at hdvd_one
      exact Nat.dvd_one.mp hdvd_one
    have htree_γ : mahlerTreeOf p hp1 γ = τ := ((mem_singSupp_iff hp1 f τ γ).mp pair.2.2).2
    exact hdisj ⟨γ, pair.2.2, mem_mahlerCycle_iff_orderOf.mpr ⟨htree_γ, hfin, hcop⟩⟩
  let F : Finset ℕ := hS_fin.toFinset
  have hF_ne : F.Nonempty := (Set.Finite.toFinset_nonempty hS_fin).mpr hS_ne
  let d_max : ℕ := F.max' hF_ne
  have hd_max_mem : d_max ∈ S := (Set.Finite.mem_toFinset hS_fin).mp (Finset.max'_mem F hF_ne)
  have hd_max_le : ∀ α ∈ singSupp hp1 f τ, ∀ d : ℕ, α ^ (p ^ d) ∈ singSupp hp1 f τ →
      d ≤ d_max := fun α hα d hαd ↦
    Finset.le_max' F d ((Set.Finite.mem_toFinset hS_fin).mpr ⟨α, hα, hαd⟩)
  refine ⟨d_max, hd_max_mem, hd_max_le, ?_⟩
  dsimp only [treeDisp]
  apply le_antisymm
  · exact iSup₂_le fun α hα ↦ iSup₂_le fun d hαd ↦ WithTop.coe_le_coe.mpr (hd_max_le α hα d hαd)
  · obtain ⟨α, hα, hαd⟩ := hd_max_mem
    refine le_trans ?_ (le_iSup₂ (f := fun (β : Kˣ) (_ : β ∈ singSupp hp1 f τ) ↦
      ⨆ (d : ℕ) (_ : β ^ (p ^ d) ∈ singSupp hp1 f τ), (d : WithTop ℕ)) α hα)
    exact le_iSup₂ (f := fun (d : ℕ) (_ : α ^ (p ^ d) ∈ singSupp hp1 f τ) ↦ (d : WithTop ℕ))
      d_max hαd

/-- `treeDisp hp f τ = ⊤` if and only if `sing(f, τ) ∩ 𝒞(τ)` is nonempty (`2 ≤ p`). -/
theorem treeDisp_eq_top_iff {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    treeDisp hp f τ = ⊤ ↔ ((singSupp (by omega) f τ : Set Kˣ) ∩ mahlerCycle τ).Nonempty := by
  classical
  constructor
  · intro htop
    by_contra hdisj
    by_cases hne : (singSupp (by omega) f τ).Nonempty
    · obtain ⟨d_max, _, _, hd_eq⟩ := exists_max_treeDisp_of_disjoint_mahlerCycle hp hne hdisj
      rw [hd_eq] at htop
      exact WithTop.coe_ne_top htop
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      dsimp only [treeDisp] at htop
      simp [hne] at htop
  · rintro ⟨γ, hγ_sing, hγ_cyc⟩
    have hp1 : 1 ≤ p := by omega
    let e := cycleLength τ
    have he_pos : 1 ≤ e :=
      one_le_cycleLength_of_isTorsionTree hp
        ((isTorsionTree_iff_exists τ).mpr
          ⟨γ, (mem_mahlerCycle_iff_orderOf.mp hγ_cyc).1,
            (mem_mahlerCycle_iff_orderOf.mp hγ_cyc).2.1⟩)
    have hγ_e : γ ^ (p ^ e) = γ := pow_prime_pow_cycleLength_eq_self hγ_cyc
    have hpow_en : ∀ n : ℕ, γ ^ (p ^ (e * n)) = γ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, pow_add, pow_mul, ih, hγ_e]
    have hle : ∀ n : ℕ, (n : WithTop ℕ) ≤ treeDisp hp f τ := by
      intro n
      have hmem : γ ^ (p ^ (e * n)) ∈ singSupp hp1 f τ := by
        rw [hpow_en n]
        exact hγ_sing
      have hn_le : n ≤ e * n := Nat.le_mul_of_pos_left n (by omega)
      refine le_trans (WithTop.coe_le_coe.mpr hn_le) ?_
      dsimp only [treeDisp]
      refine le_trans ?_ (le_iSup₂ (f := fun (β : Kˣ) (_ : β ∈ singSupp hp1 f τ) ↦
        ⨆ (d : ℕ) (_ : β ^ (p ^ d) ∈ singSupp hp1 f τ), (d : WithTop ℕ)) γ hγ_sing)
      exact le_iSup₂ (f := fun (d : ℕ) (_ : γ ^ (p ^ d) ∈ singSupp hp1 f τ) ↦ (d : WithTop ℕ))
        (e * n) hmem
    by_contra hne
    obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp hne
    have hm := hle (m + 1)
    rw [← hm_eq] at hm
    have hm' : m + 1 ≤ m := Nat.cast_le.mp hm
    omega

lemma treeDisp_treeProj {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    treeDisp hp (treeProj (by omega) τ f) τ = treeDisp hp f τ := by
  classical
  have hsing : singSupp (by omega) (treeProj (by omega) τ f) τ = singSupp (by omega) f τ := by
    ext α
    simp [mem_singSupp_iff]
  dsimp only [treeDisp]
  simp only [hsing]

/-- The Mahler dispersion at `∞` of a Laurent polynomial `fL ∈ K[x, x⁻¹]` (`2 ≤ p`):
`0` if `fL = C (fL.coeff 0)`, and otherwise the largest `d : ℕ` such that there exists
`j ≠ 0` with `fL.coeff j ≠ 0` and `fL.coeff (j * (p : ℤ) ^ d) ≠ 0` (`defn:dispersion`). -/
noncomputable def laurentPointDisp {K : Type*} [Field K] (p : ℕ) (_hp : 2 ≤ p)
    (fL : LaurentPolynomial K) : ℕ := by
  classical
  let B := fL.coeff.support.sup Int.natAbs
  exact ((Finset.range (B + 1)).filter (fun d ↦
    ∃ j ∈ fL.coeff.support, j ≠ 0 ∧ j * (p : ℤ) ^ d ∈ fL.coeff.support)).sup id

lemma laurentPointDisp_eq_zero_of_eq_C {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p)
    {fL : LaurentPolynomial K} (hC : fL = LaurentPolynomial.C (fL.coeff 0)) :
    laurentPointDisp p hp fL = 0 := by
  classical
  dsimp only [laurentPointDisp]
  have hemp :
      ((Finset.range (fL.coeff.support.sup Int.natAbs + 1)).filter (fun d ↦
        ∃ j ∈ fL.coeff.support, j ≠ 0 ∧ j * (p : ℤ) ^ d ∈ fL.coeff.support)) = ∅ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finsupp.mem_support_iff, Finset.notMem_empty,
      iff_false, not_and]
    rintro _ ⟨j, hj_supp, hj0, _⟩
    apply hj_supp
    conv_lhs => rw [hC]
    simp [hj0]
  rw [hemp, Finset.sup_empty, bot_eq_zero]

lemma le_laurentPointDisp {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p)
    {fL : LaurentPolynomial K} {j : ℤ} (hj0 : j ≠ 0) (hj : fL.coeff j ≠ 0)
    {d : ℕ} (hjd : fL.coeff (j * (p : ℤ) ^ d) ≠ 0) :
    d ≤ laurentPointDisp p hp fL := by
  classical
  have hmem_supp : j * (p : ℤ) ^ d ∈ fL.coeff.support := Finsupp.mem_support_iff.mpr hjd
  have hd_le_abs : d ≤ (j * (p : ℤ) ^ d).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    calc d ≤ p ^ d := le_prime_pow hp d
      _ = 1 * p ^ d := (one_mul _).symm
      _ ≤ j.natAbs * p ^ d := Nat.mul_le_mul_right _ (Int.natAbs_pos.mpr hj0)
  have hd_range : d ∈ Finset.range (fL.coeff.support.sup Int.natAbs + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hd_le_abs (Finset.le_sup hmem_supp)))
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨hd_range, j, Finsupp.mem_support_iff.mpr hj, hj0, hmem_supp⟩)

lemma laurentPointDisp_le {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p)
    {fL : LaurentPolynomial K} {m : ℕ}
    (hm : ∀ j : ℤ, j ≠ 0 → fL.coeff j ≠ 0 → ∀ d : ℕ, fL.coeff (j * (p : ℤ) ^ d) ≠ 0 → d ≤ m) :
    laurentPointDisp p hp fL ≤ m := by
  classical
  dsimp only [laurentPointDisp]
  refine Finset.sup_le fun d hd ↦ ?_
  obtain ⟨_, j, hj, hj0, hjd⟩ := Finset.mem_filter.mp hd
  exact hm j hj0 (Finsupp.mem_support_iff.mp hj) d (Finsupp.mem_support_iff.mp hjd)

lemma exists_coeff_ne_zero_of_ne_C {K : Type*} [Field K] (p : ℕ) (hp : 2 ≤ p)
    {fL : LaurentPolynomial K} (hne : fL ≠ LaurentPolynomial.C (fL.coeff 0)) :
    ∃ j : ℤ, j ≠ 0 ∧ fL.coeff j ≠ 0 ∧ fL.coeff (j * (p : ℤ) ^ laurentPointDisp p hp fL) ≠ 0 := by
  classical
  have hex0 : ∃ j : ℤ, j ≠ 0 ∧ fL.coeff j ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply hne
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, hnot k hk]
  obtain ⟨j₀, hj₀, hcoeff₀⟩ := hex0
  let F := (Finset.range (fL.coeff.support.sup Int.natAbs + 1)).filter (fun d' ↦
    ∃ j' ∈ fL.coeff.support, j' ≠ 0 ∧ j' * (p : ℤ) ^ d' ∈ fL.coeff.support)
  have hne_filt : F.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), j₀, Finsupp.mem_support_iff.mpr hcoeff₀, hj₀,
      by simpa using Finsupp.mem_support_iff.mpr hcoeff₀⟩⟩
  have hsup_eq : laurentPointDisp p hp fL = F.max' hne_filt := by
    apply le_antisymm
    · exact Finset.sup_le fun d hd ↦ Finset.le_max' F d hd
    · exact Finset.le_sup (f := id) (Finset.max'_mem F hne_filt)
  have hmem_sup := Finset.max'_mem F hne_filt
  rw [← hsup_eq, Finset.mem_filter] at hmem_sup
  obtain ⟨_, j, hj, hj0, hjd⟩ := hmem_sup
  exact ⟨j, hj0, Finsupp.mem_support_iff.mp hj, Finsupp.mem_support_iff.mp hjd⟩

/-- The Mahler dispersion `disp(f, pt) ∈ ℕ ∪ {∞}` of `f ∈ K(x)` at `pt ∈ 𝒯_M ∪ {∞}` (`2 ≤ p`)
(`defn:dispersion`). -/
@[expose]
noncomputable def mahlerDisp {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) : MahlerPoint K p (by omega) → WithTop ℕ
  | none => (laurentPointDisp p hp (laurentPart f) : WithTop ℕ)
  | some τ => treeDisp hp f τ

@[simp]
lemma mahlerDisp_none {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) :
    mahlerDisp hp f none = (laurentPointDisp p hp (laurentPart f) : WithTop ℕ) :=
  rfl

@[simp]
lemma mahlerDisp_some {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    mahlerDisp hp f (some τ) = treeDisp hp f τ :=
  rfl

/-- A rational function `f ∈ K(x)` has infinite Mahler dispersion at `τ ∈ supp(f) ∩ 𝒯_M`
if and only if `sing(f, τ) ∩ 𝒞(τ)` is nonempty (`lem:infinite-dispersion`). -/
theorem mahlerDisp_some_eq_top_iff {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    mahlerDisp hp f (some τ) = ⊤ ↔
      ((singSupp (by omega) f τ : Set Kˣ) ∩ mahlerCycle τ).Nonempty :=
  treeDisp_eq_top_iff hp f τ

end MahlerDispersion

section SummableDispersion

/-- If `f = Δ(g)`, then `supp(f) ⊆ supp(g)` (`prop:summable-dispersion`, first claim). -/
theorem mahlerSupp_subset_of_mahlerDelta_eq {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} (hp : 1 ≤ p) {f g : RatFunc K} (hfg : f = mahlerDelta p hp g) :
    mahlerSupp hp f ⊆ mahlerSupp hp g := by
  classical
  have heq : f = mahlerOp p hp g + (-1 : K) • g := by
    rw [hfg, mahlerDelta_apply, sub_eq_add_neg, neg_one_smul]
  rw [heq]
  refine Finset.Subset.trans (mahlerSupp_add_subset hp _ _) ?_
  rw [mahlerSupp_mahlerOp, mahlerSupp_smul hp (by norm_num : (-1 : K) ≠ 0), Finset.union_idempotent]

private lemma laurentPointDisp_eq_add_one_of_laurentMahlerDelta_eq {K : Type*} [Field K]
    {p : ℕ} (hp : 2 ≤ p) {fL gL : LaurentPolynomial K}
    (hfL : fL ≠ 0) (hfgL : fL = laurentMahlerDelta p gL) :
    laurentPointDisp p hp fL = laurentPointDisp p hp gL + 1 := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hpz : (p : ℤ) ≠ 0 := by omega
  have hgL_ne_C : gL ≠ LaurentPolynomial.C (gL.coeff 0) := by
    intro hC
    apply hfL
    rw [hfgL, laurentMahlerDelta_apply]
    conv_lhs => rw [hC]
    simp
  let dg := laurentPointDisp p hp gL
  let df := laurentPointDisp p hp fL
  have hle1 : dg + 1 ≤ df := by
    obtain ⟨j, hj0, hj_coeff, hjd_coeff⟩ := exists_coeff_ne_zero_of_ne_C p hp hgL_ne_C
    obtain ⟨i, hi_ndvd, n, rfl⟩ := exists_not_dvd_mul_prime_pow hp hj0
    have hi0 : i ≠ 0 := fun h0 ↦ hi_ndvd (h0 ▸ dvd_zero _)
    have habs_le : ∀ k : ℕ, gL.coeff (i * (p : ℤ) ^ k) ≠ 0 →
        k ≤ gL.coeff.support.sup Int.natAbs := by
      intro k hk
      have hle : k ≤ (i * (p : ℤ) ^ k).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        calc k ≤ p ^ k := le_prime_pow hp k
          _ = 1 * p ^ k := (one_mul _).symm
          _ ≤ i.natAbs * p ^ k := Nat.mul_le_mul_right _ (Int.natAbs_pos.mpr hi0)
      exact le_trans hle (Finset.le_sup (Finsupp.mem_support_iff.mpr hk))
    let S_low := (Finset.range (n + 1)).filter (fun k ↦ gL.coeff (i * (p : ℤ) ^ k) ≠ 0)
    have hS_low_ne : S_low.Nonempty :=
      ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_coeff⟩⟩
    let n₀ := S_low.min' hS_low_ne
    have hn₀_mem := Finset.mem_filter.mp (Finset.min'_mem S_low hS_low_ne)
    rw [Finset.mem_range] at hn₀_mem
    let B := gL.coeff.support.sup Int.natAbs
    have hndg_coeff : gL.coeff (i * (p : ℤ) ^ (n + dg)) ≠ 0 := by
      rw [pow_add, ← mul_assoc]
      exact hjd_coeff
    have hn_dg_le_B : n + dg ≤ B := habs_le (n + dg) hndg_coeff
    let S_high := (Finset.range (B + 1)).filter (fun k ↦ gL.coeff (i * (p : ℤ) ^ k) ≠ 0)
    have hS_high_ne : S_high.Nonempty :=
      ⟨n + dg, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hndg_coeff⟩⟩
    let n₁ := S_high.max' hS_high_ne
    have hn₁_mem := Finset.mem_filter.mp (Finset.max'_mem S_high hS_high_ne)
    have hn_dg_le_n₁ : n + dg ≤ n₁ := Finset.le_max' S_high (n + dg)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hndg_coeff⟩)
    let j_min := i * (p : ℤ) ^ n₀
    have hj_min_ne : j_min ≠ 0 := mul_ne_zero hi0 (pow_ne_zero n₀ hpz)
    have hf_min : fL.coeff j_min ≠ 0 := by
      rw [hfgL, laurentMahlerDelta_apply]
      change (laurentMahlerOp p gL).coeff j_min - gL.coeff j_min ≠ 0
      rw [sub_ne_zero]
      have hprev : (laurentMahlerOp p gL).coeff j_min = 0 := by
        rcases Nat.eq_zero_or_pos n₀ with hn₀_zero | hn₀_pos
        · dsimp only [j_min]
          rw [hn₀_zero, pow_zero, mul_one, laurentMahlerOp_coeff p hp1,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ndvd)]
        · let m := n₀ - 1
          have hn₀_succ : n₀ = m + 1 := by omega
          have hpow_eq : i * (p : ℤ) ^ (m + 1) = (i * (p : ℤ) ^ m) * (p : ℤ) := by
            rw [pow_succ']; ring
          dsimp only [j_min]
          rw [hn₀_succ, hpow_eq, laurentMahlerOp_coeff_mul p hp1]
          by_contra hne0
          have hle_m := Finset.min'_le S_low m
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne0⟩)
          omega
      rw [hprev]
      exact Ne.symm hn₀_mem.2
    let d' := n₁ - n₀ + 1
    have hf_max : fL.coeff (j_min * (p : ℤ) ^ d') ≠ 0 := by
      have hexp : j_min * (p : ℤ) ^ d' = i * (p : ℤ) ^ (n₁ + 1) := by
        dsimp only [j_min, d']
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      rw [hexp, hfgL, laurentMahlerDelta_apply]
      change (laurentMahlerOp p gL).coeff (i * (p : ℤ) ^ (n₁ + 1)) -
        gL.coeff (i * (p : ℤ) ^ (n₁ + 1)) ≠ 0
      rw [sub_ne_zero]
      have hterm1 : (laurentMahlerOp p gL).coeff (i * (p : ℤ) ^ (n₁ + 1)) =
          gL.coeff (i * (p : ℤ) ^ n₁) := by
        have hpow_eq : i * (p : ℤ) ^ (n₁ + 1) = (i * (p : ℤ) ^ n₁) * (p : ℤ) := by
          rw [pow_succ']; ring
        rw [hpow_eq, laurentMahlerOp_coeff_mul p hp1]
      have hterm2 : gL.coeff (i * (p : ℤ) ^ (n₁ + 1)) = 0 := by
        by_contra hne0
        have hle_B : n₁ + 1 ≤ B := habs_le (n₁ + 1) hne0
        have hle_n₁ := Finset.le_max' S_high (n₁ + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne0⟩)
        omega
      rw [hterm1, hterm2]
      exact hn₁_mem.2
    have hd'_le : d' ≤ df := le_laurentPointDisp p hp hj_min_ne hf_min hf_max
    dsimp only [d'] at hd'_le
    omega
  have hle2 : df ≤ dg + 1 := by
    refine laurentPointDisp_le p hp fun j hj0 hj_coeff d hjd_coeff ↦ ?_
    have hex_shift : ∀ m : ℤ, m ≠ 0 → fL.coeff m ≠ 0 →
        ∃ (u : ℕ) (m' : ℤ), u ≤ 1 ∧ m' ≠ 0 ∧ m = m' * (p : ℤ) ^ u ∧ gL.coeff m' ≠ 0 := by
      intro m hm0 hm_coeff
      rw [hfgL, laurentMahlerDelta_apply] at hm_coeff
      change (laurentMahlerOp p gL).coeff m - gL.coeff m ≠ 0 at hm_coeff
      by_cases hgm : gL.coeff m ≠ 0
      · exact ⟨0, m, by omega, hm0, by simp, hgm⟩
      · push Not at hgm
        rw [hgm, sub_zero, laurentMahlerOp_coeff p hp1] at hm_coeff
        split_ifs at hm_coeff with hdiv
        · obtain ⟨m', rfl⟩ := hdiv
          have hm'0 : m' ≠ 0 := right_ne_zero_of_mul hm0
          have hdiv_eq : ((p : ℤ) * m') / (p : ℤ) = m' := Int.mul_ediv_cancel_left m' hpz
          rw [hdiv_eq] at hm_coeff
          exact ⟨1, m', le_rfl, hm'0, by ring, hm_coeff⟩
        · exact absurd rfl hm_coeff
    obtain ⟨u, j₁, hu, hj₁0, hj_eq, hj₁_coeff⟩ := hex_shift j hj0 hj_coeff
    obtain ⟨v, j₂, hv, hj₂0, hjd_eq, hj₂_coeff⟩ :=
      hex_shift (j * (p : ℤ) ^ d) (mul_ne_zero hj0 (pow_ne_zero d hpz)) hjd_coeff
    have hrel : j₁ * (p : ℤ) ^ (u + d) = j₂ * (p : ℤ) ^ v := by
      rw [pow_add, ← mul_assoc, ← hj_eq, hjd_eq]
    by_cases hv_le : v ≤ u + d
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hv_le
      have hj₂_eq : j₂ = j₁ * (p : ℤ) ^ k := by
        rw [hk, add_comm v k, pow_add, ← mul_assoc] at hrel
        exact (mul_right_cancel₀ (pow_ne_zero v hpz) hrel).symm
      have hk_le_dg : k ≤ dg := le_laurentPointDisp p hp hj₁0 hj₁_coeff (hj₂_eq ▸ hj₂_coeff)
      omega
    · omega
  omega

private lemma treeDisp_eq_add_one_of_finite {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} (hp : 2 ≤ p) {f g : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hfτ : (singSupp (by omega) f τ).Nonempty)
    (hfgτ : treeProj (by omega) τ f = mahlerDelta p (by omega) (treeProj (by omega) τ g))
    (hdisj_g : ¬ ((singSupp (by omega) g τ : Set Kˣ) ∩ mahlerCycle τ).Nonempty) :
    treeDisp hp f τ = treeDisp hp g τ + 1 := by
  classical
  have hp1 : 1 ≤ p := by omega
  let fτ := treeProj hp1 τ f
  let gτ := treeProj hp1 τ g
  have hpole_f : poleSet fτ = singSupp hp1 f τ := poleSet_treeProj hp1 τ f
  have hpole_g : poleSet gτ = singSupp hp1 g τ := poleSet_treeProj hp1 τ g
  have hgτ_ne : (singSupp hp1 g τ).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, ← hpole_g, poleSet_eq_empty_iff,
      treePart_of_isTreeRatFunc (isTreeRatFunc_treeProj hp1 τ g)] at hemp
    have hf0 : fτ = 0 := by
      change fτ = mahlerDelta p hp1 gτ at hfgτ
      change gτ = 0 at hemp
      rw [hfgτ, hemp, map_zero]
    obtain ⟨α, hα⟩ := hfτ
    rw [← hpole_f, hf0, poleSet_zero] at hα
    exact Finset.notMem_empty α hα
  have hdisj_f : ¬ ((singSupp hp1 f τ : Set Kˣ) ∩ mahlerCycle τ).Nonempty := by
    rintro ⟨γ, hγ_sing, hγ_cyc⟩
    have hγ_pole : γ ∈ poleSet fτ := hpole_f.symm ▸ hγ_sing
    change fτ = mahlerDelta p hp1 gτ at hfgτ
    rw [hfgτ, mahlerDelta_apply, sub_eq_add_neg, ← neg_one_smul K gτ] at hγ_pole
    rcases mem_poleSet_add hγ_pole with h1 | h2
    · rw [mem_poleSet_mahlerOp_iff, hpole_g] at h1
      exact hdisj_g ⟨γ ^ p, h1, by simpa using (pow_prime_pow_mem_mahlerCycle hγ_cyc 1).1⟩
    · rw [poleSet_smul (by norm_num : (-1 : K) ≠ 0), hpole_g] at h2
      exact hdisj_g ⟨γ, h2, hγ_cyc⟩
  obtain ⟨dg, hdg_ex, hdg_max, hdg_eq⟩ :=
    exists_max_treeDisp_of_disjoint_mahlerCycle hp hgτ_ne hdisj_g
  obtain ⟨df, hdf_ex, hdf_max, hdf_eq⟩ :=
    exists_max_treeDisp_of_disjoint_mahlerCycle hp hfτ hdisj_f
  rw [hdf_eq, hdg_eq]
  norm_cast
  have hle1 : dg + 1 ≤ df := by
    obtain ⟨α, hα, hαd⟩ := hdg_ex
    obtain ⟨γ, hγp⟩ := exists_unit_pow_eq hp1 α
    have hγ_not_g : γ ∉ singSupp hp1 g τ := by
      intro hγg
      have hpow_d1 : γ ^ (p ^ (dg + 1)) = α ^ (p ^ dg) := by rw [pow_succ', pow_mul, hγp]
      have hle := hdg_max γ hγg (dg + 1) (hpow_d1 ▸ hαd)
      omega
    have hγ_f : γ ∈ singSupp hp1 f τ := by
      rw [← hpole_f]
      have hγ_op : γ ∈ poleSet (mahlerOp p hp1 gτ) := by
        rw [mem_poleSet_mahlerOp_iff, hγp, hpole_g]; exact hα
      have hop_eq : mahlerOp p hp1 gτ = fτ + gτ := by
        change fτ = mahlerDelta p hp1 gτ at hfgτ
        rw [hfgτ, mahlerDelta_apply]; ring
      rw [hop_eq] at hγ_op
      rcases mem_poleSet_add hγ_op with h1 | h2
      · exact h1
      · rw [hpole_g] at h2; exact absurd h2 hγ_not_g
    have hαd_not_op : α ^ (p ^ dg) ∉ poleSet (mahlerOp p hp1 gτ) := by
      intro hop
      rw [mem_poleSet_mahlerOp_iff, hpole_g] at hop
      have hpow_d1 : α ^ (p ^ (dg + 1)) = (α ^ (p ^ dg)) ^ p := by rw [pow_succ, pow_mul]
      have hle := hdg_max α hα (dg + 1) (hpow_d1 ▸ hop)
      omega
    have hγd1_f : γ ^ (p ^ (dg + 1)) ∈ singSupp hp1 f τ := by
      have hpow_d1 : γ ^ (p ^ (dg + 1)) = α ^ (p ^ dg) := by rw [pow_succ', pow_mul, hγp]
      rw [hpow_d1, ← hpole_f]
      have hαd_g : α ^ (p ^ dg) ∈ poleSet gτ := hpole_g.symm ▸ hαd
      have hg_eq : gτ = mahlerOp p hp1 gτ + (-1 : K) • fτ := by
        change fτ = mahlerDelta p hp1 gτ at hfgτ
        rw [hfgτ, mahlerDelta_apply, neg_one_smul]; ring
      rw [hg_eq] at hαd_g
      rcases mem_poleSet_add hαd_g with h1 | h2
      · exact absurd h1 hαd_not_op
      · rwa [poleSet_smul (by norm_num : (-1 : K) ≠ 0)] at h2
    exact hdf_max γ hγ_f (dg + 1) hγd1_f
  have hle2 : df ≤ dg + 1 := by
    obtain ⟨β, hβ, hβdf⟩ := hdf_ex
    have hex_shift : ∀ x ∈ singSupp hp1 f τ,
        ∃ i : ℕ, i ≤ 1 ∧ x ^ (p ^ i) ∈ singSupp hp1 g τ := by
      intro x hx
      rw [← hpole_f] at hx
      change fτ = mahlerDelta p hp1 gτ at hfgτ
      rw [hfgτ, mahlerDelta_apply, sub_eq_add_neg, ← neg_one_smul K gτ] at hx
      rcases mem_poleSet_add hx with h1 | h2
      · rw [mem_poleSet_mahlerOp_iff, hpole_g] at h1
        exact ⟨1, le_rfl, by simpa using h1⟩
      · rw [poleSet_smul (by norm_num : (-1 : K) ≠ 0), hpole_g] at h2
        exact ⟨0, by omega, by simpa using h2⟩
    obtain ⟨i, hi, hβi⟩ := hex_shift β hβ
    obtain ⟨j, hj, hβdfj⟩ := hex_shift (β ^ (p ^ df)) hβdf
    by_cases hi_le : i ≤ df + j
    · have hpow_eq : (β ^ (p ^ i)) ^ (p ^ (df + j - i)) = β ^ (p ^ (df + j)) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi_le]
      have hpow_rhs : β ^ (p ^ (df + j)) = (β ^ (p ^ df)) ^ (p ^ j) := by rw [pow_add, pow_mul]
      have hle := hdg_max (β ^ (p ^ i)) hβi (df + j - i) ((hpow_eq.trans hpow_rhs) ▸ hβdfj)
      omega
    · omega
  omega

private lemma pfCoeff_mahlerOp_of_mem_mahlerCycle {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} (hp : 2 ≤ p) {g : RatFunc K} {τ : MahlerTree K p (by omega)}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) {m : ℕ} (hm1 : 1 ≤ m)
    (hm_max : ∀ δ ∈ mahlerCycle τ, poleOrder g δ ≤ m) :
    pfCoeff (mahlerOp p (by omega) g) γ m = mahlerCoeff p m m γ * pfCoeff g (γ ^ p) m := by
  classical
  have hp1 : 1 ≤ p := by omega
  have : NeZero p := ⟨by omega⟩
  let sys := canonicalCompatibleRoots K p hp
  have hζ_prim : IsPrimitiveRoot (sys.root 1) p := by simpa using sys.isPrimitiveRoot 1
  let ζU : Kˣ := sys.rootUnit hp1 1
  have hζU_pow : ζU ^ p = 1 := Units.ext (by simpa [ζU] using sys.root_pow_prime_pow_self 1)
  choose rootOf hrootOf using fun β : Kˣ ↦ exists_unit_pow_eq hp1 β
  have hroot_imp : ∀ (β : Kˣ) (i : ℕ), ζU ^ i * rootOf β = γ → β = γ ^ p := by
    intro β i hunit
    calc β = (rootOf β) ^ p := (hrootOf β).symm
      _ = (ζU ^ p) ^ i * (rootOf β) ^ p := by rw [hζU_pow, one_pow, one_mul]
      _ = (ζU ^ i * rootOf β) ^ p := by rw [← pow_mul, mul_comm p i, pow_mul, ← mul_pow]
      _ = γ ^ p := by rw [hunit]
  have hterm : ∀ (β : Kˣ) (r : ℕ), 1 ≤ r →
      pfCoeff (mahlerOp p hp1 ((RatFunc.X - RatFunc.C (β : K))⁻¹ ^ r)) γ m =
        ∑ i ∈ Finset.range p,
          if ζU ^ i * rootOf β = γ ∧ m ≤ r then mahlerCoeff p r m γ else 0 := by
    intro β r hr1
    rw [mahlerOp_inv_sub_pow_inv_eq hp sys hr1 (hrootOf β), pfCoeff_sum]
    simp_rw [pfCoeff_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hval : (sys.root 1 : K) ^ i * (rootOf β : K) = ((ζU ^ i * rootOf β : Kˣ) : K) := by
      simp [ζU]
    simp_rw [hval]
    by_cases hm_le : m ≤ r
    · rw [Finset.sum_eq_single m]
      · rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ hm1]
        split_ifs with h1 h2 h2
        · rw [h1.1]
        · exact absurd ⟨h1.1.symm, hm_le⟩ h2
        · exact absurd ⟨h2.1.symm, rfl⟩ h1
        · rfl
      · intro k hk hne
        rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hk).1]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hne.symm)
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨hm1, hm_le⟩) hnot
    · rw [Finset.sum_eq_zero]
      · exact (ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hm_le)).symm
      · intro k hk
        rw [pfCoeff_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hk).1]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd (h.2 ▸ (Finset.mem_Icc.mp hk).2) hm_le)
  rw [← pfCoeff_treePart, treePart_mahlerOp, eq_sum_pfCoeff g, map_sum, pfCoeff_sum]
  simp_rw [map_sum, map_mul, mahlerOp_C, ← RatFunc.smul_eq_C_mul, pfCoeff_sum, pfCoeff_smul]
  have hγp_cyc : γ ^ p ∈ mahlerCycle τ := by
    simpa using (pow_prime_pow_mem_mahlerCycle hγ 1).1
  by_cases hγp_pole : γ ^ p ∈ poleSet g
  · rw [Finset.sum_eq_single (γ ^ p)]
    · have hord_le : poleOrder g (γ ^ p) ≤ m := hm_max (γ ^ p) hγp_cyc
      by_cases hm_le_ord : m ≤ poleOrder g (γ ^ p)
      · have hm_eq_ord : poleOrder g (γ ^ p) = m := le_antisymm hord_le hm_le_ord
        rw [hm_eq_ord, Finset.sum_eq_single m]
        · rw [hterm (γ ^ p) m hm1]
          have hex_i : ∃! i, i ∈ Finset.range p ∧ ζU ^ i * rootOf (γ ^ p) = γ := by
            have hu : (γ * (rootOf (γ ^ p))⁻¹) ^ p = 1 := by
              rw [mul_pow, inv_pow, hrootOf (γ ^ p), _root_.mul_inv_cancel]
            have hpow_val : ((γ * (rootOf (γ ^ p))⁻¹ : Kˣ) : K) ^ p = 1 := by
              rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
            obtain ⟨i, hi_lt, hi_eq⟩ := hζ_prim.eq_pow_of_pow_eq_one hpow_val
            have hi_unit : ζU ^ i * rootOf (γ ^ p) = γ := by
              have hi_u : ζU ^ i = γ * (rootOf (γ ^ p))⁻¹ := Units.ext (by simpa [ζU] using hi_eq)
              rw [hi_u, inv_mul_cancel_right]
            refine ⟨i, ⟨Finset.mem_range.mpr hi_lt, hi_unit⟩, fun j ⟨hj_mem, hj_unit⟩ ↦ ?_⟩
            have hj_eq : (sys.root 1) ^ j = ((γ * (rootOf (γ ^ p))⁻¹ : Kˣ) : K) := by
              have hj_u : ζU ^ j = γ * (rootOf (γ ^ p))⁻¹ := eq_mul_inv_of_mul_eq hj_unit
              simpa [ζU] using congrArg Units.val hj_u
            exact hζ_prim.injOn_pow (Finset.mem_coe.mpr hj_mem)
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hi_lt)) (hj_eq.trans hi_eq.symm)
          obtain ⟨i₀, ⟨hi₀_mem, hi₀_eq⟩, hi₀_uniq⟩ := hex_i
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀_eq, mul_comm]
          · intro i hi hne
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hi₀_uniq i ⟨hi, h.1⟩) hne)]
          · intro hnot
            exact absurd hi₀_mem hnot
        · intro r hr hne
          have hr_mem := Finset.mem_Icc.mp hr
          rw [hterm (γ ^ p) r hr_mem.1, Finset.sum_eq_zero, mul_zero]
          intro i _
          exact ite_eq_right_iff.mpr (fun h ↦ absurd (le_antisymm hr_mem.2 h.2) hne)
        · intro hnot
          exact absurd (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩) hnot
      · rw [pfCoeff_eq_zero_of_poleOrder_lt (by omega), mul_zero]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_mem := Finset.mem_Icc.mp hr
        rw [hterm (γ ^ p) r hr_mem.1, Finset.sum_eq_zero, mul_zero]
        intro i _
        exact ite_eq_right_iff.mpr (fun h ↦ by omega)
    · intro β _ hne
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [hterm β r (Finset.mem_Icc.mp hr).1, Finset.sum_eq_zero, mul_zero]
      intro i _
      exact ite_eq_right_iff.mpr (fun h ↦ absurd (hroot_imp β i h.1) hne)
    · intro hnot
      exact absurd hγp_pole hnot
  · rw [pfCoeff_eq_zero_of_notMem_poleSet hγp_pole m, mul_zero]
    refine Finset.sum_eq_zero fun β hβ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
    rw [hterm β r (Finset.mem_Icc.mp hr).1, Finset.sum_eq_zero, mul_zero]
    intro i _
    exact ite_eq_right_iff.mpr (fun h ↦ absurd (hroot_imp β i h.1 ▸ hβ) hγp_pole)

private lemma treeDisp_eq_top_of_mahlerDelta_eq {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} (hp : 2 ≤ p) {f g : RatFunc K} {τ : MahlerTree K p (by omega)}
    (hfgτ : treeProj (by omega) τ f = mahlerDelta p (by omega) (treeProj (by omega) τ g))
    (htop_g : treeDisp hp g τ = ⊤) :
    treeDisp hp f τ = ⊤ := by
  classical
  have hp1 : 1 ≤ p := by omega
  let fτ := treeProj hp1 τ f
  let gτ := treeProj hp1 τ g
  have hpole_f : poleSet fτ = singSupp hp1 f τ := poleSet_treeProj hp1 τ f
  have hpole_g : poleSet gτ = singSupp hp1 g τ := poleSet_treeProj hp1 τ g
  rw [treeDisp_eq_top_iff] at htop_g ⊢
  by_contra hdisj_f
  let C_g := (singSupp hp1 g τ).filter (fun γ ↦ γ ∈ mahlerCycle τ)
  have hC_g_ne : C_g.Nonempty := by
    obtain ⟨γ, hγ1, hγ2⟩ := htop_g
    exact ⟨γ, Finset.mem_filter.mpr ⟨hγ1, hγ2⟩⟩
  let m := C_g.sup (poleOrder gτ)
  obtain ⟨γ₀, hγ₀_mem, hγ₀_ord⟩ := Finset.exists_mem_eq_sup C_g hC_g_ne (poleOrder gτ)
  rw [Finset.mem_filter] at hγ₀_mem
  have hγ₀_pole : γ₀ ∈ poleSet gτ := hpole_g.symm ▸ hγ₀_mem.1
  have hm1 : 1 ≤ m := by
    dsimp only [m]
    rw [hγ₀_ord]
    exact (poleOrder_pos_iff gτ γ₀).mpr hγ₀_pole
  have hcoeff₀_ne : pfCoeff gτ γ₀ m ≠ 0 := by
    dsimp only [m]
    rw [hγ₀_ord]
    exact pfCoeff_poleOrder_ne_zero_of_mem_poleSet hγ₀_pole
  have hm_max : ∀ δ ∈ mahlerCycle τ, poleOrder gτ δ ≤ m := by
    intro δ hδ
    by_cases hδ_pole : δ ∈ poleSet gτ
    · rw [hpole_g] at hδ_pole
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨hδ_pole, hδ⟩)
    · rw [(poleOrder_eq_zero_iff gτ δ).mpr hδ_pole]
      exact Nat.zero_le m
  have hstep : ∀ γ ∈ mahlerCycle τ,
      pfCoeff gτ γ m = mahlerCoeff p m m γ * pfCoeff gτ (γ ^ p) m := by
    intro γ hγ
    have hf_zero : pfCoeff fτ γ m = 0 :=
      pfCoeff_eq_zero_of_notMem_poleSet (fun hpole ↦ hdisj_f ⟨γ, hpole_f ▸ hpole, hγ⟩) m
    have hrel : pfCoeff fτ γ m = pfCoeff (mahlerOp p hp1 gτ) γ m - pfCoeff gτ γ m := by
      change fτ = mahlerDelta p hp1 gτ at hfgτ
      rw [hfgτ, mahlerDelta_apply, pfCoeff_sub]
    rw [hf_zero, pfCoeff_mahlerOp_of_mem_mahlerCycle hp hγ hm1 hm_max] at hrel
    exact (sub_eq_zero.mp hrel.symm).symm
  have hiter : ∀ n : ℕ,
      pfCoeff gτ γ₀ m =
        (((p : K) ^ m)⁻¹) ^ n * ((γ₀ : K) ^ ((m : ℤ) - (p ^ n * m : ℤ))) *
          pfCoeff gτ (γ₀ ^ (p ^ n)) m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hγn : γ₀ ^ (p ^ n) ∈ mahlerCycle τ := (pow_prime_pow_mem_mahlerCycle hγ₀_mem.2 n).1
      rw [ih, hstep (γ₀ ^ (p ^ n)) hγn, mahlerCoeff_self hp1 hm1]
      have hpow_alg :
          ((γ₀ : K) ^ ((m : ℤ) - (p ^ n * m : ℤ))) *
            (((γ₀ ^ (p ^ n) : Kˣ) : K) ^ ((m : ℤ) - (p * m : ℤ))) =
            ((γ₀ : K) ^ ((m : ℤ) - (p ^ (n + 1) * m : ℤ))) := by
        rw [Units.val_pow_eq_pow_val, ← zpow_natCast ((γ₀ : K)) (p ^ n), ← zpow_mul,
          ← zpow_add₀ γ₀.ne_zero]
        congr 1
        push_cast
        ring
      have hpow_succ : (γ₀ ^ (p ^ n)) ^ p = γ₀ ^ (p ^ (n + 1)) := by
        rw [← pow_mul, ← pow_succ]
      rw [hpow_succ]
      calc (((p : K) ^ m)⁻¹) ^ n * ((γ₀ : K) ^ ((m : ℤ) - (p ^ n * m : ℤ))) *
              (((p : K) ^ m)⁻¹ * (((γ₀ ^ (p ^ n) : Kˣ) : K) ^ ((m : ℤ) - (p * m : ℤ))) *
                pfCoeff gτ (γ₀ ^ (p ^ (n + 1))) m)
          = ((((p : K) ^ m)⁻¹) ^ n * ((p : K) ^ m)⁻¹) *
              (((γ₀ : K) ^ ((m : ℤ) - (p ^ n * m : ℤ))) *
                (((γ₀ ^ (p ^ n) : Kˣ) : K) ^ ((m : ℤ) - (p * m : ℤ)))) *
              pfCoeff gτ (γ₀ ^ (p ^ (n + 1))) m := by ring
        _ = (((p : K) ^ m)⁻¹) ^ (n + 1) * ((γ₀ : K) ^ ((m : ℤ) - (p ^ (n + 1) * m : ℤ))) *
              pfCoeff gτ (γ₀ ^ (p ^ (n + 1))) m := by rw [← pow_succ, hpow_alg]
  let e := cycleLength τ
  have he_pos : 1 ≤ e :=
    one_le_cycleLength_of_isTorsionTree hp
      ((isTorsionTree_iff_exists τ).mpr
        ⟨γ₀, (mem_mahlerCycle_iff_orderOf.mp hγ₀_mem.2).1,
          (mem_mahlerCycle_iff_orderOf.mp hγ₀_mem.2).2.1⟩)
  have hγ₀_e : γ₀ ^ (p ^ e) = γ₀ := pow_prime_pow_cycleLength_eq_self hγ₀_mem.2
  have hloop := hiter e
  rw [hγ₀_e] at hloop
  have hγ₀_zpow : ((γ₀ : K) ^ ((m : ℤ) - (p ^ e * m : ℤ))) = 1 := by
    have hunit : γ₀ ^ ((m : ℤ) - ((p ^ e * m : ℕ) : ℤ)) = 1 := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, pow_mul, hγ₀_e, _root_.mul_inv_cancel]
    have hval := congrArg Units.val hunit
    simpa [Units.val_zpow_eq_zpow_val] using hval
  rw [hγ₀_zpow, mul_one] at hloop
  have hp_pow_eq : (((p : K) ^ m)⁻¹) ^ e = 1 := by
    have hmul : (((p : K) ^ m)⁻¹) ^ e * pfCoeff gτ γ₀ m = 1 * pfCoeff gτ γ₀ m := by
      rw [one_mul]
      exact hloop.symm
    exact mul_right_cancel₀ hcoeff₀_ne hmul
  have hp_nat_ne : (p ^ m) ^ e ≠ 1 := by
    have hpm_ge : 2 ≤ p ^ m := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega) hm1)
    have hpme_ge : 2 ≤ (p ^ m) ^ e :=
      le_trans hpm_ge (by simpa using Nat.pow_le_pow_right (by omega) he_pos)
    omega
  have hp_K_ne : (((p : K) ^ m)⁻¹) ^ e ≠ 1 := by
    rw [inv_pow, inv_ne_one]
    exact_mod_cast hp_nat_ne
  exact hp_K_ne hp_pow_eq

/-- If `f = Δ(g)`, then `disp(f, pt) = disp(g, pt) + 1` for every `pt ∈ supp(f)`
(`prop:summable-dispersion`, second claim). -/
theorem mahlerDisp_eq_add_one_of_mahlerDelta_eq {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} (hp : 2 ≤ p) {f g : RatFunc K} (hfg : f = mahlerDelta p (by omega) g)
    {pt : MahlerPoint K p (by omega)} (hpt : pt ∈ mahlerSupp (by omega) f) :
    mahlerDisp hp f pt = mahlerDisp hp g pt + 1 := by
  have hp1 : 1 ≤ p := by omega
  cases pt with
  | none =>
    simp only [mahlerDisp_none]
    have hfL_ne : laurentPart f ≠ 0 := (mem_mahlerSupp_none_iff hp1 f).mp hpt
    have hfgL : laurentPart f = laurentMahlerDelta p (laurentPart g) :=
      ((mahlerDelta_eq_iff_laurent_and_tree hp1 f g).mp hfg).1
    rw [laurentPointDisp_eq_add_one_of_laurentMahlerDelta_eq hp hfL_ne hfgL]
    rfl
  | some τ =>
    simp only [mahlerDisp_some]
    have hfτ_ne : (singSupp hp1 f τ).Nonempty := (mem_mahlerSupp_some_iff hp1 f τ).mp hpt
    have hfgT : treePart f = mahlerDelta p hp1 (treePart g) :=
      ((mahlerDelta_eq_iff_laurent_and_tree hp1 f g).mp hfg).2
    have hfgτ : treeProj hp1 τ f = mahlerDelta p hp1 (treeProj hp1 τ g) :=
      (treePart_mahlerDelta_eq_iff_treeProj hp1 f g).mp hfgT τ
    by_cases hdisj_g : ((singSupp hp1 g τ : Set Kˣ) ∩ mahlerCycle τ).Nonempty
    · have htop_g : treeDisp hp g τ = ⊤ := (treeDisp_eq_top_iff hp g τ).mpr hdisj_g
      rw [treeDisp_eq_top_of_mahlerDelta_eq hp hfgτ htop_g, htop_g]
      rfl
    · exact treeDisp_eq_add_one_of_finite hp hfτ_ne hfgτ hdisj_g

/-- If `f ∈ K(x)` is Mahler summable, then `disp(f, pt) ≠ 0` for every `pt ∈ supp(f)`
(`cor:summable-dispersion`). -/
theorem mahlerDisp_ne_zero_of_isMahlerSummable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} (hp : 2 ≤ p) {f : RatFunc K} (hf : IsMahlerSummable p (by omega) f)
    {pt : MahlerPoint K p (by omega)} (hpt : pt ∈ mahlerSupp (by omega) f) :
    mahlerDisp hp f pt ≠ 0 := by
  rcases hf with ⟨g, rfl⟩
  rw [mahlerDisp_eq_add_one_of_mahlerDelta_eq hp rfl hpt]
  cases mahlerDisp hp g pt with
  | top => simp
  | coe d => simp

end SummableDispersion

attribute [nolint defsWithUnderscore]
  instDecidableEqMahlerTree instDecidableEqUnits MahlerPoint singSupp mahlerSupp treeSubspace
  treeProjFun treeProj treeDisp laurentPointDisp mahlerDisp

end Papers.arxiv_2202_09805
