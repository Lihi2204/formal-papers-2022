module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   and Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations",
   lipics-itcs-2022-48, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.lipics_itcs_2022_48.Tensor

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive

/-!
# Induced Matchings, Asymptotic Induced Matching Number, and Tightness

This module formalizes matchings, induced matchings, the induced matching number `Q_IM(Φ)`, the
asymptotic induced matching number `Q̃_IM(Φ)`, Fekete convergence, Lemma 33 (`Θ(H) ≤ Q̃_IM(Φ_H) ≤
Q̃(A_H)`), and Definition 34 (tightness) from Section 3.2 of *Larger Corner-Free Sets from
Combinatorial Degenerations* (LIPIcs ITCS 2022, 48).

## Main definitions

- `IsMatching`, `IsInducedMatching`, `inducedMatchingNum`: combinatorial matchings, induced
  matchings `D = Φ ∩ (D_1 × ⋯ × D_k)`, and `Q_IM(Φ)`.
- `suppProd`, `suppPow`: product `Φ × Ψ` and `n`-th tensor support power `Φ^{× n}`.
- `asympInducedMatchingNum`: `Q̃_IM(Φ) = sup_{n ≥ 1} Q_IM(Φ^{× n})^{1/n}`.
- `IsTight`: Strassen's tightness condition for `Φ ⊆ ∏ i, I i`.

## Main results

- `inducedMatchingNum_mul_le_prod`: `Q_IM(Φ) · Q_IM(Ψ) ≤ Q_IM(Φ × Ψ)`.
- `tendsto_asympInducedMatchingNum`: Fekete convergence `Q_IM(Φ^{× n})^{1/n} → Q̃_IM(Φ)`.
- `lemma33_shannonCapacity_le_asympInducedMatchingNum_le_asympSubrank`: Lemma 33,
  `Θ(H) ≤ Q̃_IM(Φ_H) ≤ Q̃(A_H)`.
-/

namespace Papers.lipics_itcs_2022_48

open Filter Topology

section Matchings

variable {k : ℕ} {I J : Fin k → Type*}

/-- A subset `D` of `∀ i, I i` is a matching if distinct elements differ in all `k` coordinates. -/
@[expose] public def IsMatching (D : Set (∀ i : Fin k, I i)) : Prop :=
  ∀ ⦃a⦄, a ∈ D → ∀ ⦃b⦄, b ∈ D → a ≠ b → ∀ i : Fin k, a i ≠ b i

/-- A finite set `D` is an induced matching of `Φ` if it is a matching contained in `Φ` such that
every `x ∈ Φ` whose coordinates all lie in the coordinate projections of `D` already belongs to
`D`: `D = Φ ∩ (D_0 × ⋯ × D_{k-1})`. -/
@[expose] public def IsInducedMatching (Φ : Set (∀ i : Fin k, I i))
    (D : Finset (∀ i : Fin k, I i)) : Prop :=
  IsMatching (D : Set (∀ i : Fin k, I i)) ∧
    (D : Set (∀ i : Fin k, I i)) ⊆ Φ ∧
    ∀ x ∈ Φ, (∀ i : Fin k, ∃ a ∈ D, a i = x i) → x ∈ D

public lemma isInducedMatching_empty (hk : 1 ≤ k) (Φ : Set (∀ i : Fin k, I i)) :
    IsInducedMatching Φ ∅ := by
  refine ⟨fun _ ha => (by simp at ha), by simp, fun x _ hx => ?_⟩
  obtain ⟨a, ha, _⟩ := hx ⟨0, hk⟩
  exact (Finset.notMem_empty _ ha).elim

public lemma isInducedMatching_singleton {Φ : Set (∀ i : Fin k, I i)} {a : ∀ i : Fin k, I i}
    (ha : a ∈ Φ) : IsInducedMatching Φ {a} := by
  refine ⟨fun x hx y hy hxy => ?_, ?_, fun x hx hproj => ?_⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · simpa using ha
  · simp only [Finset.mem_singleton] at hproj ⊢
    ext i
    obtain ⟨b, rfl, hbi⟩ := hproj i
    exact hbi.symm

public lemma IsMatching.card_le {D : Finset (∀ i : Fin k, I i)}
    (hD : IsMatching (D : Set (∀ i : Fin k, I i))) (j : Fin k) [Fintype (I j)] :
    D.card ≤ Fintype.card (I j) := by
  classical
  have hinj : Set.InjOn (fun a : ∀ i : Fin k, I i => a j) (D : Set (∀ i : Fin k, I i)) := by
    intro a ha b hb hab
    by_contra hne
    exact hD ha hb hne j hab
  calc D.card = (D.image fun a => a j).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (I j) := Finset.card_le_univ _

/-- Reindex an induced matching along leg equivalences `e i : I i ≃ J i`. -/
public lemma IsInducedMatching.image_equiv (e : ∀ i : Fin k, I i ≃ J i)
    {Φ : Set (∀ i : Fin k, I i)} {Ψ : Set (∀ i : Fin k, J i)}
    (hmap : ∀ x : ∀ i : Fin k, I i, (fun i => e i (x i)) ∈ Ψ ↔ x ∈ Φ)
    {D : Finset (∀ i : Fin k, I i)} (hD : IsInducedMatching Φ D) :
    let f : (∀ i : Fin k, I i) ≃ (∀ i : Fin k, J i) :=
      Equiv.piCongrRight e
    IsInducedMatching Ψ (D.map f.toEmbedding) := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ha _ hb hab i
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hne : a' ≠ b' := fun h => hab (congrArg f h)
    exact fun h => hD.1 ha' hb' hne i ((e i).injective h)
  · intro y hy
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact (hmap a).mpr (hD.2.1 ha)
  · intro y hy hproj
    let x : ∀ i : Fin k, I i := fun i => (e i).symm (y i)
    have hyfx : y = f x := by
      ext i; simp [f, x]
    have hxPhi : x ∈ Φ := by
      rw [← hmap x]
      convert hy using 1
      ext i; simp [x]
    have hxproj : ∀ i : Fin k, ∃ a ∈ D, a i = x i := by
      intro i
      obtain ⟨b, hb, hbi⟩ := hproj i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      refine ⟨a, ha, ?_⟩
      simp only [f, Equiv.piCongrRight_apply] at hbi
      exact (e i).eq_symm_apply.mpr hbi
    have hxD : x ∈ D := hD.2.2 x hxPhi hxproj
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨x, hxD, hyfx.symm⟩

/-- **Definition (Section 3.2)**: The induced matching number `Q_IM(Φ)` is the maximum cardinality
of an induced matching `D ⊆ Φ`. -/
@[expose] public noncomputable def inducedMatchingNum (Φ : Set (∀ i : Fin k, I i)) : ℕ :=
  sSup {r : ℕ | ∃ D : Finset (∀ i : Fin k, I i), IsInducedMatching Φ D ∧ D.card = r}

public lemma bddAbove_inducedMatchingNum_set [∀ i, Finite (I i)] (hk : 1 ≤ k)
    (Φ : Set (∀ i : Fin k, I i)) :
    BddAbove {r : ℕ | ∃ D : Finset (∀ i : Fin k, I i), IsInducedMatching Φ D ∧ D.card = r} := by
  let j0 : Fin k := ⟨0, hk⟩
  let _ := Fintype.ofFinite (I j0)
  refine ⟨Fintype.card (I j0), ?_⟩
  rintro r ⟨D, hD, rfl⟩
  exact hD.1.card_le j0

public lemma card_le_inducedMatchingNum [∀ i, Finite (I i)] (hk : 1 ≤ k)
    {Φ : Set (∀ i : Fin k, I i)} {D : Finset (∀ i : Fin k, I i)}
    (hD : IsInducedMatching Φ D) : D.card ≤ inducedMatchingNum Φ :=
  le_csSup (bddAbove_inducedMatchingNum_set hk Φ) ⟨D, hD, rfl⟩

public lemma exists_isInducedMatching_card_eq [∀ i, Finite (I i)] (hk : 1 ≤ k)
    (Φ : Set (∀ i : Fin k, I i)) :
    ∃ D : Finset (∀ i : Fin k, I i),
      IsInducedMatching Φ D ∧ D.card = inducedMatchingNum Φ := by
  have hne : {r : ℕ | ∃ D : Finset (∀ i : Fin k, I i),
      IsInducedMatching Φ D ∧ D.card = r}.Nonempty :=
    ⟨0, ∅, isInducedMatching_empty hk Φ, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_inducedMatchingNum_set hk Φ)

public lemma inducedMatchingNum_le_card (Φ : Set (∀ i : Fin k, I i)) (j : Fin k)
    [Fintype (I j)] : inducedMatchingNum Φ ≤ Fintype.card (I j) := by
  refine csSup_le' ?_
  rintro r ⟨D, hD, rfl⟩
  exact hD.1.card_le j

public lemma one_le_inducedMatchingNum_of_nonempty [∀ i, Finite (I i)] (hk : 1 ≤ k)
    {Φ : Set (∀ i : Fin k, I i)} (hΦ : Φ.Nonempty) : 1 ≤ inducedMatchingNum Φ := by
  obtain ⟨a, ha⟩ := hΦ
  have h := card_le_inducedMatchingNum hk (isInducedMatching_singleton ha)
  simpa using h

public lemma inducedMatchingNum_eq_zero_of_empty
    {Φ : Set (∀ i : Fin k, I i)} (hΦ : Φ = ∅) : inducedMatchingNum Φ = 0 := by
  subst hΦ
  have hle : inducedMatchingNum (∅ : Set (∀ i : Fin k, I i)) ≤ 0 := by
    refine csSup_le' ?_
    rintro r ⟨D, hD, rfl⟩
    have hD0 : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => hD.2.1 ha
    simp [hD0]
  exact Nat.le_zero.mp hle

public lemma inducedMatchingNum_eq_of_equiv [∀ i, Finite (I i)] [∀ i, Finite (J i)]
    (hk : 1 ≤ k) (e : ∀ i : Fin k, I i ≃ J i)
    {Φ : Set (∀ i : Fin k, I i)} {Ψ : Set (∀ i : Fin k, J i)}
    (hmap : ∀ x : ∀ i : Fin k, I i, (fun i => e i (x i)) ∈ Ψ ↔ x ∈ Φ) :
    inducedMatchingNum Φ = inducedMatchingNum Ψ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD, hDc⟩ := exists_isInducedMatching_card_eq hk Φ
    rw [← hDc]
    have hD' := hD.image_equiv e hmap
    simpa [Finset.card_map] using card_le_inducedMatchingNum hk hD'
  · obtain ⟨D, hD, hDc⟩ := exists_isInducedMatching_card_eq hk Ψ
    rw [← hDc]
    have hmap' : ∀ y : ∀ i : Fin k, J i, (fun i => (e i).symm (y i)) ∈ Φ ↔ y ∈ Ψ := by
      intro y
      have := (hmap (fun i => (e i).symm (y i))).symm
      convert this using 2
      ext i
      simp
    have hD' := hD.image_equiv (fun i => (e i).symm) hmap'
    simpa [Finset.card_map] using card_le_inducedMatchingNum hk hD'

/-- Product support `Φ × Ψ ⊆ ∏ i, (I i × J i)`. -/
@[expose] public def suppProd (Φ : Set (∀ i : Fin k, I i))
    (Ψ : Set (∀ i : Fin k, J i)) : Set (∀ i : Fin k, I i × J i) :=
  {p | (fun i => (p i).1) ∈ Φ ∧ (fun i => (p i).2) ∈ Ψ}

/-- `n`-th tensor power support `Φ^{× n} ⊆ ∏ i, (Fin n → I i)`. -/
@[expose] public def suppPow (Φ : Set (∀ i : Fin k, I i)) (n : ℕ) :
    Set (∀ i : Fin k, Fin n → I i) :=
  {x | ∀ t : Fin n, (fun i => x i t) ∈ Φ}

public lemma suppPow_support_eq_strongPow_support {V : Type*}
    (H : DirectedUniformHypergraph k V) (n : ℕ) :
    suppPow H.support n = (H.strongPow n).support := by
  ext x
  exact (H.mem_strongPow_support_iff n x).symm

public lemma IsInducedMatching.prod {Φ : Set (∀ i : Fin k, I i)} {Ψ : Set (∀ i : Fin k, J i)}
    {D₁ : Finset (∀ i : Fin k, I i)} {D₂ : Finset (∀ i : Fin k, J i)}
    (hD₁ : IsInducedMatching Φ D₁) (hD₂ : IsInducedMatching Ψ D₂) :
    let e : (∀ i : Fin k, I i) × (∀ i : Fin k, J i) ≃ (∀ i : Fin k, I i × J i) :=
      ⟨fun p i => (p.1 i, p.2 i), fun q => (fun i => (q i).1, fun i => (q i).2),
        fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    IsInducedMatching (suppProd Φ Ψ) ((D₁ ×ˢ D₂).map e.toEmbedding) := by
  classical
  intro e
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ha _ hb hab i
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe,
      Finset.mem_product] at ha hb
    obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, rfl⟩ := ha
    obtain ⟨⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, rfl⟩ := hb
    have hne : a₁ ≠ b₁ ∨ a₂ ≠ b₂ := by
      by_contra h
      push Not at h
      apply hab
      ext j
      · exact congrFun h.1 j
      · exact congrFun h.2 j
    intro heq
    have hf : a₁ i = b₁ i := congrArg Prod.fst heq
    have hs : a₂ i = b₂ i := congrArg Prod.snd heq
    rcases hne with h1 | h2
    · exact hD₁.1 ha₁ hb₁ h1 i hf
    · exact hD₂.1 ha₂ hb₂ h2 i hs
  · intro x hx
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe,
      Finset.mem_product] at hx
    obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, rfl⟩ := hx
    exact ⟨hD₁.2.1 ha₁, hD₂.2.1 ha₂⟩
  · intro x hx hproj
    let x₁ : ∀ i : Fin k, I i := fun i => (x i).1
    let x₂ : ∀ i : Fin k, J i := fun i => (x i).2
    have hx₁ : x₁ ∈ D₁ := by
      refine hD₁.2.2 x₁ hx.1 fun i => ?_
      obtain ⟨b, hb, hbi⟩ := hproj i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product] at hb
      obtain ⟨⟨a₁, a₂⟩, ⟨ha₁, _⟩, rfl⟩ := hb
      exact ⟨a₁, ha₁, congrArg Prod.fst hbi⟩
    have hx₂ : x₂ ∈ D₂ := by
      refine hD₂.2.2 x₂ hx.2 fun i => ?_
      obtain ⟨b, hb, hbi⟩ := hproj i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product] at hb
      obtain ⟨⟨a₁, a₂⟩, ⟨_, ha₂⟩, rfl⟩ := hb
      exact ⟨a₂, ha₂, congrArg Prod.snd hbi⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product]
    refine ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, ?_⟩
    ext i <;> rfl

public lemma inducedMatchingNum_mul_le_prod [∀ i, Finite (I i)] [∀ i, Finite (J i)]
    (hk : 1 ≤ k) (Φ : Set (∀ i : Fin k, I i)) (Ψ : Set (∀ i : Fin k, J i)) :
    inducedMatchingNum Φ * inducedMatchingNum Ψ ≤ inducedMatchingNum (suppProd Φ Ψ) := by
  obtain ⟨D₁, hD₁, hDc₁⟩ := exists_isInducedMatching_card_eq hk Φ
  obtain ⟨D₂, hD₂, hDc₂⟩ := exists_isInducedMatching_card_eq hk Ψ
  have hprod := hD₁.prod hD₂
  calc inducedMatchingNum Φ * inducedMatchingNum Ψ = D₁.card * D₂.card := by rw [hDc₁, hDc₂]
    _ = (D₁ ×ˢ D₂).card := (Finset.card_product D₁ D₂).symm
    _ = ((D₁ ×ˢ D₂).map _).card := (Finset.card_map _).symm
    _ ≤ inducedMatchingNum (suppProd Φ Ψ) := card_le_inducedMatchingNum hk hprod

public lemma inducedMatchingNum_suppPow_one [∀ i, Finite (I i)] (hk : 1 ≤ k)
    (Φ : Set (∀ i : Fin k, I i)) :
    inducedMatchingNum (suppPow Φ 1) = inducedMatchingNum Φ := by
  refine inducedMatchingNum_eq_of_equiv hk (fun i => Equiv.funUnique (Fin 1) (I i)) fun x => ?_
  simp only [suppPow, Set.mem_ofPred_eq]
  constructor
  · intro hx t
    rw [Fin.eq_zero t]
    exact hx
  · intro hx
    exact hx 0

public lemma inducedMatchingNum_suppPow_add [∀ i, Finite (I i)] (hk : 1 ≤ k)
    (Φ : Set (∀ i : Fin k, I i)) (m n : ℕ) :
    inducedMatchingNum (suppPow Φ m) * inducedMatchingNum (suppPow Φ n) ≤
      inducedMatchingNum (suppPow Φ (m + n)) := by
  have heqv : inducedMatchingNum (suppPow Φ (m + n)) =
      inducedMatchingNum (suppProd (suppPow Φ m) (suppPow Φ n)) := by
    let e : ∀ i : Fin k, (Fin (m + n) → I i) ≃ ((Fin m → I i) × (Fin n → I i)) := fun _ =>
      { toFun := fun g => (fun a => g (Fin.castAdd n a), fun b => g (Fin.natAdd m b))
        invFun := fun p => Fin.addCases p.1 p.2
        left_inv := fun g => by
          ext t
          refine Fin.addCases (fun a => by simp) (fun b => by simp) t
        right_inv := fun ⟨p₁, p₂⟩ => by ext t <;> simp }
    refine inducedMatchingNum_eq_of_equiv hk e fun x => ?_
    simp only [suppProd, suppPow, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hn⟩ t
      refine Fin.addCases (fun a => ?_) (fun b => ?_) t
      · exact hm a
      · exact hn b
    · intro h
      exact ⟨fun a => h (Fin.castAdd n a), fun b => h (Fin.natAdd m b)⟩
  rw [heqv]
  exact inducedMatchingNum_mul_le_prod hk (suppPow Φ m) (suppPow Φ n)

/-- **Definition (Section 3.2)**: Asymptotic induced matching number
`Q̃_IM(Φ) = sup_{n ≥ 1} Q_IM(Φ^{× n})^{1/n}`. -/
@[expose] public noncomputable def asympInducedMatchingNum (Φ : Set (∀ i : Fin k, I i)) : ℝ :=
  ⨆ n : ℕ, ((inducedMatchingNum (suppPow Φ (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹))

private lemma rpow_inv_succ_le_of_le_pow {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (n : ℕ)
    (h : a ≤ t ^ (n + 1)) : a ^ ((n + 1 : ℝ)⁻¹) ≤ t :=
  (Real.rpow_inv_le_iff_of_pos ha ht (by positivity)).2 (by exact_mod_cast h)

public lemma rpow_inducedMatchingNum_suppPow_le_card (Φ : Set (∀ i : Fin k, I i)) (j : Fin k)
    [Fintype (I j)] (n : ℕ) :
    ((inducedMatchingNum (suppPow Φ (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹)) ≤
      Fintype.card (I j) := by
  have hle : inducedMatchingNum (suppPow Φ (n + 1)) ≤ (Fintype.card (I j)) ^ (n + 1) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      inducedMatchingNum_le_card (suppPow Φ (n + 1)) j
  exact rpow_inv_succ_le_of_le_pow (Nat.cast_nonneg _) (Nat.cast_nonneg _) n
    (by exact_mod_cast hle)

public lemma bddAbove_range_rpow_inducedMatchingNum [∀ i, Finite (I i)] (hk : 1 ≤ k)
    (Φ : Set (∀ i : Fin k, I i)) :
    BddAbove (Set.range fun n : ℕ =>
      ((inducedMatchingNum (suppPow Φ (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹))) := by
  let j0 : Fin k := ⟨0, hk⟩
  let _ := Fintype.ofFinite (I j0)
  refine ⟨Fintype.card (I j0), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact rpow_inducedMatchingNum_suppPow_le_card Φ j0 n

public lemma rpow_inducedMatchingNum_suppPow_le_asymp [∀ i, Finite (I i)] (hk : 1 ≤ k)
    (Φ : Set (∀ i : Fin k, I i)) {n : ℕ} (hn : 1 ≤ n) :
    ((inducedMatchingNum (suppPow Φ n) : ℝ) ^ ((n : ℝ)⁻¹)) ≤ asympInducedMatchingNum Φ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.cast_add, Nat.cast_one]
  exact le_ciSup (bddAbove_range_rpow_inducedMatchingNum hk Φ) m

public lemma asympInducedMatchingNum_le_card (Φ : Set (∀ i : Fin k, I i)) (j : Fin k)
    [Fintype (I j)] :
    asympInducedMatchingNum Φ ≤ Fintype.card (I j) :=
  ciSup_le (rpow_inducedMatchingNum_suppPow_le_card Φ j)

public lemma asympInducedMatchingNum_eq_zero_of_empty
    {Φ : Set (∀ i : Fin k, I i)} (hΦ : Φ = ∅) : asympInducedMatchingNum Φ = 0 := by
  have him0 : ∀ n : ℕ, inducedMatchingNum (suppPow Φ (n + 1)) = 0 := by
    intro n
    apply inducedMatchingNum_eq_zero_of_empty
    ext x
    simp only [suppPow, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hx0 := h 0
    rw [hΦ] at hx0
    exact hx0
  have hz : ∀ n : ℕ,
      ((inducedMatchingNum (suppPow Φ (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹)) = 0 := fun n => by
    rw [him0 n, Nat.cast_zero, Real.zero_rpow (by positivity)]
  dsimp only [asympInducedMatchingNum]
  simp_rw [hz]
  simp

/-- **Fekete's lemma for the asymptotic induced matching number**:
`Q_IM(Φ^{× n})^{1/n} → Q̃_IM(Φ)` as `n → ∞`. -/
public theorem tendsto_asympInducedMatchingNum [∀ i, Finite (I i)] (hk : 1 ≤ k)
    (Φ : Set (∀ i : Fin k, I i)) :
    Tendsto (fun n : ℕ =>
        ((inducedMatchingNum (suppPow Φ (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹)))
      atTop (𝓝 (asympInducedMatchingNum Φ)) := by
  by_cases hΦ : Φ.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hΦ
    have hne_pow : ∀ n : ℕ, (suppPow Φ n).Nonempty := fun n =>
      ⟨fun i _ => a₀ i, fun _ => ha₀⟩
    have hpos_n : ∀ n : ℕ, 1 ≤ inducedMatchingNum (suppPow Φ n) := fun n =>
      one_le_inducedMatchingNum_of_nonempty hk (hne_pow n)
    set a : ℕ → ℝ := fun n => (inducedMatchingNum (suppPow Φ n) : ℝ) with ha
    have hapos : ∀ n, 0 < a n := fun n => Nat.cast_pos.2 (hpos_n n)
    set u : ℕ → ℝ := fun n => (a n)⁻¹ with hu
    have hsub : Submultiplicative u := fun m n => by
      simpa only [hu, ← mul_inv] using inv_anti₀ (mul_pos (hapos m) (hapos n))
        (by simpa only [ha, Nat.cast_mul] using
          (Nat.cast_le (α := ℝ)).2 (inducedMatchingNum_suppPow_add hk Φ m n))
    have hunn : ∀ n, 0 ≤ u n := fun n => (inv_pos.2 (hapos n)).le
    let j0 : Fin k := ⟨0, hk⟩
    let _ := Fintype.ofFinite (I j0)
    have hcard_pos : 0 < Fintype.card (I j0) := @Fintype.card_pos (I j0) _ ⟨a₀ j0⟩
    have hcardR : (0 : ℝ) < Fintype.card (I j0) := Nat.cast_pos.2 hcard_pos
    have hlow : (Fintype.card (I j0) : ℝ)⁻¹ ≤ hsub.lim := by
      change _ ≤ sInf _
      refine le_csInf (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 hn
      have hle_n : inducedMatchingNum (suppPow Φ n) ≤ (Fintype.card (I j0)) ^ n := by
        simpa only [Fintype.card_fun, Fintype.card_fin] using
          inducedMatchingNum_le_card (suppPow Φ n) j0
      have h1 : (Fintype.card (I j0) : ℝ)⁻¹ ^ n ≤ u n := by
        simpa only [hu, ha, inv_pow, Nat.cast_pow] using inv_anti₀ (hapos n)
          (Nat.cast_le.2 hle_n)
      calc (Fintype.card (I j0) : ℝ)⁻¹ = ((Fintype.card (I j0) : ℝ)⁻¹ ^ n) ^ (n : ℝ)⁻¹ :=
            (Real.pow_rpow_inv_natCast (by positivity) hn0).symm
        _ ≤ u n ^ (n : ℝ)⁻¹ := by gcongr
    have hLpos : 0 < hsub.lim := lt_of_lt_of_le (by positivity) hlow
    have hT : Tendsto (fun n => a n ^ (n : ℝ)⁻¹) atTop (𝓝 hsub.lim⁻¹) := by
      refine ((hsub.tendsto_lim hunn).inv₀ hLpos.ne').congr fun n => ?_
      simp only [hu, Real.inv_rpow (hapos n).le, inv_inv]
    have hT' : Tendsto (fun n : ℕ => a (n + 1) ^ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 hsub.lim⁻¹) := by
      have hT1 := (tendsto_add_atTop_iff_nat 1).2 hT
      simpa [Nat.cast_add, Nat.cast_one] using hT1
    have hS : asympInducedMatchingNum Φ = hsub.lim⁻¹ := by
      refine le_antisymm (ciSup_le fun n => ?_) (le_of_tendsto' hT' fun n => ?_)
      · simpa only [hu, Real.inv_rpow (Nat.cast_nonneg _), inv_inv, ha, Nat.cast_add,
          Nat.cast_one] using inv_anti₀ hLpos (hsub.lim_le_rpow hunn (Nat.add_one_ne_zero n))
      · have hle := rpow_inducedMatchingNum_suppPow_le_asymp hk Φ (Nat.succ_pos n)
        simpa [ha, Nat.cast_add, Nat.cast_one] using hle
    rw [hS]
    exact hT'
  · rw [Set.not_nonempty_iff_eq_empty] at hΦ
    rw [asympInducedMatchingNum_eq_zero_of_empty hΦ]
    refine tendsto_const_nhds.congr fun n => ?_
    have him0 : inducedMatchingNum (suppPow Φ (n + 1)) = 0 := by
      apply inducedMatchingNum_eq_zero_of_empty
      ext x
      simp only [suppPow, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hx0 := h 0
      rw [hΦ] at hx0
      exact hx0
    rw [him0, Nat.cast_zero, Real.zero_rpow (by positivity)]

end Matchings

section Lemma33

variable {k : ℕ} {V : Type*}

public lemma indepNum_le_inducedMatchingNum_support (hk : 1 ≤ k) [Finite V]
    (H : DirectedUniformHypergraph k V) :
    H.indepNum ≤ inducedMatchingNum H.support := by
  classical
  obtain ⟨S, hS, hSc⟩ := H.exists_isIndepSet_card_eq_indepNum
  let diag : V → (Fin k → V) := fun v _ => v
  have hdiag_inj : Function.Injective diag := fun v₁ v₂ h => congrFun h ⟨0, hk⟩
  let D : Finset (Fin k → V) := S.image diag
  have hD : IsInducedMatching H.support D := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ha _ hb hab i
      simp only [D, Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨v, _, rfl⟩ := ha
      obtain ⟨w, _, rfl⟩ := hb
      intro hvw
      apply hab
      ext _; exact hvw
    · intro x hx
      simp only [D, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨v, _, rfl⟩ := hx
      exact H.const_mem_support v
    · intro x hx hproj
      rcases hx with hxedge | ⟨v, hv⟩
      · exfalso
        have hall : ∀ i : Fin k, x i ∈ S := fun i => by
          obtain ⟨a, haD, hai⟩ := hproj i
          simp only [D, Finset.mem_image] at haD
          obtain ⟨v, hvS, rfl⟩ := haD
          rwa [← hai]
        obtain ⟨i, hi⟩ := hS x hxedge
        exact hi (hall i)
      · obtain ⟨a, haD, hai⟩ := hproj ⟨0, hk⟩
        simp only [D, Finset.mem_image] at haD
        obtain ⟨w, hwS, rfl⟩ := haD
        have hwv : w = v := hai.trans (hv ⟨0, hk⟩)
        have hxdiag : x = diag w := by
          ext i
          exact (hv i).trans hwv.symm
        rw [hxdiag]
        exact Finset.mem_image_of_mem diag hwS
  calc H.indepNum = S.card := hSc.symm
    _ = D.card := (Finset.card_image_of_injective S hdiag_inj).symm
    _ ≤ inducedMatchingNum H.support := card_le_inducedMatchingNum hk hD

public lemma shannonCapacity_le_asympInducedMatchingNum (hk : 1 ≤ k) [Finite V]
    (H : DirectedUniformHypergraph k V) :
    H.shannonCapacity ≤ asympInducedMatchingNum H.support := by
  refine ciSup_le fun n => ?_
  calc ((H.strongPow (n + 1)).indepNum : ℝ) ^ ((n + 1 : ℝ)⁻¹)
      ≤ ((inducedMatchingNum (H.strongPow (n + 1)).support : ℝ) ^ ((n + 1 : ℝ)⁻¹)) := by
        gcongr
        exact_mod_cast indepNum_le_inducedMatchingNum_support hk (H.strongPow (n + 1))
    _ = ((inducedMatchingNum (suppPow H.support (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹)) := by
        rw [suppPow_support_eq_strongPow_support]
    _ ≤ asympInducedMatchingNum H.support := by
        simpa [Nat.cast_add, Nat.cast_one] using
          rpow_inducedMatchingNum_suppPow_le_asymp hk H.support (Nat.succ_pos n)

public lemma inducedMatchingNum_le_subrank (K : Type*) [Field K] (hk : 2 ≤ k)
    {I : Fin k → Type*} [∀ i, Fintype (I i)] (f : KTensor K I) :
    inducedMatchingNum (KTensor.support f) ≤ f.subrank := by
  classical
  obtain ⟨D, hD, hDc⟩ := exists_isInducedMatching_card_eq (by omega) (KTensor.support f)
  rw [← hDc]
  let e : Fin D.card ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let j0 : Fin k := ⟨0, by omega⟩
  have hres : KTensor.IsRestriction (KTensor.unitTensor K k D.card) f := by
    refine ⟨fun i => Matrix.of fun a x =>
      if x = (e a).1 i then (if i = j0 then (f (e a).1)⁻¹ else 1) else 0, ?_⟩
    funext b
    rw [KTensor.restrict_apply]
    simp only [Matrix.of_apply]
    let y₀ : ∀ i : Fin k, I i := fun i => (e (b i)).1 i
    have hy₀ : ∀ y : ∀ i : Fin k, I i, y ≠ y₀ →
        (∏ i : Fin k, if y i = (e (b i)).1 i then
          (if i = j0 then (f (e (b i)).1)⁻¹ else (1 : K)) else 0) * f y = 0 := by
      intro y hy
      have hex : ∃ i : Fin k, y i ≠ (e (b i)).1 i := by
        by_contra h
        push Not at h
        exact hy (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul]
    rw [Finset.sum_eq_single y₀ (fun y _ hy => hy₀ y hy)
      (fun h => absurd (Finset.mem_univ y₀) h)]
    by_cases hdiag : ∃ a : Fin D.card, b = (fun _ => a)
    · obtain ⟨a, rfl⟩ := hdiag
      rw [KTensor.unitTensor_apply_const]
      have hy₀_eq : y₀ = (e a).1 := rfl
      rw [hy₀_eq]
      have hprod : (∏ i : Fin k, if (e a).1 i = (e a).1 i then
          (if i = j0 then (f (e a).1)⁻¹ else (1 : K)) else 0) = (f (e a).1)⁻¹ := by
        simp only [ite_true, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      have hfne : f (e a).1 ≠ 0 := hD.2.1 (e a).2
      rw [hprod, inv_mul_cancel₀ hfne]
    · have hu0 : KTensor.unitTensor K k D.card b = 0 :=
        KTensor.unitTensor_apply_eq_zero_of_not_const (K := K) k D.card hdiag
      rw [hu0]
      by_cases hfy0 : f y₀ = 0
      · rw [hfy0, mul_zero]
      · exfalso
        have hy₀_supp : y₀ ∈ KTensor.support f := hfy0
        have hy₀_proj : ∀ i : Fin k, ∃ a ∈ D, a i = y₀ i := fun i =>
          ⟨(e (b i)).1, (e (b i)).2, rfl⟩
        have hy₀_D : y₀ ∈ D := hD.2.2 y₀ hy₀_supp hy₀_proj
        let c : Fin D.card := e.symm ⟨y₀, hy₀_D⟩
        apply hdiag
        refine ⟨c, funext fun i => ?_⟩
        by_contra hbi
        have hne : (e (b i)).1 ≠ (e c).1 := fun h => hbi (e.injective (Subtype.ext h))
        have heq_coord : (e (b i)).1 i = (e c).1 i := by
          change y₀ i = (e (e.symm ⟨y₀, hy₀_D⟩)).1 i
          simp
        exact hD.1 (e (b i)).2 (e c).2 hne i heq_coord
  exact KTensor.isRestriction_unitTensor_of_le hk hres

public lemma adjTensor_support_eq_support (K : Type*) [Zero K] [One K] [NeZero (1 : K)]
    (H : DirectedUniformHypergraph k V) :
    KTensor.support (H.adjTensor K : KTensor K (fun _ => V)) = H.support := by
  ext e
  exact H.adjTensor_ne_zero_iff e

public lemma adjTensor_tpow_eq_adjTensor_strongPow (K : Type*) [CommSemiring K]
    (H : DirectedUniformHypergraph k V) (n : ℕ) :
    KTensor.tpow (H.adjTensor K : KTensor K (fun _ => V)) n = (H.strongPow n).adjTensor K := by
  classical
  funext x
  rw [KTensor.tpow_apply, DirectedUniformHypergraph.adjTensor_apply_eq_ite]
  simp_rw [DirectedUniformHypergraph.adjTensor_apply_eq_ite]
  by_cases hx : x ∈ (H.strongPow n).support
  · have hall : ∀ t : Fin n, (fun i => x i t) ∈ H.support :=
      (H.mem_strongPow_support_iff n x).mp hx
    have hprod : (∏ t : Fin n, if (fun i => x i t) ∈ H.support then (1 : K) else 0) = 1 := by
      refine Finset.prod_eq_one fun t _ => ?_
      exact ite_eq_left_iff.mpr fun h => absurd (hall t) h
    rw [hprod]
    exact (ite_eq_left_iff.mpr fun h => absurd hx h).symm
  · have hex : ∃ t₀ : Fin n, (fun i => x i t₀) ∉ H.support := by
      by_contra h
      push Not at h
      exact hx ((H.mem_strongPow_support_iff n x).mpr h)
    obtain ⟨t₀, ht₀⟩ := hex
    have hprod : (∏ t : Fin n, if (fun i => x i t) ∈ H.support then (1 : K) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      exact ite_eq_right_iff.mpr fun h => absurd h ht₀
    rw [hprod]
    exact (ite_eq_right_iff.mpr fun h => absurd h hx).symm

public lemma asympInducedMatchingNum_le_asympSubrank (K : Type*) [Field K] (hk : 2 ≤ k)
    [Fintype V] (H : DirectedUniformHypergraph k V) :
    asympInducedMatchingNum H.support ≤
      KTensor.asympSubrank (H.adjTensor K : KTensor K (fun _ => V)) := by
  refine ciSup_le fun n => ?_
  have hsupp : suppPow H.support (n + 1) =
      KTensor.support (KTensor.tpow (H.adjTensor K : KTensor K (fun _ => V)) (n + 1)) := by
    rw [adjTensor_tpow_eq_adjTensor_strongPow, adjTensor_support_eq_support,
      suppPow_support_eq_strongPow_support]
  calc ((inducedMatchingNum (suppPow H.support (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹))
      = ((inducedMatchingNum (KTensor.support
            (KTensor.tpow (H.adjTensor K : KTensor K (fun _ => V)) (n + 1))) : ℝ) ^
          ((n + 1 : ℝ)⁻¹)) := by rw [hsupp]
    _ ≤ ((KTensor.subrank
            (KTensor.tpow (H.adjTensor K : KTensor K (fun _ => V)) (n + 1)) : ℝ) ^
          ((n + 1 : ℝ)⁻¹)) := by
        gcongr
        exact_mod_cast inducedMatchingNum_le_subrank K hk
          (KTensor.tpow (H.adjTensor K : KTensor K (fun _ => V)) (n + 1))
    _ ≤ KTensor.asympSubrank (H.adjTensor K : KTensor K (fun _ => V)) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          KTensor.rpow_subrank_tpow_le_asympSubrank hk
            (H.adjTensor K : KTensor K (fun _ => V)) (Nat.succ_pos n)

/-- **Lemma 33**: For a directed `k`-uniform hypergraph `H` (`k ≥ 2`) on a finite vertex set and
any field `K`, `Θ(H) ≤ Q̃_IM(Φ_H) ≤ Q̃(A_H)`. -/
public theorem lemma33_shannonCapacity_le_asympInducedMatchingNum_le_asympSubrank
    (K : Type*) [Field K] (hk : 2 ≤ k) [Fintype V] (H : DirectedUniformHypergraph k V) :
    H.shannonCapacity ≤ asympInducedMatchingNum H.support ∧
      asympInducedMatchingNum H.support ≤
        KTensor.asympSubrank (H.adjTensor K : KTensor K (fun _ => V)) :=
  ⟨shannonCapacity_le_asympInducedMatchingNum (by omega) H,
    asympInducedMatchingNum_le_asympSubrank K hk H⟩

end Lemma33

section Tightness

variable {k : ℕ} {I : Fin k → Type*}

/-- **Definition 34 (Strassen)**: A subset `Φ ⊆ ∏ i, I i` is *tight* if there exist injective maps
`u i : I i → ℤ` for each `i : Fin k` such that `∑ i, u i (a i) = 0` for all `a ∈ Φ`. -/
@[expose] public def IsTight (Φ : Set (∀ i : Fin k, I i)) : Prop :=
  ∃ u : ∀ i : Fin k, I i → ℤ, (∀ i : Fin k, Function.Injective (u i)) ∧
    ∀ a ∈ Φ, ∑ i : Fin k, u i (a i) = 0

end Tightness

end Papers.lipics_itcs_2022_48
