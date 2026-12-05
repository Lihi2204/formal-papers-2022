module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Kengo Miyamoto,
   "Automorphism Shuffles for Graphs and Hypergraphs and Its Applications", arXiv:2205.04774
   (v1), https://arxiv.org/abs/2205.04774, DOI: https://doi.org/10.1587/transfun.2022CIP0020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Preliminaries: Shuffles, Independence, and Directed Multigraphs

Formalization of the preliminaries for card-based graph shuffle protocols:
1. Card permutation actions (`permAction`), uniform distributions (`uniformFinsetPMF`,
   `uniformFintypePMF`, `uniformSubgroupPMF`), uniform closed shuffles (`IsUniformClosedShuffle`),
   and pile-scramble shuffles (`pileScramblePMF`, `pileScrambleCardPMF`).
2. Generalized pile-scramble protocols: `piPMF`, `fiberPermSubgroup`, `fiberPermSubgroupEquivPi`,
   `card_fiberPermSubgroup`, `genPileScramblePMF`, class counts, and the five-pile illustration.
3. Discrete stochastic independence (`AreIndependentPMF`), `areIndependentPMF_iff_indepFun`, and
   `uniform_and_indep_of_trace_equivariant`.
4. Finite directed multigraphs (`Quiver V`), degrees, handshaking, `quiverEquivTrans`,
   `QuiverIso₀`, `QuiverAut₀`, `inDegreeSubgroup`, `outDegreeSubgroup`, `graphShufflePMF`, and
   protocol correctness and security (`IsCorrectProtocol`, `IsSecureProtocol`).

## Main declarations

* `permAction`, `uniformFinsetPMF`, `uniformFintypePMF`, `uniformSubgroupPMF`,
  `IsUniformClosedShuffle`, `pileScramblePMF`, `pileScrambleCardPMF`,
  `pileScramblePMF_eq_uniformSubgroupPMF`.
* `fiberPermSubgroup`, `fiberPermSubgroupEquivPi`, `card_fiberPermSubgroup`,
  `genPileScramblePMF`, `genPileScramblePMF_eq_uniformSubgroupPMF`, `genPileScrambleClassCount`,
  `genPileScrambleNontrivialCount`, `example2_1_sizes`, `card_fiberPermSubgroup_example2_1`.
* `AreIndependentPMF`, `areIndependentPMF_iff_indepFun`,
  `uniform_and_indep_of_trace_equivariant`.
* `outDegree`, `inDegree`, `edgeCount`, `sum_outDegree_eq_edgeCount`,
  `sum_inDegree_eq_edgeCount`, `quiverEquivTrans`, `QuiverIso₀`, `QuiverAut₀`,
  `inDegreeSubgroup`, `outDegreeSubgroup`,
  `quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup`, `graphShufflePMF`,
  `IsCorrectProtocol`, `IsSecureProtocol`.

## Source correspondence

* `01_Introduction.tex`: uniform closed shuffles.
* `02_Preliminaries.tex`: pile-scramble shuffles, generalized
  pile-scramble protocols, directed multigraphs, graph shuffles, and correctness/security.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_04774

/-! ### 1. Card actions and uniform shuffles -/

section CardAction

/-- Left permutation action on card sequences: permutation `π` moves the card at `v` to `π v`, so
the resulting sequence has `x (π.symm v)` at position `v`. -/
def permAction {V Card : Type*} (π : Equiv.Perm V) (x : V → Card) : V → Card :=
  fun v ↦ x (π.symm v)

lemma permAction_def {V Card : Type*} (π : Equiv.Perm V) (x : V → Card) :
    permAction π x = fun v ↦ x (π.symm v) := rfl

@[simp, grind =] theorem permAction_apply {V Card : Type*} (π : Equiv.Perm V) (x : V → Card)
    (v : V) : permAction π x v = x (π.symm v) := rfl

@[simp, grind =] theorem permAction_one {V Card : Type*} (x : V → Card) :
    permAction (1 : Equiv.Perm V) x = x := rfl

@[simp, grind =] theorem permAction_mul {V Card : Type*} (π₁ π₂ : Equiv.Perm V) (x : V → Card) :
    permAction (π₁ * π₂) x = permAction π₁ (permAction π₂ x) := rfl

@[simp] theorem permAction_inv_permAction {V Card : Type*} (π : Equiv.Perm V) (x : V → Card) :
    permAction π⁻¹ (permAction π x) = x := by
  rw [← permAction_mul, inv_mul_cancel, permAction_one]

@[simp] theorem permAction_permAction_inv {V Card : Type*} (π : Equiv.Perm V) (x : V → Card) :
    permAction π (permAction π⁻¹ x) = x := by
  rw [← permAction_mul, mul_inv_cancel, permAction_one]

end CardAction

section UniformPMF

/-- Uniform probability mass function supported on a nonempty finite set `s`. -/
def uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s ?_ ?_
  · have hsum : ∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) =
        ∑ _ ∈ s, (s.card : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl fun a ha ↦ by simp [ha]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)
  · intro a ha; simp [ha]

theorem uniformFinsetPMF_apply_of_mem {α : Type*} {s : Finset α} (hs : s.Nonempty) {a : α}
    (ha : a ∈ s) : uniformFinsetPMF s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  classical
  change (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = (s.card : ℝ≥0∞)⁻¹; simp [ha]

theorem uniformFinsetPMF_apply_of_notMem {α : Type*} {s : Finset α} (hs : s.Nonempty) {a : α}
    (ha : a ∉ s) : uniformFinsetPMF s hs a = 0 := by
  classical
  change (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) = 0; simp [ha]

@[simp] theorem uniformFinsetPMF_apply {α : Type*} (s : Finset α) (hs : s.Nonempty) (a : α)
    [Decidable (a ∈ s)] :
    uniformFinsetPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  by_cases ha : a ∈ s
  · simp [ha, uniformFinsetPMF_apply_of_mem hs ha]
  · simp [ha, uniformFinsetPMF_apply_of_notMem hs ha]

@[simp] theorem support_uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    (uniformFinsetPMF s hs).support = (s : Set α) := by
  ext a; simp only [PMF.mem_support_iff, Finset.mem_coe]
  by_cases ha : a ∈ s
  · simp [ha, uniformFinsetPMF_apply_of_mem hs ha, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]
  · simp [ha, uniformFinsetPMF_apply_of_notMem hs ha]

theorem mem_support_uniformFinsetPMF_iff {α : Type*} (s : Finset α) (hs : s.Nonempty) (a : α) :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by simp

/-- Uniform probability mass function on a nonempty finite type `α`. -/
def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (ENNReal.natCast_ne_top _)

@[simp] theorem uniformFintypePMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformFintypePMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

@[simp] theorem support_uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] :
    (uniformFintypePMF α).support = Set.univ := by
  ext a; simp [PMF.mem_support_iff, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]

/-- Pushing forward a uniform distribution along an equivalence yields the uniform distribution on
the target finite type. -/
theorem uniformFintypePMF_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] (e : α ≃ β) : (uniformFintypePMF α).map e = uniformFintypePMF β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha; have hne : b ≠ e a := fun h ↦ ha (e.symm_apply_eq.mpr h).symm; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem uniformFintypePMF_map_apply {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq α]
    (f : Ω → α) (a : α) :
    (uniformFintypePMF Ω).map f a =
      ((Finset.univ.filter fun ω ↦ f ω = a).card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  symm
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [uniformFintypePMF_apply]
  split_ifs <;> simp_all [eq_comm]

/-- Uniform probability mass function on a subgroup `H ≤ Equiv.Perm V`, supported on `H` (always
nonempty via `1 ∈ H`). -/
def uniformSubgroupPMF {V : Type*} [Fintype V] (H : Subgroup (Equiv.Perm V)) :
    PMF (Equiv.Perm V) := by
  classical
  have _ := Fintype.ofFinite H
  have _ : Nonempty H := ⟨⟨1, H.one_mem⟩⟩
  exact (uniformFintypePMF H).map Subtype.val

private theorem map_subtype_uniformFintypePMF_apply_mem {V : Type*} {H : Subgroup (Equiv.Perm V)}
    [Fintype H] [Nonempty H] {π : Equiv.Perm V} (hπ : π ∈ H) :
    ((uniformFintypePMF H).map Subtype.val) π = (Nat.card H : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (⟨π, hπ⟩ : H)]
  · simp [Nat.card_eq_fintype_card]
  · intro x _ hx; have hne : π ≠ x.1 := fun h ↦ hx (Subtype.ext h.symm); simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem map_subtype_uniformFintypePMF_apply_notMem {V : Type*}
    {H : Subgroup (Equiv.Perm V)} [Fintype H] [Nonempty H] {π : Equiv.Perm V} (hπ : π ∉ H) :
    ((uniformFintypePMF H).map Subtype.val) π = 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hne : π ≠ x.1 := fun h ↦ hπ (h ▸ x.2); simp [hne]

theorem uniformSubgroupPMF_apply_of_mem {V : Type*} [Fintype V] {H : Subgroup (Equiv.Perm V)}
    {π : Equiv.Perm V} (hπ : π ∈ H) : uniformSubgroupPMF H π = (Nat.card H : ℝ≥0∞)⁻¹ := by
  classical
  let _ := Fintype.ofFinite H; have _ : Nonempty H := ⟨⟨1, H.one_mem⟩⟩
  exact map_subtype_uniformFintypePMF_apply_mem hπ

theorem uniformSubgroupPMF_apply_of_notMem {V : Type*} [Fintype V] {H : Subgroup (Equiv.Perm V)}
    {π : Equiv.Perm V} (hπ : π ∉ H) : uniformSubgroupPMF H π = 0 := by
  classical
  let _ := Fintype.ofFinite H; have _ : Nonempty H := ⟨⟨1, H.one_mem⟩⟩
  exact map_subtype_uniformFintypePMF_apply_notMem hπ

@[simp] theorem uniformSubgroupPMF_apply {V : Type*} [Fintype V] (H : Subgroup (Equiv.Perm V))
    (π : Equiv.Perm V) [Decidable (π ∈ H)] :
    uniformSubgroupPMF H π = if π ∈ H then (Nat.card H : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hπ : π ∈ H
  · simp [hπ, uniformSubgroupPMF_apply_of_mem hπ]
  · simp [hπ, uniformSubgroupPMF_apply_of_notMem hπ]

@[simp] theorem support_uniformSubgroupPMF {V : Type*} [Fintype V] (H : Subgroup (Equiv.Perm V)) :
    (uniformSubgroupPMF H).support = (H : Set (Equiv.Perm V)) := by
  classical
  ext π; simp only [PMF.mem_support_iff, SetLike.mem_coe]
  by_cases hπ : π ∈ H
  · simp [hπ, uniformSubgroupPMF_apply_of_mem hπ, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]
  · simp [hπ, uniformSubgroupPMF_apply_of_notMem hπ]

theorem mem_support_uniformSubgroupPMF_iff {V : Type*} [Fintype V] (H : Subgroup (Equiv.Perm V))
    (π : Equiv.Perm V) : π ∈ (uniformSubgroupPMF H).support ↔ π ∈ H := by simp

theorem map_subtype_uniformFintypePMF {V : Type*} [Fintype V]
    (H : Subgroup (Equiv.Perm V)) [Fintype H] :
    (uniformFintypePMF H).map Subtype.val = uniformSubgroupPMF H := by
  have _ : Nonempty H := ⟨⟨1, H.one_mem⟩⟩
  ext π
  by_cases hπ : π ∈ H
  · rw [map_subtype_uniformFintypePMF_apply_mem hπ, uniformSubgroupPMF_apply_of_mem hπ]
  · rw [map_subtype_uniformFintypePMF_apply_notMem hπ, uniformSubgroupPMF_apply_of_notMem hπ]

theorem uniformSubgroupPMF_top (V : Type*) [Fintype V] [DecidableEq V] :
    uniformSubgroupPMF (⊤ : Subgroup (Equiv.Perm V)) = uniformFintypePMF (Equiv.Perm V) := by
  let _ : DecidablePred (· ∈ (⊤ : Subgroup (Equiv.Perm V))) := fun _ ↦ isTrue (Subgroup.mem_top _)
  rw [← map_subtype_uniformFintypePMF (⊤ : Subgroup (Equiv.Perm V))]
  exact uniformFintypePMF_map_equiv Subgroup.topEquiv.toEquiv

/-- A distribution `μ` on `Equiv.Perm V` is a *uniform closed shuffle* over `H` if it equals
the uniform distribution on `H`. -/
def IsUniformClosedShuffle {V : Type*} [Fintype V] (μ : PMF (Equiv.Perm V))
    (H : Subgroup (Equiv.Perm V)) : Prop := μ = uniformSubgroupPMF H

lemma isUniformClosedShuffle_def {V : Type*} [Fintype V] (μ : PMF (Equiv.Perm V))
    (H : Subgroup (Equiv.Perm V)) : IsUniformClosedShuffle μ H = (μ = uniformSubgroupPMF H) := rfl

@[simp, grind =] theorem isUniformClosedShuffle_iff {V : Type*} [Fintype V]
    (μ : PMF (Equiv.Perm V)) (H : Subgroup (Equiv.Perm V)) :
    IsUniformClosedShuffle μ H ↔ μ = uniformSubgroupPMF H := Iff.rfl

/-- Permutation distribution of an `(n, m)`-pile-scramble shuffle: uniform on `Equiv.Perm (Fin n)`.
-/
def pileScramblePMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) := uniformFintypePMF (Equiv.Perm (Fin n))

/-- Card-sequence distribution produced by applying an `(n, m)`-pile-scramble shuffle to `n`
piles of `m` cards. -/
def pileScrambleCardPMF (n m : ℕ) {Card : Type*} (piles : Fin n → Fin m → Card) :
    PMF (Fin n → Fin m → Card) := (pileScramblePMF n).map (fun π ↦ permAction π piles)

theorem pileScramblePMF_eq_uniformSubgroupPMF (n : ℕ) :
    pileScramblePMF n = uniformSubgroupPMF (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
  (uniformSubgroupPMF_top (Fin n)).symm

theorem isUniformClosedShuffle_pileScramblePMF (n : ℕ) :
    IsUniformClosedShuffle (pileScramblePMF n) ⊤ := pileScramblePMF_eq_uniformSubgroupPMF n

end UniformPMF

/-! ### 2. Generalized pile-scramble protocol -/

section GeneralizedPileScramble

/-- Independent product of probability mass functions over a finite index type. -/
def piPMF {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  PMF.ofFintype (fun f ↦ ∏ i, p i (f i)) <| by
    have hprod : (∑ f : ∀ i, α i, ∏ i, p i (f i)) = ∏ i, ∑ a : α i, p i a :=
      (Fintype.prod_sum fun i a ↦ p i a).symm
    have hsum : ∀ i, ∑ a : α i, p i a = 1 := fun i ↦
      (tsum_fintype fun a ↦ p i a).symm.trans (p i).tsum_coe
    simp [hprod, hsum]

@[simp] theorem piPMF_apply {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i) : piPMF p f = ∏ i, p i (f i) := rfl

theorem piPMF_uniformFintypePMF {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] :
    piPMF (fun i ↦ uniformFintypePMF (α i)) = uniformFintypePMF (∀ i, α i) := by
  ext f; rw [piPMF_apply, uniformFintypePMF_apply, Fintype.card_pi]
  simp only [uniformFintypePMF_apply]
  have hprod : ∀ s : Finset ι,
      ∏ i ∈ s, (Fintype.card (α i) : ℝ≥0∞)⁻¹ = (∏ i ∈ s, (Fintype.card (α i) : ℝ≥0∞))⁻¹ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ih,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
  rw [hprod Finset.univ, Nat.cast_prod]

/-- Subgroup of permutations preserving a pile-size function `sz : V → ℕ`. -/
def fiberPermSubgroup {V : Type*} (sz : V → ℕ) : Subgroup (Equiv.Perm V) where
  carrier := {π | ∀ v, sz (π v) = sz v}
  mul_mem' h₁ h₂ v := (h₁ _).trans (h₂ v)
  one_mem' _ := rfl
  inv_mem' {π} h v := by
    have hv := h (π.symm v); simp only [Equiv.apply_symm_apply] at hv; exact hv.symm

lemma fiberPermSubgroup_def {V : Type*} (sz : V → ℕ) :
    (fiberPermSubgroup sz : Set (Equiv.Perm V)) = {π | ∀ v, sz (π v) = sz v} := rfl

@[simp, grind =] theorem mem_fiberPermSubgroup {V : Type*} (sz : V → ℕ)
    (π : Equiv.Perm V) : π ∈ fiberPermSubgroup sz ↔ ∀ v, sz (π v) = sz v := Iff.rfl

instance instDecidablePredMemFiberPermSubgroup {V : Type*} [Fintype V] (sz : V → ℕ) :
    DecidablePred (· ∈ fiberPermSubgroup sz) := fun _ ↦ Fintype.decidableForallFintype

private lemma fiber_perm_cast_eq {V : Type*} [Fintype V] {sz : V → ℕ}
    (f : ∀ s : Finset.univ.image sz, Equiv.Perm {v : V // sz v = s.1})
    {s₁ s₂ : Finset.univ.image sz} (hs : s₁.1 = s₂.1)
    {u₁ : {v : V // sz v = s₁.1}} {u₂ : {v : V // sz v = s₂.1}} (hu : u₁.1 = u₂.1) :
    (f s₁ u₁).1 = (f s₂ u₂).1 := by
  obtain rfl : s₁ = s₂ := Subtype.ext hs; obtain rfl : u₁ = u₂ := Subtype.ext hu; rfl

/-- Group isomorphism between `fiberPermSubgroup sz` and the direct product of symmetric groups on
the nonempty size fibers `{v : V // sz v = s}`. -/
def fiberPermSubgroupEquivPi {V : Type*} [Fintype V] (sz : V → ℕ) :
    fiberPermSubgroup sz ≃* ∀ s : Finset.univ.image sz, Equiv.Perm {v : V // sz v = s.1} where
  toFun π s :=
    { toFun := fun v ↦ ⟨π.1 v.1, (π.2 v.1).trans v.2⟩
      invFun := fun v ↦ ⟨π.1.symm v.1, ((fiberPermSubgroup sz).inv_mem π.2 v.1).trans v.2⟩
      left_inv := fun v ↦ Subtype.ext (π.1.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (π.1.apply_symm_apply v.1) }
  invFun f :=
    ⟨{ toFun := fun v ↦ (f ⟨sz v, Finset.mem_image_of_mem sz (Finset.mem_univ v)⟩ ⟨v, rfl⟩).1
       invFun := fun v ↦
         ((f ⟨sz v, Finset.mem_image_of_mem sz (Finset.mem_univ v)⟩).symm ⟨v, rfl⟩).1
       left_inv := fun v ↦ by
         let s : Finset.univ.image sz := ⟨sz v, Finset.mem_image_of_mem sz (Finset.mem_univ v)⟩
         let w := f s ⟨v, rfl⟩
         let sw : Finset.univ.image sz :=
           ⟨sz w.1, Finset.mem_image_of_mem sz (Finset.mem_univ w.1)⟩
         have h1 := fiber_perm_cast_eq (fun t ↦ (f t).symm) (s₁ := sw) (s₂ := s) w.2
           (u₁ := ⟨w.1, rfl⟩) (u₂ := w) rfl
         exact h1.trans (congrArg Subtype.val ((f s).symm_apply_apply ⟨v, rfl⟩))
       right_inv := fun v ↦ by
         let s : Finset.univ.image sz := ⟨sz v, Finset.mem_image_of_mem sz (Finset.mem_univ v)⟩
         let w := (f s).symm ⟨v, rfl⟩
         let sw : Finset.univ.image sz :=
           ⟨sz w.1, Finset.mem_image_of_mem sz (Finset.mem_univ w.1)⟩
         have h1 := fiber_perm_cast_eq f (s₁ := sw) (s₂ := s) w.2 (u₁ := ⟨w.1, rfl⟩) (u₂ := w) rfl
         exact h1.trans (congrArg Subtype.val ((f s).apply_symm_apply ⟨v, rfl⟩)) },
     fun v ↦ (f ⟨sz v, Finset.mem_image_of_mem sz (Finset.mem_univ v)⟩ ⟨v, rfl⟩).2⟩
  left_inv π := by ext v; rfl
  right_inv f := by
    funext s; apply Equiv.ext; rintro ⟨v, hv⟩; apply Subtype.ext
    exact fiber_perm_cast_eq f hv rfl
  map_mul' _ _ := by funext s; apply Equiv.ext; rintro ⟨v, hv⟩; rfl

/-- Cardinality of `fiberPermSubgroup sz` as the product of factorials of the size-class sizes. -/
theorem card_fiberPermSubgroup {V : Type*} [Fintype V] [DecidableEq V] (sz : V → ℕ) :
    Fintype.card (fiberPermSubgroup sz) =
      ∏ s ∈ Finset.univ.image sz, (Finset.univ.filter fun v ↦ sz v = s).card.factorial := by
  rw [Fintype.card_congr (fiberPermSubgroupEquivPi sz).toEquiv, Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_subtype]
  exact Finset.prod_coe_sort (Finset.univ.image sz)
    (fun s ↦ (Finset.univ.filter fun v ↦ sz v = s).card.factorial)

/-- Permutation distribution of a generalized pile-scramble protocol with pile sizes `sz`:
independent uniform permutations on each size fiber mapped via `fiberPermSubgroupEquivPi.symm`. -/
def genPileScramblePMF {V : Type*} [Fintype V] [DecidableEq V] (sz : V → ℕ) :
    PMF (Equiv.Perm V) :=
  (piPMF fun s : Finset.univ.image sz ↦ uniformFintypePMF (Equiv.Perm {v : V // sz v = s.1})).map
    fun f ↦ ((fiberPermSubgroupEquivPi sz).symm f).1

/-- A generalized pile-scramble protocol produces the uniform distribution over
`fiberPermSubgroup sz`. -/
theorem genPileScramblePMF_eq_uniformSubgroupPMF {V : Type*} [Fintype V] [DecidableEq V]
    (sz : V → ℕ) : genPileScramblePMF sz = uniformSubgroupPMF (fiberPermSubgroup sz) := by
  unfold genPileScramblePMF; rw [piPMF_uniformFintypePMF]
  have hcomp : (fun f : ∀ s : Finset.univ.image sz, Equiv.Perm {v : V // sz v = s.1} ↦
      ((fiberPermSubgroupEquivPi sz).symm f).1) =
      Subtype.val ∘ (fiberPermSubgroupEquivPi sz).symm.toEquiv := rfl
  rw [hcomp, ← PMF.map_comp, uniformFintypePMF_map_equiv]
  exact map_subtype_uniformFintypePMF (fiberPermSubgroup sz)

/-- Number of distinct pile-size classes for `sz`. -/
def genPileScrambleClassCount {V : Type*} [Fintype V] (sz : V → ℕ) : ℕ :=
  (Finset.univ.image sz).card

lemma genPileScrambleClassCount_def {V : Type*} [Fintype V] (sz : V → ℕ) :
    genPileScrambleClassCount sz = (Finset.univ.image sz).card := rfl

/-- Number of nontrivial pile-size classes (those containing at least two piles). -/
def genPileScrambleNontrivialCount {V : Type*} [Fintype V] (sz : V → ℕ) : ℕ :=
  ((Finset.univ.image sz).filter fun s ↦ 2 ≤ (Finset.univ.filter fun v ↦ sz v = s).card).card

theorem genPileScrambleNontrivialCount_le_classCount {V : Type*} [Fintype V] (sz : V → ℕ) :
    genPileScrambleNontrivialCount sz ≤ genPileScrambleClassCount sz := Finset.card_filter_le _ _

/-- Five-pile size profile `(2, 3, 2, 3, 2)` illustrating a generalized pile-scramble protocol. -/
def example2_1_sizes : Fin 5 → ℕ := ![2, 3, 2, 3, 2]

theorem card_fiberPermSubgroup_example2_1 :
    Fintype.card (fiberPermSubgroup example2_1_sizes) = 12 := by
  rw [card_fiberPermSubgroup]; decide

theorem genPileScrambleClassCount_example2_1 :
    genPileScrambleClassCount example2_1_sizes = 2 := by decide

theorem genPileScrambleNontrivialCount_example2_1 :
    genPileScrambleNontrivialCount example2_1_sizes = 2 := by decide

end GeneralizedPileScramble

/-! ### 3. Discrete stochastic independence and trace equivariance -/

section Independence

/-- Discrete stochastic independence of two finite-valued functions `X` and `Y` under `μ`:
their joint pushforward mass factors as the product of their marginal masses. -/
def AreIndependentPMF {Ω α β : Type*} (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ a b, μ.map (fun ω ↦ (X ω, Y ω)) (a, b) = μ.map X a * μ.map Y b

lemma areIndependentPMF_def {Ω α β : Type*} (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    AreIndependentPMF μ X Y =
      (∀ a b, μ.map (fun ω ↦ (X ω, Y ω)) (a, b) = μ.map X a * μ.map Y b) := rfl

theorem AreIndependentPMF.symm {Ω α β : Type*} [Finite Ω] [Finite α] [Finite β]
    {μ : PMF Ω} {X : Ω → α} {Y : Ω → β} (h : AreIndependentPMF μ X Y) :
    AreIndependentPMF μ Y X := by
  classical
  let _ := Fintype.ofFinite Ω; let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  intro b a
  have heq : (fun ω ↦ (Y ω, X ω)) = Prod.swap ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [heq, ← PMF.map_comp, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (a, b)]
  · simp [h a b, mul_comm]
  · rintro ⟨a', b'⟩ _ hne
    have hne' : (b, a) ≠ (b', a') := fun hp ↦
      hne (Prod.ext (Prod.mk.inj hp).2.symm (Prod.mk.inj hp).1.symm)
    simp [hne']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma sum_map_eq_map_comp {Ω α α' : Type*} [Finite Ω] [Fintype α] [DecidableEq α']
    (μ : PMF Ω) (X : Ω → α) (φ : α → α') (a' : α') :
    μ.map (φ ∘ X) a' = ∑ a ∈ Finset.univ.filter (fun a ↦ φ a = a'), μ.map X a := by
  classical
  let _ := Fintype.ofFinite Ω
  simp only [PMF.map_apply, tsum_fintype, Function.comp_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : φ (X ω) = a'
  · rw [Finset.sum_eq_single (X ω)]
    · simp [h]
    · intro a _ hne; simp [hne]
    · intro hm; simp [Finset.mem_filter, h] at hm
  · rw [Finset.sum_eq_zero]
    · simp [Ne.symm h]
    · intro a ha; have hne : a ≠ X ω := fun heq ↦ h (heq ▸ (Finset.mem_filter.mp ha).2); simp [hne]

theorem AreIndependentPMF.comp {Ω α β α' β' : Type*} [Finite Ω] [Finite α] [Finite β]
    [Finite α'] [Finite β'] {μ : PMF Ω} {X : Ω → α} {Y : Ω → β}
    (h : AreIndependentPMF μ X Y) (φ : α → α') (ψ : β → β') :
    AreIndependentPMF μ (φ ∘ X) (ψ ∘ Y) := by
  classical
  let _ := Fintype.ofFinite Ω; let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite α'; let _ := Fintype.ofFinite β'
  intro a' b'
  have hjoint : (fun ω ↦ ((φ ∘ X) ω, (ψ ∘ Y) ω)) = (Prod.map φ ψ) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [hjoint, sum_map_eq_map_comp, sum_map_eq_map_comp, sum_map_eq_map_comp]
  have hfilt : (Finset.univ.filter fun p : α × β ↦ Prod.map φ ψ p = (a', b')) =
      (Finset.univ.filter fun a : α ↦ φ a = a') ×ˢ
        (Finset.univ.filter fun b : β ↦ ψ b = b') := by
    ext ⟨a, b⟩; simp [Prod.map, Prod.mk.injEq]
  rw [hfilt, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ h a b

theorem map_fst_map_prodMk {Ω α β : Type*} [Fintype β] (μ : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (a : α) : μ.map X a = ∑ b : β, μ.map (fun ω ↦ (X ω, Y ω)) (a, b) := by
  have h : (μ.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = μ.map X := by rw [PMF.map_comp]; rfl
  rw [← h, PMF.map_fst_apply_fintype]

theorem sum_toReal_map_eq_one {Ω α : Type*} [Fintype α] (μ : PMF Ω) (X : Ω → α) :
    ∑ a : α, (μ.map X a).toReal = 1 := PMF.sum_toReal_eq_one (μ.map X)

/-- Discrete PMF independence coincides with measure-theoretic `ProbabilityTheory.IndepFun`
under measurable singleton spaces. -/
theorem areIndependentPMF_iff_indepFun {Ω α β : Type*} [Finite Ω] [Finite α] [Finite β]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    AreIndependentPMF μ X Y ↔ ProbabilityTheory.IndepFun X Y μ.toMeasure := by
  have hmX : Measurable X := fun _ _ ↦ (Set.to_countable _).measurableSet
  have hmY : Measurable Y := fun _ _ ↦ (Set.to_countable _).measurableSet
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable,
    PMF.toMeasure_map _ μ (hmX.prodMk hmY), PMF.toMeasure_map _ μ hmX, PMF.toMeasure_map _ μ hmY]
  have hsing (a : α) (b : β) : MeasurableSet ({(a, b)} : Set (α × β)) :=
    Set.singleton_prod_singleton (a := a) (b := b) ▸
      (measurableSet_singleton a).prod (measurableSet_singleton b)
  constructor
  · intro h; refine MeasureTheory.Measure.ext fun s hs ↦ ?_
    rw [← (μ.map fun ω ↦ (X ω, Y ω)).toMeasure.tsum_indicator_apply_singleton s hs,
      ← ((μ.map X).toMeasure.prod (μ.map Y).toMeasure).tsum_indicator_apply_singleton s hs]
    refine tsum_congr fun ⟨a, b⟩ ↦ ?_
    by_cases hmem : (a, b) ∈ s
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        PMF.toMeasure_apply_singleton _ _ (hsing a b), ← Set.singleton_prod_singleton,
        MeasureTheory.Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), h a b]
    · simp [hmem]
  · intro h a b
    have hval := congrArg (fun ν : MeasureTheory.Measure (α × β) ↦ ν {(a, b)}) h
    rw [PMF.toMeasure_apply_singleton _ _ (hsing a b), ← Set.singleton_prod_singleton,
      MeasureTheory.Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)] at hval
    exact hval

private def fiberEquivOfAct {Ω G τ : Type*} [Group G] (T : Ω → τ) (F : Ω → G)
    (act : G → Ω ≃ Ω) (hT : ∀ g ω, T (act g ω) = T ω) (hF : ∀ g ω, F (act g ω) = F ω * g⁻¹)
    (t : τ) (g₁ g₂ : G) :
    {ω : Ω // F ω = g₁ ∧ T ω = t} ≃ {ω : Ω // F ω = g₂ ∧ T ω = t} where
  toFun ω := ⟨act (g₂⁻¹ * g₁) ω.1,
    by rw [hF, ω.2.1, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul],
    (hT _ _).trans ω.2.2⟩
  invFun ω' := ⟨(act (g₂⁻¹ * g₁)).symm ω'.1,
    by
      have h1 := hF (g₂⁻¹ * g₁) ((act (g₂⁻¹ * g₁)).symm ω'.1)
      rw [Equiv.apply_symm_apply, ω'.2.1, mul_inv_rev, inv_inv] at h1
      simpa [mul_assoc] using (congrArg (· * g₂⁻¹ * g₁) h1).symm,
    (hT (g₂⁻¹ * g₁) _).symm.trans (by simp [ω'.2.2])⟩
  left_inv ω := Subtype.ext ((act _).symm_apply_apply ω.1)
  right_inv ω' := Subtype.ext ((act _).apply_symm_apply ω'.1)

/-- Pure PMF version of trace-equivariant uniformity and independence without measurability
instances. -/
theorem uniform_and_areIndependentPMF_of_trace_equivariant {Ω G τ : Type*}
    [Fintype Ω] [Nonempty Ω] [Group G] [Fintype G] [Finite τ]
    (T : Ω → τ) (F : Ω → G) (act : G → Ω ≃ Ω)
    (hT : ∀ g ω, T (act g ω) = T ω) (hF : ∀ g ω, F (act g ω) = F ω * g⁻¹) :
    (uniformFintypePMF Ω).map F = uniformFintypePMF G ∧
      AreIndependentPMF (uniformFintypePMF Ω) F T := by
  classical
  let _ := Fintype.ofFinite τ
  let c (t : τ) : ℕ := Fintype.card {ω : Ω // F ω = 1 ∧ T ω = t}
  have hfiber (g : G) (t : τ) :
      (Finset.univ.filter fun ω : Ω ↦ F ω = g ∧ T ω = t).card = c t := by
    rw [← Fintype.card_subtype]; exact Fintype.card_congr (fiberEquivOfAct T F act hT hF t g 1)
  have hjoint (g : G) (t : τ) :
      (uniformFintypePMF Ω).map (fun ω ↦ (F ω, T ω)) (g, t) =
        (c t : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    rw [uniformFintypePMF_map_apply]
    have hfilt : (Finset.univ.filter fun ω : Ω ↦ (F ω, T ω) = (g, t)) =
        Finset.univ.filter fun ω : Ω ↦ F ω = g ∧ T ω = t := by ext; simp [Prod.mk.injEq]
    rw [hfilt, hfiber g t]
  have hT_card (t : τ) : (Finset.univ.filter fun ω : Ω ↦ T ω = t).card = Fintype.card G * c t := by
    have hsplit : (Finset.univ.filter fun ω : Ω ↦ T ω = t) =
        Finset.univ.biUnion (fun g : G ↦ Finset.univ.filter fun ω : Ω ↦ F ω = g ∧ T ω = t) := by
      ext; simp
    rw [hsplit, Finset.card_biUnion]
    · simp [hfiber, Finset.sum_const, smul_eq_mul]
    · intro g₁ _ g₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.1.symm.trans h2.2.1)
  have hF_card (g : G) : (Finset.univ.filter fun ω : Ω ↦ F ω = g).card = ∑ t : τ, c t := by
    have hsplit : (Finset.univ.filter fun ω : Ω ↦ F ω = g) =
        Finset.univ.biUnion (fun t : τ ↦ Finset.univ.filter fun ω : Ω ↦ F ω = g ∧ T ω = t) := by
      ext; simp
    rw [hsplit, Finset.card_biUnion]
    · simp [hfiber]
    · intro t₁ _ t₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.2.symm.trans h2.2.2)
  have hOmega : Fintype.card Ω = Fintype.card G * ∑ t : τ, c t := by
    have hsum : (∑ t : τ, (Finset.univ.filter fun ω : Ω ↦ T ω = t).card) = Fintype.card Ω := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := T) (s := Finset.univ)
        (t := (Finset.univ : Finset τ)) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [← hsum]; simp_rw [hT_card, ← Finset.mul_sum]
  have hS_pos : 0 < ∑ t : τ, c t :=
    Nat.pos_of_mul_pos_left (hOmega ▸ Fintype.card_pos (α := Ω))
  have hS_ne0 : (∑ t : τ, (c t : ℝ≥0∞)) ≠ 0 := by
    rw [← Nat.cast_sum]; exact Nat.cast_ne_zero.mpr hS_pos.ne'
  have hS_top : (∑ t : τ, (c t : ℝ≥0∞)) ≠ ⊤ := by
    rw [← Nat.cast_sum]; exact ENNReal.natCast_ne_top _
  have hG_ne0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hG_top : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmapF (g : G) : (uniformFintypePMF Ω).map F g = uniformFintypePMF G g := by
    rw [uniformFintypePMF_map_apply, uniformFintypePMF_apply, hF_card g, hOmega, Nat.cast_mul,
      Nat.cast_sum, ENNReal.mul_inv (Or.inl hG_ne0) (Or.inl hG_top)]
    calc (∑ x : τ, (c x : ℝ≥0∞)) * ((Fintype.card G : ℝ≥0∞)⁻¹ * (∑ x : τ, (c x : ℝ≥0∞))⁻¹)
        = ((∑ x : τ, (c x : ℝ≥0∞)) * (∑ x : τ, (c x : ℝ≥0∞))⁻¹) *
            (Fintype.card G : ℝ≥0∞)⁻¹ := by ring
      _ = (Fintype.card G : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel hS_ne0 hS_top, one_mul]
  have hmapT (t : τ) :
      (uniformFintypePMF Ω).map T t = (c t : ℝ≥0∞) * (∑ t' : τ, (c t' : ℝ≥0∞))⁻¹ := by
    rw [uniformFintypePMF_map_apply, hT_card t, hOmega, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum,
      ENNReal.mul_inv (Or.inl hG_ne0) (Or.inl hG_top)]
    calc ((Fintype.card G : ℝ≥0∞) * (c t : ℝ≥0∞)) *
          ((Fintype.card G : ℝ≥0∞)⁻¹ * (∑ x : τ, (c x : ℝ≥0∞))⁻¹)
        = ((Fintype.card G : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹) *
            ((c t : ℝ≥0∞) * (∑ x : τ, (c x : ℝ≥0∞))⁻¹) := by ring
      _ = (c t : ℝ≥0∞) * (∑ x : τ, (c x : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.mul_inv_cancel hG_ne0 hG_top, one_mul]
  refine ⟨PMF.ext hmapF, fun g t ↦ ?_⟩
  rw [hjoint g t, hmapF g, hmapT t, uniformFintypePMF_apply, hOmega, Nat.cast_mul, Nat.cast_sum,
    ENNReal.mul_inv (Or.inl hG_ne0) (Or.inl hG_top)]
  ring

/-- Trace-Equivariance Uniformity & Independence theorem: if an equivalence family `act : G → Ω ≃ Ω`
leaves `T : Ω → τ` invariant and acts right-equivariantly on `F : Ω → G` via `F (act g ω) =
F ω * g⁻¹`, then under the uniform distribution on `Ω`, `F` is uniform on `G` and independent of
`T` (both as a `PMF` and in `ProbabilityTheory.IndepFun`). -/
theorem uniform_and_indep_of_trace_equivariant {Ω G τ : Type*}
    [Fintype Ω] [Nonempty Ω] [Group G] [Fintype G] [Finite τ]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace τ] [MeasurableSingletonClass τ]
    (T : Ω → τ) (F : Ω → G) (act : G → Ω ≃ Ω)
    (hT : ∀ g ω, T (act g ω) = T ω) (hF : ∀ g ω, F (act g ω) = F ω * g⁻¹) :
    (uniformFintypePMF Ω).map F = uniformFintypePMF G ∧
      AreIndependentPMF (uniformFintypePMF Ω) F T ∧
      ProbabilityTheory.IndepFun F T (uniformFintypePMF Ω).toMeasure := by
  obtain ⟨hmap, hind⟩ := uniform_and_areIndependentPMF_of_trace_equivariant T F act hT hF
  exact ⟨hmap, hind, (areIndependentPMF_iff_indepFun (uniformFintypePMF Ω) F T).mp hind⟩

end Independence

/-! ### 4. Directed multigraphs, automorphisms, and graph shuffles -/

section DirectedMultigraphs

/-- Outdegree `out(v) = |v⁺|` of a vertex `v` in a finite directed multigraph (`Quiver V`). -/
def outDegree {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (v : V) : ℕ :=
  Fintype.card (Quiver.Star v)

/-- Indegree `in(v) = |v⁻|` of a vertex `v` in a finite directed multigraph (`Quiver V`). -/
def inDegree {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (v : V) : ℕ :=
  Fintype.card (Quiver.Costar v)

/-- Total number of directed edges in a finite directed multigraph (`Quiver V`). -/
def edgeCount (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] : ℕ :=
  ∑ u : V, ∑ v : V, Fintype.card (u ⟶ v)

lemma edgeCount_def (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] :
    edgeCount V = ∑ u : V, ∑ v : V, Fintype.card (u ⟶ v) := rfl

theorem outDegree_eq_sum {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (v : V) : outDegree v = ∑ w : V, Fintype.card (v ⟶ w) := Fintype.card_sigma

theorem inDegree_eq_sum {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (v : V) : inDegree v = ∑ u : V, Fintype.card (u ⟶ v) := Fintype.card_sigma

theorem sum_outDegree_eq_edgeCount (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : ∑ v : V, outDegree v = edgeCount V := by
  simp only [outDegree_eq_sum, edgeCount]

theorem sum_inDegree_eq_edgeCount (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : ∑ v : V, inDegree v = edgeCount V := by
  simp only [inDegree_eq_sum, edgeCount]; exact Finset.sum_comm

/-- Composition of two quiver isomorphisms. -/
def quiverEquivTrans {V W X : Type*} [Quiver V] [Quiver W] [Quiver X]
    (e₁ : Quiver.Equiv V W) (e₂ : Quiver.Equiv W X) : Quiver.Equiv V X where
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  homEquiv := e₁.homEquiv.trans e₂.homEquiv

@[simp] theorem quiverEquivTrans_objEquiv {V W X : Type*} [Quiver V] [Quiver W] [Quiver X]
    (e₁ : Quiver.Equiv V W) (e₂ : Quiver.Equiv W X) :
    (quiverEquivTrans e₁ e₂).objEquiv = e₁.objEquiv.trans e₂.objEquiv := rfl

/-- Vertex-level quiver isomorphisms `Iso₀(G, G')`: vertex bijections `V ≃ W` that extend to
full quiver isomorphisms `Quiver.Equiv V W`. -/
def QuiverIso₀ (V W : Type*) [Quiver V] [Quiver W] : Set (V ≃ W) :=
  {f : V ≃ W | ∃ e : Quiver.Equiv V W, e.objEquiv = f}

theorem mem_quiverIso₀_iff {V W : Type*} [Quiver V] [Quiver W] (f : V ≃ W) :
    f ∈ QuiverIso₀ V W ↔ ∃ e : Quiver.Equiv V W, e.objEquiv = f := Iff.rfl

theorem mem_quiverIso₀_iff_homEquiv {V W : Type*} [Quiver V] [Quiver W] (f : V ≃ W) :
    f ∈ QuiverIso₀ V W ↔ ∀ a b : V, Nonempty ((a ⟶ b) ≃ (f a ⟶ f b)) := by
  constructor
  · rintro ⟨e, rfl⟩ a b; exact ⟨e.homEquiv⟩
  · intro h; exact ⟨⟨f, fun {a b} ↦ Classical.choice (h a b)⟩, rfl⟩

theorem mem_quiverIso₀_iff_card {V W : Type*} [Quiver V] [Quiver W]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ c d : W, Fintype (c ⟶ d)] (f : V ≃ W) :
    f ∈ QuiverIso₀ V W ↔ ∀ a b : V, Fintype.card (a ⟶ b) = Fintype.card (f a ⟶ f b) := by
  rw [mem_quiverIso₀_iff_homEquiv]; exact forall₂_congr fun _ _ ↦ Fintype.card_eq.symm

/-- Vertex-level automorphism group `Aut₀(G) ≤ Equiv.Perm V` of a directed multigraph `V`. -/
def QuiverAut₀ (V : Type*) [Quiver V] : Subgroup (Equiv.Perm V) where
  carrier := QuiverIso₀ V V
  mul_mem' := by rintro π₁ π₂ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩; exact ⟨quiverEquivTrans e₂ e₁, rfl⟩
  one_mem' := ⟨Quiver.Equiv.refl V, rfl⟩
  inv_mem' := by rintro π ⟨e, rfl⟩; exact ⟨e.symm, rfl⟩

theorem mem_quiverAut₀_iff {V : Type*} [Quiver V] (π : Equiv.Perm V) :
    π ∈ QuiverAut₀ V ↔ π ∈ QuiverIso₀ V V := Iff.rfl

theorem mem_quiverAut₀_iff_homEquiv {V : Type*} [Quiver V] (π : Equiv.Perm V) :
    π ∈ QuiverAut₀ V ↔ ∀ a b : V, Nonempty ((a ⟶ b) ≃ (π a ⟶ π b)) :=
  mem_quiverIso₀_iff_homEquiv π

theorem mem_quiverAut₀_iff_card {V : Type*} [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]
    (π : Equiv.Perm V) :
    π ∈ QuiverAut₀ V ↔ ∀ a b : V, Fintype.card (a ⟶ b) = Fintype.card (π a ⟶ π b) :=
  mem_quiverIso₀_iff_card π

/-- Subgroup of vertex permutations preserving every vertex's indegree. -/
def inDegreeSubgroup (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] :
    Subgroup (Equiv.Perm V) := fiberPermSubgroup (inDegree (V := V))

/-- Subgroup of vertex permutations preserving every vertex's outdegree. -/
def outDegreeSubgroup (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] :
    Subgroup (Equiv.Perm V) := fiberPermSubgroup (outDegree (V := V))

@[simp] theorem mem_inDegreeSubgroup {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (π : Equiv.Perm V) :
    π ∈ inDegreeSubgroup V ↔ ∀ v : V, inDegree (π v) = inDegree v := Iff.rfl

@[simp] theorem mem_outDegreeSubgroup {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (π : Equiv.Perm V) :
    π ∈ outDegreeSubgroup V ↔ ∀ v : V, outDegree (π v) = outDegree v := Iff.rfl

/-- Every quiver automorphism preserves both vertex indegrees and vertex outdegrees. -/
theorem quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup
    (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] :
    QuiverAut₀ V ≤ inDegreeSubgroup V ⊓ outDegreeSubgroup V := by
  rintro π ⟨e, rfl⟩
  exact ⟨fun v ↦ (Fintype.card_congr (e.costarEquiv v)).symm,
    fun v ↦ (Fintype.card_congr (e.starEquiv v)).symm⟩

/-- Graph shuffle associated with a finite quiver `V`: the uniform closed shuffle over
`QuiverAut₀ V`. -/
def graphShufflePMF (V : Type*) [Quiver V] [Fintype V] : PMF (Equiv.Perm V) :=
  uniformSubgroupPMF (QuiverAut₀ V)

lemma graphShufflePMF_def (V : Type*) [Quiver V] [Fintype V] :
    graphShufflePMF V = uniformSubgroupPMF (QuiverAut₀ V) := rfl

theorem isUniformClosedShuffle_graphShufflePMF (V : Type*) [Quiver V] [Fintype V] :
    IsUniformClosedShuffle (graphShufflePMF V) (QuiverAut₀ V) := rfl

/-- Correctness of a graph shuffle protocol on `V`: the output permutation `outPerm` pushed
forward from the protocol randomness `μ` equals `graphShufflePMF V`. -/
def IsCorrectProtocol {V Ω : Type*} [Quiver V] [Fintype V]
    (μ : PMF Ω) (outPerm : Ω → Equiv.Perm V) : Prop := μ.map outPerm = graphShufflePMF V

lemma isCorrectProtocol_def {V Ω : Type*} [Quiver V] [Fintype V]
    (μ : PMF Ω) (outPerm : Ω → Equiv.Perm V) :
    IsCorrectProtocol μ outPerm = (μ.map outPerm = graphShufflePMF V) := rfl

@[simp, grind =] theorem isCorrectProtocol_iff {V Ω : Type*} [Quiver V] [Fintype V]
    (μ : PMF Ω) (outPerm : Ω → Equiv.Perm V) :
    IsCorrectProtocol μ outPerm ↔ μ.map outPerm = graphShufflePMF V := Iff.rfl

/-- Security of a graph shuffle protocol on `V`: the chosen permutation `outPerm` and the
visible trace `trace` are stochastically independent under `μ`. -/
def IsSecureProtocol {V Ω τ : Type*}
    (μ : PMF Ω) (outPerm : Ω → Equiv.Perm V) (trace : Ω → τ) : Prop :=
  AreIndependentPMF μ outPerm trace

lemma isSecureProtocol_def {V Ω τ : Type*}
    (μ : PMF Ω) (outPerm : Ω → Equiv.Perm V) (trace : Ω → τ) :
    IsSecureProtocol μ outPerm trace = AreIndependentPMF μ outPerm trace := rfl

theorem isSecureProtocol_iff_indepFun {V Ω τ : Type*} [Finite V]
    [Finite Ω] [Finite τ] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    [MeasurableSpace τ] [MeasurableSingletonClass τ]
    (μ : PMF Ω) (outPerm : Ω → Equiv.Perm V) (trace : Ω → τ) :
    IsSecureProtocol μ outPerm trace ↔ ProbabilityTheory.IndepFun outPerm trace μ.toMeasure :=
  areIndependentPMF_iff_indepFun μ outPerm trace

/-- Trace-equivariant protocols producing `QuiverAut₀ V`-valued permutations are both correct and
secure. -/
theorem isCorrect_and_isSecure_of_trace_equivariant {V Ω τ : Type*}
    [Quiver V] [Fintype V] [Fintype Ω] [Nonempty Ω] [Finite τ]
    (T : Ω → τ) (F : Ω → QuiverAut₀ V) (act : QuiverAut₀ V → Ω ≃ Ω)
    (hT : ∀ g ω, T (act g ω) = T ω) (hF : ∀ g ω, F (act g ω) = F ω * g⁻¹) :
    IsCorrectProtocol (uniformFintypePMF Ω) (fun ω ↦ (F ω).1) ∧
      IsSecureProtocol (uniformFintypePMF Ω) (fun ω ↦ (F ω).1) T := by
  classical
  let _ := Fintype.ofFinite (QuiverAut₀ V)
  obtain ⟨hmap, hind⟩ := uniform_and_areIndependentPMF_of_trace_equivariant T F act hT hF
  refine ⟨?_, hind.comp Subtype.val id⟩
  rw [isCorrectProtocol_iff, show (fun ω ↦ (F ω).1) = Subtype.val ∘ F from rfl,
    ← PMF.map_comp, hmap, graphShufflePMF]
  exact map_subtype_uniformFintypePMF (QuiverAut₀ V)

end DirectedMultigraphs

end Papers.arxiv_2205_04774
