module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Linear-Map Counting on the All-Ones Kernel

This module formalizes the finite-field linear-map counting lemmas for `K`-linear functionals
`f : (Fin n → K) →ₗ[K] K` satisfying `f (fun _ ↦ 1) = 0`.

## Main declarations

- `Papers.arxiv_2212_07580.zeroOnOnesSubspace`: the `K`-submodule of `(Fin n → K) →ₗ[K] K`
  consisting of linear functionals vanishing on the all-ones vector `fun _ ↦ 1`.
- `Papers.arxiv_2212_07580.finrank_zeroOnOnesSubspace`:
  `Module.finrank K (zeroOnOnesSubspace K n) = n - 1` for `1 ≤ n`.
- `Papers.arxiv_2212_07580.card_zeroOnOnesSubspace`:
  `Fintype.card (zeroOnOnesSubspace K n) = (Fintype.card K) ^ (n - 1)` for finite `K` and
  `1 ≤ n`.
- `Papers.arxiv_2212_07580.card_filter_zeroOnOnesSubspace_eq`: exact fiber count
  `(Fintype.card K) ^ (n - 1 - l)` when `Fin.cons (fun _ ↦ 1) x` is `K`-linearly independent.
- `Papers.arxiv_2212_07580.card_filter_zeroOnOnesSubspace_le_of_mem_span`: upper bound
  `(Fintype.card K) ^ (n - Module.finrank K (Submodule.span K (S : Set (Fin n → K))))`
  whenever `fun _ ↦ 1` lies in the span of `S`.
- `Papers.arxiv_2212_07580.card_filter_zeroOnOnesSubspace_le_of_mem_span_range`:
  indexed-family form of the span upper bound.

## Source correspondence

- `main.tex`:
  - `\label{claim-linear-map-randomness}`
    (`Papers.arxiv_2212_07580.card_filter_zeroOnOnesSubspace_eq`)
  - `\label{claim-prob-two-tuples-candidates}`
    (`Papers.arxiv_2212_07580.card_filter_zeroOnOnesSubspace_le_of_mem_span`,
    `Papers.arxiv_2212_07580.card_filter_zeroOnOnesSubspace_le_of_mem_span_range`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07580

section Subspace

/-- The subspace of `K`-linear functionals on `Fin n → K` vanishing on the all-ones vector
`fun _ ↦ 1`. -/
def zeroOnOnesSubspace (K : Type*) [CommSemiring K] (n : ℕ) :
    Submodule K ((Fin n → K) →ₗ[K] K) where
  carrier := { f | f (fun _ ↦ 1) = 0 }
  add_mem' {f g} hf hg := by dsimp at hf hg ⊢; simp [hf, hg]
  zero_mem' := by simp
  smul_mem' c {f} hf := by dsimp at hf ⊢; simp [hf]

@[simp, grind =]
theorem mem_zeroOnOnesSubspace {K : Type*} [CommSemiring K] {n : ℕ}
    {f : (Fin n → K) →ₗ[K] K} :
    f ∈ zeroOnOnesSubspace K n ↔ f (fun _ ↦ 1) = 0 :=
  Iff.rfl

@[simp]
theorem zeroOnOnesSubspace_apply_ones {K : Type*} [CommSemiring K] {n : ℕ}
    (f : zeroOnOnesSubspace K n) :
    f.1 (fun _ ↦ 1) = 0 :=
  f.2

theorem coe_zeroOnOnesSubspace (K : Type*) [CommSemiring K] (n : ℕ) :
    (zeroOnOnesSubspace K n : Set ((Fin n → K) →ₗ[K] K)) = { f | f (fun _ ↦ 1) = 0 } := by
  ext f
  exact mem_zeroOnOnesSubspace

/-- Finiteness of `zeroOnOnesSubspace K n` over a finite field `K`. -/
noncomputable scoped instance instFintypeZeroOnOnesSubspace
    (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Fintype (zeroOnOnesSubspace K n) :=
  let _ : Finite ((Fin n → K) →ₗ[K] K) :=
    Finite.of_injective (fun f : (Fin n → K) →ₗ[K] K ↦ (f : (Fin n → K) → K))
      DFunLike.coe_injective
  Fintype.ofFinite _

private def evalOnes (K : Type*) [Field K] (n : ℕ) :
    ((Fin n → K) →ₗ[K] K) →ₗ[K] K where
  toFun f := f (fun _ ↦ 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem zeroOnOnesSubspace_eq_ker (K : Type*) [Field K] (n : ℕ) :
    zeroOnOnesSubspace K n = LinearMap.ker (evalOnes K n) := by
  ext f
  rfl

private theorem evalOnes_surjective {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (evalOnes K n) := by
  intro c
  refine ⟨c • LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) ⟨0, hn⟩, ?_⟩
  simp [evalOnes]

/-- For `1 ≤ n`, the subspace of `K`-linear functionals on `Fin n → K` vanishing on the all-ones
vector has dimension `n - 1`. -/
theorem finrank_zeroOnOnesSubspace {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (zeroOnOnesSubspace K n) = n - 1 := by
  have hrange : LinearMap.range (evalOnes K n) = ⊤ :=
    LinearMap.range_eq_top.mpr (evalOnes_surjective hn)
  have hrk := LinearMap.finrank_range_add_finrank_ker (evalOnes K n)
  rw [hrange, finrank_top, Module.finrank_self, ← zeroOnOnesSubspace_eq_ker,
    Module.finrank_linearMap_self, Module.finrank_fin_fun] at hrk
  omega

/-- For a finite field `K` and `1 ≤ n`, there are `(Fintype.card K) ^ (n - 1)` linear
functionals on `Fin n → K` vanishing on the all-ones vector. -/
theorem card_zeroOnOnesSubspace {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (zeroOnOnesSubspace K n) = Fintype.card K ^ (n - 1) := by
  rw [Module.card_eq_pow_finrank (K := K), finrank_zeroOnOnesSubspace hn]

end Subspace

section Counting

private def evalTuple (K : Type*) [Field K] {n l : ℕ} (x : Fin l → Fin n → K) :
    zeroOnOnesSubspace K n →ₗ[K] (Fin l → K) where
  toFun f i := f.1 (x i)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private theorem evalTuple_surjective {K : Type*} [Field K] {n l : ℕ} (x : Fin l → Fin n → K)
    (hli : LinearIndependent K (Fin.cons (fun _ : Fin n ↦ (1 : K)) x)) :
    Function.Surjective (evalTuple K x) := by
  intro y
  classical
  let x₀ : Fin (l + 1) → Fin n → K := Fin.cons (fun _ : Fin n ↦ (1 : K)) x
  let b₀ := Module.Basis.span hli
  let y₀ : Fin (l + 1) → K := Fin.cons (0 : K) y
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b₀.constr K y₀)
  have hg_apply (j : Fin (l + 1)) : g (x₀ j) = y₀ j := by
    have hgj : g (b₀ j : Fin n → K) = (b₀.constr K y₀) (b₀ j) :=
      congr_arg (fun φ : _ →ₗ[K] K ↦ φ (b₀ j)) hg
    rw [b₀.constr_basis] at hgj
    simpa [x₀, b₀, Module.Basis.coe_span_apply] using hgj
  have hg_ones : g (fun _ ↦ 1) = 0 := by
    simpa [x₀, y₀] using hg_apply 0
  refine ⟨⟨g, mem_zeroOnOnesSubspace.mpr hg_ones⟩, ?_⟩
  ext i
  change g (x i) = y i
  simpa [x₀, y₀] using hg_apply i.succ

/-- Exact counting for linear functionals vanishing on the all-ones vector: if `Fin.cons (fun _
↦ 1) x` is `K`-linearly
independent, then for every `y : Fin l → K`, exactly `(Fintype.card K) ^ (n - 1 - l)`
functionals in `zeroOnOnesSubspace K n` map each `x i` to `y i`. -/
theorem card_filter_zeroOnOnesSubspace_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n l : ℕ} (hn : 1 ≤ n) (x : Fin l → Fin n → K)
    (hli : LinearIndependent K (Fin.cons (fun _ : Fin n ↦ (1 : K)) x)) (y : Fin l → K) :
    (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ i, f.1 (x i) = y i).card =
      Fintype.card K ^ (n - 1 - l) := by
  classical
  have hsurj : Function.Surjective (evalTuple K x) := evalTuple_surjective x hli
  obtain ⟨f₀, hf₀⟩ := hsurj y
  let e : { f : zeroOnOnesSubspace K n // ∀ i, f.1 (x i) = y i } ≃
      LinearMap.ker (evalTuple K x) :=
    { toFun := fun f ↦ ⟨f.1 - f₀, by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        ext i
        exact (f.2 i).trans (congr_fun hf₀ i).symm⟩
      invFun := fun k ↦ ⟨k.1 + f₀, fun i ↦ by
        have hk : evalTuple K x k.1 = 0 := k.2
        have hki : k.1.1 (x i) = 0 := congr_fun hk i
        change (k.1.1 + f₀.1) (x i) = y i
        rw [LinearMap.add_apply, hki, zero_add]
        exact congr_fun hf₀ i⟩
      left_inv := fun f ↦ Subtype.ext (sub_add_cancel f.1 f₀)
      right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right k.1 f₀) }
  have hcard :
      (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ i, f.1 (x i) = y i).card =
        Fintype.card (LinearMap.ker (evalTuple K x)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  have hker_dim : Module.finrank K (LinearMap.ker (evalTuple K x)) = n - 1 - l := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (evalTuple K x)
    have hrange : LinearMap.range (evalTuple K x) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top, Module.finrank_fin_fun, finrank_zeroOnOnesSubspace hn] at hrk
    omega
  rw [hcard, Module.card_eq_pow_finrank (K := K), hker_dim]

/-- Span upper bound for linear functionals vanishing on the all-ones vector: if `fun _ ↦ 1`
lies in the `K`-span of `S`,
then at most `(Fintype.card K) ^ (n - d)` functionals in `zeroOnOnesSubspace K n` agree with
`y` on `S`, where `d = Module.finrank K (Submodule.span K (S : Set (Fin n → K)))`. -/
theorem card_filter_zeroOnOnesSubspace_le_of_mem_span {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → K))
    (h1 : (fun _ : Fin n ↦ (1 : K)) ∈ Submodule.span K (S : Set (Fin n → K)))
    (y : (Fin n → K) → K) :
    (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ v ∈ S, f.1 v = y v).card ≤
      Fintype.card K ^ (n - Module.finrank K (Submodule.span K (S : Set (Fin n → K)))) := by
  classical
  let ones : Fin n → K := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨0, hn⟩
    simp [ones] at this
  have hs : LinearIndepOn K _root_.id ({ones} : Set (Fin n → K)) :=
    (_root_.linearIndepOn_singleton_iff K).mpr hones_ne
  let t : Set (Fin n → K) := insert ones (S : Set (Fin n → K))
  have hst : ({ones} : Set (Fin n → K)) ⊆ t := Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  let b : Set (Fin n → K) := hs.extend hst
  have hones_b : ones ∈ b := hs.subset_extend hst rfl
  have hb_sub : b ⊆ t := hs.extend_subset hst
  have hb_li : LinearIndepOn K _root_.id b := hs.linearIndepOn_extend hst
  have hb_span : Submodule.span K b = Submodule.span K (S : Set (Fin n → K)) := by
    rw [hs.span_extend_eq_span hst]
    exact Submodule.span_insert_eq_span h1
  let B' : Finset (Fin n → K) := (Set.toFinite (b \ {ones})).toFinset
  have hB'_sub_S : B' ⊆ S := by
    intro v hv
    have hv' : v ∈ b ∧ v ≠ ones := by simpa [B'] using hv
    have hvt := hb_sub hv'.1
    simpa [t, hv'.2] using hvt
  have hones_nmem_B' : ones ∉ B' := by
    simp [B']
  let e : Fin B'.card ≃ B' := B'.equivFin.symm
  let x : Fin B'.card → Fin n → K := fun i ↦ (e i).1
  let g : Fin (B'.card + 1) → b :=
    Fin.cons ⟨ones, hones_b⟩ fun i ↦ ⟨x i, by
      have hx : x i ∈ B' := (e i).2
      have hx' : x i ∈ b \ {ones} := by simpa [B'] using hx
      exact hx'.1⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        have hval : ones = x j' := congr_arg Subtype.val hij
        exact hones_nmem_B' (hval ▸ (e j').2)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        have hval : x i' = ones := congr_arg Subtype.val hij
        exact hones_nmem_B' (hval ▸ (e i').2)
      | succ j' =>
        have hval : x i' = x j' := congr_arg (Subtype.val : b → Fin n → K) hij
        have hij' : i' = j' := e.injective (Subtype.ext hval)
        simp [hij']
  have hcons_eq : Fin.cons ones x = Subtype.val ∘ g := by
    ext i
    refine Fin.cases rfl (fun i' ↦ rfl) i
  have hli : LinearIndependent K (Fin.cons ones x) := by
    rw [hcons_eq]
    exact hb_li.comp g hg_inj
  have hrange_cons : Set.range (Fin.cons ones x) = b := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      rw [hcons_eq]
      exact (g i).2
    · intro hv
      by_cases hv1 : v = ones
      · subst hv1
        exact ⟨0, rfl⟩
      · have hvB' : v ∈ B' := by simp [B', hv, hv1]
        obtain ⟨i, hi⟩ := e.surjective ⟨v, hvB'⟩
        refine ⟨i.succ, ?_⟩
        simpa [x] using congr_arg Subtype.val hi
  have hfinrank_eq :
      Module.finrank K (Submodule.span K (S : Set (Fin n → K))) = B'.card + 1 := by
    rw [← hb_span, ← hrange_cons, finrank_span_eq_card hli, Fintype.card_fin]
  have hsubset :
      (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ v ∈ S, f.1 v = y v) ⊆
        Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ i, f.1 (x i) = y (x i) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro i
    exact hf (x i) (hB'_sub_S (e i).2)
  calc
    (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ v ∈ S, f.1 v = y v).card
      ≤ (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ i, f.1 (x i) = y (x i)).card :=
        Finset.card_le_card hsubset
    _ = Fintype.card K ^ (n - 1 - B'.card) :=
        card_filter_zeroOnOnesSubspace_eq hn x hli (fun i ↦ y (x i))
    _ = Fintype.card K ^ (n - Module.finrank K (Submodule.span K (S : Set (Fin n → K)))) := by
        rw [hfinrank_eq, Nat.sub_sub, Nat.add_comm 1 B'.card]

/-- Indexed-family form of
`Papers.arxiv_2212_07580.card_filter_zeroOnOnesSubspace_le_of_mem_span`. -/
theorem card_filter_zeroOnOnesSubspace_le_of_mem_span_range {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] {n : ℕ} (hn : 1 ≤ n) (z : ι → Fin n → K)
    (h1 : (fun _ : Fin n ↦ (1 : K)) ∈ Submodule.span K (Set.range z)) (y : ι → K) :
    (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ i, f.1 (z i) = y i).card ≤
      Fintype.card K ^ (n - Module.finrank K (Submodule.span K (Set.range z))) := by
  classical
  let S : Finset (Fin n → K) := Finset.univ.image z
  have hS : (S : Set (Fin n → K)) = Set.range z := by
    ext v
    simp [S]
  let y' : (Fin n → K) → K := fun v ↦
    if hv : ∃ i, z i = v then y hv.choose else 0
  have hsubset :
      (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ i, f.1 (z i) = y i) ⊆
        Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ v ∈ S, f.1 v = y' v := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro v hv
    have hv' : ∃ i, z i = v := by simpa [S] using hv
    have hchoose : z hv'.choose = v := hv'.choose_spec
    simp only [y', hv', ↓reduceDIte]
    have hfz := hf hv'.choose
    rwa [hchoose] at hfz
  calc
    (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ i, f.1 (z i) = y i).card
      ≤ (Finset.univ.filter fun f : zeroOnOnesSubspace K n ↦ ∀ v ∈ S, f.1 v = y' v).card :=
        Finset.card_le_card hsubset
    _ ≤ Fintype.card K ^ (n - Module.finrank K (Submodule.span K (S : Set (Fin n → K)))) :=
        card_filter_zeroOnOnesSubspace_le_of_mem_span hn S (hS ▸ h1) y'
    _ = Fintype.card K ^ (n - Module.finrank K (Submodule.span K (Set.range z))) := by
        rw [hS]

end Counting

end Papers.arxiv_2212_07580

end
