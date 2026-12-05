module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.PAryBent
public import PaperLib.Combinatorics.BooleanFunction.PAryDual

import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Dual Preimage Partitions, Partial Sums, and Cyclotomic Orthogonality

This module formalizes the dual preimage partitions, partial character sums, and cyclotomic
orthogonality lemmas from Section 2 (`\label{matback}`) of Rumi Melih Pelen, *Three Weight Ternary
Linear Codes from Non-Weakly Regular Bent Functions* (`arXiv:2201.07113v1`):

- Dual preimage sets $C_i(f)$ (`bentPosPreimage`) and $D_i(f)$ (`bentNegPreimage`) partitioning
  $B_+(f)$ and $B_-(f)$.
- Partial dual character sums $S_0(f, y)$ (`bentPosCharSum`) and $S_1(f, y)$ (`bentNegCharSum`),
  their inverse Walsh difference, and their exact dual-bent evaluations.
- Cyclotomic character orthogonality over $\mathbb{Z}[\zeta_p]$ and $\mathbb{Z}[\zeta_3]$.

## Main declarations

- `bentPosPreimage`, `bentNegPreimage`: dual preimage sets $C_i(f)$ and $D_i(f)$.
- `iUnion_bentPosPreimage`, `iUnion_bentNegPreimage`, `disjoint_bentPosPreimage`,
  `disjoint_bentNegPreimage`: partition and disjointness properties.
- `bentPosCharSum`, `bentNegCharSum`: partial dual character sums $S_0(f, y)$ and $S_1(f, y)$.
- `bentPosCharSum_sub_bentNegCharSum`, `bentPosCharSum_eq`, `bentNegCharSum_eq`: inverse Walsh
  identity and exact dual-bent evaluations.
- `eq_const_of_sum_int_mul_pRootOfUnityZMod_eq_zero`,
  `sub_eq_sub_zero_of_sum_int_mul_pRootOfUnityZMod_eq`, `ternary_coeff_eq_of_sum_eq`: cyclotomic
  character orthogonality over $\mathbb{Z}[\zeta_p]$ and $\mathbb{Z}[\zeta_3]$.

## Source correspondence

- Section 2 (`\label{matback}`): `bentPosPreimage` & `bentNegPreimage` (`\label{preimages}`),
  `iUnion_bentPosPreimage` & `iUnion_bentNegPreimage` (`\eqref{preim}`), `bentPosCharSum` &
  `bentNegCharSum` (`\eqref{inverse}`, `\eqref{inversee}`), `bentPosCharSum_sub_bentNegCharSum`
  (`\eqref{invwlsh}`), `bentPosCharSum_eq` & `bentNegCharSum_eq` (Proposition `\ref{dual}`), and
  `eq_const_of_sum_int_mul_pRootOfUnityZMod_eq_zero` (Section 2.4 cyclotomic integral basis).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction
open scoped BigOperators NumberField

section PreimageAndPartialSums

variable {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]

/-- Preimage set $C_i(f) := \{\alpha \in B_+(f) \mid f^*(\alpha) = i\}$. -/
def bentPosPreimage (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (i : ZMod p) : Set V :=
  {α : V | α ∈ paryBentPosSet B f ∧ paryBentDual B f α = i}

/-- Definitional unfolding of `bentPosPreimage`. -/
lemma bentPosPreimage_def (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (i : ZMod p) :
    bentPosPreimage B f i = {α : V | α ∈ paryBentPosSet B f ∧ paryBentDual B f α = i} :=
  rfl

/-- Membership characterization for `bentPosPreimage`. -/
@[simp, grind =]
lemma mem_bentPosPreimage_iff {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p}
    {i : ZMod p} {α : V} :
    α ∈ bentPosPreimage B f i ↔ α ∈ paryBentPosSet B f ∧ paryBentDual B f α = i :=
  Iff.rfl

noncomputable instance decidableMemBentPosPreimage (B : LinearMap.BilinForm (ZMod p) V)
    (f : V → ZMod p) (i : ZMod p) : DecidablePred (· ∈ bentPosPreimage B f i) :=
  fun α ↦ inferInstanceAs (Decidable (α ∈ paryBentPosSet B f ∧ paryBentDual B f α = i))

/-- Preimage set $D_i(f) := \{\alpha \in B_-(f) \mid f^*(\alpha) = i\}$. -/
def bentNegPreimage (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (i : ZMod p) : Set V :=
  {α : V | α ∈ paryBentNegSet B f ∧ paryBentDual B f α = i}

/-- Definitional unfolding of `bentNegPreimage`. -/
lemma bentNegPreimage_def (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (i : ZMod p) :
    bentNegPreimage B f i = {α : V | α ∈ paryBentNegSet B f ∧ paryBentDual B f α = i} :=
  rfl

/-- Membership characterization for `bentNegPreimage`. -/
@[simp, grind =]
lemma mem_bentNegPreimage_iff {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p}
    {i : ZMod p} {α : V} :
    α ∈ bentNegPreimage B f i ↔ α ∈ paryBentNegSet B f ∧ paryBentDual B f α = i :=
  Iff.rfl

noncomputable instance decidableMemBentNegPreimage (B : LinearMap.BilinForm (ZMod p) V)
    (f : V → ZMod p) (i : ZMod p) : DecidablePred (· ∈ bentNegPreimage B f i) :=
  fun α ↦ inferInstanceAs (Decidable (α ∈ paryBentNegSet B f ∧ paryBentDual B f α = i))

/-- Partition $B_+(f) = \bigcup_{i \in \mathbb{F}_p} C_i(f)$. -/
lemma iUnion_bentPosPreimage (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    (⋃ i : ZMod p, bentPosPreimage B f i) = paryBentPosSet B f := by
  ext α
  simp [bentPosPreimage]

/-- Partition $B_-(f) = \bigcup_{i \in \mathbb{F}_p} D_i(f)$. -/
lemma iUnion_bentNegPreimage (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) :
    (⋃ i : ZMod p, bentNegPreimage B f i) = paryBentNegSet B f := by
  ext α
  simp [bentNegPreimage]

/-- Pairwise disjointness of $C_i(f)$ across $i \in \mathbb{F}_p$. -/
lemma disjoint_bentPosPreimage (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p)
    {i j : ZMod p} (hij : i ≠ j) :
    Disjoint (bentPosPreimage B f i) (bentPosPreimage B f j) := by
  rw [Set.disjoint_left]
  intro α hi hj
  exact hij (hi.2.symm.trans hj.2)

/-- Pairwise disjointness of $D_i(f)$ across $i \in \mathbb{F}_p$. -/
lemma disjoint_bentNegPreimage (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p)
    {i j : ZMod p} (hij : i ≠ j) :
    Disjoint (bentNegPreimage B f i) (bentNegPreimage B f j) := by
  rw [Set.disjoint_left]
  intro α hi hj
  exact hij (hi.2.symm.trans hj.2)

/-- Partial character sum
$S_0(f, y) := \sum_{\alpha \in B_+(f)} \zeta_p^{f^*(\alpha) + B(\alpha, y)}$. -/
noncomputable def bentPosCharSum (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (y : V) :
    ℂ :=
  ∑ α ∈ (paryBentPosSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)

/-- Definitional unfolding of `bentPosCharSum`. -/
lemma bentPosCharSum_def (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (y : V) :
    bentPosCharSum B f y =
      ∑ α ∈ (paryBentPosSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y) :=
  rfl

/-- Partial character sum
$S_1(f, y) := \sum_{\alpha \in B_-(f)} \zeta_p^{f^*(\alpha) + B(\alpha, y)}$. -/
noncomputable def bentNegCharSum (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (y : V) :
    ℂ :=
  ∑ α ∈ (paryBentNegSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y)

/-- Definitional unfolding of `bentNegCharSum`. -/
lemma bentNegCharSum_def (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (y : V) :
    bentNegCharSum B f y =
      ∑ α ∈ (paryBentNegSet B f).toFinset, pRootOfUnityZMod p (paryBentDual B f α + B α y) :=
  rfl

/-- Decomposition of $S_0(f, y)$ across the preimage partition $B_+(f) = \bigsqcup_i C_i(f)$. -/
lemma bentPosCharSum_eq_sum_bentPosPreimage [Fact p.Prime]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (y : V) :
    bentPosCharSum B f y =
      ∑ i : ZMod p,
        (∑ α ∈ (bentPosPreimage B f i).toFinset, pRootOfUnityZMod p (B α y)) *
          pRootOfUnityZMod p i := by
  classical
  rw [bentPosCharSum_def]
  have hunion :
      (paryBentPosSet B f).toFinset =
        Finset.univ.biUnion (fun i : ZMod p ↦ (bentPosPreimage B f i).toFinset) := by
    ext α
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_bentPosPreimage_iff]
    exact ⟨fun h ↦ ⟨paryBentDual B f α, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ : Finset (ZMod p))
        (fun i : ZMod p ↦ (bentPosPreimage B f i).toFinset) := by
    intro i _ j _ hij
    exact Set.disjoint_toFinset.mpr (disjoint_bentPosPreimage B f hij)
  rw [hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα' := (Set.mem_toFinset.mp hα).2
  rw [← hα', ← pRootOfUnityZMod_add, add_comm]

/-- Decomposition of $S_1(f, y)$ across the preimage partition $B_-(f) = \bigsqcup_i D_i(f)$. -/
lemma bentNegCharSum_eq_sum_bentNegPreimage [Fact p.Prime]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) (y : V) :
    bentNegCharSum B f y =
      ∑ i : ZMod p,
        (∑ α ∈ (bentNegPreimage B f i).toFinset, pRootOfUnityZMod p (B α y)) *
          pRootOfUnityZMod p i := by
  classical
  rw [bentNegCharSum_def]
  have hunion :
      (paryBentNegSet B f).toFinset =
        Finset.univ.biUnion (fun i : ZMod p ↦ (bentNegPreimage B f i).toFinset) := by
    ext α
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_bentNegPreimage_iff]
    exact ⟨fun h ↦ ⟨paryBentDual B f α, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ : Finset (ZMod p))
        (fun i : ZMod p ↦ (bentNegPreimage B f i).toFinset) := by
    intro i _ j _ hij
    exact Set.disjoint_toFinset.mpr (disjoint_bentNegPreimage B f hij)
  rw [hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα' := (Set.mem_toFinset.mp hα).2
  rw [← hα', ← pRootOfUnityZMod_add, add_comm]

/-- Inverse Walsh relation $S_0(f, y) - S_1(f, y) = \epsilon_{p, n}^{-1} p^{n/2} \zeta_p^{f(y)}$. -/
theorem bentPosCharSum_sub_bentNegCharSum [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {f : V → ZMod p}
    (hf : IsPAryBent B f) (y : V) :
    bentPosCharSum B f y - bentNegCharSum B f y =
      (kswBaseFactor p (Module.finrank (ZMod p) V))⁻¹ *
        Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
        pRootOfUnityZMod p (f y) :=
  sum_paryBentPosSet_sub_negSet hp2 hB_symm hB_nd hf y

/-- Evaluation of $S_0(f, y)$ for a dual-bent function. -/
theorem bentPosCharSum_eq [Fact p.Prime] (hp2 : p ≠ 2) [FiniteDimensional (ZMod p) V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsPAryDualBent B f) (y : V) :
    bentPosCharSum B f y =
      if p ^ Module.finrank (ZMod p) V % 4 = 1 then
        (if paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 then
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (f y)
        else 0)
      else
        (if paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 then 0
        else
          -Complex.I * Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (f y)) :=
  sum_paryBentPosSet_eq hp2 hB_symm hB_nd hf y

/-- Evaluation of $S_1(f, y)$ for a dual-bent function. -/
theorem bentNegCharSum_eq [Fact p.Prime] (hp2 : p ≠ 2) [FiniteDimensional (ZMod p) V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsPAryDualBent B f) (y : V) :
    bentNegCharSum B f y =
      if p ^ Module.finrank (ZMod p) V % 4 = 1 then
        (if paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 then 0
        else
          -Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (f y))
      else
        (if paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 then
          Complex.I * Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
            pRootOfUnityZMod p (f y)
        else 0) :=
  sum_paryBentNegSet_eq hp2 hB_symm hB_nd hf y

/-- Equivalence between `paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 = true` and
`IsBentTypePlus` for dual-bent `f`. -/
lemma paryBentSign_dual_add_bilin_iff_typePlus [Fact p.Prime]
    {B : LinearMap.BilinForm (ZMod p) V}
    (hB_symm : B.IsSymm) {f : V → ZMod p} (hf : IsPAryDualBent B f) (y : V) :
    paryBentSign B (fun α ↦ paryBentDual B f α + B α y) 0 = true ↔
      IsBentTypePlus B (fun α ↦ paryBentDual B f α + B α y) := by
  rw [isBentTypePlus_iff]
  exact ⟨fun h ↦ ⟨isPAryBent_add_bilin hB_symm hf.2 y, h⟩, fun h ↦ h.2⟩

end PreimageAndPartialSums

/-! ### 2. Cyclotomic Orthogonality, Evenness, and Type Relations -/

section CyclotomicOrthogonality

private noncomputable def evalCycloRingC (p : ℕ) [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    𝓞 (CyclotomicField p ℚ) →+* ℂ :=
  let hp : p.Prime := Fact.out
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  let hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
  let hprimC := isPrimitiveRoot_pRootOfUnity p hp.ne_zero
  (((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm
    ⟨pRootOfUnity p, (mem_primitiveRoots hp.pos).mpr hprimC⟩).toRingHom).comp
    (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ))

private lemma evalCycloRingC_injective (p : ℕ) [Fact p.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    Function.Injective (evalCycloRingC p) := by
  let hp : p.Prime := Fact.out
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  let hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
  let hprimC := isPrimitiveRoot_pRootOfUnity p hp.ne_zero
  exact (((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm
    ⟨pRootOfUnity p, (mem_primitiveRoots hp.pos).mpr hprimC⟩).toRingHom.injective).comp
    (FaithfulSMul.algebraMap_injective (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ))

/-- **Cyclotomic character orthogonality**: for any prime $p$, if integer coefficients
$c : \mathrm{ZMod}\ p \to \mathbb{Z}$ satisfy $\sum_{j \in \mathbb{F}_p} c(j) \zeta_p^j = 0$,
then $c$ is constant ($c(j) = c(0)$ for all $j \in \mathbb{F}_p$). -/
theorem eq_const_of_sum_int_mul_pRootOfUnityZMod_eq_zero {p : ℕ} [Fact p.Prime]
    (c : ZMod p → ℤ)
    (h : (∑ j : ZMod p, (c j : ℂ) * pRootOfUnityZMod p j) = 0) :
    ∀ j : ZMod p, c j = c 0 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta p ℚ K) p :=
    IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ₀ : 𝓞 K := hζ.toInteger
  let pb : PowerBasis ℤ (𝓞 K) := hζ.integralPowerBasis
  have hpb_dim : pb.dim = p - 1 := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime hp]
  have hpb_gen : pb.gen = ζ₀ := hζ.integralPowerBasis_gen
  let evalC : 𝓞 K →+* ℂ := evalCycloRingC p
  have hevalC_ζ₀ : evalC ζ₀ = pRootOfUnity p := by
    let hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
    let hprimC := isPrimitiveRoot_pRootOfUnity p hp.ne_zero
    let z : primitiveRoots p ℂ := ⟨pRootOfUnity p, (mem_primitiveRoots hp.pos).mpr hprimC⟩
    have h := hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr
      ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm z)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hevalC_pow (a : ZMod p) : evalC (ζ₀ ^ a.val) = pRootOfUnityZMod p a := by
    rw [map_pow, hevalC_ζ₀, pRootOfUnityZMod_def]
  have hring_zero : ∑ j : ZMod p, (c j : 𝓞 K) * ζ₀ ^ j.val = 0 := by
    apply evalCycloRingC_injective p
    rw [map_sum, map_zero, ← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_intCast, hevalC_pow]
  have hsum_zeta : ∑ k ∈ Finset.range p, ζ₀ ^ k = 0 := by
    apply evalCycloRingC_injective p
    rw [map_sum, map_zero]
    have hbij : (∑ k ∈ Finset.range p, evalC (ζ₀ ^ k)) = ∑ a : ZMod p, pRootOfUnityZMod p a := by
      refine Finset.sum_bij (fun k _ ↦ (k : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), by simp⟩) (fun k hk ↦ ?_)
      · rw [Finset.mem_range] at hk₁ hk₂
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
      · rw [Finset.mem_range] at hk
        rw [map_pow, hevalC_ζ₀, pRootOfUnityZMod_def, ZMod.val_natCast_of_lt hk]
    rw [hbij, sum_pRootOfUnityZMod p hp.one_lt]
  have hsplit : ∑ k ∈ Finset.range p, ζ₀ ^ k =
      (∑ k ∈ Finset.range (p - 1), ζ₀ ^ k) + ζ₀ ^ (p - 1) := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hp.pos]
    rw [Finset.sum_range_succ]
  have hpred : ζ₀ ^ (p - 1) = - ∑ k ∈ Finset.range (p - 1), ζ₀ ^ k :=
    eq_neg_of_add_eq_zero_right (hsplit.symm.trans hsum_zeta)
  have hbij_zmod :
      (∑ j : ZMod p, (c j : 𝓞 K) * ζ₀ ^ j.val) =
        ∑ k ∈ Finset.range p, (c (k : ZMod p) : 𝓞 K) * ζ₀ ^ k := by
    refine Finset.sum_bij (fun j _ ↦ j.val)
      (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
      (fun j₁ _ j₂ _ heq ↦ ZMod.val_injective p heq)
      (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun j _ ↦ by simp)
  rw [hbij_zmod] at hring_zero
  have hsplit_sum :
      (∑ k ∈ Finset.range p, (c (k : ZMod p) : 𝓞 K) * ζ₀ ^ k) =
        (∑ k ∈ Finset.range (p - 1), (c (k : ZMod p) : 𝓞 K) * ζ₀ ^ k) +
          (c ((p - 1 : ℕ) : ZMod p) : 𝓞 K) * ζ₀ ^ (p - 1) := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hp.pos]
    rw [Finset.sum_range_succ]
  rw [hsplit_sum, hpred, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    at hring_zero
  have hbasis_zero :
      ∑ i : Fin pb.dim,
        ((c (i.1 : ZMod p) - c ((p - 1 : ℕ) : ZMod p) : ℤ) • pb.basis i) = 0 := by
    have hreidx :
        (∑ i : Fin pb.dim, ((c (i.1 : ZMod p) - c ((p - 1 : ℕ) : ZMod p) : ℤ) • pb.basis i)) =
          ∑ k ∈ Finset.range (p - 1),
            ((c (k : ZMod p) : 𝓞 K) * ζ₀ ^ k - (c ((p - 1 : ℕ) : ZMod p) : 𝓞 K) * ζ₀ ^ k) := by
      rw [← hpb_dim, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pb.basis_eq_pow, hpb_gen, zsmul_eq_mul, Int.cast_sub, sub_mul]
    rw [hreidx, hring_zero]
  have hcoeff_eq : ∀ k : ℕ, k < p - 1 → c (k : ZMod p) = c ((p - 1 : ℕ) : ZMod p) := by
    intro k hk
    let idx : Fin pb.dim := ⟨k, by omega⟩
    let proj : (Fin pb.dim →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lapply idx
    have hrepr := congrArg (fun x ↦ proj (pb.basis.repr x)) hbasis_zero
    simp only [map_sum, map_zsmul, pb.basis.repr_self, proj, Finsupp.lapply_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, map_zero] at hrepr
    rw [Finset.sum_eq_single idx (fun _ _ hne ↦ by simp [hne])
      (fun hnot ↦ absurd (Finset.mem_univ idx) hnot)] at hrepr
    simp only [↓reduceIte] at hrepr
    exact sub_eq_zero.mp hrepr
  have hall_eq_last : ∀ j : ZMod p, c j = c ((p - 1 : ℕ) : ZMod p) := by
    intro j
    have hj_lt : j.val < p := ZMod.val_lt j
    by_cases hlt : j.val < p - 1
    · simpa using hcoeff_eq j.val hlt
    · have heq : j.val = p - 1 := by omega
      have hj : j = ((p - 1 : ℕ) : ZMod p) := by
        apply ZMod.val_injective p
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      rw [hj]
  intro j
  exact (hall_eq_last j).trans (hall_eq_last 0).symm

/-- Corollary: if $\sum_j a_j \zeta_p^j = \sum_j b_j \zeta_p^j$ with $a_j, b_j \in \mathbb{Z}$,
then $a_j - b_j = a_0 - b_0$ for all $j \in \mathbb{F}_p$. -/
lemma sub_eq_sub_zero_of_sum_int_mul_pRootOfUnityZMod_eq {p : ℕ} [Fact p.Prime]
    (a b : ZMod p → ℤ)
    (h : (∑ j : ZMod p, (a j : ℂ) * pRootOfUnityZMod p j) =
      ∑ j : ZMod p, (b j : ℂ) * pRootOfUnityZMod p j) :
    ∀ j : ZMod p, a j - b j = a 0 - b 0 := by
  refine eq_const_of_sum_int_mul_pRootOfUnityZMod_eq_zero (fun j ↦ a j - b j) ?_
  have hsub :
      (∑ j : ZMod p, ((a j - b j : ℤ) : ℂ) * pRootOfUnityZMod p j) =
        (∑ j : ZMod p, (a j : ℂ) * pRootOfUnityZMod p j) -
          ∑ j : ZMod p, (b j : ℂ) * pRootOfUnityZMod p j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hsub, h, sub_self]

/-- Over $\mathbb{F}_3$, two decompositions $a_0 + a_1 \zeta_3 + a_2 \zeta_3^2$ and
$b_0 + b_1 \zeta_3 + b_2 \zeta_3^2$ with equal sums $a_0 + a_1 + a_2 = b_0 + b_1 + b_2$ have
identical coefficients. -/
lemma ternary_coeff_eq_of_sum_eq (a b : ZMod 3 → ℤ)
    (hzeta : (∑ j : ZMod 3, (a j : ℂ) * pRootOfUnityZMod 3 j) =
      ∑ j : ZMod 3, (b j : ℂ) * pRootOfUnityZMod 3 j)
    (hsum : a 0 + a 1 + a 2 = b 0 + b 1 + b 2) :
    ∀ j : ZMod 3, a j = b j := by
  have hdiff := sub_eq_sub_zero_of_sum_int_mul_pRootOfUnityZMod_eq a b hzeta
  have h1 := hdiff 1
  have h2 := hdiff 2
  intro j
  fin_cases j
  · change a 0 = b 0; omega
  · change a 1 = b 1; omega
  · change a 2 = b 2; omega

end CyclotomicOrthogonality

end Papers.arxiv_2201_07113
