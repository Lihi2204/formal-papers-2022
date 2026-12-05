module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Cohomology of
   modified Rota-Baxter Leibniz algebra of weight $\lambda$", arXiv:2211.07944,
   https://arxiv.org/abs/2211.07944. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07944.Operators
public import PaperLib.Topology.LeibnizCohomology.CochainComplex.Cohomology

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module

/-!
# Chain Map Between Loday–Pirashvili and Induced Modified Rota–Baxter Cochains

This module formalizes Definition 4.1 and Lemma 4.2 of Section 4 (`\label{sec4}`) of Bibhash Mondal
and Ripan Saha, *"Cohomology of modified Rota-Baxter Leibniz algebra of weight $\lambda$"*
(`arXiv:2211.07944`): using the Loday–Pirashvili cochain complex `LeibnizBimodule.coboundary` for
`(𝔤, [·, ·])` with coefficients in `(V, l_V, r_V)` and for `(𝔤, [·, ·]_T)` with coefficients in
`(V, l_V', r_V')`, we construct the chain map
`φ^n : MultilinearMap K (fun _ : Fin n ↦ 𝔤) V →ₗ[K]
  MultilinearMap K (fun _ : Fin n ↦ InducedMRBLeibniz lam T) V`
and prove `φ^{n+1} ∘ δ^n = ∂^n ∘ φ^n` in all degrees `n : ℕ`.

## Main declarations

- `Papers.arxiv_2211_07944.mrbChainMap`: the chain map
  `φ^n : C^n_{LA}(𝔤, V) →ₗ[K] C^n_{mRBO}(𝔤, V)` (Definition 4.1).
- `Papers.arxiv_2211_07944.mrbChainMap_zero`, `Papers.arxiv_2211_07944.mrbChainMap_one`,
  `Papers.arxiv_2211_07944.mrbChainMap_two`: explicit evaluations in degrees `0`, `1`, and `2`.
- `Papers.arxiv_2211_07944.mrbChainMap_comp_coboundary`: Lemma 4.2, proving
  `φ^{n+1} (δ^n f) = ∂^n (φ^n f)` for every `n : ℕ`.

## Source correspondence

- `main.tex`, Section 4 (`\label{sec4}`):
  * Definition 4.1 (lines 322–333): `mrbChainMap`, `mrbChainMap_zero`, `mrbChainMap_one`,
    `mrbChainMap_two` (with the repaired degree-`0` identity and even-`r` sign/exponent; see
    `README.md#formalization-notes`).
  * Lemma 4.2 (`\label{lemma 4.2}`, lines 334–339): `mrbChainMap_comp_coboundary`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07944

universe u v w

/-! ### The chain map `φ^n : C^n_{LA}(𝔤, V) →ₗ[K] C^n_{mRBO}(𝔤, V)` and Lemma 4.2 -/

section ChainMap

variable {K : Type u} {𝔤 : Type v} {V : Type w} [CommRing K]
variable [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] [AddCommGroup V] [Module K V]

/-- Coordinatewise action of a subset `S : Finset (Fin n)` on `x : Fin n → 𝔤`: keeps `x k` for
`k ∈ S` and applies `T` to `x k` for `k ∉ S`. -/
def mrbSubsetMap (lam : K) (T : 𝔤 →ₗ[K] 𝔤) {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    InducedMRBLeibniz lam T →ₗ[K] 𝔤 :=
  if k ∈ S then
    { toFun := fun x ↦ (InducedMRBLeibniz.ofInduced lam T).symm x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  else
    { toFun := fun x ↦ T ((InducedMRBLeibniz.ofInduced lam T).symm x)
      map_add' := fun _ _ ↦ map_add T _ _
      map_smul' := fun _ _ ↦ map_smul T _ _ }

/-- Postcomposition of a multilinear cochain with a `K`-linear endomorphism `TV : V →ₗ[K] V`. -/
def postCompMultilinear {M : Type*} [AddCommMonoid M] [Module K M] (TV : V →ₗ[K] V) {n : ℕ}
    (g : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ M) V) :
    MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ M) V where
  toFun x := TV (g x)
  map_update_add' x i a b := by rw [g.map_update_add, map_add]
  map_update_smul' x i r a := by rw [g.map_update_smul, map_smul]

/-- Evaluation of `postCompMultilinear`. -/
@[simp] theorem postCompMultilinear_apply {M : Type*} [AddCommMonoid M] [Module K M]
    (TV : V →ₗ[K] V) {n : ℕ} (g : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ M) V)
    (x : Fin n → M) :
    postCompMultilinear TV g x = TV (g x) := rfl

/-- Single-subset summand in Definition 4.1 for `S : Finset (Fin n)`:
`(-lam)^{|S|/2} • f(act_S(x))` when `Even |S|`, and
`- (-lam)^{|S|/2} • TV(f(act_S(x)))` when `Odd |S|`. -/
def mrbSubsetSummand (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (TV : V →ₗ[K] V) {n : ℕ}
    (S : Finset (Fin n)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ 𝔤) V →ₗ[K]
      MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ InducedMRBLeibniz lam T) V where
  toFun f :=
    let base := f.compLinearMap (mrbSubsetMap lam T S)
    if Even S.card then
      (-lam) ^ (S.card / 2) • base
    else
      -((-lam) ^ (S.card / 2) • postCompMultilinear TV base)
  map_add' f g := MultilinearMap.ext fun x ↦ by
    dsimp only
    split_ifs <;>
      simp only [add_apply, neg_apply, smul_apply,
        MultilinearMap.compLinearMap_apply, postCompMultilinear_apply, map_add, smul_add];
      abel
  map_smul' r f := MultilinearMap.ext fun x ↦ by
    dsimp only
    split_ifs <;>
      simp only [smul_apply, neg_apply, MultilinearMap.compLinearMap_apply,
        postCompMultilinear_apply, map_smul, smul_neg, RingHom.id_apply]
    · rw [smul_comm ((-lam) ^ (S.card / 2)) r]
    · rw [smul_comm ((-lam) ^ (S.card / 2)) r]

/-- Pointwise evaluation formula for `mrbSubsetSummand` valid on arbitrary functions `g`. -/
def mrbSubsetSummandEval (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (TV : V →ₗ[K] V) {n : ℕ}
    (S : Finset (Fin n)) (g : (Fin n → 𝔤) → V) (x : Fin n → InducedMRBLeibniz lam T) : V :=
  if Even S.card then
    (-lam) ^ (S.card / 2) • g (fun k ↦ mrbSubsetMap lam T S k (x k))
  else
    -((-lam) ^ (S.card / 2) • TV (g (fun k ↦ mrbSubsetMap lam T S k (x k))))

/-- `mrbSubsetSummand` agrees with `mrbSubsetSummandEval`. -/
theorem mrbSubsetSummand_apply (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (TV : V →ₗ[K] V) {n : ℕ}
    (S : Finset (Fin n)) (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ 𝔤) V)
    (x : Fin n → InducedMRBLeibniz lam T) :
    mrbSubsetSummand lam T TV S f x = mrbSubsetSummandEval lam T TV S f x := by
  dsimp only [mrbSubsetSummand, mrbSubsetSummandEval, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> rfl

/-- Definition 4.1: the chain map `φ^n : C^n_{LA}(𝔤, V) →ₗ[K] C^n_{mRBO}(𝔤, V)` defined for all
`n : ℕ` by summing over subsets `S : Finset (Fin n)`. -/
def mrbChainMap (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (TV : V →ₗ[K] V) (n : ℕ) :
    MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ 𝔤) V →ₗ[K]
      MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ InducedMRBLeibniz lam T) V :=
  ∑ S : Finset (Fin n), mrbSubsetSummand lam T TV S

/-- Degree-`0` evaluation of `mrbChainMap` at `0 : Fin 0 → InducedMRBLeibniz lam T`. -/
theorem mrbChainMap_zero_apply (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (TV : V →ₗ[K] V)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V) :
    mrbChainMap lam T TV 0 f 0 = f 0 := by
  rw [mrbChainMap, LinearMap.sum_apply, sum_apply, Finset.univ_unique, Finset.sum_singleton]
  have hd : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
  simp only [hd, mrbSubsetSummand, LinearMap.coe_mk, AddHom.coe_mk, Finset.card_empty,
    Even.zero, ↓reduceIte, Nat.zero_div, pow_zero, one_smul, MultilinearMap.compLinearMap_apply]
  congr 1
  exact Subsingleton.elim _ _

/-- Degree-`0` evaluation of `mrbChainMap`: `φ^0(f) = f` (identified via `cochainZeroEquiv`). -/
theorem mrbChainMap_zero (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (TV : V →ₗ[K] V) (f : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V) :
    LeibnizBimodule.cochainZeroEquiv K (InducedMRBLeibniz lam T) V (mrbChainMap lam T TV 0 f) =
      LeibnizBimodule.cochainZeroEquiv K 𝔤 V f :=
  mrbChainMap_zero_apply lam T TV f

/-- Degree-`1` evaluation of `mrbChainMap`: `φ^1(f)(a) = f(T a) - T_V(f(a))`. -/
theorem mrbChainMap_one (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (TV : V →ₗ[K] V)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ 𝔤) V) (a : 𝔤) :
    mrbChainMap lam T TV 1 f (fun _ ↦ InducedMRBLeibniz.ofInduced lam T a) =
      f (fun _ ↦ T a) - TV (f (fun _ ↦ a)) := by
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := by decide
  have h12 : (1 : ℕ) / 2 = 0 := rfl
  simp only [mrbChainMap, hu, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton, LinearMap.add_apply, add_apply, mrbSubsetSummand,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.card_empty, Even.zero, ↓reduceIte,
    pow_zero, one_smul, Finset.card_singleton, Nat.not_even_one, h12,
    MultilinearMap.compLinearMap_apply, neg_apply, postCompMultilinear_apply, sub_eq_add_neg]
  have h0 : (fun i : Fin 1 ↦ mrbSubsetMap lam T {0} i (InducedMRBLeibniz.ofInduced lam T a)) =
      fun _ ↦ a := funext fun i ↦ by fin_cases i; rfl
  rw [h0]
  rfl

/-- Degree-`2` evaluation of `mrbChainMap`:
`φ^2(f)(a, b) = f(T a, T b) - T_V(f(a, T b)) - T_V(f(T a, b)) - lam • f(a, b)`. -/
theorem mrbChainMap_two (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (TV : V →ₗ[K] V)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V) (a b : 𝔤) :
    mrbChainMap lam T TV 2 f
        ![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] =
      f ![T a, T b] - TV (f ![a, T b]) - TV (f ![T a, b]) - lam • f ![a, b] := by
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hm0 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} :
      Finset (Finset (Fin 2))) := by decide
  have hm1 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} :
      Finset (Finset (Fin 2))) := by decide
  have hm2 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have he0 : Even (∅ : Finset (Fin 2)).card := by decide
  have ho1 : ¬ Even ({0} : Finset (Fin 2)).card := by decide
  have ho2 : ¬ Even ({1} : Finset (Fin 2)).card := by decide
  have he3 : Even ({0, 1} : Finset (Fin 2)).card := by decide
  have hd0 : (∅ : Finset (Fin 2)).card / 2 = 0 := by decide
  have hd1 : ({0} : Finset (Fin 2)).card / 2 = 0 := by decide
  have hd2 : ({1} : Finset (Fin 2)).card / 2 = 0 := by decide
  have hd3 : ({0, 1} : Finset (Fin 2)).card / 2 = 1 := by decide
  simp only [mrbChainMap, hu, Finset.sum_insert hm0, Finset.sum_insert hm1,
    Finset.sum_insert (Finset.notMem_singleton.mpr hm2), Finset.sum_singleton,
    LinearMap.add_apply, add_apply, mrbSubsetSummand]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, he0, ho1, ho2, he3, ↓reduceIte,
    hd0, hd1, hd2, hd3, pow_zero, pow_one, one_smul, MultilinearMap.compLinearMap_apply,
    neg_apply, smul_apply, postCompMultilinear_apply, neg_smul]
  have hf0 : (fun k : Fin 2 ↦ mrbSubsetMap lam T ∅ k
      (![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] k)) =
      ![T a, T b] := by ext k; fin_cases k <;> rfl
  have hf1 : (fun k : Fin 2 ↦ mrbSubsetMap lam T {0} k
      (![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] k)) =
      ![a, T b] := by ext k; fin_cases k <;> rfl
  have hf2 : (fun k : Fin 2 ↦ mrbSubsetMap lam T {1} k
      (![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] k)) =
      ![T a, b] := by ext k; fin_cases k <;> rfl
  have hf3 : (fun k : Fin 2 ↦ mrbSubsetMap lam T {0, 1} k
      (![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] k)) =
      ![a, b] := by ext k; fin_cases k <;> rfl
  rw [hf0, hf1, hf2, hf3]
  abel

/-! #### Combinatorial proof of Lemma 4.2 (`φ^{n+1} ∘ δ^n = ∂^n ∘ φ^n`) -/

private def liftSubset {n : ℕ} (i : Fin (n + 1)) (S₀ : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S₀.map ⟨i.succAbove, i.succAbove_right_injective⟩

private lemma notMem_liftSubset {n : ℕ} (i : Fin (n + 1)) (S₀ : Finset (Fin n)) :
    i ∉ liftSubset i S₀ := by
  simp [liftSubset, Fin.succAbove_ne]

private lemma card_liftSubset {n : ℕ} (i : Fin (n + 1)) (S₀ : Finset (Fin n)) :
    (liftSubset i S₀).card = S₀.card :=
  Finset.card_map _

private lemma mem_liftSubset_iff {n : ℕ} (i : Fin (n + 1)) (S₀ : Finset (Fin n)) (k : Fin n) :
    i.succAbove k ∈ liftSubset i S₀ ↔ k ∈ S₀ := by
  simp [liftSubset]

private lemma sum_finset_split_at {M : Type*} [AddCommMonoid M] {n : ℕ}
    (i : Fin (n + 1)) (F : Finset (Fin (n + 1)) → M) :
    ∑ S : Finset (Fin (n + 1)), F S =
      ∑ S₀ : Finset (Fin n), (F (liftSubset i S₀) + F (insert i (liftSubset i S₀))) := by
  rw [Finset.sum_add_distrib]
  have hdisj : Disjoint (Finset.univ.image (liftSubset i))
      (Finset.univ.image (fun S₀ ↦ insert i (liftSubset i S₀))) := by
    rw [Finset.disjoint_left]
    rintro S h1 h2
    rcases Finset.mem_image.mp h1 with ⟨S₀, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨S₁, _, hEq⟩
    have hi : i ∈ liftSubset i S₀ := hEq ▸ Finset.mem_insert_self i _
    exact notMem_liftSubset i S₀ hi
  have hunion : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
      (Finset.univ.image (liftSubset i)) ∪
        (Finset.univ.image (fun S₀ ↦ insert i (liftSubset i S₀))) := by
    ext S
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image]
    let S₀ : Finset (Fin n) := S.preimage i.succAbove i.succAbove_right_injective.injOn
    have hsub : liftSubset i S₀ = S.erase i := by
      ext m
      simp only [liftSubset, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_preimage,
        Finset.mem_erase, S₀]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨Fin.succAbove_ne i k, hk⟩
      · rintro ⟨hmi, hm⟩
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hmi
        exact ⟨k, hm, rfl⟩
    by_cases hi : i ∈ S
    · right; refine ⟨S₀, trivial, ?_⟩
      rw [hsub, Finset.insert_erase hi]
    · left; refine ⟨S₀, trivial, ?_⟩
      rw [hsub, Finset.erase_eq_of_notMem hi]
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
  · intro S₁ _ S₂ _ hEq
    have h1 := congrArg (fun s ↦ s.erase i) hEq
    simp only [Finset.erase_insert (notMem_liftSubset i S₁),
      Finset.erase_insert (notMem_liftSubset i S₂)] at h1
    ext k
    rw [← mem_liftSubset_iff i S₁ k, ← mem_liftSubset_iff i S₂ k, h1]
  · intro S₁ _ S₂ _ hEq
    ext k
    rw [← mem_liftSubset_iff i S₁ k, ← mem_liftSubset_iff i S₂ k, hEq]

private lemma odd_succ_div_two (c : ℕ) (hc : Even c) : (c + 1) / 2 = c / 2 := by
  rcases hc with ⟨m, rfl⟩; omega

private lemma odd_div_two_succ (c : ℕ) (hc : ¬ Even c) : (c + 1) / 2 = c / 2 + 1 := by
  rw [Nat.not_even_iff_odd] at hc
  rcases hc with ⟨m, rfl⟩; omega

private lemma removeNth_mrbSubsetMap_lift {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {n : ℕ}
    (i : Fin (n + 1)) (S₀ : Finset (Fin n)) (x : Fin (n + 1) → InducedMRBLeibniz lam T) :
    Fin.removeNth i (fun m ↦ mrbSubsetMap lam T (liftSubset i S₀) m (x m)) =
      fun k ↦ mrbSubsetMap lam T S₀ k (Fin.removeNth i x k) := by
  ext k
  simp [Fin.removeNth, mrbSubsetMap, mem_liftSubset_iff]

private lemma removeNth_mrbSubsetMap_insert {lam : K} {T : 𝔤 →ₗ[K] 𝔤} {n : ℕ}
    (i : Fin (n + 1)) (S₀ : Finset (Fin n)) (x : Fin (n + 1) → InducedMRBLeibniz lam T) :
    Fin.removeNth i (fun m ↦ mrbSubsetMap lam T (insert i (liftSubset i S₀)) m (x m)) =
      fun k ↦ mrbSubsetMap lam T S₀ k (Fin.removeNth i x k) := by
  ext k
  have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
  simp [Fin.removeNth, mrbSubsetMap, hne, mem_liftSubset_iff]

/-- Lemma 4.2 (`\label{lemma 4.2}`): `φ^{n+1}(δ^n f) = ∂^n(φ^n f)` for all `n : ℕ`. -/
theorem mrbChainMap_comp_coboundary (lam : K) (T : 𝔤 →ₗ[K] 𝔤)
    [hT : IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [hTV : IsMRBLeibnizBimodule lam T B TV]
    (n : ℕ) (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ 𝔤) V) :
    mrbChainMap lam T TV (n + 1) (B.coboundary n f) =
      (inducedLeibnizBimodule lam T B TV).coboundary n (mrbChainMap lam T TV n f) := by
  ext x
  have hlact :
      (∑ S : Finset (Fin (n + 1)),
        mrbSubsetSummandEval lam T TV S
          (fun y ↦ ∑ i : Fin n, (-1 : ℤ) ^ (i.val : ℕ) •
            B.lact (y i.castSucc) (f (Fin.removeNth i.castSucc y))) x) =
      ∑ i : Fin n, (-1 : ℤ) ^ (i.val : ℕ) •
        (inducedLeibnizBimodule lam T B TV).lact (x i.castSucc)
          (mrbChainMap lam T TV n f (Fin.removeNth i.castSucc x)) := by
    have hite_sum_n : ∀ (p : Prop) [Decidable p] (g₁ g₂ : Fin n → V),
        (if p then ∑ a : Fin n, g₁ a else ∑ a : Fin n, g₂ a) =
          ∑ a : Fin n, if p then g₁ a else g₂ a := by
      intro p _ g₁ g₂; split_ifs <;> rfl
    simp only [mrbSubsetSummandEval, Finset.smul_sum, map_sum]
    simp_rw [← Finset.sum_neg_distrib (G := V)]
    simp_rw [hite_sum_n]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_finset_split_at i.castSucc]
    simp only [mrbChainMap, LinearMap.sum_apply, sum_apply,
      mrbSubsetSummand, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
    have hnot : i.castSucc ∉ liftSubset i.castSucc S₀ := notMem_liftSubset i.castSucc S₀
    have hcard1 : (liftSubset i.castSucc S₀).card = S₀.card := card_liftSubset i.castSucc S₀
    have hcard2 : (insert i.castSucc (liftSubset i.castSucc S₀)).card = S₀.card + 1 :=
      Finset.card_insert_of_notMem hnot |>.trans (congrArg (· + 1) hcard1)
    have hrem1 := removeNth_mrbSubsetMap_lift i.castSucc S₀ x
    have hrem2 := removeNth_mrbSubsetMap_insert i.castSucc S₀ x
    have hx1 : mrbSubsetMap lam T (liftSubset i.castSucc S₀) i.castSucc (x i.castSucc) =
        T ((InducedMRBLeibniz.ofInduced lam T).symm (x i.castSucc)) := by
      simp [mrbSubsetMap, hnot]; rfl
    have hx2 : mrbSubsetMap lam T (insert i.castSucc (liftSubset i.castSucc S₀))
        i.castSucc (x i.castSucc) =
        (InducedMRBLeibniz.ofInduced lam T).symm (x i.castSucc) := by
      simp [mrbSubsetMap]; rfl
    by_cases hev : Even S₀.card
    · have hodd2 : ¬ Even (insert i.castSucc (liftSubset i.castSucc S₀)).card := by
        rw [hcard2, Nat.even_add_one]; exact not_not_intro hev
      have hdiv2 : (insert i.castSucc (liftSubset i.castSucc S₀)).card / 2 = S₀.card / 2 := by
        rw [hcard2]; exact odd_succ_div_two S₀.card hev
      simp only [hev, hodd2, ↓reduceIte, hcard1, hdiv2, smul_apply,
        MultilinearMap.compLinearMap_apply, hrem1, hrem2, hx1, hx2,
        inducedLeibnizBimodule_lact_apply, map_smul, smul_sub, ← Int.cast_smul_eq_zsmul K,
        smul_smul]
      module
    · have hev2 : Even (insert i.castSucc (liftSubset i.castSucc S₀)).card := by
        rw [hcard2, Nat.even_add_one]; exact hev
      have hdiv2 : (insert i.castSucc (liftSubset i.castSucc S₀)).card / 2 = S₀.card / 2 + 1 := by
        rw [hcard2]; exact odd_div_two_succ S₀.card hev
      simp only [hev, hev2, ↓reduceIte, hcard1, hdiv2, smul_apply,
        neg_apply, MultilinearMap.compLinearMap_apply, postCompMultilinear_apply,
        hrem1, hrem2, hx1, hx2, inducedLeibnizBimodule_lact_apply, map_smul, map_neg,
        smul_neg, smul_sub, pow_succ, ← Int.cast_smul_eq_zsmul K, smul_smul]
      rw [hTV.lact_op]
      simp only [map_add, smul_add, smul_smul]
      module
  have hract :
      (∑ S : Finset (Fin (n + 1)),
        mrbSubsetSummandEval lam T TV S
          (fun y ↦ (-1 : ℤ) ^ (n + 1) •
            B.ract (f (Fin.init y)) (y (Fin.last n))) x) =
      (-1 : ℤ) ^ (n + 1) •
        (inducedLeibnizBimodule lam T B TV).ract
          (mrbChainMap lam T TV n f (Fin.init x)) (x (Fin.last n)) := by
    simp only [mrbSubsetSummandEval, ← Fin.removeNth_last]
    rw [sum_finset_split_at (Fin.last n)]
    simp only [mrbChainMap, LinearMap.sum_apply, sum_apply,
      mrbSubsetSummand, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_sum₂,
      inducedLeibnizBimodule_ract_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
    have hnot : Fin.last n ∉ liftSubset (Fin.last n) S₀ := notMem_liftSubset (Fin.last n) S₀
    have hcard1 : (liftSubset (Fin.last n) S₀).card = S₀.card := card_liftSubset (Fin.last n) S₀
    have hcard2 : (insert (Fin.last n) (liftSubset (Fin.last n) S₀)).card = S₀.card + 1 :=
      Finset.card_insert_of_notMem hnot |>.trans (congrArg (· + 1) hcard1)
    have hrem1 := removeNth_mrbSubsetMap_lift (Fin.last n) S₀ x
    have hrem2 := removeNth_mrbSubsetMap_insert (Fin.last n) S₀ x
    have hx1 : mrbSubsetMap lam T (liftSubset (Fin.last n) S₀) (Fin.last n) (x (Fin.last n)) =
        T ((InducedMRBLeibniz.ofInduced lam T).symm (x (Fin.last n))) := by
      simp [mrbSubsetMap, hnot]; rfl
    have hx2 : mrbSubsetMap lam T (insert (Fin.last n) (liftSubset (Fin.last n) S₀))
        (Fin.last n) (x (Fin.last n)) =
        (InducedMRBLeibniz.ofInduced lam T).symm (x (Fin.last n)) := by
      simp [mrbSubsetMap]; rfl
    by_cases hev : Even S₀.card
    · have hodd2 : ¬ Even (insert (Fin.last n) (liftSubset (Fin.last n) S₀)).card := by
        rw [hcard2, Nat.even_add_one]; exact not_not_intro hev
      have hdiv2 : (insert (Fin.last n) (liftSubset (Fin.last n) S₀)).card / 2 = S₀.card / 2 := by
        rw [hcard2]; exact odd_succ_div_two S₀.card hev
      simp only [hev, hodd2, ↓reduceIte, hcard1, hdiv2, smul_apply,
        LinearMap.smul_apply, MultilinearMap.compLinearMap_apply, hrem1, hrem2, hx1, hx2,
        map_smul, smul_sub, ← Int.cast_smul_eq_zsmul K, smul_smul]
      module
    · have hev2 : Even (insert (Fin.last n) (liftSubset (Fin.last n) S₀)).card := by
        rw [hcard2, Nat.even_add_one]; exact hev
      have hdiv2 : (insert (Fin.last n) (liftSubset (Fin.last n) S₀)).card / 2 =
          S₀.card / 2 + 1 := by
        rw [hcard2]; exact odd_div_two_succ S₀.card hev
      simp only [hev, hev2, ↓reduceIte, hcard1, hdiv2, smul_apply,
        LinearMap.smul_apply, neg_apply, LinearMap.neg_apply,
        MultilinearMap.compLinearMap_apply, postCompMultilinear_apply,
        hrem1, hrem2, hx1, hx2, map_smul, map_neg, smul_sub, pow_succ,
        ← Int.cast_smul_eq_zsmul K, smul_smul]
      rw [hTV.ract_op]
      simp only [map_add, smul_add, smul_neg, smul_smul]
      module
  have hbrack :
      (∑ S : Finset (Fin (n + 1)),
        mrbSubsetSummandEval lam T TV S
          (fun y ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
            (-1 : ℤ) ^ (i.val + 1) •
              f (Function.update (i.castSucc.removeNth y) j ⁅y i.castSucc, y j.succ⁆)) x) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ (i.val + 1) •
          mrbChainMap lam T TV n f
            (Function.update (i.castSucc.removeNth x) j ⁅x i.castSucc, x j.succ⁆) := by
    have hite_sum_n : ∀ (p : Prop) [Decidable p] (g₁ g₂ : Fin n → V),
        (if p then ∑ a : Fin n, g₁ a else ∑ a : Fin n, g₂ a) =
          ∑ a : Fin n, if p then g₁ a else g₂ a := by
      intro p _ g₁ g₂; split_ifs <;> rfl
    have hite_sum_Ici : ∀ (i : Fin n) (p : Prop) [Decidable p] (g₁ g₂ : Fin n → V),
        (if p then ∑ j ∈ Finset.Ici i, g₁ j else ∑ j ∈ Finset.Ici i, g₂ j) =
          ∑ j ∈ Finset.Ici i, if p then g₁ j else g₂ j := by
      intro i p _ g₁ g₂; split_ifs <;> rfl
    simp only [mrbSubsetSummandEval, Finset.smul_sum, map_sum]
    simp_rw [← Finset.sum_neg_distrib]
    simp_rw [hite_sum_n]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hite_sum_Ici i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≤ j := Finset.mem_Ici.mp hj
    have hsucc_eq : i.castSucc.succAbove j = j.succ :=
      Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
    rw [sum_finset_split_at i.castSucc]
    have hsplit_j : ∀ G : Finset (Fin n) → V,
        ∑ S₀ : Finset (Fin n), G S₀ =
          ∑ S₁ ∈ Finset.univ.filter (fun S₁ : Finset (Fin n) ↦ j ∉ S₁),
            (G S₁ + G (insert j S₁)) := by
      have hdisj : Disjoint (Finset.univ.filter (fun S₁ : Finset (Fin n) ↦ j ∉ S₁))
          ((Finset.univ.filter (fun S₁ : Finset (Fin n) ↦ j ∉ S₁)).image (insert j)) := by
        rw [Finset.disjoint_left]
        rintro S h1 h2
        rcases Finset.mem_image.mp h2 with ⟨S₁, _, rfl⟩
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_insert_self j S₁)
      have hunion : (Finset.univ : Finset (Finset (Fin n))) =
          (Finset.univ.filter (fun S₁ : Finset (Fin n) ↦ j ∉ S₁)) ∪
            ((Finset.univ.filter (fun S₁ : Finset (Fin n) ↦ j ∉ S₁)).image (insert j)) := by
        ext S
        simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_filter,
          Finset.mem_image]
        by_cases hj' : j ∈ S
        · right; refine ⟨S.erase j, ⟨trivial, Finset.notMem_erase j S⟩, Finset.insert_erase hj'⟩
        · left; exact ⟨trivial, hj'⟩
      intro G
      conv_lhs => rw [hunion, Finset.sum_union hdisj]
      rw [Finset.sum_image, Finset.sum_add_distrib]
      intro S₁ h1 S₂ h2 hEq
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      have her := congrArg (fun s ↦ s.erase j) hEq
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using her
    rw [hsplit_j]
    simp only [mrbChainMap, LinearMap.sum_apply, sum_apply,
      mrbSubsetSummand, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
    rw [hsplit_j]
    have hmrb_mem : ∀ (S : Finset (Fin (n + 1))) (k : Fin (n + 1)) (y : InducedMRBLeibniz lam T),
        k ∈ S → mrbSubsetMap lam T S k y = (InducedMRBLeibniz.ofInduced lam T).symm y := by
      intro S k y hk; simp [mrbSubsetMap, hk]; rfl
    have hmrb_notMem : ∀ (S : Finset (Fin (n + 1))) (k : Fin (n + 1)) (y : InducedMRBLeibniz lam T),
        k ∉ S → mrbSubsetMap lam T S k y = T ((InducedMRBLeibniz.ofInduced lam T).symm y) := by
      intro S k y hk; simp [mrbSubsetMap, hk]; rfl
    have hmrb_mem_n : ∀ (S : Finset (Fin n)) (k : Fin n) (y : InducedMRBLeibniz lam T),
        k ∈ S → mrbSubsetMap lam T S k y = (InducedMRBLeibniz.ofInduced lam T).symm y := by
      intro S k y hk; simp [mrbSubsetMap, hk]; rfl
    have hmrb_notMem_n : ∀ (S : Finset (Fin n)) (k : Fin n) (y : InducedMRBLeibniz lam T),
        k ∉ S → mrbSubsetMap lam T S k y = T ((InducedMRBLeibniz.ofInduced lam T).symm y) := by
      intro S k y hk; simp [mrbSubsetMap, hk]; rfl
    refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
    have hjnot : j ∉ S₁ := (Finset.mem_filter.mp hS₁).2
    let a := (InducedMRBLeibniz.ofInduced lam T).symm (x i.castSucc)
    let b := (InducedMRBLeibniz.ofInduced lam T).symm (x j.succ)
    let baseTuple : Fin n → 𝔤 := fun k ↦
      mrbSubsetMap lam T S₁ k (Fin.removeNth i.castSucc x k)
    have hcard_ins1 : (insert j S₁).card = S₁.card + 1 := Finset.card_insert_of_notMem hjnot
    have hnot_i1 : i.castSucc ∉ liftSubset i.castSucc S₁ := notMem_liftSubset i.castSucc S₁
    have hnot_i2 : i.castSucc ∉ liftSubset i.castSucc (insert j S₁) :=
      notMem_liftSubset i.castSucc (insert j S₁)
    have hnot_j1 : j.succ ∉ liftSubset i.castSucc S₁ := by
      rw [← hsucc_eq, mem_liftSubset_iff]; exact hjnot
    have hmem_j2 : j.succ ∈ liftSubset i.castSucc (insert j S₁) := by
      rw [← hsucc_eq, mem_liftSubset_iff]; exact Finset.mem_insert_self j S₁
    have ht_00 : Function.update
        (i.castSucc.removeNth
          (fun k : Fin (n + 1) ↦ mrbSubsetMap lam T (liftSubset i.castSucc S₁) k (x k)))
        j ⁅mrbSubsetMap lam T (liftSubset i.castSucc S₁) i.castSucc (x i.castSucc),
          mrbSubsetMap lam T (liftSubset i.castSucc S₁) j.succ (x j.succ)⁆ =
        Function.update baseTuple j ⁅T a, T b⁆ := by
      ext q; rcases eq_or_ne q j with rfl | hq
      · simp only [Function.update_self, hmrb_notMem _ _ _ hnot_i1,
          hmrb_notMem _ _ _ hnot_j1, a, b]
      · simp only [Function.update_of_ne hq, baseTuple, Fin.removeNth_apply]
        by_cases hmem : q ∈ S₁
        · rw [hmrb_mem _ _ _ ((mem_liftSubset_iff i.castSucc S₁ q).mpr hmem),
            hmrb_mem_n _ _ _ hmem]
        · rw [hmrb_notMem _ _ _ (fun h ↦ hmem ((mem_liftSubset_iff i.castSucc S₁ q).mp h)),
            hmrb_notMem_n _ _ _ hmem]
    have ht_10 : Function.update
        (i.castSucc.removeNth
          (fun k : Fin (n + 1) ↦
            mrbSubsetMap lam T (insert i.castSucc (liftSubset i.castSucc S₁)) k (x k)))
        j ⁅mrbSubsetMap lam T (insert i.castSucc (liftSubset i.castSucc S₁))
            i.castSucc (x i.castSucc),
          mrbSubsetMap lam T (insert i.castSucc (liftSubset i.castSucc S₁)) j.succ (x j.succ)⁆ =
        Function.update baseTuple j ⁅a, T b⁆ := by
      ext q; rcases eq_or_ne q j with rfl | hq
      · simp only [Function.update_self, hmrb_mem _ _ _ (Finset.mem_insert_self i.castSucc _),
          hmrb_notMem _ _ _ (fun h ↦ by
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact Fin.succAbove_ne i.castSucc q (hsucc_eq.trans h1)
            · exact hnot_j1 h2), a, b]
      · have hne : i.castSucc.succAbove q ≠ i.castSucc := Fin.succAbove_ne i.castSucc q
        simp only [Function.update_of_ne hq, baseTuple, Fin.removeNth_apply]
        by_cases hmem : q ∈ S₁
        · rw [hmrb_mem _ _ _
              (Finset.mem_insert_of_mem ((mem_liftSubset_iff i.castSucc S₁ q).mpr hmem)),
            hmrb_mem_n _ _ _ hmem]
        · rw [hmrb_notMem _ _ _ (by simp [hne, mem_liftSubset_iff, hmem]),
            hmrb_notMem_n _ _ _ hmem]
    have ht_01 : Function.update
        (i.castSucc.removeNth
          (fun k : Fin (n + 1) ↦
            mrbSubsetMap lam T (liftSubset i.castSucc (insert j S₁)) k (x k)))
        j ⁅mrbSubsetMap lam T (liftSubset i.castSucc (insert j S₁)) i.castSucc (x i.castSucc),
          mrbSubsetMap lam T (liftSubset i.castSucc (insert j S₁)) j.succ (x j.succ)⁆ =
        Function.update baseTuple j ⁅T a, b⁆ := by
      ext q; rcases eq_or_ne q j with rfl | hq
      · simp only [Function.update_self, hmrb_notMem _ _ _ hnot_i2,
          hmrb_mem _ _ _ hmem_j2, a, b]
      · simp only [Function.update_of_ne hq, baseTuple, Fin.removeNth_apply]
        by_cases hmem : q ∈ S₁
        · rw [hmrb_mem _ _ _
              ((mem_liftSubset_iff i.castSucc _ q).mpr (Finset.mem_insert_of_mem hmem)),
            hmrb_mem_n _ _ _ hmem]
        · rw [hmrb_notMem _ _ _ (by simp [mem_liftSubset_iff, hq, hmem]),
            hmrb_notMem_n _ _ _ hmem]
    have ht_11 : Function.update
        (i.castSucc.removeNth
          (fun k : Fin (n + 1) ↦
            mrbSubsetMap lam T
              (insert i.castSucc (liftSubset i.castSucc (insert j S₁))) k (x k)))
        j ⁅mrbSubsetMap lam T
            (insert i.castSucc (liftSubset i.castSucc (insert j S₁))) i.castSucc (x i.castSucc),
          mrbSubsetMap lam T
            (insert i.castSucc (liftSubset i.castSucc (insert j S₁))) j.succ (x j.succ)⁆ =
        Function.update baseTuple j ⁅a, b⁆ := by
      ext q; rcases eq_or_ne q j with rfl | hq
      · simp only [Function.update_self, hmrb_mem _ _ _ (Finset.mem_insert_self i.castSucc _),
          hmrb_mem _ _ _ (Finset.mem_insert_of_mem hmem_j2), a, b]
      · have hne : i.castSucc.succAbove q ≠ i.castSucc := Fin.succAbove_ne i.castSucc q
        simp only [Function.update_of_ne hq, baseTuple, Fin.removeNth_apply]
        by_cases hmem : q ∈ S₁
        · rw [hmrb_mem _ _ _ (Finset.mem_insert_of_mem
              ((mem_liftSubset_iff i.castSucc _ q).mpr (Finset.mem_insert_of_mem hmem))),
            hmrb_mem_n _ _ _ hmem]
        · rw [hmrb_notMem _ _ _ (by simp [hne, mem_liftSubset_iff, hq, hmem]),
            hmrb_notMem_n _ _ _ hmem]
    have hr_0 : (fun k ↦ mrbSubsetMap lam T S₁ k
          (Function.update (i.castSucc.removeNth x) j ⁅x i.castSucc, x j.succ⁆ k)) =
        Function.update baseTuple j (T (⁅a, T b⁆ + ⁅T a, b⁆)) := by
      ext q; rcases eq_or_ne q j with rfl | hq
      · simp only [Function.update_self, hmrb_notMem_n _ _ _ hjnot,
          InducedMRBLeibniz.symm_lie, map_add, a, b]
      · simp only [Function.update_of_ne hq, baseTuple, Fin.removeNth_apply]
    have hr_1 : (fun k ↦ mrbSubsetMap lam T (insert j S₁) k
          (Function.update (i.castSucc.removeNth x) j ⁅x i.castSucc, x j.succ⁆ k)) =
        Function.update baseTuple j (⁅a, T b⁆ + ⁅T a, b⁆) := by
      ext q; rcases eq_or_ne q j with rfl | hq
      · simp only [Function.update_self,
          hmrb_mem_n _ _ _ (Finset.mem_insert_self q S₁),
          InducedMRBLeibniz.symm_lie, a, b]
      · simp only [Function.update_of_ne hq, baseTuple, Fin.removeNth_apply]
        by_cases hmem : q ∈ S₁
        · rw [hmrb_mem_n _ _ _ (Finset.mem_insert_of_mem hmem), hmrb_mem_n _ _ _ hmem]
        · rw [hmrb_notMem_n _ _ _ (by simp [hq, hmem]), hmrb_notMem_n _ _ _ hmem]
    have hmrb : T (⁅a, T b⁆ + ⁅T a, b⁆) = ⁅T a, T b⁆ - lam • ⁅a, b⁆ :=
      eq_sub_of_add_eq (hT.map_lie_mrb a b).symm
    have hc_00 : (liftSubset i.castSucc S₁).card = S₁.card := card_liftSubset i.castSucc S₁
    have hc_10 : (insert i.castSucc (liftSubset i.castSucc S₁)).card = S₁.card + 1 :=
      (Finset.card_insert_of_notMem hnot_i1).trans (congrArg (· + 1) hc_00)
    have hc_01 : (liftSubset i.castSucc (insert j S₁)).card = S₁.card + 1 :=
      (card_liftSubset i.castSucc (insert j S₁)).trans hcard_ins1
    have hc_11 : (insert i.castSucc (liftSubset i.castSucc (insert j S₁))).card = S₁.card + 2 :=
      (Finset.card_insert_of_notMem hnot_i2).trans (congrArg (· + 1) hc_01)
    by_cases hev : Even S₁.card
    · have hodd_10 : ¬ Even (insert i.castSucc (liftSubset i.castSucc S₁)).card := by
        rw [hc_10, Nat.even_add_one]; exact not_not_intro hev
      have hodd_01 : ¬ Even (liftSubset i.castSucc (insert j S₁)).card := by
        rw [hc_01, Nat.even_add_one]; exact not_not_intro hev
      have hev_11 : Even (insert i.castSucc (liftSubset i.castSucc (insert j S₁))).card := by
        rw [hc_11]; exact hev.add (by decide : Even 2)
      have hodd_ins : ¬ Even (insert j S₁).card := by
        rw [hcard_ins1, Nat.even_add_one]; exact not_not_intro hev
      have hd_10 : (insert i.castSucc (liftSubset i.castSucc S₁)).card / 2 = S₁.card / 2 := by
        rw [hc_10]; exact odd_succ_div_two S₁.card hev
      have hd_01 : (liftSubset i.castSucc (insert j S₁)).card / 2 = S₁.card / 2 := by
        rw [hc_01]; exact odd_succ_div_two S₁.card hev
      have hd_11 :
          (insert i.castSucc (liftSubset i.castSucc (insert j S₁))).card / 2 = S₁.card / 2 + 1 := by
        rw [hc_11]; omega
      have hd_ins : (insert j S₁).card / 2 = S₁.card / 2 := by
        rw [hcard_ins1]; exact odd_succ_div_two S₁.card hev
      simp only [hev, hodd_10, hodd_01, hev_11, hodd_ins, ↓reduceIte, hc_00, hd_10,
        hd_01, hd_11, hd_ins, smul_apply, neg_apply,
        MultilinearMap.compLinearMap_apply, postCompMultilinear_apply,
        ht_00, ht_10, ht_01, ht_11, hr_0, hr_1, hmrb, f.map_update_sub, f.map_update_add,
        f.map_update_smul, map_add, map_smul, smul_add, smul_sub, smul_neg,
        pow_succ, ← Int.cast_smul_eq_zsmul K, smul_smul, RingHom.id_apply]
      module
    · have hev_10 : Even (insert i.castSucc (liftSubset i.castSucc S₁)).card := by
        rw [hc_10, Nat.even_add_one]; exact hev
      have hev_01 : Even (liftSubset i.castSucc (insert j S₁)).card := by
        rw [hc_01, Nat.even_add_one]; exact hev
      have hodd_11 : ¬ Even (insert i.castSucc (liftSubset i.castSucc (insert j S₁))).card := by
        rw [hc_11, Nat.even_add]
        have hev2 : Even 2 := by decide
        tauto
      have hev_ins : Even (insert j S₁).card := by
        rw [hcard_ins1, Nat.even_add_one]; exact hev
      have hd_10 :
          (insert i.castSucc (liftSubset i.castSucc S₁)).card / 2 = S₁.card / 2 + 1 := by
        rw [hc_10]; exact odd_div_two_succ S₁.card hev
      have hd_01 : (liftSubset i.castSucc (insert j S₁)).card / 2 = S₁.card / 2 + 1 := by
        rw [hc_01]; exact odd_div_two_succ S₁.card hev
      have hd_11 :
          (insert i.castSucc (liftSubset i.castSucc (insert j S₁))).card / 2 = S₁.card / 2 + 1 := by
        rw [hc_11]; omega
      have hd_ins : (insert j S₁).card / 2 = S₁.card / 2 + 1 := by
        rw [hcard_ins1]; exact odd_div_two_succ S₁.card hev
      simp only [hev, hev_10, hev_01, hodd_11, hev_ins, ↓reduceIte, hc_00, hd_10,
        hd_01, hd_11, hd_ins, smul_apply, neg_apply,
        MultilinearMap.compLinearMap_apply, postCompMultilinear_apply,
        ht_00, ht_10, ht_01, ht_11, hr_0, hr_1, hmrb, f.map_update_sub, f.map_update_add,
        f.map_update_smul, map_sub, map_smul, smul_add, smul_sub, smul_neg,
        pow_succ, ← Int.cast_smul_eq_zsmul K, smul_smul, RingHom.id_apply]
      module
  simp only [mrbChainMap, LinearMap.sum_apply, sum_apply, mrbSubsetSummand_apply]
  have hsplit_lhs :
      (∑ S : Finset (Fin (n + 1)), mrbSubsetSummandEval lam T TV S (B.coboundary n f) x) =
        (∑ S : Finset (Fin (n + 1)),
          mrbSubsetSummandEval lam T TV S
            (fun y ↦ ∑ i : Fin n, (-1 : ℤ) ^ (i.val : ℕ) •
              B.lact (y i.castSucc) (f (Fin.removeNth i.castSucc y))) x) +
        (∑ S : Finset (Fin (n + 1)),
          mrbSubsetSummandEval lam T TV S
            (fun y ↦ (-1 : ℤ) ^ (n + 1) •
              B.ract (f (Fin.init y)) (y (Fin.last n))) x) +
        (∑ S : Finset (Fin (n + 1)),
          mrbSubsetSummandEval lam T TV S
            (fun y ↦ ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
              (-1 : ℤ) ^ (i.val + 1) •
                f (Function.update (i.castSucc.removeNth y) j ⁅y i.castSucc, y j.succ⁆)) x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [mrbSubsetSummandEval, LeibnizBimodule.coboundary_apply]
    split_ifs <;> simp only [map_add, smul_add]; abel
  refine (hsplit_lhs.trans (by rw [hlact, hract, hbrack])).trans ?_
  simp only [LeibnizBimodule.coboundary_apply, mrbChainMap, LinearMap.sum_apply]

end ChainMap

end Papers.arxiv_2211_07944
