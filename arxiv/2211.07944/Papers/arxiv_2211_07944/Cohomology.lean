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

public import Papers.arxiv_2211_07944.CochainComplex

/-!
# Cohomology of Modified Rota–Baxter Leibniz Algebras of Weight `λ`

This module formalizes Definition 4.3, Theorem 4.4, and the cocycle, coboundary, and cohomology
spaces `Z^n_{mRBLA}(𝔤, V)`, `B^n_{mRBLA}(𝔤, V)`, `H^n_{mRBLA}(𝔤, V)` from Section 4 of
Bibhash Mondal and Ripan Saha, *"Cohomology of modified Rota-Baxter Leibniz algebra of weight
$\lambda$"* (`arXiv:2211.07944`).

## Main declarations

- `Papers.arxiv_2211_07944.MRBCochain`: the `n`-cochain `K`-module `C^n_{mRBLA}(𝔤, V)`
  (Definition 4.3), equal to `C^0_{LA}(𝔤, V)` for `n = 0` and
  `C^n_{LA}(𝔤, V) × C^{n-1}_{mRBO}(𝔤, V)` for `n ≥ 1`.
- `Papers.arxiv_2211_07944.mrbDifferential`: the `K`-linear coboundary map
  `d^n : C^n_{mRBLA}(𝔤, V) →ₗ[K] C^{n+1}_{mRBLA}(𝔤, V)` (Definition 4.3).
- `Papers.arxiv_2211_07944.mrbDifferential_comp_mrbDifferential`: Theorem 4.4,
  `d^{n+1} (d^n c) = 0` for all `n : ℕ`.
- `Papers.arxiv_2211_07944.MRBCocycle`, `Papers.arxiv_2211_07944.MRBCoboundary`,
  `Papers.arxiv_2211_07944.MRBCohomology`: the `n`-cocycle submodule `Z^n_{mRBLA}(𝔤, V)`,
  `n`-coboundary submodule `B^n_{mRBLA}(𝔤, V)`, and quotient cohomology `K`-module
  `H^n_{mRBLA}(𝔤, V) = Z^n_{mRBLA}(𝔤, V) ⧸ B^n_{mRBLA}(𝔤, V)`.
- `Papers.arxiv_2211_07944.mrbDifferential_one_eq_zero_snd`: the degree-2 coboundary
  reduction `d^1 (α, x) = d^1 (α + δ^0 x, 0)` used in Theorem 5.7.

## Source correspondence

- `main.tex`, Section 4 (`\label{sec4}`):
  - Definition 4.3 (lines 358–364): `MRBCochain`, `mrbDifferential`.
  - Theorem 4.4 (lines 365–377): `mrbDifferential_comp_mrbDifferential`.
  - Lines 378–380: `MRBCocycle`, `MRBCoboundary`, `MRBCohomology`.
  - Section 5, Theorem 5.7 (lines 464–466): `mrbDifferential_one_eq_zero_snd`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07944

universe u v w

noncomputable section

section CochainComplex

variable (K : Type u) {𝔤 : Type v}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (V : Type w)
variable [AddCommGroup V] [Module K V]

/-- Definition 4.3: the space `C^n_{mRBLA}(𝔤, V)` of `n`-cochains of a modified Rota–Baxter
Leibniz algebra `(𝔤, ⁅·, ·⁆, T)` of weight `lam` with coefficients in `V`. -/
def MRBCochain : ℕ → Type (max v w)
  | 0 => MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V
  | n + 1 =>
      MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ 𝔤) V ×
        MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ InducedMRBLeibniz lam T) V

/-- Definitional unfolding of `MRBCochain` in degree `0`. -/
theorem MRBCochain_zero_eq :
    MRBCochain K lam T V 0 = MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V := rfl

/-- Definitional unfolding of `MRBCochain` in degree `n + 1`. -/
theorem MRBCochain_succ_eq (n : ℕ) :
    MRBCochain K lam T V (n + 1) =
      (MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ 𝔤) V ×
        MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ InducedMRBLeibniz lam T) V) := rfl

instance instAddCommGroupMRBCochain (n : ℕ) : AddCommGroup (MRBCochain K lam T V n) :=
  match n with
  | 0 => inferInstanceAs (AddCommGroup (MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V))
  | _ + 1 => inferInstanceAs (AddCommGroup (_ × _))

instance instModuleMRBCochain (n : ℕ) : Module K (MRBCochain K lam T V n) :=
  match n with
  | 0 => inferInstanceAs (Module K (MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V))
  | _ + 1 => inferInstanceAs (Module K (_ × _))

/-- Underlying Loday–Pirashvili `n`-cochain component of an `n`-cochain in `C^n_{mRBLA}(𝔤, V)`. -/
def MRBCochain.laPart {n : ℕ} :
    MRBCochain K lam T V n →ₗ[K] MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ 𝔤) V :=
  match n with
  | 0 => LinearMap.id
  | _ + 1 => LinearMap.fst K _ _

/-- Underlying modified Rota–Baxter operator `(n - 1)`-cochain component for `n ≥ 1`. -/
def MRBCochain.mrbPart {n : ℕ} :
    MRBCochain K lam T V (n + 1) →ₗ[K]
      MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ InducedMRBLeibniz lam T) V :=
  LinearMap.snd K _ _

end CochainComplex

section Differential

variable {K : Type u} {𝔤 : Type v} {V : Type w}
variable [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]
variable [AddCommGroup V] [Module K V]

/-- Pointwise evaluation of the coboundary map `d^n : C^n_{mRBLA}(𝔤, V) → C^{n+1}_{mRBLA}(𝔤, V)`
(Definition 4.3). -/
def mrbDifferentialFun
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV] :
    (n : ℕ) → MRBCochain K lam T V n → MRBCochain K lam T V (n + 1)
  | 0, f => (B.coboundary 0 f, -mrbChainMap lam T TV 0 f)
  | n + 1, fg =>
      (B.coboundary (n + 1) fg.1,
        -(inducedLeibnizBimodule lam T B TV).coboundary n fg.2 -
          mrbChainMap lam T TV (n + 1) fg.1)

/-- Definition 4.3: the `K`-linear coboundary operator
`d^n : C^n_{mRBLA}(𝔤, V) →ₗ[K] C^{n+1}_{mRBLA}(𝔤, V)`. -/
def mrbDifferential
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (n : ℕ) : MRBCochain K lam T V n →ₗ[K] MRBCochain K lam T V (n + 1) where
  toFun := mrbDifferentialFun lam T B TV n
  map_add' a b := by
    cases n with
    | zero =>
      let a₀ : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V := a
      let b₀ : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V := b
      change (B.coboundary 0 (a₀ + b₀), -mrbChainMap lam T TV 0 (a₀ + b₀)) =
        (B.coboundary 0 a₀, -mrbChainMap lam T TV 0 a₀) +
          (B.coboundary 0 b₀, -mrbChainMap lam T TV 0 b₀)
      rw [map_add, map_add, neg_add, Prod.mk_add_mk]
    | succ m =>
      rcases a with ⟨a₁, a₂⟩
      rcases b with ⟨b₁, b₂⟩
      change (B.coboundary (m + 1) (a₁ + b₁),
        -(inducedLeibnizBimodule lam T B TV).coboundary m (a₂ + b₂) -
          mrbChainMap lam T TV (m + 1) (a₁ + b₁)) =
        (B.coboundary (m + 1) a₁,
          -(inducedLeibnizBimodule lam T B TV).coboundary m a₂ -
            mrbChainMap lam T TV (m + 1) a₁) +
        (B.coboundary (m + 1) b₁,
          -(inducedLeibnizBimodule lam T B TV).coboundary m b₂ -
            mrbChainMap lam T TV (m + 1) b₁)
      rw [map_add, map_add, map_add, Prod.mk_add_mk]
      refine Prod.ext rfl ?_
      abel_nf
  map_smul' r a := by
    cases n with
    | zero =>
      let a₀ : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V := a
      change (B.coboundary 0 (r • a₀), -mrbChainMap lam T TV 0 (r • a₀)) =
        r • (B.coboundary 0 a₀, -mrbChainMap lam T TV 0 a₀)
      rw [map_smul, map_smul, ← smul_neg, Prod.smul_mk]
    | succ m =>
      rcases a with ⟨a₁, a₂⟩
      change (B.coboundary (m + 1) (r • a₁),
        -(inducedLeibnizBimodule lam T B TV).coboundary m (r • a₂) -
          mrbChainMap lam T TV (m + 1) (r • a₁)) =
        r • (B.coboundary (m + 1) a₁,
          -(inducedLeibnizBimodule lam T B TV).coboundary m a₂ -
            mrbChainMap lam T TV (m + 1) a₁)
      rw [map_smul, map_smul, map_smul, Prod.smul_mk]
      refine Prod.ext rfl ?_
      simp only [sub_eq_add_neg, smul_add, smul_neg]

@[simp] theorem mrbDifferential_zero
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (f : MRBCochain K lam T V 0) :
    mrbDifferential lam T B TV 0 f = (B.coboundary 0 f, -mrbChainMap lam T TV 0 f) := rfl

@[simp] theorem mrbDifferential_succ
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (n : ℕ) (f : MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ 𝔤) V)
    (g : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ InducedMRBLeibniz lam T) V) :
    mrbDifferential lam T B TV (n + 1) (f, g) =
      (B.coboundary (n + 1) f,
        -(inducedLeibnizBimodule lam T B TV).coboundary n g -
          mrbChainMap lam T TV (n + 1) f) := rfl

/-- Theorem 4.4: `d^{n+1} ∘ d^n = 0` for all `n : ℕ`. -/
theorem mrbDifferential_comp_mrbDifferential
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (n : ℕ) (c : MRBCochain K lam T V n) :
    mrbDifferential lam T B TV (n + 1) (mrbDifferential lam T B TV n c) = 0 := by
  cases n with
  | zero =>
    change (B.coboundary 1 (B.coboundary 0 c),
      -(inducedLeibnizBimodule lam T B TV).coboundary 0 (-mrbChainMap lam T TV 0 c) -
        mrbChainMap lam T TV 1 (B.coboundary 0 c)) = (0, 0)
    rw [B.coboundary_coboundary_apply 0 c, map_neg, neg_neg,
      mrbChainMap_comp_coboundary lam T B TV 0 c, sub_self]
  | succ m =>
    rcases c with ⟨f, g⟩
    change (B.coboundary (m + 2) (B.coboundary (m + 1) f),
      -(inducedLeibnizBimodule lam T B TV).coboundary (m + 1)
          (-(inducedLeibnizBimodule lam T B TV).coboundary m g -
            mrbChainMap lam T TV (m + 1) f) -
        mrbChainMap lam T TV (m + 2) (B.coboundary (m + 1) f)) = (0, 0)
    rw [B.coboundary_coboundary_apply (m + 1) f,
      map_sub, map_neg,
      (inducedLeibnizBimodule lam T B TV).coboundary_coboundary_apply m g,
      mrbChainMap_comp_coboundary lam T B TV (m + 1) f]
    refine Prod.ext rfl ?_
    simp only [neg_zero, zero_sub, neg_neg, sub_self]

/-- The `K`-submodule `Z^n_{mRBLA}(𝔤, V) = ker(d^n)` of `n`-cocycles. -/
def MRBCocycle
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (n : ℕ) : Submodule K (MRBCochain K lam T V n) :=
  LinearMap.ker (mrbDifferential lam T B TV n)

/-- The `K`-submodule `B^n_{mRBLA}(𝔤, V)` of `n`-coboundaries (`0` for `n = 0` and `range(d^{n-1})`
for `n ≥ 1`). -/
def MRBCoboundary
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV] :
    (n : ℕ) → Submodule K (MRBCochain K lam T V n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (mrbDifferential lam T B TV n)

/-- Every `n`-coboundary is an `n`-cocycle (`B^n_{mRBLA}(𝔤, V) ≤ Z^n_{mRBLA}(𝔤, V)`). -/
theorem mrbCoboundary_le_mrbCocycle
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (n : ℕ) :
    MRBCoboundary lam T B TV n ≤ MRBCocycle lam T B TV n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨c, rfl⟩
    exact mrbDifferential_comp_mrbDifferential lam T B TV m c

/-- The `n`-th cohomology `K`-module
`H^n_{mRBLA}(𝔤, V) := Z^n_{mRBLA}(𝔤, V) ⧸ B^n_{mRBLA}(𝔤, V)` (Section 4, line 378). -/
abbrev MRBCohomology
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (n : ℕ) : Type (max v w) :=
  MRBCocycle lam T B TV n ⧸
    (MRBCoboundary lam T B TV n).comap (MRBCocycle lam T B TV n).subtype

/-- Explicit characterization of a `2`-cocycle `(ω, χ) ∈ Z^2_{mRBLA}(𝔤, V)`:
`δ^2(ω) = 0` and `-∂^1(χ) - ϕ^2(ω) = 0` (i.e. `∂^1(χ) + ϕ^2(ω) = 0`). -/
theorem mem_mrbCocycle_two_iff
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V) :
    (ω, χ) ∈ MRBCocycle lam T B TV 2 ↔
      B.coboundary 2 ω = 0 ∧
        -(inducedLeibnizBimodule lam T B TV).coboundary 1 χ -
          mrbChainMap lam T TV 2 ω = 0 := by
  change mrbDifferential lam T B TV 2 (ω, χ) = 0 ↔ _
  rw [mrbDifferential_succ]
  dsimp only [MRBCochain]
  exact Prod.mk_eq_zero

/-- Degree-2 coboundary reduction used in Theorem 5.7 (line 465):
for any `(α, x) ∈ C^2_{mRBLA}(𝔤, V)`, setting `ψ₁ := α + δ^0(x)` gives
`d^1(α, x) = d^1(ψ₁, 0) = (δ^1(ψ₁), -ϕ^1(ψ₁))`. -/
theorem mrbDifferential_one_eq_zero_snd
    (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (α : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ 𝔤) V)
    (x : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ InducedMRBLeibniz lam T) V) :
    let x₀ : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) V :=
      (LeibnizBimodule.cochainZeroEquiv K 𝔤 V).symm (x 0)
    mrbDifferential lam T B TV 1 (α, x) =
      mrbDifferential lam T B TV 1 (α + B.coboundary 0 x₀, 0) := by
  intro x₀
  have hcomm := mrbChainMap_comp_coboundary lam T B TV 0 x₀
  have hϕ0 : mrbChainMap lam T TV 0 x₀ = x := by
    apply (LeibnizBimodule.cochainZeroEquiv K (InducedMRBLeibniz lam T) V).injective
    rw [mrbChainMap_zero, LeibnizBimodule.cochainZeroEquiv_apply,
      LeibnizBimodule.cochainZeroEquiv_symm_apply, LeibnizBimodule.cochainZeroEquiv_apply]
  rw [hϕ0] at hcomm
  simp only [mrbDifferential_succ, map_add, map_zero, neg_zero, zero_sub,
    B.coboundary_coboundary_apply 0 x₀, add_zero, hcomm]
  dsimp only [MRBCochain]
  refine Prod.ext rfl ?_
  simp only [sub_eq_add_neg, neg_add_rev, add_comm]

end Differential

end

end Papers.arxiv_2211_07944
