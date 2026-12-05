module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09282.Lattice
public import Papers.arxiv_2211_09282.ShiftSinglet
public import Papers.arxiv_2211_09282.SpinSymmetry
public import TauCeti.Algebra.Lie.Sl2.Standard

/-!
# Spin-`j = |X|/2` Irreducibility, Casimir Eigenvalue, and Polarization of `𝔰𝔲(N)` Singlets

Spin representation theory and polarization geometry of the half-filled $\mathfrak{su}(N)$-singlet
subspace on `SpinFermionFock X` for Gordon W. Semenoff, *Boundary ferromagnetism in zigzag edged
graphene*, *J. Math. Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`), proved under standard Lean
axioms:

1. **Spin invariance and $\mathfrak{sl}_2(\mathbb{C})$ submodule** (`suNSingletLieSubmodule`):
   invariance of `suNSingletSubspace X` under `spinSl2Hom`, `spinPlus`, `spinMinus`, `spinJ`,
   `spinCasimir`, and `spinSU2Action`.
2. **Explicit $\mathfrak{sl}_2(\mathbb{C})$ equivalence and irreducibility**
   (`suNSingletSl2Equiv`, `isIrreducible_suNSingletLieSubmodule`, `finrank_suNSingletLieSubmodule`):
   `LieModuleEquiv` with `TauCeti.Sl2Std ℂ (Fintype.card X)` sending `dickeBasis e k` to the `k`-th
   standard weight vector, proving irreducibility and dimension $|X| + 1 = 2j + 1$ ($j = |X|/2$).
3. **Quadratic spin Casimir eigenvalue** (`spinCasimir_eq_of_mem_suNSingletSubspace`):
   $\vec{J}^2 F = j(j + 1) F$ with $j = |X|/2$ on all $F \in \mathrm{suNSingletSubspace}\ X$.
4. **Dicke spin expectations, coherent $\mathrm{SU}(2)$ polarization, tight bound, and $L = 5$
   unpolarized singlet** (`spinExpectationVec_orthonormalDickeVec`, `highestWeightSinglet`,
   `exists_coherent_singlet_polarized`, `norm_spinExpectationVec_le_of_mem_suNSingletSubspace`,
   `unpolarizedEdgeSingletFive`): $\langle \vec{J} \rangle = \frac{|X| - 2k}{2} \hat{e}_3$ on the
   orthonormal Dicke basis, $\mathrm{SU}(2)$ polarization along every $\hat{e} \in S^2$ on the
   coherent orbit, $\|\langle \vec{J} \rangle\| \le \frac{|X|}{2} \|F\|^2$ on all singlets, and the
   $L = 5$ ($N = 2$, $j = 1$) unpolarized singlet counterexample.

## Main declarations

* `suNSingletLieSubmodule`: `suNSingletSubspace X` as an $\mathfrak{sl}_2(\mathbb{C})$ submodule.
* `suNSingletSl2Equiv`, `isIrreducible_suNSingletLieSubmodule`, `finrank_suNSingletLieSubmodule`:
  isomorphism with `TauCeti.Sl2Std ℂ (Fintype.card X)`, irreducibility, and rank $|X| + 1$.
* `spinCasimir_eq_of_mem_suNSingletSubspace`: Casimir eigenvalue $\frac{|X|}{2}(\frac{|X|}{2} + 1)$.
* `spinExpectationVec_orthonormalDickeVec`, `highestWeightSinglet`,
  `exists_coherent_singlet_polarized`, `norm_spinExpectationVec_le_of_mem_suNSingletSubspace`:
  Dicke spin expectations, coherent $\mathrm{SU}(2)$-polarized singlets, and tight norm bound.
* `unpolarizedEdgeSingletFive`, `spinExpectationVec_unpolarizedEdgeSingletFive`,
  `unpolarizedEdgeSingletFive_not_polarized`, `unpolarizedEdgeSingletFive_not_in_su2_orbit`:
  $L = 5$ edge-mode counterexample with vanishing spin expectation.

## Source correspondence

* Lines 69–75 and 646–666: `suNSingletLieSubmodule`, `suNSingletSl2Equiv`,
  `isIrreducible_suNSingletLieSubmodule`, `finrank_suNSingletLieSubmodule`,
  `spinCasimir_eq_of_mem_suNSingletSubspace`, `highestWeightSinglet`.
* Lines 74 and 667–673: `spinExpectationVec_orthonormalDickeVec`,
  `exists_coherent_singlet_polarized`, `norm_spinExpectationVec_le_of_mem_suNSingletSubspace`.

## Formalization Notes

* `arXiv:2211.09282v1`, `edge_zigzag.tex` lines 74 and 668–672: the prose states that in any state
  of an irreducible $\mathfrak{su}(2)$ representation the spin is polarized in some direction and
  that irreducibility implies every ground state is an $\mathrm{SU}(2)$ rotation of the
  highest-weight state with $\langle \vec{J} \rangle = \hat{e} \frac{N}{2}$ for unit $\hat{e}$.
  Irreducibility means linear combinations of $\mathrm{SU}(2)$-rotated states span the module,
  whereas a single group orbit does not exhaust all unit vectors when $j \ge 1$ ($N \ge 2$). On
  `EdgeMode 5` ($N = 2$, $j = 1$), the $k = 1$ ($m = 0$) Dicke state `unpolarizedEdgeSingletFive`
  is normalized in `suNSingletSubspace (EdgeMode 5)` with vanishing spin expectation, outside the
  $\mathrm{SU}(2)$ orbit of `highestWeightSinglet` (`unpolarizedEdgeSingletFive_not_polarized`,
  `unpolarizedEdgeSingletFive_not_in_su2_orbit`). The repaired claims hold on the coherent orbit
  (`exists_coherent_singlet_polarized`) with sharp bound
  $\|\langle \vec{J} \rangle\| \le \frac{|X|}{2} \|F\|^2$ on all singlets
  (`norm_spinExpectationVec_le_of_mem_suNSingletSubspace`).
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### 1. Spin Invariance of `suNSingletSubspace X` and `LieSubmodule` Structure -/

section SingletInvariance

variable {X : Type*} [Fintype X]

/-- `suNSingletSubspace X` is invariant under `spinSl2Hom X`. -/
theorem spinSl2Hom_mem_suNSingletSubspace (M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    {F : SpinFermionFock X} (hF : F ∈ suNSingletSubspace X) :
    spinSl2Hom X M F ∈ suNSingletSubspace X := by
  rw [mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero] at hF ⊢
  rw [← lie_eq_spinSl2Hom_apply]
  exact ⟨fun x y hxy ↦ by rw [← lie_spinHopping_apply, hF.1 x y hxy, lie_zero],
    fun x ↦ by rw [← lie_siteChargeDensity_apply, hF.2 x, lie_zero]⟩

/-- The spin raising operator `spinPlus` preserves `suNSingletSubspace X`. -/
theorem spinPlus_mem_suNSingletSubspace {F : SpinFermionFock X} (hF : F ∈ suNSingletSubspace X) :
    spinPlus F ∈ suNSingletSubspace X :=
  lie_slFinTwoBasis_zero F ▸ lie_eq_spinSl2Hom_apply _ F ▸ spinSl2Hom_mem_suNSingletSubspace _ hF

/-- The spin lowering operator `spinMinus` preserves `suNSingletSubspace X`. -/
theorem spinMinus_mem_suNSingletSubspace {F : SpinFermionFock X} (hF : F ∈ suNSingletSubspace X) :
    spinMinus F ∈ suNSingletSubspace X :=
  lie_slFinTwoBasis_one F ▸ lie_eq_spinSl2Hom_apply _ F ▸ spinSl2Hom_mem_suNSingletSubspace _ hF

/-- Every Cartesian spin generator `spinJ a` preserves `suNSingletSubspace X`. -/
theorem spinJ_mem_suNSingletSubspace (a : Fin 3) {F : SpinFermionFock X}
    (hF : F ∈ suNSingletSubspace X) : spinJ a F ∈ suNSingletSubspace X := by
  fin_cases a
  · change spinJ 0 F ∈ suNSingletSubspace X
    rw [spinJ_zero, LinearMap.smul_apply, LinearMap.add_apply]
    exact (suNSingletSubspace X).smul_mem _ ((suNSingletSubspace X).add_mem
      (spinPlus_mem_suNSingletSubspace hF) (spinMinus_mem_suNSingletSubspace hF))
  · change spinJ 1 F ∈ suNSingletSubspace X
    rw [spinJ_one, LinearMap.smul_apply, LinearMap.sub_apply]
    exact (suNSingletSubspace X).smul_mem _ ((suNSingletSubspace X).sub_mem
      (spinPlus_mem_suNSingletSubspace hF) (spinMinus_mem_suNSingletSubspace hF))
  · change spinJ 2 F ∈ suNSingletSubspace X
    have h2 : spinJ 2 F = (2 : ℂ)⁻¹ • (((2 : ℂ) • spinJ 2) F) := by
      rw [LinearMap.smul_apply, smul_smul]; norm_num
    rw [h2, ← lie_slFinTwoBasis_two, lie_eq_spinSl2Hom_apply]
    exact (suNSingletSubspace X).smul_mem _ (spinSl2Hom_mem_suNSingletSubspace _ hF)

/-- The quadratic spin Casimir `spinCasimir` preserves `suNSingletSubspace X`. -/
theorem spinCasimir_mem_suNSingletSubspace {F : SpinFermionFock X}
    (hF : F ∈ suNSingletSubspace X) : spinCasimir F ∈ suNSingletSubspace X := by
  rw [spinCasimir_def, LinearMap.sum_apply]
  refine (suNSingletSubspace X).sum_mem fun a _ ↦ ?_
  rw [sq, mul_apply_eq_comp]
  exact spinJ_mem_suNSingletSubspace a (spinJ_mem_suNSingletSubspace a hF)

/-- The second-quantized unitary $\mathrm{SU}(2)$ action `spinSU2Action g` preserves
`suNSingletSubspace X`. -/
theorem spinSU2Action_mem_suNSingletSubspace (g : TauCeti.SU2) {F : SpinFermionFock X}
    (hF : F ∈ suNSingletSubspace X) : spinSU2Action g F ∈ suNSingletSubspace X := by
  rw [mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero] at hF ⊢
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rw [spinHopping_spinSU2Action, hF.1 x y hxy, map_zero]
  · rw [siteChargeDensity_spinSU2Action, hF.2 x, map_zero]

variable (X) in
/-- The half-filled $\mathfrak{su}(N)$-singlet subspace bundled as an
$\mathfrak{sl}_2(\mathbb{C})$-submodule of `SpinFermionFock X`. -/
noncomputable def suNSingletLieSubmodule :
    LieSubmodule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (SpinFermionFock X) where
  __ := suNSingletSubspace X
  lie_mem {M F} hF := by
    rw [lie_eq_spinSl2Hom_apply]
    exact spinSl2Hom_mem_suNSingletSubspace M hF

/-- Membership in `suNSingletLieSubmodule X` agrees with membership in `suNSingletSubspace X`. -/
@[simp] theorem mem_suNSingletLieSubmodule_iff {F : SpinFermionFock X} :
    F ∈ suNSingletLieSubmodule X ↔ F ∈ suNSingletSubspace X := (Iff.rfl)

/-- The underlying `ℂ`-submodule of `suNSingletLieSubmodule X` is `suNSingletSubspace X`. -/
@[simp] theorem coe_toSubmodule_suNSingletLieSubmodule :
    (suNSingletLieSubmodule X : Submodule ℂ (SpinFermionFock X)) = suNSingletSubspace X := (rfl)

end SingletInvariance

/-! ### 2. Explicit `LieModuleEquiv` with `TauCeti.Sl2Std` and Irreducibility -/

section Sl2EquivAndIrreducibility

variable {X : Type*} [Fintype X]

private noncomputable def suNSingletSubmoduleLinearEquiv :
    suNSingletLieSubmodule X ≃ₗ[ℂ] suNSingletSubspace X where
  toFun v := ⟨v.1, mem_suNSingletLieSubmodule_iff.mp v.2⟩
  invFun v := ⟨v.1, mem_suNSingletLieSubmodule_iff.mpr v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def dickeLieBasis (e : Fin (Fintype.card X) ≃ X) :
    Module.Basis (Fin (Fintype.card X + 1)) ℂ (suNSingletLieSubmodule X) :=
  (dickeBasis e).map suNSingletSubmoduleLinearEquiv.symm

private lemma coe_dickeLieBasis (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X + 1)) :
    (dickeLieBasis e k : SpinFermionFock X) = sl2DickeBasisVec e k := by
  change (suNSingletSubmoduleLinearEquiv.symm (dickeBasis e k) : SpinFermionFock X) = _
  rw [dickeBasis_apply]; rfl

private noncomputable def suNSingletLinearEquiv (e : Fin (Fintype.card X) ≃ X) :
    suNSingletLieSubmodule X ≃ₗ[ℂ] TauCeti.Sl2Std ℂ (Fintype.card X) :=
  (dickeLieBasis e).equiv (TauCeti.Sl2Std.basis ℂ (Fintype.card X)) (Equiv.refl _)

private lemma suNSingletLinearEquiv_dickeLieBasis (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X + 1)) :
    suNSingletLinearEquiv e (dickeLieBasis e k) =
      TauCeti.Sl2Std.basis ℂ (Fintype.card X) k := by
  rw [suNSingletLinearEquiv, Module.Basis.equiv_apply, Equiv.refl_apply]

private lemma sum_lie_eq {ι L M : Type*} [LieRing L] [AddCommGroup M] [LieRingModule L M]
    (s : Finset ι) (f : ι → L) (m : M) : ⁅∑ i ∈ s, f i, m⁆ = ∑ i ∈ s, ⁅f i, m⁆ := by
  classical
  refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
  rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]

private lemma lie_sum_eq {ι L M : Type*} [LieRing L] [AddCommGroup M] [LieRingModule L M]
    (x : L) (s : Finset ι) (f : ι → M) : ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
  rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]

private lemma suNSingletLinearEquiv_map_lie_basis (e : Fin (Fintype.card X) ≃ X)
    (i : Fin 3) (k : Fin (Fintype.card X + 1)) :
    suNSingletLinearEquiv e ⁅TauCeti.slFinTwoBasis ℂ i, dickeLieBasis e k⁆ =
      ⁅TauCeti.slFinTwoBasis ℂ i, suNSingletLinearEquiv e (dickeLieBasis e k)⁆ := by
  let N := Fintype.card X
  rw [suNSingletLinearEquiv_dickeLieBasis]; fin_cases i
  · change suNSingletLinearEquiv e ⁅TauCeti.slFinTwoBasis ℂ 0, dickeLieBasis e k⁆ =
      ⁅TauCeti.slFinTwoBasis ℂ 0, TauCeti.Sl2Std.basis ℂ N k⁆
    have hvec : ⁅TauCeti.slFinTwoBasis ℂ 0, dickeLieBasis e k⁆ =
        (k.1 : ℂ) • dickeLieBasis e ⟨k.1 - 1, by omega⟩ := by
      apply Subtype.ext
      rw [LieSubmodule.coe_bracket, coe_dickeLieBasis, lie_slFinTwoBasis_zero, spinPlus_def,
        LinearMap.sum_apply]; simp_rw [LinearMap.comp_apply]
      rw [sum_fermionCreate_zero_fermionAnnih_one_sl2DickeBasisVec, SetLike.val_smul,
        coe_dickeLieBasis]
      by_cases hk : 0 < k.1
      · exact dite_eq_left hk
      · have hk0 : (k.1 : ℂ) = 0 := by exact_mod_cast (show k.1 = 0 by omega)
        rw [dite_eq_right hk, hk0, zero_smul]
    rw [hvec, map_smul, suNSingletLinearEquiv_dickeLieBasis,
      TauCeti.Sl2Std.lie_slFinTwoBasis_zero, TauCeti.Sl2Std.raise_basis]
  · change suNSingletLinearEquiv e ⁅TauCeti.slFinTwoBasis ℂ 1, dickeLieBasis e k⁆ =
      ⁅TauCeti.slFinTwoBasis ℂ 1, TauCeti.Sl2Std.basis ℂ N k⁆
    rw [TauCeti.Sl2Std.lie_slFinTwoBasis_one]
    by_cases hk : k.1 < N
    · have hvec : ⁅TauCeti.slFinTwoBasis ℂ 1, dickeLieBasis e k⁆ =
          ((N : ℂ) - (k.1 : ℂ)) • dickeLieBasis e ⟨k.1 + 1, by omega⟩ := by
        apply Subtype.ext
        rw [LieSubmodule.coe_bracket, coe_dickeLieBasis, lie_slFinTwoBasis_one, spinMinus_def,
          LinearMap.sum_apply]; simp_rw [LinearMap.comp_apply]
        rw [sum_fermionCreate_one_fermionAnnih_zero_sl2DickeBasisVec, dite_eq_left hk,
          SetLike.val_smul, coe_dickeLieBasis, Nat.cast_sub hk.le]
      rw [hvec, map_smul, suNSingletLinearEquiv_dickeLieBasis, TauCeti.Sl2Std.lower_basis k hk]
    · have hklast : k = Fin.last N := Fin.ext (by have := k.2; dsimp [N] at hk ⊢; omega)
      have hvec : ⁅TauCeti.slFinTwoBasis ℂ 1, dickeLieBasis e k⁆ = 0 := by
        apply Subtype.ext
        rw [LieSubmodule.coe_bracket, coe_dickeLieBasis, lie_slFinTwoBasis_one, spinMinus_def,
          LinearMap.sum_apply]; simp_rw [LinearMap.comp_apply]
        rw [sum_fermionCreate_one_fermionAnnih_zero_sl2DickeBasisVec, dite_eq_right hk]; rfl
      rw [hvec, map_zero, hklast, TauCeti.Sl2Std.lower_basis_last]
  · change suNSingletLinearEquiv e ⁅TauCeti.slFinTwoBasis ℂ 2, dickeLieBasis e k⁆ =
      ⁅TauCeti.slFinTwoBasis ℂ 2, TauCeti.Sl2Std.basis ℂ N k⁆
    have hvec : ⁅TauCeti.slFinTwoBasis ℂ 2, dickeLieBasis e k⁆ =
        ((N : ℂ) - 2 * (k.1 : ℂ)) • dickeLieBasis e k := by
      apply Subtype.ext
      rw [LieSubmodule.coe_bracket, coe_dickeLieBasis, lie_slFinTwoBasis_two, spinJ_two,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_smul,
        show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul, LinearMap.sum_apply,
        sum_fermionNumber_sub_sl2DickeBasisVec, SetLike.val_smul, coe_dickeLieBasis]
    rw [hvec, map_smul, suNSingletLinearEquiv_dickeLieBasis,
      TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis]

/-- Explicit $\mathfrak{sl}_2(\mathbb{C})$-module equivalence between the half-filled
$\mathfrak{su}(N)$-singlet submodule `suNSingletLieSubmodule X` and the standard irreducible
highest-weight module `TauCeti.Sl2Std ℂ (Fintype.card X)`, sending `sl2DickeBasisVec e k` to
`TauCeti.Sl2Std.basis ℂ (Fintype.card X) k`. -/
noncomputable def suNSingletSl2Equiv (e : Fin (Fintype.card X) ≃ X) :
    suNSingletLieSubmodule X ≃ₗ⁅ℂ, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ⁆
      TauCeti.Sl2Std ℂ (Fintype.card X) where
  __ := suNSingletLinearEquiv e
  map_lie' {M v} := by
    change suNSingletLinearEquiv e ⁅M, v⁆ = ⁅M, suNSingletLinearEquiv e v⁆
    let bM := TauCeti.slFinTwoBasis ℂ
    let bV := dickeLieBasis e
    conv_lhs => rw [← bM.sum_repr M, ← bV.sum_repr v]
    conv_rhs => rw [← bM.sum_repr M, ← bV.sum_repr v]
    rw [sum_lie_eq, map_sum, map_sum, sum_lie_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_lie, lie_sum_eq, map_smul, map_sum, smul_lie, lie_sum_eq]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [lie_smul, map_smul, map_smul, lie_smul, suNSingletLinearEquiv_map_lie_basis e i k]

/-- `suNSingletSl2Equiv e` sends the `k`-th $\mathfrak{sl}_2$-normalized Dicke basis vector to
the `k`-th standard weight basis vector of `TauCeti.Sl2Std ℂ (Fintype.card X)`. -/
@[simp] theorem suNSingletSl2Equiv_apply_sl2DickeBasisVec (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X + 1)) :
    suNSingletSl2Equiv e
        ⟨sl2DickeBasisVec e k,
          mem_suNSingletLieSubmodule_iff.mpr (sl2DickeBasisVec_mem_suNSingletSubspace e k)⟩ =
      TauCeti.Sl2Std.basis ℂ (Fintype.card X) k := by
  have hk : (⟨sl2DickeBasisVec e k,
      mem_suNSingletLieSubmodule_iff.mpr (sl2DickeBasisVec_mem_suNSingletSubspace e k)⟩ :
        suNSingletLieSubmodule X) = dickeLieBasis e k :=
    Subtype.ext (coe_dickeLieBasis e k).symm
  rw [hk]; exact suNSingletLinearEquiv_dickeLieBasis e k

/-- Inverse of `suNSingletSl2Equiv e` on the standard weight basis of
`TauCeti.Sl2Std ℂ (Fintype.card X)`. -/
@[simp] theorem coe_suNSingletSl2Equiv_symm_basis (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X + 1)) :
    ((suNSingletSl2Equiv e).symm (TauCeti.Sl2Std.basis ℂ (Fintype.card X) k) :
      SpinFermionFock X) = sl2DickeBasisVec e k := by
  rw [← suNSingletSl2Equiv_apply_sl2DickeBasisVec e k, LieModuleEquiv.symm_apply_apply]

variable (X) in
/-- **Spin-$j = |X|/2$ irreducibility of `suNSingletLieSubmodule X`**: the half-filled
$\mathfrak{su}(N)$-singlet submodule carries an irreducible representation of
$\mathfrak{sl}_2(\mathbb{C})$. -/
theorem isIrreducible_suNSingletLieSubmodule :
    LieModule.IsIrreducible ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (suNSingletLieSubmodule X) := by
  let φ := suNSingletSl2Equiv (Fintype.equivFin X).symm
  have hnt : Nontrivial (TauCeti.Sl2Std ℂ (Fintype.card X)) := inferInstance
  have : Nontrivial (suNSingletLieSubmodule X) := φ.toEquiv.nontrivial
  refine LieModule.IsIrreducible.mk fun W hW ↦ ?_
  have hmap_ne : W.map φ.toLieModuleHom ≠ ⊥ := fun hbot ↦ hW <| (LieSubmodule.eq_bot_iff W).mpr
    fun w hw ↦ by
      have hmem : φ w ∈ W.map φ.toLieModuleHom := ⟨w, hw, rfl⟩
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact φ.injective (hmem.trans (map_zero φ).symm)
  have htop : W.map φ.toLieModuleHom = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hmap_ne
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have hv : φ v ∈ W.map φ.toLieModuleHom := htop ▸ LieSubmodule.mem_top _
  obtain ⟨w, hw, hwv⟩ := hv
  exact φ.injective hwv ▸ hw

/-- Typeclass instance registering `isIrreducible_suNSingletLieSubmodule`. -/
instance instIsIrreducibleSuNSingletLieSubmodule :
    LieModule.IsIrreducible ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (suNSingletLieSubmodule X) :=
  isIrreducible_suNSingletLieSubmodule X

variable (X) in
/-- The $\mathfrak{su}(N)$-singlet Lie submodule has complex dimension $|X| + 1 = 2j + 1$. -/
@[simp] theorem finrank_suNSingletLieSubmodule :
    Module.finrank ℂ (suNSingletLieSubmodule X) = Fintype.card X + 1 := by
  rw [(suNSingletSl2Equiv (Fintype.equivFin X).symm).toLinearEquiv.finrank_eq,
    TauCeti.Sl2Std.finrank_eq]

end Sl2EquivAndIrreducibility

/-! ### 3. Quadratic Spin Casimir Eigenvalue $j(j + 1)$ with $j = |X| / 2$ -/

section CasimirEigenvalue

private lemma sl2Casimir_sl2Std_apply (n : ℕ) (v : TauCeti.Sl2Std ℂ n) :
    TauCeti.sl2Casimir ℂ (TauCeti.slFinTwoBasis ℂ 2) (TauCeti.slFinTwoBasis ℂ 0)
        (TauCeti.slFinTwoBasis ℂ 1) (TauCeti.Sl2Std ℂ n) v =
      ((n : ℂ) * ((n : ℂ) + 2) / 2) • v := by
  funext i
  rw [TauCeti.sl2Casimir_apply, TauCeti.Sl2Std.lie_slFinTwoBasis_zero,
    TauCeti.Sl2Std.lie_slFinTwoBasis_one, TauCeti.Sl2Std.lie_slFinTwoBasis_zero,
    TauCeti.Sl2Std.lie_slFinTwoBasis_one, TauCeti.Sl2Std.lie_slFinTwoBasis_two,
    TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.add_apply, TauCeti.Sl2Std.add_apply,
    TauCeti.Sl2Std.smul_apply, TauCeti.Sl2Std.smul_apply, TauCeti.Sl2Std.raise_lower_apply,
    TauCeti.Sl2Std.lower_raise_apply, TauCeti.Sl2Std.diag_apply, TauCeti.Sl2Std.diag_apply]; ring

/-- **Exact quadratic spin Casimir eigenvalue on `suNSingletSubspace X`**: every half-filled
$\mathfrak{su}(N)$-singlet state `F` is an eigenvector of $\vec{J}^2$ with eigenvalue
$j(j + 1)$ where $j = |X| / 2$. -/
theorem spinCasimir_eq_of_mem_suNSingletSubspace {X : Type*} [Fintype X] {F : SpinFermionFock X}
    (hF : F ∈ suNSingletSubspace X) :
    spinCasimir F = (((Fintype.card X : ℂ) / 2) * ((Fintype.card X : ℂ) / 2 + 1)) • F := by
  let N := Fintype.card X
  let φ := suNSingletSl2Equiv (Fintype.equivFin X).symm
  let u : suNSingletLieSubmodule X := ⟨F, mem_suNSingletLieSubmodule_iff.mpr hF⟩
  have hlie (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (m : suNSingletLieSubmodule X) :
      φ ⁅x, m⁆ = ⁅x, φ m⁆ := φ.map_lie'
  have hsub : TauCeti.sl2Casimir ℂ (TauCeti.slFinTwoBasis ℂ 2) (TauCeti.slFinTwoBasis ℂ 0)
        (TauCeti.slFinTwoBasis ℂ 1) (suNSingletLieSubmodule X) u =
      ((N : ℂ) * ((N : ℂ) + 2) / 2) • u := by
    apply φ.injective
    rw [TauCeti.sl2Casimir_apply, map_add, map_add, map_smul]; simp_rw [hlie]
    rw [← TauCeti.sl2Casimir_apply, sl2Casimir_sl2Std_apply, map_smul]
  have hamb : TauCeti.sl2Casimir ℂ (TauCeti.slFinTwoBasis ℂ 2) (TauCeti.slFinTwoBasis ℂ 0)
        (TauCeti.slFinTwoBasis ℂ 1) (SpinFermionFock X) F =
      ((N : ℂ) * ((N : ℂ) + 2) / 2) • F := by
    change TauCeti.sl2Casimir ℂ _ _ _ (SpinFermionFock X) (u : SpinFermionFock X) = _
    rw [← TauCeti.coe_sl2Casimir_lieSubmodule, hsub, SetLike.val_smul]
  rw [spinCasimir_eq_half_sl2Casimir, LinearMap.smul_apply, hamb, smul_smul]
  congr 1; dsimp [N]; ring

end CasimirEigenvalue

/-! ### 4. Dicke Spin Expectations, Coherent `SU(2)` Polarization, Tight Bound, and Erratum 2 -/

section PolarizationAndErratum

variable {X : Type*} [Fintype X]

private lemma orthonormalDickeVec_eq_smul_sl2DickeBasisVec (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X + 1)) :
    orthonormalDickeVec e k =
      (((Real.sqrt (Nat.choose (Fintype.card X) k.1 : ℝ) : ℝ) : ℂ)⁻¹ *
        (Nat.choose (Fintype.card X) k.1 : ℂ)) • sl2DickeBasisVec e k := by
  have hpos : 0 < Nat.choose (Fintype.card X) k.1 := Nat.choose_pos (Nat.lt_succ_iff.mp k.2)
  have hne : (Nat.choose (Fintype.card X) k.1 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [orthonormalDickeVec_def, sl2DickeBasisVec_def, smul_smul, mul_assoc, mul_inv_cancel₀ hne,
    mul_one]

private lemma inner_sl2DickeBasisVec_of_ne (e : Fin (Fintype.card X) ≃ X)
    {k k' : Fin (Fintype.card X + 1)} (hne : k ≠ k') :
    ⟪sl2DickeBasisVec e k, sl2DickeBasisVec e k'⟫_ℂ = 0 := by
  rw [sl2DickeBasisVec_def, sl2DickeBasisVec_def, inner_smul_left, inner_smul_right,
    inner_unnormDickeState, ite_eq_right hne, mul_zero, mul_zero]

private lemma inner_orthonormalDickeVec_spinPlus (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X + 1)) :
    ⟪orthonormalDickeVec e k, spinPlus (orthonormalDickeVec e k)⟫_ℂ = 0 := by
  have hsl2 : ⟪sl2DickeBasisVec e k, spinPlus (sl2DickeBasisVec e k)⟫_ℂ = 0 := by
    rw [spinPlus_def, LinearMap.sum_apply]; simp_rw [LinearMap.comp_apply]
    rw [sum_fermionCreate_zero_fermionAnnih_one_sl2DickeBasisVec]
    by_cases hk : 0 < k.1
    · have hne : k ≠ ⟨k.1 - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [dite_eq_left hk, inner_smul_right, inner_sl2DickeBasisVec_of_ne e hne, mul_zero]
    · rw [dite_eq_right hk, inner_zero_right]
  rw [orthonormalDickeVec_eq_smul_sl2DickeBasisVec, map_smul, inner_smul_left, inner_smul_right,
    hsl2, mul_zero, mul_zero]

private lemma inner_orthonormalDickeVec_spinMinus (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X + 1)) :
    ⟪orthonormalDickeVec e k, spinMinus (orthonormalDickeVec e k)⟫_ℂ = 0 := by
  rw [← adjoint_spinPlus, LinearMap.adjoint_inner_right, ← inner_conj_symm,
    inner_orthonormalDickeVec_spinPlus, map_zero]

/-- Each orthonormal symmetric Dicke state `orthonormalDickeVec e k` is an eigenvector of `spinJ 2`
with weight `(|X| - 2k) / 2`. -/
theorem spinJ_two_orthonormalDickeVec (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X + 1)) :
    spinJ 2 (orthonormalDickeVec e k) =
      ((((Fintype.card X : ℝ) - 2 * (k.1 : ℝ)) / 2 : ℝ) : ℂ) • orthonormalDickeVec e k := by
  rw [orthonormalDickeVec_eq_smul_sl2DickeBasisVec, map_smul, smul_comm]; congr 1
  rw [spinJ_two, LinearMap.smul_apply, LinearMap.sum_apply, sum_fermionNumber_sub_sl2DickeBasisVec,
    smul_smul]; congr 1; push_cast; ring

/-- **Exact spin expectation vector on the orthonormal Dicke basis**:
`spinExpectationVec (orthonormalDickeVec e k)` points along the third axis with amplitude
`(|X| - 2k) / 2`. -/
theorem spinExpectationVec_orthonormalDickeVec (e : Fin (Fintype.card X) ≃ X)
    (k : Fin (Fintype.card X + 1)) :
    spinExpectationVec (orthonormalDickeVec e k) =
      (((Fintype.card X : ℝ) - 2 * (k.1 : ℝ)) / 2) •
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1] := by
  ext a; rw [spinExpectationVec_apply]; fin_cases a
  · change (⟪orthonormalDickeVec e k, spinJ 0 (orthonormalDickeVec e k)⟫_ℂ).re = _
    rw [spinJ_zero, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right, inner_add_right,
      inner_orthonormalDickeVec_spinPlus, inner_orthonormalDickeVec_spinMinus]; simp
  · change (⟪orthonormalDickeVec e k, spinJ 1 (orthonormalDickeVec e k)⟫_ℂ).re = _
    rw [spinJ_one, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right, inner_sub_right,
      inner_orthonormalDickeVec_spinPlus, inner_orthonormalDickeVec_spinMinus]; simp
  · change (⟪orthonormalDickeVec e k, spinJ 2 (orthonormalDickeVec e k)⟫_ℂ).re = _
    rw [spinJ_two_orthonormalDickeVec, inner_smul_right, inner_orthonormalDickeVec,
      ite_eq_left rfl]; simp

/-- Highest-weight completely polarized $\mathfrak{su}(N)$-singlet ground state
`ψ_0†(e 0) ⋯ ψ_0†(e (|X| - 1)) |0⟩` with all electrons in spin state `0` (`↑`). -/
noncomputable def highestWeightSinglet (e : Fin (Fintype.card X) ≃ X) : SpinFermionFock X :=
  singleOccState e (fun _ ↦ 0)

/-- Defining equation for `highestWeightSinglet e`. -/
theorem highestWeightSinglet_def (e : Fin (Fintype.card X) ≃ X) :
    highestWeightSinglet e = singleOccState e (fun _ ↦ 0) := (rfl)

/-- `highestWeightSinglet e` coincides with the `k = 0` orthonormal Dicke state
`orthonormalDickeVec e 0`. -/
theorem highestWeightSinglet_eq_orthonormalDickeVec_zero (e : Fin (Fintype.card X) ≃ X) :
    highestWeightSinglet e = orthonormalDickeVec e 0 := by
  rw [highestWeightSinglet_def, orthonormalDickeVec_zero]

/-- `highestWeightSinglet e` belongs to the half-filled $\mathfrak{su}(N)$-singlet subspace. -/
theorem highestWeightSinglet_mem_suNSingletSubspace (e : Fin (Fintype.card X) ≃ X) :
    highestWeightSinglet e ∈ suNSingletSubspace X := by
  rw [highestWeightSinglet_eq_orthonormalDickeVec_zero]
  exact orthonormalDickeVec_mem_suNSingletSubspace e 0

/-- `highestWeightSinglet e` has unit $L^2$ norm. -/
@[simp] theorem norm_highestWeightSinglet (e : Fin (Fintype.card X) ≃ X) :
    ‖highestWeightSinglet e‖ = 1 := by
  rw [highestWeightSinglet_eq_orthonormalDickeVec_zero, norm_orthonormalDickeVec]

/-- The spin raising operator `spinPlus` annihilates `highestWeightSinglet e`. -/
@[simp] theorem spinPlus_highestWeightSinglet (e : Fin (Fintype.card X) ≃ X) :
    spinPlus (highestWeightSinglet e) = 0 := by
  rw [highestWeightSinglet_def, ← sl2DickeBasisVec_zero, spinPlus_def, LinearMap.sum_apply]
  simp_rw [LinearMap.comp_apply]
  rw [sum_fermionCreate_zero_fermionAnnih_one_sl2DickeBasisVec]; simp

/-- The spin expectation vector of `highestWeightSinglet e` is `(|X| / 2) e₃`. -/
theorem spinExpectationVec_highestWeightSinglet (e : Fin (Fintype.card X) ≃ X) :
    spinExpectationVec (highestWeightSinglet e) =
      ((Fintype.card X : ℝ) / 2) • (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1] := by
  rw [highestWeightSinglet_eq_orthonormalDickeVec_zero, spinExpectationVec_orthonormalDickeVec]
  simp

/-- **Coherent $\mathrm{SU}(2)$ polarization along every direction $\hat{e} \in S^2$**: for every
unit vector `ê : EuclideanSpace ℝ (Fin 3)`, some $\mathrm{SU}(2)$ rotation `g` carries
`highestWeightSinglet e` to a unit state in `suNSingletSubspace X` with spin expectation
`(|X| / 2) • ê`. -/
theorem exists_coherent_singlet_polarized (e : Fin (Fintype.card X) ≃ X)
    {ê : EuclideanSpace ℝ (Fin 3)} (hê : ‖ê‖ = 1) :
    ∃ g : TauCeti.SU2,
      spinSU2Action g (highestWeightSinglet e) ∈ suNSingletSubspace X ∧
      ‖spinSU2Action g (highestWeightSinglet e)‖ = 1 ∧
      spinExpectationVec (spinSU2Action g (highestWeightSinglet e)) =
        ((Fintype.card X : ℝ) / 2) • ê := by
  obtain ⟨g, hg⟩ :=
    exists_spinSU2Action_spinExpectationVec_eq_smul (spinExpectationVec_highestWeightSinglet e) hê
  exact ⟨g, spinSU2Action_mem_suNSingletSubspace g (highestWeightSinglet_mem_suNSingletSubspace e),
    by rw [(spinSU2Action g).norm_map, norm_highestWeightSinglet], hg⟩

private lemma abs_re_inner_spinJ_two_le_of_mem_suNSingletSubspace {u : SpinFermionFock X}
    (hu : u ∈ suNSingletSubspace X) :
    |(⟪u, spinJ 2 u⟫_ℂ).re| ≤ ((Fintype.card X : ℝ) / 2) * ‖u‖ ^ 2 := by
  let N := Fintype.card X
  let e := (Fintype.equivFin X).symm
  let b := orthonormalDickeBasis e
  let c : Fin (N + 1) → ℂ := fun k ↦ b.repr ⟨u, hu⟩ k
  have hu_eq : u = ∑ k : Fin (N + 1), c k • orthonormalDickeVec e k := by
    have hval := congrArg (Subtype.val : suNSingletSubspace X → SpinFermionFock X)
      (b.sum_repr ⟨u, hu⟩).symm
    simpa [c, b, Submodule.coe_sum] using hval
  have hnorm_sq : ‖u‖ ^ 2 = ∑ k : Fin (N + 1), ‖c k‖ ^ 2 := by
    have hself : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hself, hu_eq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_orthonormalDickeVec]
    have hcoll (k : Fin (N + 1)) :
        (∑ k' : Fin (N + 1), starRingEnd ℂ (c k) * (c k' * if k = k' then 1 else 0)) =
          ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by rw [ite_eq_right hk'.symm, mul_zero, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left rfl, mul_one, RCLike.conj_mul]
      norm_cast
    simp_rw [hcoll, Complex.re_sum, Complex.ofReal_re]
  have hexp : (⟪u, spinJ 2 u⟫_ℂ).re =
      ∑ k : Fin (N + 1), ((N : ℝ) - 2 * (k.1 : ℝ)) / 2 * ‖c k‖ ^ 2 := by
    rw [hu_eq, map_sum, sum_inner]
    simp_rw [map_smul, spinJ_two_orthonormalDickeVec, inner_sum, inner_smul_left, inner_smul_right,
      inner_orthonormalDickeVec]
    have hcoll (k : Fin (N + 1)) :
        (∑ k' : Fin (N + 1), starRingEnd ℂ (c k) * (c k' *
          (((((Fintype.card X : ℝ) - 2 * (k'.1 : ℝ)) / 2 : ℝ) : ℂ) *
            if k = k' then 1 else 0))) =
          ((((N : ℝ) - 2 * (k.1 : ℝ)) / 2 * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single k
        (fun k' _ hk' ↦ by rw [ite_eq_right hk'.symm, mul_zero, mul_zero, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left rfl, mul_one]
      have hconj : starRingEnd ℂ (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.conj_mul]; norm_cast
      dsimp [N]; rw [← mul_assoc, hconj, Complex.ofReal_mul]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hcoll k, Complex.re_sum]; simp only [Complex.ofReal_re]
  rw [hexp, hnorm_sq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖c k‖)]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (sq_nonneg ‖c k‖)
  · linarith [show (k.1 : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.lt_succ_iff.mp k.2]
  · linarith [Nat.cast_nonneg (α := ℝ) k.1]

/-- **Tight spin expectation norm bound on `suNSingletSubspace X`**: every state
`F ∈ suNSingletSubspace X` satisfies `‖spinExpectationVec F‖ ≤ (|X| / 2) * ‖F‖ ^ 2`. -/
theorem norm_spinExpectationVec_le_of_mem_suNSingletSubspace {F : SpinFermionFock X}
    (hF : F ∈ suNSingletSubspace X) :
    ‖spinExpectationVec F‖ ≤ ((Fintype.card X : ℝ) / 2) * ‖F‖ ^ 2 := by
  let v := spinExpectationVec F
  by_cases hv : v = 0
  · change ‖v‖ ≤ _; rw [hv, norm_zero]; positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let ê : EuclideanSpace ℝ (Fin 3) := (‖v‖)⁻¹ • v
    have hê : ‖ê‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨g, hg⟩ := exists_su2_toSO3_northPole_eq hê
    let u := spinSU2Action g⁻¹ F
    have hgu : spinSU2Action g u = F := by
      dsimp [u]; rw [← spinSU2Action_mul_apply, mul_inv_cancel, spinSU2Action_one]; rfl
    let np : Fin 3 → ℝ := fun b ↦ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(0 : ℝ), 0, 1]) b
    have hrot_u : (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (fun b ↦ spinExpectationVec u b) = fun b ↦ v b :=
      funext fun b ↦ by rw [← spinExpectationVec_spinSU2Action g u b, hgu]
    have hrot_np : (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (‖v‖ • np) =
        fun b ↦ v b := by
      have hg_fun : (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ np = fun b ↦ ê b :=
        funext fun b ↦ congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w b) hg
      rw [Matrix.mulVec_smul, hg_fun]; exact funext fun b ↦ mul_inv_cancel_left₀ hv_pos.ne' (v b)
    have hinv_mul : (TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *
        (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one]
    have hu_vec : (fun b ↦ spinExpectationVec u b) = ‖v‖ • np := by
      have h := congrArg ((TauCeti.SU2.toSO3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ·)
        (hrot_u.trans hrot_np.symm)
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec,
        Matrix.one_mulVec] at h
    have hu2 : (⟪u, spinJ 2 u⟫_ℂ).re = ‖v‖ := by simpa [np] using congrFun hu_vec 2
    calc ‖v‖ = (⟪u, spinJ 2 u⟫_ℂ).re := hu2.symm
      _ ≤ |(⟪u, spinJ 2 u⟫_ℂ).re| := le_abs_self _
      _ ≤ ((Fintype.card X : ℝ) / 2) * ‖u‖ ^ 2 :=
          abs_re_inner_spinJ_two_le_of_mem_suNSingletSubspace
            (spinSU2Action_mem_suNSingletSubspace g⁻¹ hF)
      _ = ((Fintype.card X : ℝ) / 2) * ‖F‖ ^ 2 := by rw [(spinSU2Action g⁻¹).norm_map F]

/-- Normalized $k = 1$ ($m = 0$) Dicke singlet state on `EdgeMode 5` ($N = 2$, $j = 1$). -/
noncomputable def unpolarizedEdgeSingletFive : SpinFermionFock (EdgeMode 5) :=
  orthonormalDickeVec (Fintype.equivFin (EdgeMode 5)).symm
    ⟨1, by rw [card_edgeMode, edgeModeCount_five]; omega⟩

/-- Defining equation for `unpolarizedEdgeSingletFive`. -/
theorem unpolarizedEdgeSingletFive_def :
    unpolarizedEdgeSingletFive = orthonormalDickeVec (Fintype.equivFin (EdgeMode 5)).symm
      ⟨1, by rw [card_edgeMode, edgeModeCount_five]; omega⟩ := (rfl)

/-- `unpolarizedEdgeSingletFive` lies in `suNSingletSubspace (EdgeMode 5)`. -/
theorem unpolarizedEdgeSingletFive_mem :
    unpolarizedEdgeSingletFive ∈ suNSingletSubspace (EdgeMode 5) := by
  rw [unpolarizedEdgeSingletFive_def]; exact orthonormalDickeVec_mem_suNSingletSubspace _ _

/-- `unpolarizedEdgeSingletFive` is unit-normalized in `SpinFermionFock (EdgeMode 5)`. -/
@[simp] theorem norm_unpolarizedEdgeSingletFive : ‖unpolarizedEdgeSingletFive‖ = 1 := by
  rw [unpolarizedEdgeSingletFive_def, norm_orthonormalDickeVec]

/-- `unpolarizedEdgeSingletFive` has identically vanishing spin expectation vector. -/
@[simp] theorem spinExpectationVec_unpolarizedEdgeSingletFive :
    spinExpectationVec unpolarizedEdgeSingletFive = 0 := by
  rw [unpolarizedEdgeSingletFive_def, spinExpectationVec_orthonormalDickeVec]
  simp only [card_edgeMode, edgeModeCount_five]; norm_num

/-- **Counterexample to universal polarization on `suNSingletSubspace (EdgeMode 5)`**: no unit
vector `ê ∈ S²` satisfies the full-polarization identity `(edgeModeCount 5 / 2) • ê`. -/
theorem unpolarizedEdgeSingletFive_not_polarized :
    ∀ ê : EuclideanSpace ℝ (Fin 3), ‖ê‖ = 1 →
      spinExpectationVec unpolarizedEdgeSingletFive ≠ ((edgeModeCount 5 : ℝ) / 2) • ê := by
  intro ê hê h; have hn := congrArg norm h
  rw [spinExpectationVec_unpolarizedEdgeSingletFive, norm_zero, edgeModeCount_five, norm_smul,
    hê] at hn; norm_num at hn

/-- **Counterexample to $\mathrm{SU}(2)$ orbit transitivity on `suNSingletSubspace (EdgeMode 5)`**:
`unpolarizedEdgeSingletFive` lies outside the `spinSU2Action` orbit of `highestWeightSinglet e`. -/
theorem unpolarizedEdgeSingletFive_not_in_su2_orbit :
    ∀ (e : Fin (Fintype.card (EdgeMode 5)) ≃ EdgeMode 5) (g : TauCeti.SU2),
      spinSU2Action g (highestWeightSinglet e) ≠ unpolarizedEdgeSingletFive := by
  intro e g h; have hn := congrArg (fun v ↦ ‖spinExpectationVec v‖) h
  rw [norm_spinExpectationVec_spinSU2Action, spinExpectationVec_unpolarizedEdgeSingletFive,
    norm_zero, norm_eq_zero] at hn
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2)
    (hn.symm.trans (spinExpectationVec_highestWeightSinglet e))
  simp [card_edgeMode, edgeModeCount_five] at h2
end PolarizationAndErratum
end Papers.arxiv_2211_09282
