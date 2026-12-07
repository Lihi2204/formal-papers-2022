module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Geng, Shoumin Liu, Xumin Wang,
   "Characteristic polynomials and finitely dimensional representations of simple Lie Algebras",
   arXiv:2211.00979, https://arxiv.org/abs/2211.00979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieCharPoly.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2211_00979.Section2Classical
public import Papers.arxiv_2211_00979.Section2Orthogonal
public import TauCeti.Algebra.Lie.Weights.Automorphism
public import TauCeti.Algebra.Lie.Weights.Chevalley.Weyl
public import TauCeti.Algebra.Lie.Weights.WeylInvariance

import PaperLib.Algebra.Lie.UnitarySimple
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.Algebra.Lie.Weights.Reflection

/-!
# Section 2: Base Changes and Automorphisms on Simple Lie Algebras

Formalization of Section 2 ("Base changes and automorphisms on simple Lie algebras",
`main.tex`, lines 433–539) of Amin Geng, Shoumin Liu, and
Xumin Wang, *Characteristic polynomials and finitely dimensional representations of simple Lie
Algebras* (`arXiv:2211.00979`).

## Main declarations

* `Papers.arxiv_2211_00979.charPoly`,
  `Papers.arxiv_2211_00979.def2_1_charPoly_eq_det`,
  `Papers.arxiv_2211_00979.def2_1_eval_charPoly_eq_det`,
  `Papers.arxiv_2211_00979.projectiveSpectrum`,
  `Papers.arxiv_2211_00979.mem_def2_1_projectiveSpectrum_iff`:
  multivariable characteristic polynomial and projective spectrum of a finite-dimensional
  complex Lie module.
* `Papers.arxiv_2211_00979.cartanWeylBasis`,
  `Papers.arxiv_2211_00979.cartanWeylBasis_inl`,
  `Papers.arxiv_2211_00979.cartanWeylBasis_inr`,
  `Papers.arxiv_2211_00979.exists_cartanWeylBasis`,
  `Papers.arxiv_2211_00979.canonicalCharPoly`,
  `Papers.arxiv_2211_00979.def2_1_canonicalCharPoly_def`:
  canonical Cartan–Weyl basis `{h_{α_1}, ..., h_{α_n}, E_α (α ∈ Φ)}` of a finite-dimensional
  complex simple Lie algebra and canonical characteristic polynomial `f_ϕ(z) = f_{ϕ,𝒜}(z)`.
* `Papers.arxiv_2211_00979.thm2_2_charPoly_basisChange`,
  `Papers.arxiv_2211_00979.thm2_2_basis_change`,
  `Papers.arxiv_2211_00979.thm2_2_basis_change_exists`:
  basis-change transformation law for the characteristic polynomial.
* `Papers.arxiv_2211_00979.cor2_3_projectiveSpectrum_eq`,
  `Papers.arxiv_2211_00979.cor2_3_mem_projectiveSpectrum_iff`,
  `Papers.arxiv_2211_00979.projectiveSpectrumHomeomorph`:
  repaired projective-spectrum transformation law under `D⁻¹` and linear homeomorphism.
* `Papers.arxiv_2211_00979.thm2_4_innerAut_eq`,
  `Papers.arxiv_2211_00979.thm2_4_intLieAlgebra_eq`,
  `Papers.arxiv_2211_00979.thm2_4_equiv_eq`,
  `Papers.arxiv_2211_00979.thm2_4_adjoint_eq`:
  exact scope of automorphism invariance (coupled inner automorphisms, `Int g` on Killing Lie
  algebras, pullback-equivalent representations, and the adjoint representation under all
  automorphisms).
* `Papers.arxiv_2211_00979.cor2_5_inner_conj`, `cor2_5_group_inner_conj`,
  `cor2_5_exp_conj`, `cor2_5_expOfAdNilpotent_conj`, `cor2_5_intLieAlgebra_conj`,
  `cor2_5_sl_conj_std`, `cor2_5_sl_conj`, `cor2_5_sl_conj_of_two_le_card`,
  `slConj_mem_intLieAlgebra`, `cor2_5_sp_conj`, `cor2_5_so_conj`,
  `cor2_5_so_conj_of_three_le_card`, `cor2_5_typeD_conj`, `cor2_5_typeD_conj_of_two_le_card`:
  invariance under inner conjugation and classical `SL(n, ℂ)`, `Sp(2n, ℂ)`, `SO(n, ℂ)`, and
  `SO(J_D, ℂ)` actions.
* `Papers.arxiv_2211_00979.weylReflectionInnerAut`,
  `Papers.arxiv_2211_00979.weylInnerSubgroup`,
  `Papers.arxiv_2211_00979.cor2_5_weylAut`,
  `Papers.arxiv_2211_00979.cor2_5_weylAut_chevalley`,
  `Papers.arxiv_2211_00979.cor2_5_weylGroup_exists_innerAut`,
  `Papers.arxiv_2211_00979.cor2_5_weylGroup_chevalley_exists_innerAut`,
  `Papers.arxiv_2211_00979.cor2_5_weylGroup_invariance`:
  realization of Weyl reflections and Weyl group elements via Chevalley's `TauCeti.weylAut`
  inside `LieModule.InnerAutGroup`, and invariance of `charPoly`.

## Source correspondence

In `main.tex` (Section 2, lines 433–539):
* Definition 2.1 (lines 439–442, 491): `charPoly`, `def2_1_charPoly_eq_det`,
  `def2_1_eval_charPoly_eq_det`, `projectiveSpectrum`, `mem_def2_1_projectiveSpectrum_iff`.
* Canonical Cartan–Weyl basis and canonical characteristic polynomial (lines 496–498, 537–538):
  `cartanWeylBasis`, `cartanWeylBasis_inl`, `cartanWeylBasis_inr`, `exists_cartanWeylBasis`,
  `canonicalCharPoly`, `def2_1_canonicalCharPoly_def`.
* Equation (1) & Theorem 2.2 (lines 451–490): `thm2_2_charPoly_basisChange`,
  `thm2_2_basis_change`, `thm2_2_basis_change_exists`.
* Corollary 2.3 (lines 492–494): `cor2_3_projectiveSpectrum_eq`,
  `cor2_3_mem_projectiveSpectrum_iff`, `projectiveSpectrumHomeomorph`.
* Theorem 2.4 (lines 501–522): `thm2_4_innerAut_eq`, `thm2_4_intLieAlgebra_eq`,
  `thm2_4_equiv_eq`, `thm2_4_adjoint_eq`.
* Corollary 2.5(i) (lines 527–531): `cor2_5_inner_conj`, `cor2_5_group_inner_conj`,
  `cor2_5_exp_conj`, `cor2_5_expOfAdNilpotent_conj`, `cor2_5_intLieAlgebra_conj`,
  `cor2_5_sl_conj_std`, `cor2_5_sl_conj`, `cor2_5_sl_conj_of_two_le_card`,
  `slConj_mem_intLieAlgebra`, `cor2_5_sp_conj`, `cor2_5_so_conj`,
  `cor2_5_so_conj_of_three_le_card`, `cor2_5_typeD_conj`, `cor2_5_typeD_conj_of_two_le_card`.
* Corollary 2.5(ii) (lines 532–534): `cor2_5_weylAut`, `cor2_5_weylAut_chevalley`,
  `cor2_5_weylGroup_exists_innerAut`, `cor2_5_weylGroup_chevalley_exists_innerAut`,
  `cor2_5_weylGroup_invariance`.

## Formalization Notes

1. **Corollary 2.3 (`D` vs `D⁻¹`)**: `main.tex` line 493 prints
   $\sigma(f_{\phi,\mathcal{B}_2}(z)) = \sigma(f_{\phi,\mathcal{B}_1}(z)) D$. Because
   Theorem 2.2 gives $f_{\phi,\mathcal{B}_2}(z) = f_{\phi,\mathcal{B}_1}(z D)$, a point $z$
   lies in $\sigma(f_{\phi,\mathcal{B}_2})$ if and only if $z D \in \sigma(f_{\phi,\mathcal{B}_1})$,
   i.e. $z \in \sigma(f_{\phi,\mathcal{B}_1}) D^{-1}$. Formalized with the corrected factor
   `D⁻¹` in `cor2_3_projectiveSpectrum_eq` and `projectiveSpectrumHomeomorph`.
2. **Theorem 2.4 (outer automorphisms)**: `main.tex` lines 501–522 claim
   $f_{\phi,\mathcal{B}}(z) = f_{\phi,\tau \mathcal{B}}(z)$ for every
   $\tau \in \mathrm{Aut}(\mathfrak{g})$ and every finite-dimensional representation $\phi$. This
   fails for outer automorphisms when $\phi \circ \tau \not\simeq \phi$ (for example
   $\tau(X) = -X^T$ on $\mathfrak{sl}_3(\mathbb{C})$ acting on the standard representation, or
   triality/graph automorphisms of $\mathfrak{so}_8(\mathbb{C})$ acting on a half-spin
   representation). The valid statements are inner automorphism invariance (`thm2_4_innerAut_eq`,
   `thm2_4_intLieAlgebra_eq`), equivalence-intertwined invariance (`thm2_4_equiv_eq`), and
   arbitrary-automorphism invariance for the adjoint representation (`thm2_4_adjoint_eq`).
3. **Corollary 2.5(i) (connectedness / innerness)**: `main.tex` lines 527–531 state invariance
   for $\mathrm{Ad}(x)$ of any element $x \in G$ of a classical Lie group $G$, which fails for
   outer components of disconnected classical Lie groups such as $O(8,\mathbb{C})$ acting on a
   half-spin representation. Invariance holds for elements acting through inner automorphisms
   (`cor2_5_inner_conj`, `cor2_5_group_inner_conj`, `cor2_5_intLieAlgebra_conj`) and for
   connected classical conjugation actions: $\mathrm{SL}_n(\mathbb{C})$
   (`cor2_5_sl_conj_std`, `cor2_5_sl_conj`, `cor2_5_sl_conj_of_two_le_card`,
   `slConj_mem_intLieAlgebra`), $\mathrm{Sp}_{2n}(\mathbb{C})$
   (`cor2_5_sp_conj`, `spConj_mem_intLieAlgebra`), $\mathrm{SO}_n(\mathbb{C})$
   (`cor2_5_so_conj`, `cor2_5_so_conj_of_three_le_card`, `soConj_mem_intLieAlgebra`), and
   $\mathrm{SO}(J_D, \mathbb{C})$ (`cor2_5_typeD_conj`, `cor2_5_typeD_conj_of_two_le_card`,
   `typeDConj_mem_intLieAlgebra`).
4. **Corollary 2.5(ii) (Chevalley signs and Weyl realization)**: `main.tex` lines 532–534 assert
   that for arbitrary root vectors $\{E_\alpha\}_{\alpha \in \Phi}$ and any $a \in W$, the map
   $E_\alpha \mapsto E_{a\alpha}$ extends to a Lie algebra automorphism $\tau_a$. In fact,
   unnormalized root-vector scalings violate bracket compatibility, and even for a Chevalley
   system the Weyl reflection automorphisms permute root vectors only up to signs
   $\pm E_{s_\alpha \beta}$. On $\mathfrak{g}$, each reflection $s_\alpha$ is realized by
   Chevalley's inner Weyl automorphism `TauCeti.weylAut` of an $\mathfrak{sl}_2$-triple
   (`TauCeti.IsSl2System.map_weylAut_eq_self`, `TauCeti.IsSl2System.weightPerm_weylAut_apply`,
   `TauCeti.IsChevalleySystem.weylAut_apply_eq_or_eq_neg`), and every Weyl element lifts into
   `LieModule.InnerAutGroup`, giving characteristic polynomial invariance on every
   finite-dimensional $\mathfrak{g}$-module (`cor2_5_weylAut`, `cor2_5_weylGroup_invariance`).
-/

public section

namespace Papers.arxiv_2211_00979

open LieAlgebra LieModule
open scoped Matrix

/-! ### 1. Characteristic polynomial and projective spectrum -/

section Def2_1

variable (g V : Type*) [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [FiniteDimensional ℂ V]

/-- The multivariable characteristic polynomial of a finite-dimensional complex Lie module `V`
over `g` relative to a finite `ℂ`-basis `B` of `g`:
`det (z_none • id_V + ∑ i, z_(some i) • toEnd ℂ g V (B i))`. -/
@[expose] noncomputable def charPoly {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    MvPolynomial (Option ι) ℂ :=
  LieModule.charPoly ℂ g V B

/-- Definitional characterization of `charPoly`. -/
theorem def2_1_charPoly_def {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    charPoly g V B = LieModule.charPoly ℂ g V B := (rfl)

/-- Determinant formula for `charPoly` in any finite `ℂ`-basis `c` of `V`. -/
theorem def2_1_charPoly_eq_det {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Module.Basis ι ℂ g) (c : Module.Basis κ ℂ V) :
    charPoly g V B = (LieModule.genericCharMatrix ℂ g V B c).det :=
  LieModule.charPoly_eq_det_genericCharMatrix B c

/-- Evaluating `charPoly` at `z : Option ι → ℂ` gives the determinant of the linear
combination `z none • LinearMap.id + ∑ i, z (some i) • toEnd ℂ g V (B i)`. -/
theorem def2_1_eval_charPoly_eq_det {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ g) (z : Option ι → ℂ) :
    MvPolynomial.eval z (charPoly g V B) =
      LinearMap.det (z none • LinearMap.id +
        ∑ i : ι, z (some i) • LieModule.toEnd ℂ g V (B i)) :=
  LieModule.eval_charPoly z B

/-- The characteristic polynomial `charPoly` is nonzero over `ℂ`. -/
theorem def2_1_charPoly_ne_zero {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    charPoly g V B ≠ 0 :=
  LieModule.charPoly_ne_zero B

/-- The characteristic polynomial `charPoly` is homogeneous of degree `Module.finrank ℂ V`.
-/
theorem def2_1_isHomogeneous_charPoly {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    MvPolynomial.IsHomogeneous (charPoly g V B) (Module.finrank ℂ V) :=
  LieModule.isHomogeneous_charPoly B

/-- The projective spectrum (affine zero locus) of `charPoly g V B` in `Option ι → ℂ`. -/
@[expose] noncomputable def projectiveSpectrum {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ g) : Set (Option ι → ℂ) :=
  MvPolynomial.projectiveSpectrum (charPoly g V B)

/-- Definitional characterization of `projectiveSpectrum`. -/
theorem def2_1_projectiveSpectrum_def {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    projectiveSpectrum g V B =
      MvPolynomial.projectiveSpectrum (charPoly g V B) := (rfl)

/-- Membership in `projectiveSpectrum` holds iff the characteristic polynomial vanishes at
`z`. -/
@[simp, grind =]
theorem mem_def2_1_projectiveSpectrum_iff {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ g) {z : Option ι → ℂ} :
    z ∈ projectiveSpectrum g V B ↔
      MvPolynomial.eval z (charPoly g V B) = 0 :=
  MvPolynomial.mem_projectiveSpectrum_iff

/-- Determinant criterion for membership in `projectiveSpectrum`. -/
theorem mem_def2_1_projectiveSpectrum_iff_det {ι : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ g) {z : Option ι → ℂ} :
    z ∈ projectiveSpectrum g V B ↔
      LinearMap.det (z none • LinearMap.id +
        ∑ i : ι, z (some i) • LieModule.toEnd ℂ g V (B i)) = 0 := by
  rw [mem_def2_1_projectiveSpectrum_iff, def2_1_eval_charPoly_eq_det]

end Def2_1

section CanonicalBasis

private theorem linearIndependent_cartanWeyl {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0) :
    LinearIndependent ℂ
      (Sum.elim (fun i : b.support ↦ ((IsKilling.coroot (i.1 : Weight ℂ H g)).1 : g)) E) := by
  classical
  let _ : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  have hIndep : iSupIndep fun χ : Weight ℂ H g ↦ (rootSpace H (χ : H → ℂ)).toSubmodule :=
    (TauCeti.isInternal_rootSpace H).submodule_iSupIndep
  have hcartan_eq :
      (fun i : b.support ↦ ((IsKilling.coroot (i.1 : Weight ℂ H g)).1 : g)) =
        fun i : b.support ↦ (b.toCoweightBasis i : g) := by
    ext i
    rw [RootPairing.Base.toCoweightBasis_apply, IsKilling.rootSystem_coroot_apply]
  have hcartan :
      LinearIndependent ℂ
        (fun i : b.support ↦ ((IsKilling.coroot (i.1 : Weight ℂ H g)).1 : g)) := by
    rw [hcartan_eq]
    exact b.toCoweightBasis.linearIndependent.map' H.toSubmodule.subtype
      (Submodule.ker_subtype H.toSubmodule)
  have hroot : LinearIndependent ℂ E :=
    (hIndep.comp Subtype.val_injective).linearIndependent
      (fun α : H.root ↦ (rootSpace H (α.1 : H → ℂ)).toSubmodule)
      (fun α ↦ (hE α).1) (fun α ↦ (hE α).2)
  have h0_not_mem : (0 : Weight ℂ H g) ∉ Set.range (Subtype.val : H.root → Weight ℂ H g) := by
    rintro ⟨α, hα⟩
    exact LieSubalgebra.isNonZero_coe_root α (by simpa [LieModule.Weight.IsZero] using hα)
  have hleft :
      Submodule.span ℂ
        (Set.range fun i : b.support ↦ ((IsKilling.coroot (i.1 : Weight ℂ H g)).1 : g)) ≤
        (rootSpace H ((0 : Weight ℂ H g) : H → ℂ)).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hmem : ((IsKilling.coroot (i.1 : Weight ℂ H g)).1 : g) ∈ H.toLieSubmodule :=
      (IsKilling.coroot (i.1 : Weight ℂ H g)).2
    have h0 : rootSpace H ((0 : Weight ℂ H g) : H → ℂ) = H.toLieSubmodule :=
      LieAlgebra.rootSpace_zero_eq ℂ g H
    rw [h0]
    exact hmem
  have hright :
      Submodule.span ℂ (Set.range E) ≤
        ⨆ χ ∈ Set.range (Subtype.val : H.root → Weight ℂ H g),
          (rootSpace H (χ : H → ℂ)).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, rfl⟩
    have hle :
        (rootSpace H (α.1 : H → ℂ)).toSubmodule ≤
          ⨆ χ ∈ Set.range (Subtype.val : H.root → Weight ℂ H g),
            (rootSpace H (χ : H → ℂ)).toSubmodule :=
      le_iSup₂ (f := fun χ (_ : χ ∈ Set.range (Subtype.val : H.root → Weight ℂ H g)) ↦
        (rootSpace H (χ : H → ℂ)).toSubmodule) (α : Weight ℂ H g) ⟨α, rfl⟩
    exact hle (hE α).1
  exact hcartan.sum_type hroot ((hIndep.disjoint_biSup h0_not_mem).mono hleft hright)

/-- Canonical Cartan–Weyl `ℂ`-basis `𝒜 = {h_{α_1}, ..., h_{α_n}, E_α (α ∈ Φ)}` of a
finite-dimensional complex simple Lie algebra `g` associated with a base `b` of simple roots of a
Cartan subalgebra `H` and a choice `E` of nonzero root vectors `E_α ∈ g_α`. -/
noncomputable def cartanWeylBasis {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0) :
    Module.Basis (b.support ⊕ H.root) ℂ g :=
  basisOfLinearIndependentOfCardEqFinrank'
    (Sum.elim (fun i : b.support ↦ ((IsKilling.coroot (i.1 : Weight ℂ H g)).1 : g)) E)
    (linearIndependent_cartanWeyl b E hE)
    (by
      rw [Fintype.card_sum, Nat.add_comm, ← Fintype.card_sum,
        TauCeti.card_root_sum_support_eq_finrank H b])

/-- Evaluation of `cartanWeylBasis` on a simple coroot index `i : b.support`. -/
@[simp]
theorem cartanWeylBasis_inl {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0)
    (i : b.support) :
    cartanWeylBasis b E hE (.inl i) = (IsKilling.coroot (i.1 : Weight ℂ H g)).1 := by
  rw [cartanWeylBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

/-- Evaluation of `cartanWeylBasis` on a root index `α : H.root`. -/
@[simp]
theorem cartanWeylBasis_inr {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0)
    (α : H.root) :
    cartanWeylBasis b E hE (.inr α) = E α := by
  rw [cartanWeylBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

/-- The canonical characteristic polynomial `f_ϕ(z) = f_{ϕ,𝒜}(z)` of a finite-dimensional
complex representation `V` of a simple Lie algebra `g`, computed with respect to the canonical
Cartan–Weyl basis `cartanWeylBasis b E hE`. -/
@[expose] noncomputable def canonicalCharPoly (g V : Type*) [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0) :
    MvPolynomial (Option (b.support ⊕ H.root)) ℂ :=
  charPoly g V (cartanWeylBasis b E hE)

/-- Definitional characterization of `canonicalCharPoly`. -/
theorem def2_1_canonicalCharPoly_def (g V : Type*) [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V]
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (E : H.root → g)
    (hE : ∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0) :
    canonicalCharPoly g V b E hE = charPoly g V (cartanWeylBasis b E hE) :=
  rfl

/-- Existence of a canonical Cartan–Weyl basis `{h_{α_1}, ..., h_{α_n}, E_α (α ∈ Φ)}` of a
finite-dimensional complex simple Lie algebra `g` for any Cartan subalgebra `H` and base `b`
of simple roots. -/
theorem exists_cartanWeylBasis {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
    (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) :
    ∃ E : H.root → g,
      (∀ α : H.root, E α ∈ rootSpace H (α.1 : H → ℂ) ∧ E α ≠ 0) ∧
        Nonempty (Module.Basis (b.support ⊕ H.root) ℂ g) := by
  let _ : LieAlgebra ℚ g := TauCeti.ratLieAlgebra ℂ g
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System ℂ H (L := g)
  have hE : ∀ α : H.root, x α.1 ∈ rootSpace H (α.1 : H → ℂ) ∧ x α.1 ≠ 0 :=
    fun α ↦ ⟨hx.mem_rootSpace α.1, hx.ne_zero α.1 (LieSubalgebra.isNonZero_coe_root α)⟩
  exact ⟨fun α ↦ x α.1, hE, ⟨cartanWeylBasis b (fun α ↦ x α.1) hE⟩⟩

end CanonicalBasis

/-! ### 2. Change of basis on `g` and projective spectrum homeomorphism -/

section BasisChange

private theorem transpose_toMatrix_eq_of_eq_sum {g ι₁ ι₂ : Type*} [AddCommGroup g] [Module ℂ g]
    [Fintype ι₁] (B₁ : Module.Basis ι₁ ℂ g) (B₂ : Module.Basis ι₂ ℂ g)
    {P : Matrix ι₂ ι₁ ℂ} (hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j) :
    (B₁.toMatrix B₂)ᵀ = P := by
  classical
  ext i j
  rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, hP i, map_sum]
  simp [Finsupp.single_apply]

private theorem isUnit_of_basis_eq_sum {g ι : Type*} [AddCommGroup g] [Module ℂ g]
    [Fintype ι] [DecidableEq ι] (B₁ B₂ : Module.Basis ι ℂ g) {P : Matrix ι ι ℂ}
    (hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j) : IsUnit P := by
  rw [← transpose_toMatrix_eq_of_eq_sum B₁ B₂ hP]
  have h1 : (B₁.toMatrix B₂)ᵀ * (B₂.toMatrix B₁)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  have h2 : (B₂.toMatrix B₁)ᵀ * (B₁.toMatrix B₂)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  exact ⟨⟨(B₁.toMatrix B₂)ᵀ, (B₂.toMatrix B₁)ᵀ, h1, h2⟩, rfl⟩

/-- Change-of-basis transformation law for the characteristic polynomial: if two `ℂ`-bases `B₁, B₂`
of `g` satisfy `B₂ i = ∑ j, P i j • B₁ j`, then `charPoly g V B₂` equals
`MvPolynomial.charPolyRename P (charPoly g V B₁)`. -/
theorem thm2_2_charPoly_basisChange {g V ι₁ ι₂ : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι₁] [Fintype ι₂]
    (B₁ : Module.Basis ι₁ ℂ g) (B₂ : Module.Basis ι₂ ℂ g)
    {P : Matrix ι₂ ι₁ ℂ} (hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j) :
    charPoly g V B₂ = MvPolynomial.charPolyRename P (charPoly g V B₁) := by
  rw [def2_1_charPoly_def, def2_1_charPoly_def, LieModule.charPoly_basisChange B₁ B₂,
    transpose_toMatrix_eq_of_eq_sum B₁ B₂ hP]

/-- Pointwise change-of-basis transformation law: if `B₂ i = ∑ j, P i j • B₁ j`, then evaluating
`charPoly g V B₂` at `z` equals evaluating `charPoly g V B₁` at
`z ᵥ* Matrix.charPolyBlockMatrix P`. -/
theorem thm2_2_basis_change {g V ι₁ ι₂ : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι₁] [Fintype ι₂]
    (B₁ : Module.Basis ι₁ ℂ g) (B₂ : Module.Basis ι₂ ℂ g)
    {P : Matrix ι₂ ι₁ ℂ} (hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j) (z : Option ι₂ → ℂ) :
    MvPolynomial.eval z (charPoly g V B₂) =
      MvPolynomial.eval (Matrix.vecMul z (Matrix.charPolyBlockMatrix P))
        (charPoly g V B₁) := by
  rw [thm2_2_charPoly_basisChange B₁ B₂ hP, MvPolynomial.eval_charPolyRename]

/-- Invertibility of any square change-of-basis matrix `P` satisfying `B₂ i = ∑ j, P i j • B₁ j`.
-/
theorem thm2_2_isUnit_changeMatrix {g ι : Type*} [AddCommGroup g] [Module ℂ g]
    [Fintype ι] [DecidableEq ι] (B₁ B₂ : Module.Basis ι ℂ g) {P : Matrix ι ι ℂ}
    (hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j) : IsUnit P :=
  isUnit_of_basis_eq_sum B₁ B₂ hP

/-- Existential invertible-matrix form of the change-of-basis law for two `ι`-indexed bases of
`g`. -/
theorem thm2_2_basis_change_exists {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι ℂ g) :
    ∃ P : Matrix ι ι ℂ, IsUnit P ∧ (∀ i, B₂ i = ∑ j, P i j • B₁ j) ∧
      charPoly g V B₂ = MvPolynomial.charPolyRename P (charPoly g V B₁) ∧
      ∀ z : Option ι → ℂ,
        MvPolynomial.eval z (charPoly g V B₂) =
          MvPolynomial.eval (Matrix.vecMul z (Matrix.charPolyBlockMatrix P))
            (charPoly g V B₁) := by
  let P : Matrix ι ι ℂ := (B₁.toMatrix B₂)ᵀ
  have hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j := fun i ↦ by
    simp [P, Matrix.transpose_apply]
  exact ⟨P, isUnit_of_basis_eq_sum B₁ B₂ hP, hP, thm2_2_charPoly_basisChange B₁ B₂ hP,
    thm2_2_basis_change B₁ B₂ hP⟩

/-- Membership equivalence for projective spectra under change of basis `B₂ i = ∑ j, P i j • B₁ j`:
`z ∈ σ(B₂)` if and only if `z ᵥ* charPolyBlockMatrix P ∈ σ(B₁)`. -/
theorem cor2_3_mem_projectiveSpectrum_iff {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι]
    (B₁ B₂ : Module.Basis ι ℂ g) {P : Matrix ι ι ℂ} (hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j)
    (z : Option ι → ℂ) :
    z ∈ projectiveSpectrum g V B₂ ↔
      Matrix.vecMul z (Matrix.charPolyBlockMatrix P) ∈ projectiveSpectrum g V B₁ := by
  rw [mem_def2_1_projectiveSpectrum_iff, mem_def2_1_projectiveSpectrum_iff,
    thm2_2_basis_change B₁ B₂ hP]

/-- Exact projective-spectrum transformation under basis change `B₂ i = ∑ j, P i j • B₁ j`:
`σ(f_{φ,B₂})` is the image of `σ(f_{φ,B₁})` under right multiplication by
`(Matrix.charPolyBlockMatrix P)⁻¹`. -/
theorem cor2_3_projectiveSpectrum_eq {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι ℂ g) {P : Matrix ι ι ℂ} (hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j) :
    projectiveSpectrum g V B₂ =
      (fun w ↦ Matrix.vecMul w (Matrix.charPolyBlockMatrix P)⁻¹) ''
        projectiveSpectrum g V B₁ := by
  rw [def2_1_projectiveSpectrum_def, def2_1_projectiveSpectrum_def, def2_1_charPoly_def,
    def2_1_charPoly_def, LieModule.projectiveSpectrum_charPoly_basisChange B₁ B₂,
    transpose_toMatrix_eq_of_eq_sum B₁ B₂ hP]

/-- Basis-free form of `cor2_3_projectiveSpectrum_eq` in terms of `(B₁.toMatrix B₂)ᵀ`. -/
theorem cor2_3_projectiveSpectrum_eq_toMatrix {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι ℂ g) :
    projectiveSpectrum g V B₂ =
      (fun w ↦ Matrix.vecMul w (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ))⁻¹) ''
        projectiveSpectrum g V B₁ :=
  cor2_3_projectiveSpectrum_eq B₁ B₂ fun i ↦ by simp [Matrix.transpose_apply]

/-- Linear homeomorphism between the projective spectra of `charPoly g V B₁` and
`charPoly g V B₂`. -/
noncomputable def projectiveSpectrumHomeomorph (g V : Type*)
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι ℂ g) :
    projectiveSpectrum g V B₁ ≃ₜ projectiveSpectrum g V B₂ where
  toFun w := ⟨LieModule.charPolyBasisChangeLinearEquiv ℂ g B₁ B₂ w.1, by
    rw [def2_1_projectiveSpectrum_def, def2_1_charPoly_def,
      LieModule.mem_projectiveSpectrum_charPolyBasisChangeLinearEquiv_iff]
    exact w.2⟩
  invFun z := ⟨(LieModule.charPolyBasisChangeLinearEquiv ℂ g B₁ B₂).symm z.1, by
    have hz := z.2
    rw [def2_1_projectiveSpectrum_def, def2_1_charPoly_def,
      ← LieModule.mem_projectiveSpectrum_charPolyBasisChangeLinearEquiv_iff B₁ B₂
        ((LieModule.charPolyBasisChangeLinearEquiv ℂ g B₁ B₂).symm z.1),
      (LieModule.charPolyBasisChangeLinearEquiv ℂ g B₁ B₂).apply_symm_apply]
    exact hz⟩
  left_inv w := Subtype.ext ((LieModule.charPolyBasisChangeLinearEquiv ℂ g B₁ B₂).left_inv w.1)
  right_inv z := Subtype.ext ((LieModule.charPolyBasisChangeLinearEquiv ℂ g B₁ B₂).right_inv z.1)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    simp only [LieModule.charPolyBasisChangeLinearEquiv_apply, Matrix.vecMul, dotProduct]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    simp only [LieModule.charPolyBasisChangeLinearEquiv_symm_apply, Matrix.vecMul, dotProduct]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

/-- Explicit formula for the forward map of `projectiveSpectrumHomeomorph` in terms of
`(Matrix.charPolyBlockMatrix P)⁻¹`. -/
theorem cor2_3_projectiveSpectrumHomeomorph_apply {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι ℂ g) {P : Matrix ι ι ℂ} (hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j)
    (w : projectiveSpectrum g V B₁) :
    (projectiveSpectrumHomeomorph g V B₁ B₂ w : Option ι → ℂ) =
      Matrix.vecMul w.1 (Matrix.charPolyBlockMatrix P)⁻¹ := by
  change LieModule.charPolyBasisChangeLinearEquiv ℂ g B₁ B₂ w.1 = _
  rw [LieModule.charPolyBasisChangeLinearEquiv_apply,
    transpose_toMatrix_eq_of_eq_sum B₁ B₂ hP]

/-- Explicit formula for the inverse map of `projectiveSpectrumHomeomorph` in terms of
`Matrix.charPolyBlockMatrix P`. -/
theorem cor2_3_projectiveSpectrumHomeomorph_symm_apply {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι ℂ g) {P : Matrix ι ι ℂ} (hP : ∀ i, B₂ i = ∑ j, P i j • B₁ j)
    (z : projectiveSpectrum g V B₂) :
    ((projectiveSpectrumHomeomorph g V B₁ B₂).symm z : Option ι → ℂ) =
      Matrix.vecMul z.1 (Matrix.charPolyBlockMatrix P) := by
  change (LieModule.charPolyBasisChangeLinearEquiv ℂ g B₁ B₂).symm z.1 = _
  rw [LieModule.charPolyBasisChangeLinearEquiv_symm_apply,
    transpose_toMatrix_eq_of_eq_sum B₁ B₂ hP]

end BasisChange

/-! ### 3. Automorphism invariance (inner, representation-equivalent, and adjoint) -/

section Automorphisms

private theorem expAd_eq_rat {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (inst1 inst2 : LieAlgebra ℚ g) {z : g}
    {hz : ∀ y, ∃ k, ((LieAlgebra.ad ℂ g z) ^ k) y = 0} :
    @TauCeti.expAd ℂ g _ _ _ inst1 z hz = @TauCeti.expAd ℂ g _ _ _ inst2 z hz := by
  obtain rfl : inst1 = inst2 := Subsingleton.elim _ _
  rfl

private theorem exists_innerAutGroup_adAct_eq_intLieAlgebra {g V : Type*}
    [LieRing g] [LieAlgebra ℂ g] [LieAlgebra ℚ g] [LieAlgebra.IsKilling ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] (τ : TauCeti.intLieAlgebra ℂ g) :
    ∃ u : LieModule.InnerAutGroup ℂ g V, u.adAct = TauCeti.intLieAlgebraLieEquiv τ := by
  let S : Subgroup (LinearMap.GeneralLinearGroup ℂ g) :=
    (LieModule.innerAutGroup ℂ g V).map (MonoidHom.fst _ _)
  have hle : TauCeti.intLieAlgebra ℂ g ≤ S := by
    rw [TauCeti.intLieAlgebra_le_iff]
    intro x hxL
    have hxV : _root_.IsNilpotent (LieModule.toEnd ℂ g V x) :=
      TauCeti.isNilpotent_toEnd_of_isNilpotent_ad hxL
    let u := LieModule.InnerAutGroup.exp x hxL hxV
    refine ⟨u.1, u.2, ?_⟩
    ext y
    change u.1.1 • y = TauCeti.expAd x hxL.exists_pow_apply_eq_zero y
    rw [← LieModule.InnerAutGroup.adAct_apply, LieModule.InnerAutGroup.adAct_exp,
      LieModule.expAdGL_smul, expAd_eq_rat (TauCeti.ratLieAlgebra ℂ g) inferInstance]
  obtain ⟨⟨gL, gV⟩, hmem, hgL⟩ := hle τ.2
  refine ⟨⟨(gL, gV), hmem⟩, LieEquiv.ext fun y ↦ ?_⟩
  rw [LieModule.InnerAutGroup.adAct_apply, TauCeti.intLieAlgebraLieEquiv_apply]
  exact congrArg (fun a : LinearMap.GeneralLinearGroup ℂ g ↦ a • y) hgL

/-- Coupled inner automorphism invariance of the characteristic polynomial: for any
`u : LieModule.InnerAutGroup ℂ g V`, pushing the basis `B` forward by `u.adAct` leaves
`charPoly g V` unchanged. -/
theorem thm2_4_innerAut_eq {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] (B : Module.Basis ι ℂ g)
    (u : LieModule.InnerAutGroup ℂ g V) :
    charPoly g V (B.map u.adAct.toLinearEquiv) = charPoly g V B :=
  LieModule.charPoly_map_adAct B u

/-- Inner automorphism invariance for any element of `TauCeti.intLieAlgebra ℂ g` acting on any
finite-dimensional representation `V` of a finite-dimensional complex Lie algebra with
nondegenerate Killing form (in particular, any simple complex Lie algebra). -/
theorem thm2_4_intLieAlgebra_eq {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g] [LieAlgebra ℚ g]
    [LieAlgebra.IsKilling ℂ g] [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] [Fintype ι]
    (B : Module.Basis ι ℂ g) (τ : TauCeti.intLieAlgebra ℂ g) :
    charPoly g V (B.map (TauCeti.intLieAlgebraLieEquiv τ).toLinearEquiv) =
      charPoly g V B := by
  obtain ⟨u, hu⟩ := exists_innerAutGroup_adAct_eq_intLieAlgebra (V := V) τ
  rw [← hu]
  exact thm2_4_innerAut_eq B u

/-- Automorphism invariance for any Lie algebra automorphism `τ : g ≃ₗ⁅ℂ⁆ g` such that `V` is
equivalent to its pullback along `τ` (`∃ e : V ≃ₗ[ℂ] V, ∀ x v, e ⁅τ x, v⁆ = ⁅x, e v⁆`). -/
theorem thm2_4_equiv_eq {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] (B : Module.Basis ι ℂ g)
    (τ : g ≃ₗ⁅ℂ⁆ g) (h : ∃ e : V ≃ₗ[ℂ] V, ∀ (x : g) (v : V), e ⁅τ x, v⁆ = ⁅x, e v⁆) :
    charPoly g V (B.map τ.toLinearEquiv) = charPoly g V B :=
  LieModule.charPoly_map_lieEquiv_eq_of_equiv B τ h

/-- Covariant intertwining variant of `thm2_4_equiv_eq`: if `e : V ≃ₗ[ℂ] V` satisfies
`e ⁅x, v⁆ = ⁅τ x, e v⁆` for all `x : g` and `v : V`, then pushing `B` forward by `τ` preserves
`charPoly g V`. -/
theorem thm2_4_equiv_eq' {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] (B : Module.Basis ι ℂ g)
    (τ : g ≃ₗ⁅ℂ⁆ g) (h : ∃ e : V ≃ₗ[ℂ] V, ∀ (x : g) (v : V), e ⁅x, v⁆ = ⁅τ x, e v⁆) :
    charPoly g V (B.map τ.toLinearEquiv) = charPoly g V B := by
  obtain ⟨e, he⟩ := h
  refine thm2_4_equiv_eq B τ ⟨e.symm, fun x v ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

/-- General pullback identity: pushing `B` forward along any `τ : g ≃ₗ⁅ℂ⁆ g` equals computing
the characteristic polynomial of the `τ`-twisted module on `V`. -/
theorem thm2_4_pullback_eq {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] (B : Module.Basis ι ℂ g) (τ : g ≃ₗ⁅ℂ⁆ g) :
    charPoly g V (B.map τ.toLinearEquiv) =
      (let instM := LieModule.compLieHom V τ.toLieHom
       let _ := LieRingModule.compLieHom V τ.toLieHom
       let _ := instM
       charPoly g V B) :=
  LieModule.charPoly_map_lieEquiv B τ

/-- Adjoint automorphism invariance: for the adjoint representation `V = g`, **every** Lie algebra
automorphism `τ : g ≃ₗ⁅ℂ⁆ g` preserves `charPoly g g`. -/
theorem thm2_4_adjoint_eq {g ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [Fintype ι] (B : Module.Basis ι ℂ g) (τ : g ≃ₗ⁅ℂ⁆ g) :
    charPoly g g (B.map τ.toLinearEquiv) = charPoly g g B :=
  LieModule.charPoly_adjoint_map_lieEquiv B τ

end Automorphisms

/-! ### 4. Inner conjugation, classical `SL(n, ℂ)` conjugation, and Weyl group invariance -/

section InnerAndClassical

/-- Inner conjugation invariance: pushing `B` forward by `u.adAct` for any coupled inner
automorphism `u : LieModule.InnerAutGroup ℂ g V` leaves `charPoly g V` invariant. -/
theorem cor2_5_inner_conj {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] (B : Module.Basis ι ℂ g)
    (u : LieModule.InnerAutGroup ℂ g V) :
    charPoly g V (B.map u.adAct.toLinearEquiv) = charPoly g V B :=
  thm2_4_innerAut_eq B u

/-- Projective spectrum invariance under coupled inner automorphisms. -/
theorem cor2_5_inner_conj_projectiveSpectrum {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] (B : Module.Basis ι ℂ g)
    (u : LieModule.InnerAutGroup ℂ g V) :
    projectiveSpectrum g V (B.map u.adAct.toLinearEquiv) =
      projectiveSpectrum g V B := by
  rw [def2_1_projectiveSpectrum_def, def2_1_projectiveSpectrum_def, cor2_5_inner_conj]

/-- Group action invariance: if a group `G` acts via `Ad : G →* LieModule.InnerAutGroup ℂ g V`,
then every `x : G` preserves `charPoly g V`. -/
theorem cor2_5_group_inner_conj {G g V ι : Type*} [Group G] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] (Ad : G →* LieModule.InnerAutGroup ℂ g V)
    (x : G) (B : Module.Basis ι ℂ g) :
    charPoly g V (B.map (Ad x).adAct.toLinearEquiv) = charPoly g V B :=
  cor2_5_inner_conj B (Ad x)

/-- Exponential generator invariance: for any `x : g` acting nilpotently on both `g` and `V`,
`exp (ad x)` preserves `charPoly g V`. -/
theorem cor2_5_exp_conj {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [Fintype ι] (B : Module.Basis ι ℂ g) (x : g)
    (hxL : _root_.IsNilpotent (LieAlgebra.ad ℂ g x))
    (hxV : _root_.IsNilpotent (LieModule.toEnd ℂ g V x)) :
    charPoly g V
        (B.map (LieModule.InnerAutGroup.exp x hxL hxV).adAct.toLinearEquiv) =
      charPoly g V B :=
  cor2_5_inner_conj B (LieModule.InnerAutGroup.exp x hxL hxV)

/-- Exponential generator invariance in the Killing setting: for any `ad`-nilpotent element
`x : g`, `exp (ad x)` preserves `charPoly g V` on every finite-dimensional `g`-module `V`.
-/
theorem cor2_5_expOfAdNilpotent_conj {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsKilling ℂ g] [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] [Fintype ι]
    (B : Module.Basis ι ℂ g) (x : g) (hx : _root_.IsNilpotent (LieAlgebra.ad ℂ g x)) :
    charPoly g V
        (B.map (LieModule.InnerAutGroup.expOfAdNilpotent (V := V) x hx).adAct.toLinearEquiv) =
      charPoly g V B :=
  cor2_5_inner_conj B (LieModule.InnerAutGroup.expOfAdNilpotent (V := V) x hx)

/-- Full inner automorphism group invariance on any finite-dimensional module `V` over a
finite-dimensional Killing (in particular, simple) complex Lie algebra `g`. -/
theorem cor2_5_intLieAlgebra_conj {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g] [LieAlgebra ℚ g]
    [LieAlgebra.IsKilling ℂ g] [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] [Fintype ι]
    (B : Module.Basis ι ℂ g) (τ : TauCeti.intLieAlgebra ℂ g) :
    charPoly g V (B.map (TauCeti.intLieAlgebraLieEquiv τ).toLinearEquiv) =
      charPoly g V B :=
  thm2_4_intLieAlgebra_eq B τ

section SpecialLinearConj

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem slGroup_inv_mul_coe {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.SpecialLinearGroup n ℂ) :
    ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) * (x : Matrix n n ℂ) = 1 := by
  simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using
    congrArg (fun g : Matrix.SpecialLinearGroup n ℂ ↦ (g : Matrix n n ℂ)) (inv_mul_cancel x)

private theorem slGroup_mul_inv_coe {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.SpecialLinearGroup n ℂ) :
    (x : Matrix n n ℂ) * ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) = 1 := by
  simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using
    congrArg (fun g : Matrix.SpecialLinearGroup n ℂ ↦ (g : Matrix n n ℂ)) (mul_inv_cancel x)

/-- Conjugation action `Ad x : A ↦ x A x⁻¹` of an element `x : Matrix.SpecialLinearGroup n ℂ`
on the Lie algebra `LieAlgebra.SpecialLinear.sl n ℂ`. -/
noncomputable def slConj {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.SpecialLinearGroup n ℂ) :
    LieAlgebra.SpecialLinear.sl n ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl n ℂ where
  toFun A := ⟨(x : Matrix n n ℂ) * A.1 * ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ),
    by
      change Matrix.trace ((x : Matrix n n ℂ) * A.1 *
        ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ)) = 0
      rw [Matrix.trace_mul_cycle, slGroup_inv_mul_coe x, Matrix.one_mul]
      exact LinearMap.mem_ker.mp A.2⟩
  map_add' A B := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c A := Subtype.ext (by simp)
  map_lie' {A B} := Subtype.ext <| by
    have hinv (M : Matrix n n ℂ) :
        ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) *
          ((x : Matrix n n ℂ) * M) = M := by
      rw [← Matrix.mul_assoc, slGroup_inv_mul_coe, Matrix.one_mul]
    change (x : Matrix n n ℂ) * (A.1 * B.1 - B.1 * A.1) *
        ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) =
      ((x : Matrix n n ℂ) * A.1 * ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ)) *
        ((x : Matrix n n ℂ) * B.1 * ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ)) -
      ((x : Matrix n n ℂ) * B.1 * ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ)) *
        ((x : Matrix n n ℂ) * A.1 * ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ))
    simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, hinv]
  invFun A := ⟨((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) * A.1 *
      (x : Matrix n n ℂ), by
      change Matrix.trace (((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) * A.1 *
        (x : Matrix n n ℂ)) = 0
      rw [Matrix.trace_mul_cycle, slGroup_mul_inv_coe x, Matrix.one_mul]
      exact LinearMap.mem_ker.mp A.2⟩
  left_inv A := Subtype.ext <| by
    dsimp only; simp only [Matrix.mul_assoc, slGroup_inv_mul_coe, Matrix.mul_one]
    rw [← Matrix.mul_assoc, slGroup_inv_mul_coe, Matrix.one_mul]
  right_inv A := Subtype.ext <| by
    dsimp only; simp only [Matrix.mul_assoc, slGroup_mul_inv_coe, Matrix.mul_one]
    rw [← Matrix.mul_assoc, slGroup_mul_inv_coe, Matrix.one_mul]

/-- Definitional formula for `slConj`. -/
theorem slConj_apply {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.SpecialLinearGroup n ℂ) (A : LieAlgebra.SpecialLinear.sl n ℂ) :
    (slConj x A : Matrix n n ℂ) =
      (x : Matrix n n ℂ) * A.1 * ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) :=
  (rfl)

@[simp]
theorem slConj_one {n : Type*} [DecidableEq n] [Fintype n] :
    slConj (1 : Matrix.SpecialLinearGroup n ℂ) = LieEquiv.refl := by
  ext A
  simp [slConj_apply]

@[simp]
theorem slConj_mul {n : Type*} [DecidableEq n] [Fintype n]
    (x y : Matrix.SpecialLinearGroup n ℂ) :
    slConj (x * y) = (slConj y).trans (slConj x) := by
  ext A
  simp [slConj_apply, mul_inv_rev, Matrix.mul_assoc]

/-- Conjugation by any `x : Matrix.SpecialLinearGroup n ℂ` preserves the characteristic polynomial
of `LieAlgebra.SpecialLinear.sl n ℂ` on its standard representation `n → ℂ`. -/
theorem cor2_5_sl_conj_std {n ι : Type*} [DecidableEq n] [Fintype n] [Fintype ι]
    (x : Matrix.SpecialLinearGroup n ℂ) (B : Module.Basis ι ℂ (LieAlgebra.SpecialLinear.sl n ℂ)) :
    charPoly (LieAlgebra.SpecialLinear.sl n ℂ) (n → ℂ)
        (B.map (slConj x).toLinearEquiv) =
      charPoly (LieAlgebra.SpecialLinear.sl n ℂ) (n → ℂ) B := by
  let e : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) :=
    { toFun := fun v ↦ ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) *ᵥ v
      map_add' := fun _ _ ↦ Matrix.mulVec_add _ _ _
      map_smul' := fun _ _ ↦ Matrix.mulVec_smul _ _ _
      invFun := fun v ↦ (x : Matrix n n ℂ) *ᵥ v
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, slGroup_mul_inv_coe x, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, slGroup_inv_mul_coe x, Matrix.one_mulVec] }
  refine thm2_4_equiv_eq B (slConj x) ⟨e, fun A v ↦ ?_⟩
  change ((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) *ᵥ
      ((slConj x A : Matrix n n ℂ) *ᵥ v) =
    A.1 *ᵥ (((x⁻¹ : Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) *ᵥ v)
  rw [slConj_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  simp only [← Matrix.mul_assoc, slGroup_inv_mul_coe x, Matrix.one_mul]

private theorem slConj_transvection_eq_expAd {n : Type*} [DecidableEq n] [Fintype n]
    [instQ : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl n ℂ)]
    {i j : n} (hij : i ≠ j) (a : ℂ) :
    ∃ he : _root_.IsNilpotent
        (LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl n ℂ)
          (LieAlgebra.SpecialLinear.single i j hij a)),
      slConj (Matrix.SpecialLinearGroup.transvection hij a) =
        TauCeti.expAd (LieAlgebra.SpecialLinear.single i j hij a) he.exists_pow_apply_eq_zero := by
  let e : LieAlgebra.SpecialLinear.sl n ℂ := LieAlgebra.SpecialLinear.single i j hij a
  have he2 : e.1 * e.1 = 0 := by
    simp [e, LieAlgebra.SpecialLinear.val_single, hij.symm]
  have had3 : LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl n ℂ) e ^ 3 = 0 := by
    refine LinearMap.ext fun A ↦ Subtype.ext ?_
    change ((LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl n ℂ) e ^ 3) A : Matrix n n ℂ) = 0
    simp only [pow_succ, pow_zero, mul_apply_eq_comp, one_apply_eq_self, ad_apply]
    change e.1 * (e.1 * (e.1 * A.1 - A.1 * e.1) - (e.1 * A.1 - A.1 * e.1) * e.1) -
      (e.1 * (e.1 * A.1 - A.1 * e.1) - (e.1 * A.1 - A.1 * e.1) * e.1) * e.1 = 0
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hL : e.1 * (e.1 * (e.1 * A.1)) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he2, Matrix.zero_mul, Matrix.zero_mul]
    have hM1 : e.1 * (e.1 * (A.1 * e.1)) = 0 := by
      rw [← Matrix.mul_assoc, he2, Matrix.zero_mul]
    have hM2 : e.1 * (A.1 * (e.1 * e.1)) = 0 := by
      rw [he2, Matrix.mul_zero, Matrix.mul_zero]
    have hR : A.1 * (e.1 * (e.1 * e.1)) = 0 := by
      rw [he2, Matrix.mul_zero, Matrix.mul_zero]
    rw [hL, hM1, hM2, hR]
    abel
  have heNilp : _root_.IsNilpotent (LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl n ℂ) e) :=
    ⟨3, had3⟩
  refine ⟨heNilp, LieEquiv.ext fun A ↦ Subtype.ext ?_⟩
  have htr : (Matrix.SpecialLinearGroup.transvection hij a : Matrix n n ℂ) = 1 + e.1 := rfl
  have htrInv : ((Matrix.SpecialLinearGroup.transvection hij a)⁻¹ :
      Matrix.SpecialLinearGroup n ℂ) =
      Matrix.SpecialLinearGroup.transvection hij (-a) :=
    Matrix.SpecialLinearGroup.transvection_inv hij a
  have htr' : (((Matrix.SpecialLinearGroup.transvection hij a)⁻¹ :
      Matrix.SpecialLinearGroup n ℂ) : Matrix n n ℂ) = 1 - e.1 := by
    rw [htrInv]
    change 1 + Matrix.single i j (-a) = 1 - Matrix.single i j a
    rw [sub_eq_add_neg, ← Matrix.single_neg]
  have h3 : ⁅e, ⁅e, ⁅e, A⁆⁆⁆ = 0 := by
    have had : ((LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl n ℂ) e ^ 3) A) = 0 := by
      rw [had3, LinearMap.zero_apply]
    simpa [pow_succ, pow_zero, mul_apply_eq_comp, one_apply_eq_self, ad_apply] using had
  have hsum := TauCeti.expAd_apply_of_lie_lie_lie_eq_zero
    (K := ℂ) heNilp.exists_pow_apply_eq_zero h3
  have h2y : (TauCeti.expAd e heNilp.exists_pow_apply_eq_zero A - (A + ⁅e, A⁆)) +
      (TauCeti.expAd e heNilp.exists_pow_apply_eq_zero A - (A + ⁅e, A⁆)) =
      ⁅e, ⁅e, A⁆⁆ := by
    rw [sub_eq_iff_eq_add'.mpr hsum, ← instQ.toModule.add_smul]
    norm_num
    exact instQ.toModule.one_smul _
  have h2z_val : (2 : ℂ) •
      (((TauCeti.expAd e heNilp.exists_pow_apply_eq_zero A :
          LieAlgebra.SpecialLinear.sl n ℂ) : Matrix n n ℂ) -
        (A.1 + (e.1 * A.1 - A.1 * e.1))) =
      e.1 * (e.1 * A.1 - A.1 * e.1) - (e.1 * A.1 - A.1 * e.1) * e.1 := by
    have hsum_val := congrArg (fun M : LieAlgebra.SpecialLinear.sl n ℂ ↦ (M : Matrix n n ℂ)) h2y
    push_cast at hsum_val
    simpa only [← two_smul ℂ, Ring.lie_def] using hsum_val
  have hcoe : ((TauCeti.expAd e heNilp.exists_pow_apply_eq_zero A :
      LieAlgebra.SpecialLinear.sl n ℂ) : Matrix n n ℂ) =
      (A.1 + (e.1 * A.1 - A.1 * e.1)) +
        (2 : ℂ)⁻¹ • (e.1 * (e.1 * A.1 - A.1 * e.1) - (e.1 * A.1 - A.1 * e.1) * e.1) := by
    have hinv := congrArg (fun M : Matrix n n ℂ ↦ (2 : ℂ)⁻¹ • M) h2z_val
    rw [← mul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hinv
    exact sub_eq_iff_eq_add'.mp hinv
  rw [slConj_apply, htr, htr', hcoe]
  have hM1 : e.1 * (e.1 * A.1) = 0 := by rw [← Matrix.mul_assoc, he2, Matrix.zero_mul]
  have hM2 : A.1 * (e.1 * e.1) = 0 := by rw [he2, Matrix.mul_zero]
  ext r s
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, hM1, hM2, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

private theorem mul_transvection_apply {n : Type*} [DecidableEq n] [Fintype n]
    (M : Matrix n n ℂ) (u v : n) (a : ℂ) (r s : n) :
    (M * (1 + Matrix.single u v a)) r s =
      M r s + if s = v then M r u * a else 0 := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hsv : s = v
  · subst hsv
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp
    · intro k _ hku
      simp [hku.symm]
    · intro hu; exact False.elim (hu (Finset.mem_univ _))
  · simp only [hsv, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hsv]

private theorem diag2n_decompose {n : Type*} [DecidableEq n] [Fintype n]
    {i j : n} (hij : i ≠ j) (c : ℂ) (hc : c ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij c hc =
      Matrix.SpecialLinearGroup.transvection hij c *
        Matrix.SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
        Matrix.SpecialLinearGroup.transvection hij c *
        Matrix.SpecialLinearGroup.transvection hij (-1) *
        Matrix.SpecialLinearGroup.transvection hij.symm 1 *
        Matrix.SpecialLinearGroup.transvection hij (-1) := by
  ext r s
  simp only [Matrix.SpecialLinearGroup.diag2n_coe, Matrix.diagonal_apply,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
    mul_transvection_apply]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hsi : s = i <;> by_cases hsj : s = j <;>
    first
    | exact absurd (hri.symm.trans hrj) hij
    | exact absurd (hsi.symm.trans hsj) hij
    | · subst hri hsi; simp [hij, hij.symm]; field_simp; ring
    | · subst hri hsj; simp [hij, hij.symm, mul_inv_cancel₀ hc]
    | · subst hri; simp [hsi, hsj, Ne.symm hsi, Ne.symm hsj]
    | · subst hrj hsi; simp [hij, hij.symm, inv_mul_cancel₀ hc]
    | · subst hrj hsj; simp [hij, hij.symm]; field_simp; ring
    | · subst hrj; simp [hsi, hsj, Ne.symm hsj]
    | · subst hsi; simp [hri, hrj, Ne.symm hri]
    | · subst hsj; simp [hri, hrj, Ne.symm hri]
    | · simp [hri, hrj, hsi, hsj, Ne.symm hri]

/-- Every conjugation `slConj x` (`x : Matrix.SpecialLinearGroup n ℂ`) lies in the inner
automorphism group `TauCeti.intLieAlgebra ℂ (LieAlgebra.SpecialLinear.sl n ℂ)`. -/
theorem slConj_mem_intLieAlgebra {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.SpecialLinearGroup n ℂ) :
    let _ : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl n ℂ) := TauCeti.ratLieAlgebra ℂ _
    LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj x).toLinearEquiv ∈
      TauCeti.intLieAlgebra ℂ (LieAlgebra.SpecialLinear.sl n ℂ) := by
  let _ : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl n ℂ) := TauCeti.ratLieAlgebra ℂ _
  have h1 : ∀ {u v : n} (huv : u ≠ v) (a : ℂ),
      LinearMap.GeneralLinearGroup.ofLinearEquiv
          (slConj (Matrix.SpecialLinearGroup.transvection huv a)).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.SpecialLinear.sl n ℂ) := fun huv a ↦ by
    obtain ⟨he, hEq⟩ := slConj_transvection_eq_expAd huv a
    rw [hEq]; exact TauCeti.ofLinearEquiv_expAd_mem_intLieAlgebra _ he
  have hmul : ∀ {A B : Matrix.SpecialLinearGroup n ℂ},
      LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj A).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.SpecialLinear.sl n ℂ) →
      LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj B).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.SpecialLinear.sl n ℂ) →
      LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj (A * B)).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.SpecialLinear.sl n ℂ) := fun {A B} hA hB ↦ by
    have hcomp : LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj (A * B)).toLinearEquiv =
        LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj A).toLinearEquiv *
          LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj B).toLinearEquiv := by
      ext v; simp [slConj_mul]
    rw [hcomp]; exact mul_mem hA hB
  by_cases hn : Nontrivial n
  · refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
      (fun y ↦ LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj y).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.SpecialLinear.sl n ℂ))
      x (fun {i j} hij c hc ↦ ?_) (fun {i j} hij a ↦ h1 hij a) (fun _ _ hA hB ↦ hmul hA hB)
    rw [diag2n_decompose hij c hc]
    exact hmul (hmul (hmul (hmul (hmul (h1 hij c) (h1 hij.symm (-c⁻¹))) (h1 hij c))
      (h1 hij (-1))) (h1 hij.symm 1)) (h1 hij (-1))
  · have : Subsingleton n := not_nontrivial_iff_subsingleton.mp hn
    have hsub : Subsingleton (LieAlgebra.SpecialLinear.sl n ℂ) := by
      refine ⟨fun A B ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
      rw [Subsingleton.elim j i]
      have hdiag (M : LieAlgebra.SpecialLinear.sl n ℂ) : M.1 i i = 0 := by
        simpa [Matrix.trace] using
          (Finset.sum_eq_single i (fun k _ hki ↦ absurd (Subsingleton.elim k i) hki)
            (fun hni ↦ False.elim (hni (Finset.mem_univ i)))).symm.trans
            (LinearMap.mem_ker.mp M.2)
      exact (hdiag A).trans (hdiag B).symm
    have hid : LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj x).toLinearEquiv = 1 :=
      Units.ext (LinearMap.ext fun A ↦ @Subsingleton.elim _ hsub _ _)
    rw [hid]; exact one_mem _

/-- Characteristic polynomial invariance under `Matrix.SpecialLinearGroup n ℂ` conjugation on
every finite-dimensional representation of `LieAlgebra.SpecialLinear.sl n ℂ` when its Killing
form is nondegenerate. -/
theorem cor2_5_sl_conj {n V ι : Type*} [DecidableEq n] [Fintype n]
    [LieAlgebra.IsKilling ℂ (LieAlgebra.SpecialLinear.sl n ℂ)]
    [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl n ℂ) V]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl n ℂ) V]
    [FiniteDimensional ℂ V] [Fintype ι]
    (x : Matrix.SpecialLinearGroup n ℂ)
    (B : Module.Basis ι ℂ (LieAlgebra.SpecialLinear.sl n ℂ)) :
    charPoly (LieAlgebra.SpecialLinear.sl n ℂ) V
        (B.map (slConj x).toLinearEquiv) =
      charPoly (LieAlgebra.SpecialLinear.sl n ℂ) V B := by
  let _ : LieAlgebra ℚ (LieAlgebra.SpecialLinear.sl n ℂ) := TauCeti.ratLieAlgebra ℂ _
  let τ : TauCeti.intLieAlgebra ℂ (LieAlgebra.SpecialLinear.sl n ℂ) :=
    ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (slConj x).toLinearEquiv,
      slConj_mem_intLieAlgebra x⟩
  have hτ : TauCeti.intLieAlgebraLieEquiv τ = slConj x := LieEquiv.ext fun A ↦ by
    rw [TauCeti.intLieAlgebraLieEquiv_apply]; rfl
  rw [← hτ]; exact cor2_5_intLieAlgebra_conj B τ

/-- Characteristic polynomial invariance under `Matrix.SpecialLinearGroup n ℂ` conjugation on
every finite-dimensional representation of `LieAlgebra.SpecialLinear.sl n ℂ` for
`2 ≤ Fintype.card n` (where `sl n ℂ` is simple and hence has nondegenerate Killing form). -/
theorem cor2_5_sl_conj_of_two_le_card {n V ι : Type*} [DecidableEq n] [Fintype n]
    (hn : 2 ≤ Fintype.card n) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl n ℂ) V]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl n ℂ) V]
    [FiniteDimensional ℂ V] [Fintype ι]
    (x : Matrix.SpecialLinearGroup n ℂ)
    (B : Module.Basis ι ℂ (LieAlgebra.SpecialLinear.sl n ℂ)) :
    charPoly (LieAlgebra.SpecialLinear.sl n ℂ) V
        (B.map (slConj x).toLinearEquiv) =
      charPoly (LieAlgebra.SpecialLinear.sl n ℂ) V B := by
  have _ : LieAlgebra.IsSimple ℂ (LieAlgebra.SpecialLinear.sl n ℂ) :=
    LieAlgebra.SpecialLinear.isSimple_sl hn
  exact cor2_5_sl_conj x B

end SpecialLinearConj

private theorem cor2_5_of_mem_intLieAlgebra {g V ι : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsKilling ℂ g] [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] [Fintype ι] (B : Module.Basis ι ℂ g)
    (e : g ≃ₗ⁅ℂ⁆ g)
    (he : let _ : LieAlgebra ℚ g := TauCeti.ratLieAlgebra ℂ g
      LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv ∈ TauCeti.intLieAlgebra ℂ g) :
    charPoly g V (B.map e.toLinearEquiv) = charPoly g V B := by
  let _ : LieAlgebra ℚ g := TauCeti.ratLieAlgebra ℂ g
  let τ : TauCeti.intLieAlgebra ℂ g :=
    ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv, he⟩
  have hτ : TauCeti.intLieAlgebraLieEquiv τ = e :=
    LieEquiv.ext fun A ↦ by rw [TauCeti.intLieAlgebraLieEquiv_apply]; rfl
  rw [← hτ]; exact cor2_5_intLieAlgebra_conj B τ

/-- Characteristic polynomial invariance under `Matrix.symplecticGroup l ℂ` conjugation on every
finite-dimensional representation of `LieAlgebra.Symplectic.sp l ℂ`. -/
theorem cor2_5_sp_conj {l V ι : Type*} [DecidableEq l] [Fintype l]
    [AddCommGroup V] [Module ℂ V] [LieRingModule (LieAlgebra.Symplectic.sp l ℂ) V]
    [LieModule ℂ (LieAlgebra.Symplectic.sp l ℂ) V] [FiniteDimensional ℂ V] [Fintype ι]
    (x : Matrix.symplecticGroup l ℂ) (B : Module.Basis ι ℂ (LieAlgebra.Symplectic.sp l ℂ)) :
    charPoly (LieAlgebra.Symplectic.sp l ℂ) V (B.map (spConj x).toLinearEquiv) =
      charPoly (LieAlgebra.Symplectic.sp l ℂ) V B := by
  have _ : LieAlgebra.IsKilling ℂ (LieAlgebra.Symplectic.sp l ℂ) := isKilling_sp l
  exact cor2_5_of_mem_intLieAlgebra B (spConj x) (spConj_mem_intLieAlgebra x)

/-- Characteristic polynomial invariance under `Matrix.specialOrthogonalGroup n ℂ` conjugation on
every finite-dimensional representation of `LieAlgebra.Orthogonal.so n ℂ` when its Killing form
is nondegenerate. -/
theorem cor2_5_so_conj {n V ι : Type*} [DecidableEq n] [Fintype n]
    [LieAlgebra.IsKilling ℂ (LieAlgebra.Orthogonal.so n ℂ)]
    [AddCommGroup V] [Module ℂ V] [LieRingModule (LieAlgebra.Orthogonal.so n ℂ) V]
    [LieModule ℂ (LieAlgebra.Orthogonal.so n ℂ) V] [FiniteDimensional ℂ V] [Fintype ι]
    (x : Matrix.specialOrthogonalGroup n ℂ)
    (B : Module.Basis ι ℂ (LieAlgebra.Orthogonal.so n ℂ)) :
    charPoly (LieAlgebra.Orthogonal.so n ℂ) V (B.map (soConj x).toLinearEquiv) =
      charPoly (LieAlgebra.Orthogonal.so n ℂ) V B :=
  cor2_5_of_mem_intLieAlgebra B (soConj x) (soConj_mem_intLieAlgebra x)

/-- Characteristic polynomial invariance under `Matrix.specialOrthogonalGroup n ℂ` conjugation on
every finite-dimensional representation of `LieAlgebra.Orthogonal.so n ℂ` for
`3 ≤ Fintype.card n` (where the Killing form is nondegenerate). -/
theorem cor2_5_so_conj_of_three_le_card {n V ι : Type*} [DecidableEq n] [Fintype n]
    (hn : 3 ≤ Fintype.card n) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LieAlgebra.Orthogonal.so n ℂ) V]
    [LieModule ℂ (LieAlgebra.Orthogonal.so n ℂ) V] [FiniteDimensional ℂ V] [Fintype ι]
    (x : Matrix.specialOrthogonalGroup n ℂ)
    (B : Module.Basis ι ℂ (LieAlgebra.Orthogonal.so n ℂ)) :
    charPoly (LieAlgebra.Orthogonal.so n ℂ) V (B.map (soConj x).toLinearEquiv) =
      charPoly (LieAlgebra.Orthogonal.so n ℂ) V B := by
  have _ : LieAlgebra.IsKilling ℂ (LieAlgebra.Orthogonal.so n ℂ) := isKilling_so hn
  exact cor2_5_so_conj x B

/-- Characteristic polynomial invariance under `SO(J_D, ℂ)` conjugation (`xᵀ * JD l ℂ * x = JD l ℂ`
and `x.det = 1`) on every finite-dimensional representation of `LieAlgebra.Orthogonal.typeD l ℂ`
when its Killing form is nondegenerate. -/
theorem cor2_5_typeD_conj {l V ι : Type*} [DecidableEq l] [Fintype l]
    [LieAlgebra.IsKilling ℂ (LieAlgebra.Orthogonal.typeD l ℂ)]
    [AddCommGroup V] [Module ℂ V] [LieRingModule (LieAlgebra.Orthogonal.typeD l ℂ) V]
    [LieModule ℂ (LieAlgebra.Orthogonal.typeD l ℂ) V] [FiniteDimensional ℂ V] [Fintype ι]
    (x : Matrix (l ⊕ l) (l ⊕ l) ℂ)
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ)
    (hxdet : x.det = 1) (B : Module.Basis ι ℂ (LieAlgebra.Orthogonal.typeD l ℂ)) :
    charPoly (LieAlgebra.Orthogonal.typeD l ℂ) V
        (B.map (typeDConj x hxO).toLinearEquiv) =
      charPoly (LieAlgebra.Orthogonal.typeD l ℂ) V B :=
  cor2_5_of_mem_intLieAlgebra B (typeDConj x hxO) (typeDConj_mem_intLieAlgebra x hxO hxdet)

/-- Characteristic polynomial invariance under `SO(J_D, ℂ)` conjugation (`xᵀ * JD l ℂ * x = JD l ℂ`
and `x.det = 1`) on every finite-dimensional representation of `LieAlgebra.Orthogonal.typeD l ℂ`
for `2 ≤ Fintype.card l` (where the Killing form is nondegenerate). -/
theorem cor2_5_typeD_conj_of_two_le_card {l V ι : Type*} [DecidableEq l] [Fintype l]
    (hl : 2 ≤ Fintype.card l) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LieAlgebra.Orthogonal.typeD l ℂ) V]
    [LieModule ℂ (LieAlgebra.Orthogonal.typeD l ℂ) V] [FiniteDimensional ℂ V] [Fintype ι]
    (x : Matrix (l ⊕ l) (l ⊕ l) ℂ)
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ)
    (hxdet : x.det = 1) (B : Module.Basis ι ℂ (LieAlgebra.Orthogonal.typeD l ℂ)) :
    charPoly (LieAlgebra.Orthogonal.typeD l ℂ) V
        (B.map (typeDConj x hxO).toLinearEquiv) =
      charPoly (LieAlgebra.Orthogonal.typeD l ℂ) V B := by
  have _ : LieAlgebra.IsKilling ℂ (LieAlgebra.Orthogonal.typeD l ℂ) := isKilling_typeD l hl
  exact cor2_5_typeD_conj x hxO hxdet B

end InnerAndClassical

/-! ### 5. Weyl group invariance via `TauCeti.weylAut` and `LieModule.InnerAutGroup` -/

section WeylGroup

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ g] in
/-- The coupled inner automorphism in `LieModule.InnerAutGroup ℂ g V` realizing Chevalley's Weyl
automorphism of an `sl₂`-triple `(h, e, f)` with nilpotent `ad e` and `ad f`. -/
noncomputable def sl2TripleWeylInnerAut {h e f : g} (_t : IsSl2Triple h e f)
    (he : _root_.IsNilpotent (LieAlgebra.ad ℂ g e))
    (hf : _root_.IsNilpotent (LieAlgebra.ad ℂ g f)) :
    LieModule.InnerAutGroup ℂ g V :=
  LieModule.InnerAutGroup.expOfAdNilpotent e he *
    LieModule.InnerAutGroup.expOfAdNilpotent (-f) (by simpa using hf.neg) *
    LieModule.InnerAutGroup.expOfAdNilpotent e he

omit [FiniteDimensional ℂ g] in
/-- The adjoint component of `sl2TripleWeylInnerAut` equals `TauCeti.weylAut`. -/
theorem adAct_sl2TripleWeylInnerAut [LieAlgebra ℚ g] {h e f : g} (t : IsSl2Triple h e f)
    (he : _root_.IsNilpotent (LieAlgebra.ad ℂ g e))
    (hf : _root_.IsNilpotent (LieAlgebra.ad ℂ g f)) :
    (sl2TripleWeylInnerAut (V := V) t he hf).adAct =
      TauCeti.weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero := by
  ext y
  simp only [sl2TripleWeylInnerAut, LieModule.InnerAutGroup.adAct_mul,
    LieModule.InnerAutGroup.adAct_expOfAdNilpotent, LieModule.expAdGL_smul,
    TauCeti.weylAut_apply]
  rw [expAd_eq_rat (TauCeti.ratLieAlgebra ℂ g) inferInstance]
  congr 1
  rw [expAd_eq_rat (TauCeti.ratLieAlgebra ℂ g) inferInstance]

omit [FiniteDimensional ℂ g] in
/-- Characteristic polynomial invariance under `TauCeti.weylAut` for any `sl₂`-triple with
nilpotent raising and lowering elements. -/
theorem cor2_5_weylAut_of_isSl2Triple [LieAlgebra ℚ g] {h e f : g} (t : IsSl2Triple h e f)
    (he : _root_.IsNilpotent (LieAlgebra.ad ℂ g e))
    (hf : _root_.IsNilpotent (LieAlgebra.ad ℂ g f))
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    charPoly g V (B.map (TauCeti.weylAut t he.exists_pow_apply_eq_zero
        hf.exists_pow_apply_eq_zero).toLinearEquiv) =
      charPoly g V B := by
  rw [← adAct_sl2TripleWeylInnerAut (V := V) t he hf]
  exact thm2_4_innerAut_eq B (sl2TripleWeylInnerAut (V := V) t he hf)

/-- The coupled inner automorphism in `LieModule.InnerAutGroup ℂ g V` realizing the Weyl
reflection `TauCeti.weylAut` attached to a nonzero root `α` in a normalized system `x`. -/
noncomputable def weylReflectionInnerAut {x : LieModule.Weight ℂ H g → g}
    (hx : TauCeti.IsSl2System x) {α : LieModule.Weight ℂ H g} (hα : α.IsNonZero) :
    LieModule.InnerAutGroup ℂ g V :=
  sl2TripleWeylInnerAut (V := V) (hx.isSl2Triple α hα)
    (hx.isNilpotent_ad_rootVector α) (hx.isNilpotent_ad_rootVector (-α))

/-- Definitional characterization of `weylReflectionInnerAut`. -/
theorem weylReflectionInnerAut_def {x : LieModule.Weight ℂ H g → g}
    (hx : TauCeti.IsSl2System x) {α : LieModule.Weight ℂ H g} (hα : α.IsNonZero) :
    weylReflectionInnerAut (V := V) hx hα =
      sl2TripleWeylInnerAut (V := V) (hx.isSl2Triple α hα)
        (hx.isNilpotent_ad_rootVector α) (hx.isNilpotent_ad_rootVector (-α)) := (rfl)

/-- The adjoint component of `weylReflectionInnerAut` equals the root's `TauCeti.weylAut`. -/
theorem adAct_weylReflectionInnerAut [LieAlgebra ℚ g] {x : LieModule.Weight ℂ H g → g}
    (hx : TauCeti.IsSl2System x) {α : LieModule.Weight ℂ H g} (hα : α.IsNonZero) :
    (weylReflectionInnerAut (V := V) hx hα).adAct =
      TauCeti.weylAut (hx.isSl2Triple α hα)
        (hx.isNilpotent_ad_rootVector α).exists_pow_apply_eq_zero
        (hx.isNilpotent_ad_rootVector (-α)).exists_pow_apply_eq_zero :=
  adAct_sl2TripleWeylInnerAut (V := V) (hx.isSl2Triple α hα)
    (hx.isNilpotent_ad_rootVector α) (hx.isNilpotent_ad_rootVector (-α))

/-- Weyl reflection invariance: for any normalized root-vector system `hx : TauCeti.IsSl2System x`
and nonzero root `α`, the Weyl automorphism `TauCeti.weylAut` normalizes `H`, acts on weights by
the reflection `s_α`, and preserves `charPoly g V`. -/
theorem cor2_5_weylAut [LieAlgebra ℚ g] {x : LieModule.Weight ℂ H g → g}
    (hx : TauCeti.IsSl2System x) {α : LieModule.Weight ℂ H g} (hα : α.IsNonZero)
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    (H.map ((TauCeti.weylAut (hx.isSl2Triple α hα)
        (hx.isNilpotent_ad_rootVector α).exists_pow_apply_eq_zero
        (hx.isNilpotent_ad_rootVector (-α)).exists_pow_apply_eq_zero : g ≃ₗ⁅ℂ⁆ g) :
          g →ₗ⁅ℂ⁆ g) = H) ∧
      (∀ (β : LieModule.Weight ℂ H g) (y : H),
        TauCeti.weightPerm _ (hx.map_weylAut_eq_self hα) β y =
          β y - α y * β (LieAlgebra.IsKilling.coroot α)) ∧
      charPoly g V (B.map (TauCeti.weylAut (hx.isSl2Triple α hα)
        (hx.isNilpotent_ad_rootVector α).exists_pow_apply_eq_zero
        (hx.isNilpotent_ad_rootVector (-α)).exists_pow_apply_eq_zero).toLinearEquiv) =
        charPoly g V B :=
  ⟨hx.map_weylAut_eq_self hα, hx.weightPerm_weylAut_apply hα,
    cor2_5_weylAut_of_isSl2Triple (V := V) (hx.isSl2Triple α hα)
      (hx.isNilpotent_ad_rootVector α) (hx.isNilpotent_ad_rootVector (-α)) B⟩

/-- Chevalley-system Weyl reflection invariance: for a Chevalley system `hx : IsChevalleySystem ω x`
and roots `i, j : H.root`, `TauCeti.weylAut` sends `x j` to `± x (reflectionPerm i j)` and
preserves `charPoly g V`. -/
theorem cor2_5_weylAut_chevalley [LieAlgebra ℚ g] {ω : g ≃ₗ⁅ℂ⁆ g}
    {x : LieModule.Weight ℂ H g → g} (hx : TauCeti.IsChevalleySystem ω x) (i : H.root)
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    (∀ j : H.root,
      TauCeti.weylAut
          (hx.toIsSl2System.isSl2Triple i (LieSubalgebra.isNonZero_coe_root i))
          (hx.toIsSl2System.isNilpotent_ad_rootVector i).exists_pow_apply_eq_zero
          (hx.toIsSl2System.isNilpotent_ad_rootVector (-i)).exists_pow_apply_eq_zero (x j) =
        x ((LieAlgebra.IsKilling.rootSystem H).reflectionPerm i j) ∨
      TauCeti.weylAut
          (hx.toIsSl2System.isSl2Triple i (LieSubalgebra.isNonZero_coe_root i))
          (hx.toIsSl2System.isNilpotent_ad_rootVector i).exists_pow_apply_eq_zero
          (hx.toIsSl2System.isNilpotent_ad_rootVector (-i)).exists_pow_apply_eq_zero (x j) =
        -x ((LieAlgebra.IsKilling.rootSystem H).reflectionPerm i j)) ∧
      charPoly g V (B.map (TauCeti.weylAut
        (hx.toIsSl2System.isSl2Triple i (LieSubalgebra.isNonZero_coe_root i))
        (hx.toIsSl2System.isNilpotent_ad_rootVector i).exists_pow_apply_eq_zero
        (hx.toIsSl2System.isNilpotent_ad_rootVector (-i)).exists_pow_apply_eq_zero).toLinearEquiv) =
        charPoly g V B :=
  ⟨hx.weylAut_apply_eq_or_eq_neg i,
    (cor2_5_weylAut (V := V) hx.toIsSl2System (LieSubalgebra.isNonZero_coe_root i) B).2.2⟩

/-- The subgroup of `LieModule.InnerAutGroup ℂ g V` generated by the Weyl reflection
automorphisms attached to a normalized root-vector system `x`. -/
noncomputable def weylInnerSubgroup {x : LieModule.Weight ℂ H g → g}
    (hx : TauCeti.IsSl2System x) : Subgroup (LieModule.InnerAutGroup ℂ g V) :=
  Subgroup.closure
    {u | ∃ i : H.root,
      u = weylReflectionInnerAut (V := V) hx (LieSubalgebra.isNonZero_coe_root i)}

/-- Definitional characterization of `weylInnerSubgroup`. -/
theorem weylInnerSubgroup_def {x : LieModule.Weight ℂ H g → g}
    (hx : TauCeti.IsSl2System x) :
    weylInnerSubgroup (V := V) hx = Subgroup.closure {u | ∃ i : H.root,
      u = weylReflectionInnerAut (V := V) hx (LieSubalgebra.isNonZero_coe_root i)} := (rfl)

/-- Every inner automorphism in `weylInnerSubgroup` preserves `charPoly g V`. -/
theorem cor2_5_weylInnerSubgroup {x : LieModule.Weight ℂ H g → g}
    (hx : TauCeti.IsSl2System x) (u : weylInnerSubgroup (V := V) hx)
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g) :
    charPoly g V (B.map u.1.adAct.toLinearEquiv) = charPoly g V B :=
  thm2_4_innerAut_eq B u.1

private theorem adAct_mem_cartan_normalizer_of_mem_weylInnerSubgroup
    [LieAlgebra ℚ g] {x : LieModule.Weight ℂ H g → g} (hx : TauCeti.IsSl2System x)
    {u : LieModule.InnerAutGroup ℂ g V} (hu : u ∈ weylInnerSubgroup (V := V) hx) :
    H.map (u.adAct : g →ₗ⁅ℂ⁆ g) = H := by
  induction hu using Subgroup.closure_induction with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    rw [adAct_weylReflectionInnerAut]
    exact hx.map_weylAut_eq_self (LieSubalgebra.isNonZero_coe_root i)
  | one =>
    rw [LieModule.InnerAutGroup.adAct_one]
    ext y
    simp
  | mul u₁ u₂ _ _ h₁ h₂ =>
    have hcomp : (u₁ * u₂).adAct.toLieHom = u₁.adAct.toLieHom.comp u₂.adAct.toLieHom := by
      ext y
      exact LieModule.InnerAutGroup.adAct_mul u₁ u₂ y
    change H.map (u₁ * u₂).adAct.toLieHom = H
    rw [hcomp]
    ext y
    simp only [LieSubalgebra.mem_map, LieHom.comp_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzw : u₂.adAct z ∈ H := by
        rw [← h₂, LieSubalgebra.mem_map]
        exact ⟨z, hz, rfl⟩
      rw [← h₁, LieSubalgebra.mem_map]
      exact ⟨u₂.adAct z, hzw, rfl⟩
    · intro hy
      have hy1 : y ∈ H.map u₁.adAct.toLieHom := h₁.symm ▸ hy
      rw [LieSubalgebra.mem_map] at hy1
      obtain ⟨w, hw, rfl⟩ := hy1
      have hw2 : w ∈ H.map u₂.adAct.toLieHom := h₂.symm ▸ hw
      rw [LieSubalgebra.mem_map] at hw2
      obtain ⟨z, hz, rfl⟩ := hw2
      exact ⟨z, hz, rfl⟩
  | inv u _ hu =>
    rw [LieModule.InnerAutGroup.adAct_inv]
    exact (LieSubalgebra.map_symm_eq_iff u.adAct).2 hu

omit [FiniteDimensional ℂ g] [IsKilling ℂ g] in
private theorem weightPerm_congr_equiv {σ₁ σ₂ : g ≃ₗ⁅ℂ⁆ g} (hσ : σ₁ = σ₂)
    (h₁ : H.map (σ₁ : g →ₗ⁅ℂ⁆ g) = H) (h₂ : H.map (σ₂ : g →ₗ⁅ℂ⁆ g) = H)
    (γ : LieModule.Weight ℂ H g) (y : H) :
    TauCeti.weightPerm σ₁ h₁ γ y = TauCeti.weightPerm σ₂ h₂ γ y := by
  subst hσ
  rfl

omit [FiniteDimensional ℂ g] [IsKilling ℂ g] in
private theorem weightPerm_mul_adAct {σ₁ σ₂ : g ≃ₗ⁅ℂ⁆ g}
    (h₁ : H.map (σ₁ : g →ₗ⁅ℂ⁆ g) = H) (h₂ : H.map (σ₂ : g →ₗ⁅ℂ⁆ g) = H)
    (h₁₂ : H.map ((σ₂.trans σ₁ : g ≃ₗ⁅ℂ⁆ g) : g →ₗ⁅ℂ⁆ g) = H)
    (γ : LieModule.Weight ℂ H g) (y : H) :
    TauCeti.weightPerm (σ₂.trans σ₁) h₁₂ γ y =
      TauCeti.weightPerm σ₁ h₁ (TauCeti.weightPerm σ₂ h₂ γ) y := by
  have hsymm : ((σ₂.trans σ₁).ofSubalgebras H H h₁₂).symm y =
      (σ₂.ofSubalgebras H H h₂).symm ((σ₁.ofSubalgebras H H h₁).symm y) := by
    apply ((σ₂.trans σ₁).ofSubalgebras H H h₁₂).injective
    apply Subtype.ext
    change (((σ₂.trans σ₁).ofSubalgebras H H h₁₂)
        (((σ₂.trans σ₁).ofSubalgebras H H h₁₂).symm y) : g) =
      (((σ₂.trans σ₁).ofSubalgebras H H h₁₂)
        ((σ₂.ofSubalgebras H H h₂).symm ((σ₁.ofSubalgebras H H h₁).symm y)) : g)
    rw [LieEquiv.apply_symm_apply]
    change (y : g) = (σ₂.trans σ₁)
      ((σ₂.ofSubalgebras H H h₂).symm ((σ₁.ofSubalgebras H H h₁).symm y) : g)
    rw [LieEquiv.trans_apply, LieEquiv.ofSubalgebras_symm_apply, LieEquiv.apply_symm_apply,
      LieEquiv.ofSubalgebras_symm_apply, LieEquiv.apply_symm_apply]
  rw [TauCeti.weightPerm_apply_apply, TauCeti.weightPerm_apply_apply,
    TauCeti.weightPerm_apply_apply, hsymm]

/-- Every element `a` of the Weyl group `(LieAlgebra.IsKilling.rootSystem H).weylGroup` lifts to
an inner automorphism `u ∈ weylInnerSubgroup (V := V) hx` that normalizes `H`, acts on all
weights (and roots) via `a`, and preserves `charPoly g V`. -/
theorem cor2_5_weylGroup_exists_innerAut
    {x : LieModule.Weight ℂ H g → g} (hx : TauCeti.IsSl2System x)
    (a : (LieAlgebra.IsKilling.rootSystem H).weylGroup) :
    ∃ u ∈ weylInnerSubgroup (V := V) hx,
      ∃ hu : H.map (u.adAct : g →ₗ⁅ℂ⁆ g) = H,
        (∀ (γ : LieModule.Weight ℂ H g) (y : H),
          TauCeti.weightPerm u.adAct hu γ y =
            (a.1 • (γ : Module.Dual ℂ H)) y) ∧
        (∀ i : H.root,
          TauCeti.weightPerm u.adAct hu (i : LieModule.Weight ℂ H g) =
            ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm a i :
              LieModule.Weight ℂ H g)) ∧
        ∀ {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g),
          charPoly g V (B.map u.adAct.toLinearEquiv) = charPoly g V B := by
  let _ : LieAlgebra ℚ g := TauCeti.ratLieAlgebra ℂ g
  have hlift : ∀ {w : (LieAlgebra.IsKilling.rootSystem H).Aut}
      (hw : w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup),
      ∃ u ∈ weylInnerSubgroup (V := V) hx,
        ∃ hu : H.map (u.adAct : g →ₗ⁅ℂ⁆ g) = H,
          ∀ (γ : LieModule.Weight ℂ H g) (y : H),
            TauCeti.weightPerm u.adAct hu γ y = (w • (γ : Module.Dual ℂ H)) y := by
    intro w hw
    induction hw using RootPairing.weylGroup.induction with
    | mem i =>
      let u₀ := weylReflectionInnerAut (V := V) hx (LieSubalgebra.isNonZero_coe_root i)
      have hu₀ : u₀ ∈ weylInnerSubgroup (V := V) hx := Subgroup.subset_closure ⟨i, rfl⟩
      have hnorm₀ := adAct_mem_cartan_normalizer_of_mem_weylInnerSubgroup hx hu₀
      refine ⟨u₀, hu₀, hnorm₀, fun γ y ↦ ?_⟩
      have hact : u₀.adAct = TauCeti.weylAut (hx.isSl2Triple i (LieSubalgebra.isNonZero_coe_root i))
          (hx.isNilpotent_ad_rootVector i).exists_pow_apply_eq_zero
          (hx.isNilpotent_ad_rootVector (-i)).exists_pow_apply_eq_zero :=
        adAct_weylReflectionInnerAut (V := V) hx (LieSubalgebra.isNonZero_coe_root i)
      rw [weightPerm_congr_equiv hact hnorm₀
          (hx.map_weylAut_eq_self (LieSubalgebra.isNonZero_coe_root i)) γ y,
        hx.weightPerm_weylAut_apply (LieSubalgebra.isNonZero_coe_root i) γ y,
        RootPairing.Equiv.reflection_smul]
      have hrefl := congrFun
        (TauCeti.coe_rootSystem_reflection_apply i (γ : Module.Dual ℂ H)) y
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        LieModule.Weight.toLinear_apply] at hrefl
      rw [mul_comm, ← hrefl]
    | one =>
      have h1 : H.map ((1 : LieModule.InnerAutGroup ℂ g V).adAct : g →ₗ⁅ℂ⁆ g) = H :=
        adAct_mem_cartan_normalizer_of_mem_weylInnerSubgroup hx (one_mem _)
      have hrefl : H.map (LieEquiv.refl : g ≃ₗ⁅ℂ⁆ g).toLieHom = H := by
        ext z
        simp
      refine ⟨1, one_mem _, h1, fun γ y ↦ ?_⟩
      rw [weightPerm_congr_equiv LieModule.InnerAutGroup.adAct_one h1 hrefl γ y,
        TauCeti.weightPerm_apply_apply, one_smul]
      congr 1
    | mul w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
      obtain ⟨u₁, hu₁, hnorm₁, hact₁⟩ := ih₁
      obtain ⟨u₂, hu₂, hnorm₂, hact₂⟩ := ih₂
      have hu₁₂ : u₁ * u₂ ∈ weylInnerSubgroup (V := V) hx := mul_mem hu₁ hu₂
      have hnorm₁₂ : H.map ((u₁ * u₂).adAct : g →ₗ⁅ℂ⁆ g) = H :=
        adAct_mem_cartan_normalizer_of_mem_weylInnerSubgroup hx hu₁₂
      refine ⟨u₁ * u₂, hu₁₂, hnorm₁₂, fun γ y ↦ ?_⟩
      have htrans : (u₁ * u₂).adAct = u₂.adAct.trans u₁.adAct :=
        LieEquiv.ext fun z ↦ LieModule.InnerAutGroup.adAct_mul u₁ u₂ z
      have hcompnorm : H.map ((u₂.adAct.trans u₁.adAct : g ≃ₗ⁅ℂ⁆ g) : g →ₗ⁅ℂ⁆ g) = H := by
        simpa [htrans] using hnorm₁₂
      rw [weightPerm_congr_equiv htrans hnorm₁₂ hcompnorm γ y,
        weightPerm_mul_adAct hnorm₁ hnorm₂ hcompnorm γ y,
        hact₁ (TauCeti.weightPerm u₂.adAct hnorm₂ γ) y]
      have hdual : (TauCeti.weightPerm u₂.adAct hnorm₂ γ : Module.Dual ℂ H) =
          w₂ • (γ : Module.Dual ℂ H) :=
        LinearMap.ext fun z ↦ hact₂ γ z
      rw [hdual, ← mul_smul]
  obtain ⟨u, hu, hnorm, hact⟩ := hlift a.2
  refine ⟨u, hu, hnorm, hact, fun i ↦ ?_, fun {ι} _ B ↦ thm2_4_innerAut_eq B u⟩
  ext y
  rw [hact (i : LieModule.Weight ℂ H g) y]
  have hroot := LinearMap.congr_fun
    (RootPairing.weylGroup_apply_root (P := LieAlgebra.IsKilling.rootSystem H) a i) y
  change (a.1 • (LieAlgebra.IsKilling.rootSystem H).root i) y = _ at hroot
  simpa only [LieAlgebra.IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply]
    using hroot

/-- Existence form of Weyl group invariance without supplying a normalized root-vector system:
for every element `a` of the Weyl group of `H`, there is an inner automorphism
`u : LieModule.InnerAutGroup ℂ g V` normalizing `H`, realizing `a` on roots and weights, and
preserving `charPoly g V`. -/
theorem cor2_5_weylGroup_invariance
    (a : (LieAlgebra.IsKilling.rootSystem H).weylGroup) :
    ∃ u : LieModule.InnerAutGroup ℂ g V,
      ∃ hu : H.map (u.adAct : g →ₗ⁅ℂ⁆ g) = H,
        (∀ (γ : LieModule.Weight ℂ H g) (y : H),
          TauCeti.weightPerm u.adAct hu γ y =
            (a.1 • (γ : Module.Dual ℂ H)) y) ∧
        (∀ i : H.root,
          TauCeti.weightPerm u.adAct hu (i : LieModule.Weight ℂ H g) =
            ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm a i :
              LieModule.Weight ℂ H g)) ∧
        ∀ {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g),
          charPoly g V (B.map u.adAct.toLinearEquiv) = charPoly g V B := by
  let _ : LieAlgebra ℚ g := TauCeti.ratLieAlgebra ℂ g
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System ℂ H (L := g)
  obtain ⟨u, _, hu, hact, hroot, hcp⟩ := cor2_5_weylGroup_exists_innerAut (V := V) hx a
  exact ⟨u, hu, hact, hroot, hcp⟩

/-- Chevalley-system lift of an arbitrary Weyl group element `a`: there exists
`u ∈ weylInnerSubgroup (V := V) hx` permuting the Chevalley root vectors up to sign along
`weylGroupToPerm a` and preserving `charPoly g V`. -/
theorem cor2_5_weylGroup_chevalley_exists_innerAut {ω : g ≃ₗ⁅ℂ⁆ g}
    {x : LieModule.Weight ℂ H g → g} (hx : TauCeti.IsChevalleySystem ω x)
    (a : (LieAlgebra.IsKilling.rootSystem H).weylGroup) :
    ∃ u ∈ weylInnerSubgroup (V := V) hx.toIsSl2System,
      (∀ j : H.root,
        u.adAct (x j) = x ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm a j) ∨
        u.adAct (x j) = -x ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm a j)) ∧
      ∀ {ι : Type*} [Fintype ι] (B : Module.Basis ι ℂ g),
        charPoly g V (B.map u.adAct.toLinearEquiv) = charPoly g V B := by
  let _ : LieAlgebra ℚ g := TauCeti.ratLieAlgebra ℂ g
  have hlift : ∀ {w : (LieAlgebra.IsKilling.rootSystem H).Aut}
      (hw : w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup),
      ∃ u ∈ weylInnerSubgroup (V := V) hx.toIsSl2System,
        ∀ j : H.root,
          u.adAct (x j) =
            x ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm ⟨w, hw⟩ j) ∨
          u.adAct (x j) =
            -x ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm ⟨w, hw⟩ j) := by
    intro w hw
    induction hw using RootPairing.weylGroup.induction with
    | mem i =>
      refine ⟨weylReflectionInnerAut (V := V) hx.toIsSl2System (LieSubalgebra.isNonZero_coe_root i),
        Subgroup.subset_closure ⟨i, rfl⟩, fun j ↦ ?_⟩
      rw [adAct_weylReflectionInnerAut]
      have hperm : (LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm
          ⟨RootPairing.Equiv.reflection (LieAlgebra.IsKilling.rootSystem H) i,
            RootPairing.reflection_mem_weylGroup _ i⟩ j =
          (LieAlgebra.IsKilling.rootSystem H).reflectionPerm i j := rfl
      rw [hperm]
      exact hx.weylAut_apply_eq_or_eq_neg i j
    | one =>
      refine ⟨1, one_mem _, fun j ↦ Or.inl ?_⟩
      simp [LieModule.InnerAutGroup.adAct_one]
    | mul w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
      obtain ⟨u₁, hu₁, hact₁⟩ := ih₁
      obtain ⟨u₂, hu₂, hact₂⟩ := ih₂
      refine ⟨u₁ * u₂, mul_mem hu₁ hu₂, fun j ↦ ?_⟩
      have hperm : (LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm
            ⟨w₁ * w₂, mul_mem hw₁ hw₂⟩ j =
          (LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm ⟨w₁, hw₁⟩
            ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm ⟨w₂, hw₂⟩ j) := by
        change (LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm
            (⟨w₁, hw₁⟩ * ⟨w₂, hw₂⟩) j = _
        rw [MonoidHom.map_mul]
        rfl
      rw [hperm, LieModule.InnerAutGroup.adAct_mul]
      rcases hact₂ j with h2 | h2
      · rw [h2]
        exact hact₁ _
      · rw [h2, map_neg]
        rcases hact₁ ((LieAlgebra.IsKilling.rootSystem H).weylGroupToPerm ⟨w₂, hw₂⟩ j) with
          h1 | h1
        · exact Or.inr (by rw [h1])
        · exact Or.inl (by rw [h1, neg_neg])
  obtain ⟨u, hu, hact⟩ := hlift a.2
  exact ⟨u, hu, fun j ↦ by simpa using hact j, fun {ι} _ B ↦ thm2_4_innerAut_eq B u⟩

end WeylGroup

end Papers.arxiv_2211_00979

end
