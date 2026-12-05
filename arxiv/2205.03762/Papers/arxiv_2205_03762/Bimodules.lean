module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov, "Kupershmidt operators on
Hom-Malcev algebras and their deformation", arXiv:2205.03762 (v1),
https://arxiv.org/abs/2205.03762 (DOI: 10.1142/S0219887823500469). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_03762.HomPreMalcev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bimodules and Kupershmidt Operators of Hom-Pre-Malcev Algebras

Bimodules, semidirect-product Hom-pre-Malcev algebras, induced Hom-Malcev representations and
contragredient duals, the left-multiplication representation characterization of multiplicative
Hom-pre-Malcev algebras, Kupershmidt operators on Hom-pre-Malcev bimodules, and `α²`-twisted
bimodule representations from Section 3.2 of Harrathi, Mabrouk, Ncib, and Silvestrov
(`arXiv:2205.03762v1`), proved under standard Lean axioms.

## Main declarations

* **Admissibility & bimodule structure (`HomAlgebra`, `HomPreMalcev`)**:
  `HomAlgebra.commutator_sagle_sub_eq_hpmDefect_sum`,
  `HomAlgebra.commutator_satisfiesSagleHom_of_hpmDefect_eq_zero`,
  `HomAlgebra.isHomMalcevAdmissible_of_hpmDefect_eq_zero`,
  `HomPreMalcev.IsBimodule.intertwine_left`, `HomPreMalcev.IsBimodule.intertwine_right`,
  `HomPreMalcev.IsBimodule.intertwine_sub`, `HomPreMalcev.IsBimodule.rep2`,
  `HomPreMalcev.IsBimodule.rep3`, `HomPreMalcev.IsBimodule.rep4`, `HomPreMalcev.IsBimodule.rep5`,
  `HomPreMalcev.isBimodule_zero`, `HomPreMalcev.isBimodule_zero_right_iff_isPrintedBimodule`,
  `HomPreMalcev.HomPreMalcevAlgebra.isBimodule_leftRightMul`,
  `HomPreMalcev.HomPreMalcevAlgebra.isBimodule_leftMul_zero`.
* **Semidirect products & `\label{rep2}` / `\label{rep1}` sharpness (`HomPreMalcev`)**:
  `HomPreMalcev.semidirectHomAlgebra`, `HomPreMalcev.semidirectHomAlgebra_isMultiplicative_iff`,
  `HomPreMalcev.isBimodule_iff_semidirectHomAlgebra`, `HomPreMalcev.semidirectHomPreMalcev`,
  `HomPreMalcev.semidirectHomPreMalcev_isMultiplicative`,
  `HomPreMalcev.isBimodule_iff_exists_semidirectHomPreMalcev`, `HomPreMalcev.rightProjHPM`,
  `HomPreMalcev.rightProjHPM_isBimodule_and_not_isPrintedBimodule`,
  `HomPreMalcev.nonMultSemidirectHPM_not_isBimodule`.
* **Induced Hom-Malcev & dual representations (`HomPreMalcev`)**:
  `HomPreMalcev.IsBimodule.isRepresentation_left`,
  `HomPreMalcev.IsPrintedBimodule.isRepresentation_left`,
  `HomPreMalcev.IsBimodule.isRepresentation_sub`,
  `HomPreMalcev.IsBimodule.isRepresentation_left_and_sub`,
  `HomPreMalcev.isBimodule_zero_right_iff_isRepresentation`, `HomPreMalcev.dualRep_sub`,
  `HomPreMalcev.IsBimodule.dualRep_sub_isRepresentation`.
* **Left-multiplication characterization (`HomAlgebra`, `HomPreMalcev`)**:
  `HomPreMalcev.HomPreMalcevAlgebra.isRepresentation_leftMul_toHomBracketAlgebra`,
  `HomPreMalcev.HomPreMalcevAlgebra.isRepresentation_adjoint`,
  `HomAlgebra.hpmDefect_eq_zero_and_isMultiplicative_iff_leftMul_isRepresentation`,
  `HomAlgebra.exists_homPreMalcevAlgebra_iff_leftMul_isRepresentation`,
  `HomPreMalcev.nonMultInvolutiveHPM_not_leftMul_representation`.
* **Kupershmidt operators & `α²`-twisted representations (`HomPreMalcev`)**:
  `HomPreMalcev.IsKupershmidt.toHomBracket`,
  `HomPreMalcev.isKupershmidt_iff_kupershmidtGraph_closed`,
  `HomPreMalcev.kupershmidtGraphSubalgebra`, `HomPreMalcev.bimoduleKupershmidtMul`,
  `HomPreMalcev.IsKupershmidt.inducedHomPreMalcev`,
  `HomPreMalcev.IsKupershmidt.inducedHomPreMalcev_isMultiplicative_and_hom`,
  `HomPreMalcev.twistedAff2HPM`, `HomPreMalcev.twistedAff2HPM_nontrivial_witness`,
  `HomPreMalcev.alphaTwistedAction`, `HomPreMalcev.alphaTwistedAction_sub`,
  `HomPreMalcev.IsBimodule.alphaTwisted`,
  `HomPreMalcev.IsBimodule.isRepresentation_alphaTwisted_left`,
  `HomPreMalcev.IsBimodule.isRepresentation_alphaTwisted_sub`,
  `HomPreMalcev.IsBimodule.isRepresentation_alphaTwisted_left_and_sub`.

## Source correspondence

* `main.tex` (`arXiv:2205.03762v1`), Section 3.2
  (`\label{subsec:bimodules}`, lines 1232–1415): Definition 3.7 (`\label{representation HPM}`,
  `\label{rep1}`–`\label{rep5}`), Proposition 3.7,
  Proposition 3.8, Corollary 3.5, inline
  left-multiplication observation (`main.tex:1357`) and Proposition 3.9 (`main.tex:1358–1370`),
  Definition 3.8, Remark 3.2 (`main.tex:1381–1392`), and Theorem 3.3
  (`main.tex:1393–1414`, `α²`-twisted representations `ℓ^α` and `ℓ^α - r^α` over multiplicative
  Hom-pre-Malcev algebras).

## Formalization Notes

* `\label{rep2}` (`main.tex:1245`) prints `ℓ(α([y, z])) r(α(x)) β` whereas the semidirect-product
  calculation in Proposition 3.7 yields `ℓ(α([z, y])) r(α(x)) β`
  (`rightProjHPM_isBimodule_and_not_isPrintedBimodule`), and recovering `\label{rep1}` from the
  semidirect product requires multiplicativity (`nonMultSemidirectHPM_not_isBimodule`).
* Proposition 3.8(2), Corollary 3.5, `main.tex:1357`, and Remark 3.2 implicitly assume
  multiplicativity of `A` for Hom-Malcev admissibility of `(A, [-, -], α)` (whereas Proposition
  3.8(1) yields a representation of `(A, [-, -], α)` without multiplicativity when `(A, [-, -], α)`
  is Hom-Malcev).
* Proposition 3.9 (`main.tex:1358–1370`) writes `"representation of (A, ·, α)"` for `(A, [-, -],
  α)`, prints `L_·(α(x)) L_·(x)` for `L_·(α(x)) L_·(y)` at `main.tex:1368`, and requires
  multiplicativity in the forward direction (`nonMultInvolutiveHPM_not_leftMul_representation`).
-/

public section

namespace Papers.arxiv_2205_03762

/-! ### 1. Commutator Sagle Law, Admissibility, and Canonical Bimodule Constructions -/

namespace HomAlgebra
section AdmissibilityFromHPM
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Cyclic four-term `hpmDefect` decomposition of the Sagle commutator defect on a multiplicative
Hom-algebra. -/
theorem commutator_sagle_sub_eq_hpmDefect_sum {H : HomAlgebra R M} (hMult : H.IsMultiplicative)
    (x y z t : M) :
    H.commutator (H.twist (H.commutator x z)) (H.twist (H.commutator y t)) -
        (H.commutator (H.commutator (H.commutator x y) (H.twist z)) (H.twist (H.twist t)) +
          H.commutator (H.commutator (H.commutator y z) (H.twist t)) (H.twist (H.twist x)) +
          H.commutator (H.commutator (H.commutator z t) (H.twist x)) (H.twist (H.twist y)) +
          H.commutator (H.commutator (H.commutator t x) (H.twist y)) (H.twist (H.twist z))) =
      HomPreMalcev.hpmDefect H x t y z + HomPreMalcev.hpmDefect H y x z t +
        HomPreMalcev.hpmDefect H z y t x + HomPreMalcev.hpmDefect H t z x y :=
  HomPreMalcev.hpmDefect_cyclic_sum_eq_commutator_sagle hMult x y z t

/-- Every multiplicative Hom-algebra with vanishing `hpmDefect` satisfies Sagle's Hom identity on
its commutator Hom-algebra (characteristic-free). -/
theorem commutator_satisfiesSagleHom_of_hpmDefect_eq_zero {H : HomAlgebra R M}
    (hMult : H.IsMultiplicative) (hHPM : ∀ x y z t : M, HomPreMalcev.hpmDefect H x y z t = 0) :
    H.commutatorHomAlgebra.SatisfiesSagleHom := by
  rw [satisfiesSagleHom_iff]; intro x y z t
  simp only [commutatorHomAlgebra_mul, commutatorHomAlgebra_twist]; refine sub_eq_zero.mp ?_
  rw [commutator_sagle_sub_eq_hpmDefect_sum hMult x y z t, hHPM, hHPM, hHPM, hHPM,
    add_zero, add_zero, add_zero]

/-- Every multiplicative Hom-algebra with vanishing `hpmDefect` is Hom-Malcev admissible. -/
theorem isHomMalcevAdmissible_of_hpmDefect_eq_zero {H : HomAlgebra R M}
    (hMult : H.IsMultiplicative) (hHPM : ∀ x y z t : M, HomPreMalcev.hpmDefect H x y z t = 0) :
    H.IsHomMalcevAdmissible :=
  isHomMalcevAdmissible_of_satisfiesSagleHom hMult
    (commutator_satisfiesSagleHom_of_hpmDefect_eq_zero hMult hHPM)
end AdmissibilityFromHPM
end HomAlgebra

namespace HomPreMalcev
section BimoduleBasics
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

/-- Left intertwining identity `β ∘ₗ l x = l (A.twist x) ∘ₗ β` of `IsBimodule`. -/
theorem IsBimodule.intertwine_left {A : HomPreMalcevAlgebra R M} {l r : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (h : IsBimodule A l r β) (x : M) :
    β ∘ₗ l x = l (A.twist x) ∘ₗ β := (isBimodule_iff.mp h).1 x

/-- Right intertwining identity `β ∘ₗ r x = r (A.twist x) ∘ₗ β` of `IsBimodule`. -/
theorem IsBimodule.intertwine_right {A : HomPreMalcevAlgebra R M} {l r : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (h : IsBimodule A l r β) (x : M) :
    β ∘ₗ r x = r (A.twist x) ∘ₗ β := (isBimodule_iff.mp h).2.1 x

/-- Difference intertwining identity `β ∘ₗ (l - r) x = (l - r) (A.twist x) ∘ₗ β` of
`IsBimodule`. -/
theorem IsBimodule.intertwine_sub {A : HomPreMalcevAlgebra R M} {l r : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (h : IsBimodule A l r β) (x : M) :
    β ∘ₗ (l - r) x = (l - r) (A.twist x) ∘ₗ β := by
  ext a; have hl := LinearMap.congr_fun (h.intertwine_left x) a
  have hr := LinearMap.congr_fun (h.intertwine_right x) a
  simp only [LinearMap.comp_apply] at hl hr
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, hl, hr]

/-- First three-variable operator identity of `IsBimodule`. -/
theorem IsBimodule.rep2 {A : HomPreMalcevAlgebra R M} {l r : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (h : IsBimodule A l r β) (x y z : M) :
    r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
      r (A.mul (A.twist z) (A.mul y x)) ∘ₗ (β ∘ₗ β) +
      l (A.twist (A.twist y)) ∘ₗ r (A.mul z x) ∘ₗ β +
      l (A.twist (A.commutator z y)) ∘ₗ r (A.twist x) ∘ₗ β -
      l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0 := (isBimodule_iff.mp h).2.2.1 x y z

/-- Second three-variable operator identity of `IsBimodule`. -/
theorem IsBimodule.rep3 {A : HomPreMalcevAlgebra R M} {l r : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (h : IsBimodule A l r β) (x y z : M) :
    l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x -
      r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
      l (A.twist (A.twist z)) ∘ₗ r (A.mul y x) ∘ₗ β -
      r (A.twist (A.mul z x)) ∘ₗ (l - r) (A.twist y) ∘ₗ β +
      r (A.mul (A.commutator z y) (A.twist x)) ∘ₗ (β ∘ₗ β) = 0 :=
  (isBimodule_iff.mp h).2.2.2.1 x y z

/-- Third three-variable operator identity of `IsBimodule`. -/
theorem IsBimodule.rep4 {A : HomPreMalcevAlgebra R M} {l r : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (h : IsBimodule A l r β) (x y z : M) :
    r (A.mul (A.twist y) (A.mul z x)) ∘ₗ (β ∘ₗ β) +
      r (A.twist (A.twist x)) ∘ₗ (l - r) (A.commutator y z) ∘ₗ β -
      l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x +
      r (A.twist (A.mul y x)) ∘ₗ (l - r) (A.twist z) ∘ₗ β +
      l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0 :=
  (isBimodule_iff.mp h).2.2.2.2.1 x y z

/-- Fourth three-variable operator identity of `IsBimodule`. -/
theorem IsBimodule.rep5 {A : HomPreMalcevAlgebra R M} {l r : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (h : IsBimodule A l r β) (x y z : M) :
    l (A.commutator (A.commutator x y) (A.twist z)) ∘ₗ (β ∘ₗ β) -
      l (A.twist (A.twist x)) ∘ₗ l (A.twist y) ∘ₗ l z +
      l (A.twist (A.twist z)) ∘ₗ l (A.twist x) ∘ₗ l y +
      l (A.twist (A.commutator y z)) ∘ₗ l (A.twist x) ∘ₗ β +
      l (A.twist (A.twist y)) ∘ₗ l (A.commutator x z) ∘ₗ β = 0 :=
  (isBimodule_iff.mp h).2.2.2.2.2 x y z

/-- Trivial bimodule `(V, 0, 0, β)` on any Hom-pre-Malcev algebra `A`. -/
theorem isBimodule_zero (A : HomPreMalcevAlgebra R M) (β : Module.End R V) :
    IsBimodule A 0 0 β := by rw [isBimodule_iff]; simp

/-- When `r = 0`, `IsBimodule A l 0 β` and `IsPrintedBimodule A l 0 β` coincide identically. -/
theorem isBimodule_zero_right_iff_isPrintedBimodule (A : HomPreMalcevAlgebra R M)
    (l : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsBimodule A l 0 β ↔ IsPrintedBimodule A l 0 β := by
  rw [isBimodule_iff, isPrintedBimodule_iff]; simp

/-- Every multiplicative Hom-pre-Malcev algebra `A` is a bimodule over itself via its regular
left and right multiplications `(M, leftMul, rightMul, twist)`. -/
theorem HomPreMalcevAlgebra.isBimodule_leftRightMul (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) :
    IsBimodule A A.toHomAlgebra.leftMul A.toHomAlgebra.rightMul A.twist := by
  have hm := HomPreMalcevAlgebra.isMultiplicative_iff.mp hMult
  rw [isBimodule_iff]
  refine ⟨fun x ↦ LinearMap.ext fun w ↦ hm x w, fun x ↦ LinearMap.ext fun w ↦ hm w x,
    fun x y z ↦ LinearMap.ext fun w ↦ ?_, fun x y z ↦ LinearMap.ext fun w ↦ ?_,
    fun x y z ↦ LinearMap.ext fun w ↦ ?_, fun x y z ↦ LinearMap.ext fun w ↦ ?_⟩
  · have h := A.hom_pre_malcev w z y x
    simp only [hpmDefect_apply, HomAlgebra.commutator_apply, map_sub, LinearMap.sub_apply, hm] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      HomAlgebra.leftMul_apply, HomAlgebra.rightMul_apply, HomAlgebra.commutator_apply, map_sub,
      LinearMap.zero_apply, hm]; rw [← sub_eq_zero] at h ⊢; abel_nf at h ⊢; exact h
  · have h := A.hom_pre_malcev z w y x
    simp only [hpmDefect_apply, HomAlgebra.commutator_apply, map_sub, LinearMap.sub_apply, hm] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      HomAlgebra.leftMul_apply, HomAlgebra.rightMul_apply, HomAlgebra.commutator_apply, map_sub,
      LinearMap.zero_apply, hm]; rw [← sub_eq_zero] at h ⊢; abel_nf at h ⊢; exact h
  · have h := A.hom_pre_malcev y z w x
    simp only [hpmDefect_apply, HomAlgebra.commutator_apply, map_sub, LinearMap.sub_apply, hm] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      HomAlgebra.leftMul_apply, HomAlgebra.rightMul_apply, HomAlgebra.commutator_apply, map_sub,
      LinearMap.zero_apply, hm]; rw [← sub_eq_zero] at h ⊢; abel_nf at h ⊢; exact h
  · have h := A.hom_pre_malcev x y z w
    simp only [hpmDefect_apply, HomAlgebra.commutator_apply, map_sub, LinearMap.sub_apply, hm] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      HomAlgebra.leftMul_apply, HomAlgebra.commutator_apply, map_sub, LinearMap.zero_apply, hm]
    rw [← sub_eq_zero] at h ⊢; abel_nf at h ⊢; exact h

/-- Every multiplicative Hom-pre-Malcev algebra `A` also carries the purely left-acting bimodule
structure `(M, leftMul, 0, twist)`. -/
theorem HomPreMalcevAlgebra.isBimodule_leftMul_zero (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) : IsBimodule A A.toHomAlgebra.leftMul 0 A.twist := by
  have hreg := A.isBimodule_leftRightMul hMult; rw [isBimodule_iff]
  exact ⟨hreg.intertwine_left, fun _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, hreg.rep5⟩
end BimoduleBasics

/-! ### 2. Semidirect-Product Hom-Pre-Malcev Algebras (Proposition 3.7) -/

section SemidirectProduct
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

/-- Underlying `HomAlgebra` `(M × V, semidirectMul A l r, semidirectHom A β)` of `A ⋉ V`. -/
def semidirectHomAlgebra (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) : HomAlgebra R (M × V) :=
  ⟨⟨semidirectHom A β⟩, semidirectMul A l r⟩
/-- Definitional unfolding of `HomPreMalcev.semidirectHomAlgebra`. -/
theorem semidirectHomAlgebra_def (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    semidirectHomAlgebra A l r β = ⟨⟨semidirectHom A β⟩, semidirectMul A l r⟩ := by rfl
/-- Multiplication of `semidirectHomAlgebra A l r β` is `semidirectMul A l r`. -/
@[simp, grind =] theorem semidirectHomAlgebra_mul (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    (semidirectHomAlgebra A l r β).mul = semidirectMul A l r := by rfl
/-- Twisting map of `semidirectHomAlgebra A l r β` is `semidirectHom A β`. -/
@[simp, grind =] theorem semidirectHomAlgebra_twist (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    (semidirectHomAlgebra A l r β).twist = semidirectHom A β := by rfl

/-- The commutator of `semidirectHomAlgebra A l r β` acts on `V` via `ϱ = l - r`. -/
@[grind =] theorem semidirectHomAlgebra_commutator_apply (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) (p q : M × V) :
    (semidirectHomAlgebra A l r β).commutator p q =
      (A.toHomAlgebra.commutator p.1 q.1, (l - r) p.1 q.2 - (l - r) q.1 p.2) := by
  ext; · simp [HomAlgebra.commutator_apply]
  · simp only [HomAlgebra.commutator_apply, semidirectHomAlgebra_mul, semidirectMul_snd,
      Prod.snd_sub, LinearMap.sub_apply]; abel

/-- Over multiplicative `A`, `semidirectHomAlgebra A l r β` is multiplicative iff `β` intertwines
both `l` and `r` along `A.twist`. -/
theorem semidirectHomAlgebra_isMultiplicative_iff {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    (semidirectHomAlgebra A l r β).IsMultiplicative ↔
      (∀ x : M, β ∘ₗ l x = l (A.twist x) ∘ₗ β) ∧
        (∀ x : M, β ∘ₗ r x = r (A.twist x) ∘ₗ β) := by
  rw [HomAlgebra.isMultiplicative_iff]; constructor
  · intro hS; refine ⟨fun x ↦ LinearMap.ext fun b ↦ ?_, fun y ↦ LinearMap.ext fun a ↦ ?_⟩
    · simpa only [semidirectHomAlgebra_mul, semidirectHomAlgebra_twist, semidirectMul_apply,
        semidirectHom_apply, map_zero, LinearMap.zero_apply, add_zero, LinearMap.comp_apply] using
        congrArg Prod.snd (hS (x, 0) (0, b))
    · simpa only [semidirectHomAlgebra_mul, semidirectHomAlgebra_twist, semidirectMul_apply,
        semidirectHom_apply, map_zero, LinearMap.zero_apply, zero_add, LinearMap.comp_apply] using
        congrArg Prod.snd (hS (0, a) (y, 0))
  · rintro ⟨hβl, hβr⟩ ⟨x, a⟩ ⟨y, b⟩
    refine Prod.ext (HomPreMalcevAlgebra.isMultiplicative_iff.mp hMult x y) ?_
    have hl := LinearMap.congr_fun (hβl x) b; have hr := LinearMap.congr_fun (hβr y) a
    simp only [LinearMap.comp_apply] at hl hr
    simp only [semidirectHomAlgebra_mul, semidirectHomAlgebra_twist, semidirectMul_apply,
      semidirectHom_apply, map_add, hl, hr]

/-- First coordinate of `hpmDefect (semidirectHomAlgebra A l r β)` vanishes identically. -/
@[simp, grind =] theorem semidirectHomAlgebra_hpmDefect_fst (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) (p q s w : M × V) :
    (hpmDefect (semidirectHomAlgebra A l r β) p q s w).1 = 0 := by
  simpa only [hpmDefect_apply, HomAlgebra.commutator_apply, semidirectHomAlgebra_mul,
    semidirectHomAlgebra_twist, semidirectMul_fst, semidirectHom_apply, Prod.fst_add,
    Prod.fst_sub] using A.hom_pre_malcev p.1 q.1 s.1 w.1

private lemma semidirectHomAlgebra_hpmDefect_snd_decomp {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hβl : ∀ x : M, β ∘ₗ l x = l (A.twist x) ∘ₗ β)
    (hβr : ∀ x : M, β ∘ₗ r x = r (A.twist x) ∘ₗ β) (x y z t : M) (a b c d : V) :
    (hpmDefect (semidirectHomAlgebra A l r β) (x, a) (y, b) (z, c) (t, d)).2 =
      (r (A.twist (A.twist t)) ∘ₗ (l - r) (A.twist z) ∘ₗ (l - r) y -
          r (A.mul (A.twist y) (A.mul z t)) ∘ₗ (β ∘ₗ β) +
          l (A.twist (A.twist z)) ∘ₗ r (A.mul y t) ∘ₗ β +
          l (A.twist (A.toHomAlgebra.commutator y z)) ∘ₗ r (A.twist t) ∘ₗ β -
          l (A.twist (A.twist y)) ∘ₗ r (A.twist t) ∘ₗ (l - r) z) a +
      (l (A.twist (A.twist z)) ∘ₗ l (A.twist x) ∘ₗ r t -
          r (A.twist (A.twist t)) ∘ₗ (l - r) (A.twist z) ∘ₗ (l - r) x -
          l (A.twist (A.twist x)) ∘ₗ r (A.mul z t) ∘ₗ β -
          r (A.twist (A.mul x t)) ∘ₗ (l - r) (A.twist z) ∘ₗ β +
          r (A.mul (A.toHomAlgebra.commutator x z) (A.twist t)) ∘ₗ (β ∘ₗ β)) b +
      (r (A.mul (A.twist x) (A.mul y t)) ∘ₗ (β ∘ₗ β) +
          r (A.twist (A.twist t)) ∘ₗ (l - r) (A.toHomAlgebra.commutator x y) ∘ₗ β -
          l (A.twist (A.twist x)) ∘ₗ l (A.twist y) ∘ₗ r t +
          r (A.twist (A.mul x t)) ∘ₗ (l - r) (A.twist y) ∘ₗ β +
          l (A.twist (A.twist y)) ∘ₗ r (A.twist t) ∘ₗ (l - r) x) c +
      (l (A.toHomAlgebra.commutator (A.toHomAlgebra.commutator x y) (A.twist z)) ∘ₗ (β ∘ₗ β) -
          l (A.twist (A.twist x)) ∘ₗ l (A.twist y) ∘ₗ l z +
          l (A.twist (A.twist z)) ∘ₗ l (A.twist x) ∘ₗ l y +
          l (A.twist (A.toHomAlgebra.commutator y z)) ∘ₗ l (A.twist x) ∘ₗ β +
          l (A.twist (A.twist y)) ∘ₗ l (A.toHomAlgebra.commutator x z) ∘ₗ β) d := by
  have hmc := hMult.twist_commutator y z
  have hlx := LinearMap.congr_fun (hβl x) d; have hrt := LinearMap.congr_fun (hβr t) a
  simp only [LinearMap.comp_apply] at hlx hrt
  simp only [hpmDefect_apply, semidirectHomAlgebra_commutator_apply, semidirectHomAlgebra_mul,
    semidirectHomAlgebra_twist, semidirectMul_apply, semidirectHom_apply, Prod.snd_add,
    Prod.snd_sub, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, hlx, hrt, ← hmc]; abel

/-- Over multiplicative `A`, `IsBimodule A l r β` holds iff `semidirectHomAlgebra A l r β` is
multiplicative with vanishing `hpmDefect`. -/
theorem isBimodule_iff_semidirectHomAlgebra {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsBimodule A l r β ↔ (semidirectHomAlgebra A l r β).IsMultiplicative ∧
      ∀ p q s w : M × V, hpmDefect (semidirectHomAlgebra A l r β) p q s w = 0 := by
  rw [isBimodule_iff, semidirectHomAlgebra_isMultiplicative_iff hMult]; constructor
  · rintro ⟨hβl, hβr, h2, h3, h4, h5⟩
    refine ⟨⟨hβl, hβr⟩, fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ⟨t, d⟩ ↦
      Prod.ext (semidirectHomAlgebra_hpmDefect_fst A l r β _ _ _ _) ?_⟩
    rw [semidirectHomAlgebra_hpmDefect_snd_decomp hMult hβl hβr x y z t a b c d,
      h2 t z y, h3 t z x, h4 t x y, h5 x y z]; simp
  · rintro ⟨⟨hβl, hβr⟩, hdef⟩
    refine ⟨hβl, hβr, fun x y z ↦ LinearMap.ext fun a ↦ ?_, fun x y z ↦ LinearMap.ext fun b ↦ ?_,
      fun x y z ↦ LinearMap.ext fun c ↦ ?_, fun x y z ↦ LinearMap.ext fun d ↦ ?_⟩
    · have h := congrArg Prod.snd (hdef (0, a) (z, 0) (y, 0) (x, 0))
      rw [semidirectHomAlgebra_hpmDefect_snd_decomp hMult hβl hβr 0 z y x a 0 0 0] at h
      simpa only [map_zero, add_zero, Prod.snd_zero, LinearMap.zero_apply] using h
    · have h := congrArg Prod.snd (hdef (z, 0) (0, b) (y, 0) (x, 0))
      rw [semidirectHomAlgebra_hpmDefect_snd_decomp hMult hβl hβr z 0 y x 0 b 0 0] at h
      simpa only [map_zero, zero_add, add_zero, Prod.snd_zero, LinearMap.zero_apply] using h
    · have h := congrArg Prod.snd (hdef (y, 0) (z, 0) (0, c) (x, 0))
      rw [semidirectHomAlgebra_hpmDefect_snd_decomp hMult hβl hβr y z 0 x 0 0 c 0] at h
      simpa only [map_zero, zero_add, add_zero, Prod.snd_zero, LinearMap.zero_apply] using h
    · have h := congrArg Prod.snd (hdef (x, 0) (y, 0) (z, 0) (0, d))
      rw [semidirectHomAlgebra_hpmDefect_snd_decomp hMult hβl hβr x y z 0 0 0 0 d] at h
      simpa only [map_zero, zero_add, add_zero, Prod.snd_zero, LinearMap.zero_apply] using h

/-- Semidirect-product Hom-pre-Malcev algebra `A ⋉ V`. -/
def semidirectHomPreMalcev {A : HomPreMalcevAlgebra R M} (hMult : A.IsMultiplicative)
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (hBim : IsBimodule A l r β) :
    HomPreMalcevAlgebra R (M × V) :=
  ⟨semidirectHomAlgebra A l r β, ((isBimodule_iff_semidirectHomAlgebra hMult l r β).mp hBim).2⟩
/-- Definitional unfolding of `HomPreMalcev.semidirectHomPreMalcev`. -/
theorem semidirectHomPreMalcev_def {A : HomPreMalcevAlgebra R M} (hMult : A.IsMultiplicative)
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (hBim : IsBimodule A l r β) :
    semidirectHomPreMalcev hMult hBim = ⟨semidirectHomAlgebra A l r β,
      ((isBimodule_iff_semidirectHomAlgebra hMult l r β).mp hBim).2⟩ := by rfl
/-- Multiplication of `semidirectHomPreMalcev hMult hBim` is `semidirectMul A l r`. -/
@[simp, grind =] theorem semidirectHomPreMalcev_mul {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hBim : IsBimodule A l r β) :
    (semidirectHomPreMalcev hMult hBim).mul = semidirectMul A l r := by rfl
/-- Twisting map of `semidirectHomPreMalcev hMult hBim` is `semidirectHom A β`. -/
@[simp, grind =] theorem semidirectHomPreMalcev_twist {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hBim : IsBimodule A l r β) :
    (semidirectHomPreMalcev hMult hBim).twist = semidirectHom A β := by rfl

/-- `semidirectHomPreMalcev hMult hBim` is multiplicative whenever `A` is multiplicative. -/
theorem semidirectHomPreMalcev_isMultiplicative {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hBim : IsBimodule A l r β) : (semidirectHomPreMalcev hMult hBim).IsMultiplicative :=
  ((isBimodule_iff_semidirectHomAlgebra hMult l r β).mp hBim).1

/-- Structure-bundled semidirect-product characterization: `IsBimodule A l r β` holds iff
`(M × V, semidirectMul A l r, semidirectHom A β)` extends to a multiplicative
`HomPreMalcevAlgebra`. -/
theorem isBimodule_iff_exists_semidirectHomPreMalcev {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsBimodule A l r β ↔ ∃ S : HomPreMalcevAlgebra R (M × V),
      S.mul = semidirectMul A l r ∧ S.twist = semidirectHom A β ∧ S.IsMultiplicative := by
  refine ⟨fun hBim ↦ ⟨semidirectHomPreMalcev hMult hBim, rfl, rfl,
    semidirectHomPreMalcev_isMultiplicative hMult hBim⟩, fun ⟨S, hmul, htw, hSMult⟩ ↦ ?_⟩
  have hAlg : S.toHomAlgebra = semidirectHomAlgebra A l r β :=
    HomAlgebra.ext htw hmul
  exact (isBimodule_iff_semidirectHomAlgebra hMult l r β).mpr
    ⟨hAlg ▸ hSMult, fun p q s w ↦ hAlg ▸ S.hom_pre_malcev p q s w⟩
end SemidirectProduct

section SemidirectCounterexamples

/-- Two-dimensional associative untwisted Hom-pre-Malcev algebra on `Fin 2 → K` with
`u · v = ![u 0 * v 1, u 1 * v 1]` and `twist = LinearMap.id`. -/
def rightProjHPM (K : Type*) [Field K] : HomPreMalcevAlgebra K (Fin 2 → K) where
  mul := LinearMap.mk₂ K (fun u v ↦ ![u 0 * v 1, u 1 * v 1])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])
  twist := LinearMap.id
  hom_pre_malcev _ _ _ _ := by
    ext i; fin_cases i <;> simp [hpmDefect_apply, HomAlgebra.commutator_apply] <;> ring
/-- Definitional unfolding of `(rightProjHPM K).mul`. -/
theorem rightProjHPM_def (K : Type*) [Field K] (u v : Fin 2 → K) :
    (rightProjHPM K).mul u v = ![u 0 * v 1, u 1 * v 1] := by rfl
/-- Evaluation formula for `(rightProjHPM K).mul`. -/
@[simp, grind =] theorem rightProjHPM_mul_apply {K : Type*} [Field K] (u v : Fin 2 → K) :
    (rightProjHPM K).mul u v = ![u 0 * v 1, u 1 * v 1] := by rfl
/-- Twisting endomorphism of `rightProjHPM K` is `LinearMap.id`. -/
@[simp, grind =] theorem rightProjHPM_twist (K : Type*) [Field K] :
    (rightProjHPM K).twist = LinearMap.id := by rfl

/-- Over a characteristic-zero field `K`, `rightProjHPM K` is multiplicative and its regular
bimodule `(Fin 2 → K, leftMul, rightMul, twist)` satisfies `IsBimodule`, yet violates
`IsPrintedBimodule` at `(![0, 1], ![1, 0], ![0, 1])` applied to `![0, 1]`. -/
theorem rightProjHPM_isBimodule_and_not_isPrintedBimodule (K : Type*) [Field K] [CharZero K] :
    (rightProjHPM K).IsMultiplicative ∧
      IsBimodule (rightProjHPM K) (rightProjHPM K).toHomAlgebra.leftMul
        (rightProjHPM K).toHomAlgebra.rightMul (rightProjHPM K).twist ∧
      ¬ IsPrintedBimodule (rightProjHPM K) (rightProjHPM K).toHomAlgebra.leftMul
        (rightProjHPM K).toHomAlgebra.rightMul (rightProjHPM K).twist := by
  have hMult : (rightProjHPM K).IsMultiplicative :=
    HomPreMalcevAlgebra.isMultiplicative_iff.mpr fun _ _ ↦ by simp
  refine ⟨hMult, (rightProjHPM K).isBimodule_leftRightMul hMult, fun hPrint ↦ ?_⟩
  have h0 := congrFun (LinearMap.congr_fun
    ((isPrintedBimodule_iff.mp hPrint).2.2.1 ![0, 1] ![1, 0] ![0, 1]) ![0, 1]) 0
  simp only [rightProjHPM_twist, LinearMap.id_coe, id_eq, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, HomAlgebra.leftMul_apply, HomAlgebra.rightMul_apply,
    HomAlgebra.commutator_apply, rightProjHPM_mul_apply, LinearMap.zero_apply, Pi.sub_apply,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero,
    sub_self] at h0; norm_num at h0

/-- Without semidirect multiplicativity, `semidirectHomAlgebra A l r β` can have vanishing
`hpmDefect` over multiplicative `A` while failing left-action intertwining, hence failing both
`IsBimodule` and `IsPrintedBimodule`. -/
theorem nonMultSemidirectHPM_not_isBimodule (K : Type*) [Field K] :
    ∃ (A : HomPreMalcevAlgebra K K) (l r : K →ₗ[K] Module.End K (Fin 2 → K))
      (β : Module.End K (Fin 2 → K)),
      A.IsMultiplicative ∧
        (∀ p q s w : K × (Fin 2 → K), hpmDefect (semidirectHomAlgebra A l r β) p q s w = 0) ∧
        ¬ (semidirectHomAlgebra A l r β).IsMultiplicative ∧
        ¬ IsBimodule A l r β ∧ ¬ IsPrintedBimodule A l r β := by
  let A : HomPreMalcevAlgebra K K :=
    { mul := 0, twist := LinearMap.id, hom_pre_malcev := fun _ _ _ _ ↦ by simp [hpmDefect_apply] }
  let l : K →ₗ[K] Module.End K (Fin 2 → K) := LinearMap.mk₂ K (fun x v ↦ ![0, x * v 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])
  let β : Module.End K (Fin 2 → K) := ⟨⟨fun v ↦ ![v 0, 0],
    fun _ _ ↦ by ext i; fin_cases i <;> simp⟩, fun _ _ ↦ by ext i; fin_cases i <;> simp⟩
  have hNotInt : ¬ (∀ x : K, β ∘ₗ l x = l (A.twist x) ∘ₗ β) := fun hβl ↦ by
    have h1 := congrFun (LinearMap.congr_fun (hβl 1) ![1, 0]) 1; simp [A, l, β] at h1
  have hMultA : A.IsMultiplicative := fun _ _ ↦ rfl
  refine ⟨A, l, 0, β, hMultA, fun p q s w ↦ Prod.ext (by simp) ?_,
    fun h ↦ hNotInt ((semidirectHomAlgebra_isMultiplicative_iff hMultA l 0 β).mp h).1,
    fun hBim ↦ hNotInt hBim.intertwine_left,
    fun hPrint ↦ hNotInt (isPrintedBimodule_iff.mp hPrint).1⟩
  ext i; fin_cases i <;> simp [A, l, β, hpmDefect_apply, HomAlgebra.commutator_apply]
end SemidirectCounterexamples

/-! ### 3. Induced Hom-Malcev Representations and Contragredient Duals -/

section InducedRepresentations
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

/-- Left action `(V, l, β)` of a Hom-pre-Malcev bimodule `IsBimodule A l r β` satisfies
`HomMalcev.IsRepresentation` on `A.toHomBracketAlgebra` (without requiring `A.IsMultiplicative`;
under `A.IsMultiplicative`, `A.toHomBracketAlgebra` is Hom-Malcev). -/
theorem IsBimodule.isRepresentation_left {A : HomPreMalcevAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (h : IsBimodule A l r β) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra l β := by
  refine HomMalcev.isRepresentation_iff.mpr ⟨fun x ↦ by
    simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_twist]; exact (h.intertwine_left x).symm,
    fun x y z ↦ ?_⟩
  ext a; have h5 := LinearMap.congr_fun (h.rep5 x y z) a
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] at h5
  simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_bracket,
    HomPreMalcevAlgebra.toHomBracketAlgebra_twist, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.add_apply]
  rw [A.toHomAlgebra.commutator_skew z x, map_neg, LinearMap.neg_apply, map_neg, ← sub_eq_zero]
  rw [← sub_eq_zero] at h5; abel_nf at h5 ⊢; exact h5

/-- Left action `(V, l, β)` of `IsPrintedBimodule A l r β` also satisfies
`HomMalcev.IsRepresentation A.toHomBracketAlgebra l β`. -/
theorem IsPrintedBimodule.isRepresentation_left {A : HomPreMalcevAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (h : IsPrintedBimodule A l r β) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra l β := by
  obtain ⟨hβl, _, _, _, _, h5⟩ := isPrintedBimodule_iff.mp h
  refine HomMalcev.isRepresentation_iff.mpr ⟨fun x ↦ by
    simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_twist]; exact (hβl x).symm,
    fun x y z ↦ ?_⟩
  ext a; have h5a := LinearMap.congr_fun (h5 x y z) a
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] at h5a
  simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_bracket,
    HomPreMalcevAlgebra.toHomBracketAlgebra_twist, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.add_apply]
  rw [A.toHomAlgebra.commutator_skew z x, map_neg, LinearMap.neg_apply, map_neg, ← sub_eq_zero]
  rw [← sub_eq_zero] at h5a; abel_nf at h5a ⊢; exact h5a

/-- For a bimodule `(V, l, r, β)` over multiplicative `A`, `(V, l - r, β)` is a representation of
the Hom-Malcev algebra `A.toHomBracketAlgebra` (characteristic-free). -/
theorem IsBimodule.isRepresentation_sub {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsBimodule A l r β) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra (l - r) β := by
  set S := semidirectHomPreMalcev hMult h
  set H := S.toHomBracketAlgebra
  have hSagle : HomMalcev.SatisfiesSagleHom H :=
    S.toHomBracketAlgebra_satisfiesSagleHom (semidirectHomPreMalcev_isMultiplicative hMult h)
  have hHh (p : M × V) : H.twist p = (A.twist p.1, β p.2) := by simp [H, S]
  have hHbr (p q : M × V) : H.bracket p q =
      (A.toHomBracketAlgebra.bracket p.1 q.1, (l - r) p.1 q.2 - (l - r) q.1 p.2) := by
    simp only [H, HomPreMalcevAlgebra.toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply, S,
      semidirectHomPreMalcev_mul, semidirectMul_apply, Prod.mk_sub_mk, LinearMap.sub_apply]
    ext <;> [rfl; abel]
  refine HomMalcev.isRepresentation_iff.mpr ⟨fun x ↦ by
    simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_twist]; exact (h.intertwine_sub x).symm,
    fun x y z ↦ LinearMap.ext fun a ↦ ?_⟩
  have hs := congrArg Prod.snd
    ((HomMalcev.satisfiesSagleHom_iff.mp hSagle) (y, 0) (x, 0) (z, 0) (0, a))
  have hxa : β ((l - r) x a) = (l - r) (A.twist x) (β a) :=
    LinearMap.congr_fun (h.intertwine_sub x) a
  simp only [hHh, hHbr, Prod.snd_add, map_zero, LinearMap.zero_apply, sub_zero, zero_sub,
    map_neg, hxa] at hs
  rw [A.toHomBracketAlgebra.bracket_skew y x, A.toHomBracketAlgebra.bracket_skew x z] at hs
  simp only [map_neg, LinearMap.neg_apply, HomPreMalcevAlgebra.toHomBracketAlgebra_twist,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at hs ⊢
  rw [← sub_eq_zero] at hs ⊢; abel_nf at hs ⊢; exact hs

/-- Over multiplicative `A`, `A.toHomBracketAlgebra` is Hom-Malcev and both `l` and `l - r` define
representations on `(V, β)`. -/
theorem IsBimodule.isRepresentation_left_and_sub {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsBimodule A l r β) :
    A.toHomBracketAlgebra.IsHomMalcev ∧ HomMalcev.IsRepresentation A.toHomBracketAlgebra l β ∧
      HomMalcev.IsRepresentation A.toHomBracketAlgebra (l - r) β :=
  ⟨A.toHomBracketAlgebra_isHomMalcev hMult, h.isRepresentation_left,
    h.isRepresentation_sub hMult⟩

/-- `IsBimodule A l 0 β` holds iff `(V, l, β)` satisfies
`HomMalcev.IsRepresentation A.toHomBracketAlgebra l β`. -/
theorem isBimodule_zero_right_iff_isRepresentation (A : HomPreMalcevAlgebra R M)
    (l : M →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsBimodule A l 0 β ↔ HomMalcev.IsRepresentation A.toHomBracketAlgebra l β := by
  refine ⟨fun h ↦ h.isRepresentation_left, fun hRep ↦ ?_⟩
  rw [isBimodule_iff]
  refine ⟨fun x ↦ by
      have hx := (hRep.1 x).symm
      simpa only [HomPreMalcevAlgebra.toHomBracketAlgebra_twist] using hx,
    fun _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, fun x y z ↦ LinearMap.ext fun a ↦ ?_⟩
  have hb := hRep.bracket_apply x y z a
  simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_bracket,
    HomPreMalcevAlgebra.toHomBracketAlgebra_twist] at hb
  rw [A.toHomAlgebra.commutator_skew z x, map_neg, LinearMap.neg_apply, map_neg] at hb
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  rw [hb]; abel

/-- Local `AddCommGroup (Module.Dual R V)` shortcut avoiding `maxSynthPendingDepth = 3` on
three-deep nested `LinearMap` subtraction `M →ₗ[R] Module.End R (Module.Dual R V)`. -/
local instance instAddCommGroupModuleDual : AddCommGroup (Module.Dual R V) :=
  LinearMap.addCommGroup

/-- Linearity of `HomMalcev.dualRep` in the action map: `(l - r)^⋆ = l^⋆ - r^⋆`. -/
theorem dualRep_sub (B : _root_.HomBracketAlgebra R M) (l r : M →ₗ[R] Module.End R V)
    (eβ : V ≃ₗ[R] V) :
    HomMalcev.dualRep B (l - r) eβ = HomMalcev.dualRep B l eβ - HomMalcev.dualRep B r eβ := by
  ext x ξ a; simp only [HomMalcev.dualRep_eval, LinearMap.sub_apply, map_sub]; abel

/-- For a bimodule `(V, l, r, eβ)` over multiplicative `A` with invertible `eβ`,
`(Module.Dual R V, l^⋆ - r^⋆, (eβ⁻¹)*)` is a representation of `A.toHomBracketAlgebra`. -/
theorem IsBimodule.dualRep_sub_isRepresentation {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {eβ : V ≃ₗ[R] V}
    (hBim : IsBimodule A l r eβ.toLinearMap) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra
      (HomMalcev.dualRep A.toHomBracketAlgebra l eβ -
        HomMalcev.dualRep A.toHomBracketAlgebra r eβ)
      (HomMalcev.dualInvEnd eβ).toLinearMap := by
  rw [← dualRep_sub]; exact HomMalcev.dualRep_isRepresentation (hBim.isRepresentation_sub hMult)
end InducedRepresentations

/-! ### 4. Left-Multiplication Representation Characterization -/

namespace HomPreMalcevAlgebra
section LeftMulAndAdjoint
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For any multiplicative Hom-pre-Malcev algebra `A`, `(M, leftMul, twist)` is a representation
of `A.toHomBracketAlgebra`. -/
theorem isRepresentation_leftMul_toHomBracketAlgebra (A : HomPreMalcevAlgebra R M)
    (hMult : A.IsMultiplicative) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra A.toHomAlgebra.leftMul A.twist := by
  simpa only [toHomBracketAlgebra_twist] using
    A.isRepresentation_leftMul hMult A.isCompatible_toHomBracketAlgebra

/-- Characteristic-free adjoint representation `(M, adjoint, twist)` on `A.toHomBracketAlgebra`,
obtained as `leftMul - rightMul` from `(A.isBimodule_leftRightMul hMult).isRepresentation_sub`. -/
theorem isRepresentation_adjoint (A : HomPreMalcevAlgebra R M) (hMult : A.IsMultiplicative) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra
      (HomMalcev.adjoint A.toHomBracketAlgebra) A.twist := by
  have hEq : A.toHomAlgebra.leftMul - A.toHomAlgebra.rightMul =
      HomMalcev.adjoint A.toHomBracketAlgebra := by ext x y; simp
  rw [← hEq]; exact (A.isBimodule_leftRightMul hMult).isRepresentation_sub hMult
end LeftMulAndAdjoint
end HomPreMalcevAlgebra
end HomPreMalcev

namespace HomAlgebra
section LeftMulCharacterization
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A Hom-algebra `H` is a multiplicative Hom-pre-Malcev algebra iff `H` is Hom-Malcev admissible
and `(M, H.leftMul, H.twist)` is a representation of `H.commutatorHomBracket`. -/
theorem hpmDefect_eq_zero_and_isMultiplicative_iff_leftMul_isRepresentation (H : HomAlgebra R M) :
    (H.IsMultiplicative ∧ ∀ x y z t : M, HomPreMalcev.hpmDefect H x y z t = 0) ↔
      H.IsHomMalcevAdmissible ∧
        HomMalcev.IsRepresentation H.commutatorHomBracket H.leftMul H.twist := by
  constructor
  · rintro ⟨hMult, hHPM⟩; let P : HomPreMalcev.HomPreMalcevAlgebra R M := ⟨H, hHPM⟩
    exact ⟨isHomMalcevAdmissible_of_hpmDefect_eq_zero hMult hHPM,
      P.isRepresentation_leftMul hMult (HomPreMalcev.isCompatible_iff.mpr ⟨rfl, rfl⟩)⟩
  · rintro ⟨_, hRep⟩
    have hMult : H.IsMultiplicative :=
      isMultiplicative_iff.mpr fun x y ↦ (hRep.twist_apply x y).symm
    refine ⟨hMult, fun x y z t ↦ ?_⟩; have hb := hRep.bracket_apply x y z t
    simp only [commutatorHomBracket_bracket, commutatorHomBracket_twist, leftMul_apply] at hb
    rw [H.commutator_skew z x, map_neg, LinearMap.neg_apply, map_neg, hMult.twist_commutator y z,
      ← isMultiplicative_iff.mp hMult x t] at hb
    rw [HomPreMalcev.hpmDefect_apply, hb]; abel

/-- Structure-bundled characterization: `H` underlies a multiplicative `HomPreMalcevAlgebra` iff
`H` is Hom-Malcev admissible and `H.leftMul` is a representation of `H.commutatorHomBracket`. -/
theorem exists_homPreMalcevAlgebra_iff_leftMul_isRepresentation (H : HomAlgebra R M) :
    (∃ P : HomPreMalcev.HomPreMalcevAlgebra R M, P.toHomAlgebra = H ∧ P.IsMultiplicative) ↔
      H.IsHomMalcevAdmissible ∧
        HomMalcev.IsRepresentation H.commutatorHomBracket H.leftMul H.twist := by
  rw [← hpmDefect_eq_zero_and_isMultiplicative_iff_leftMul_isRepresentation]
  exact ⟨fun ⟨P, hPH, hMult⟩ ↦ ⟨hPH ▸ hMult, fun x y z t ↦ hPH ▸ P.hom_pre_malcev x y z t⟩,
    fun ⟨hMult, hHPM⟩ ↦ ⟨⟨H, hHPM⟩, rfl, hMult⟩⟩
end LeftMulCharacterization
end HomAlgebra

namespace HomPreMalcev

/-- Without multiplicativity, `nonMultInvolutiveHPMCounterexample K` is an involutive
Hom-pre-Malcev algebra whose commutator fails `IsHomMalcevAdmissible` and whose `leftMul` fails
intertwining `leftMul (twist x) ∘ₗ twist = twist ∘ₗ leftMul x`. -/
theorem nonMultInvolutiveHPM_not_leftMul_representation (K : Type*) [Field K] :
    let A := nonMultInvolutiveHPMCounterexample K
    A.IsInvolutive ∧ ¬ A.toHomAlgebra.IsHomMalcevAdmissible ∧
      ¬ (∀ x : Fin 7 → K, A.toHomAlgebra.leftMul (A.twist x) ∘ₗ A.twist =
          A.twist ∘ₗ A.toHomAlgebra.leftMul x) := by
  refine ⟨nonMultInvolutiveHPMCounterexample_isInvolutive K,
    nonMultInvolutiveHPMCounterexample_not_isHomMalcevAdmissible K, fun hInt ↦ ?_⟩
  exact nonMultInvolutiveHPMCounterexample_not_isMultiplicative K
    (HomPreMalcevAlgebra.isMultiplicative_iff.mpr fun x y ↦ (LinearMap.congr_fun (hInt x) y).symm)

/-! ### 5. Kupershmidt Operators on HPM Bimodules and `α²`-Twisted Representations -/

section KupershmidtSection
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

/-- Any Kupershmidt operator `T` on `(A, l, r, β)` descends to a Kupershmidt operator on
`(A.toHomBracketAlgebra, l - r, β)`. -/
theorem IsKupershmidt.toHomBracket {A : HomPreMalcevAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] M}
    (hKup : IsKupershmidt A l r β T) :
    HomMalcev.IsKupershmidt A.toHomBracketAlgebra (l - r) β T := by
  obtain ⟨hTβ, hTmul⟩ := isKupershmidt_iff.mp hKup
  refine HomMalcev.isKupershmidt_iff.mpr ⟨by simp [hTβ], fun a b ↦ ?_⟩
  simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply,
    hTmul a b, hTmul b a, ← map_sub, LinearMap.sub_apply]
  congr 1; abel

/-- Graph characterization: `IsKupershmidt A l r β T` holds iff `HomMalcev.kupershmidtGraph T` is
closed under `semidirectMul A l r` and `semidirectHom A β`. -/
theorem isKupershmidt_iff_kupershmidtGraph_closed (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] M) :
    IsKupershmidt A l r β T ↔
      (∀ {p q : M × V}, p ∈ HomMalcev.kupershmidtGraph T → q ∈ HomMalcev.kupershmidtGraph T →
        semidirectMul A l r p q ∈ HomMalcev.kupershmidtGraph T) ∧
      ∀ {p : M × V}, p ∈ HomMalcev.kupershmidtGraph T →
        semidirectHom A β p ∈ HomMalcev.kupershmidtGraph T := by
  rw [isKupershmidt_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun {p q} hp hq ↦ ?_, fun {p} hp ↦ ?_⟩, fun ⟨hmul, hhom⟩ ↦
    ⟨LinearMap.ext fun a ↦ (hhom (HomMalcev.mem_kupershmidtGraph_iff.mpr rfl :
        (T a, a) ∈ HomMalcev.kupershmidtGraph T)).symm,
      fun a b ↦ hmul
        (HomMalcev.mem_kupershmidtGraph_iff.mpr rfl : (T a, a) ∈ HomMalcev.kupershmidtGraph T)
        (HomMalcev.mem_kupershmidtGraph_iff.mpr rfl : (T b, b) ∈ HomMalcev.kupershmidtGraph T)⟩⟩
  · rw [HomMalcev.mem_kupershmidtGraph_iff] at hp hq ⊢
    simp only [semidirectMul_fst, semidirectMul_snd, hp, hq]; exact h2 p.2 q.2
  · rw [HomMalcev.mem_kupershmidtGraph_iff] at hp ⊢
    simp only [semidirectHom_apply, hp]; exact (LinearMap.congr_fun h1 p.2).symm

/-- Graph `HomPreMalcevSubalgebra` of `semidirectHomPreMalcev hMult hBim` induced by `T`. -/
def kupershmidtGraphSubalgebra {A : HomPreMalcevAlgebra R M} (hMult : A.IsMultiplicative)
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (hBim : IsBimodule A l r β)
    {T : V →ₗ[R] M} (hKup : IsKupershmidt A l r β T) :
    HomPreMalcevSubalgebra (semidirectHomPreMalcev hMult hBim) :=
  ⟨HomMalcev.kupershmidtGraph T,
    fun hp hq ↦ ((isKupershmidt_iff_kupershmidtGraph_closed A l r β T).mp hKup).1 hp hq,
    fun hp ↦ ((isKupershmidt_iff_kupershmidtGraph_closed A l r β T).mp hKup).2 hp⟩
/-- Definitional unfolding of `HomPreMalcev.kupershmidtGraphSubalgebra`. -/
theorem kupershmidtGraphSubalgebra_def {A : HomPreMalcevAlgebra R M} (hMult : A.IsMultiplicative)
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (hBim : IsBimodule A l r β)
    {T : V →ₗ[R] M} (hKup : IsKupershmidt A l r β T) :
    (kupershmidtGraphSubalgebra hMult hBim hKup).toSubmodule = HomMalcev.kupershmidtGraph T := by
  rfl
/-- Underlying submodule of `kupershmidtGraphSubalgebra hMult hBim hKup` is `kupershmidtGraph T`. -/
@[simp, grind =] theorem kupershmidtGraphSubalgebra_toSubmodule {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hBim : IsBimodule A l r β) {T : V →ₗ[R] M} (hKup : IsKupershmidt A l r β T) :
    (kupershmidtGraphSubalgebra hMult hBim hKup).toSubmodule = HomMalcev.kupershmidtGraph T := by
  rfl

/-- Bilinear operation `a ⋆_T b = l (T a) b + r (T b) a` induced on `V` by `T : V →ₗ[R] M`. -/
def bimoduleKupershmidtMul (l r : M →ₗ[R] Module.End R V) (T : V →ₗ[R] M) :
    V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (fun a b ↦ l (T a) b + r (T b) a)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
/-- Definitional unfolding of `HomPreMalcev.bimoduleKupershmidtMul`. -/
theorem bimoduleKupershmidtMul_def (l r : M →ₗ[R] Module.End R V) (T : V →ₗ[R] M) (a b : V) :
    bimoduleKupershmidtMul l r T a b = l (T a) b + r (T b) a := by rfl
/-- Evaluation formula for `HomPreMalcev.bimoduleKupershmidtMul`. -/
@[simp, grind =] theorem bimoduleKupershmidtMul_apply (l r : M →ₗ[R] Module.End R V)
    (T : V →ₗ[R] M) (a b : V) : bimoduleKupershmidtMul l r T a b = l (T a) b + r (T b) a := by rfl

/-- Multiplicative Hom-pre-Malcev algebra `(V, a ⋆_T b = l (T a) b + r (T b) a, β)` induced on a
bimodule `V` by a Kupershmidt operator `T : V →ₗ[R] M` via the graph embedding into `A ⋉ V`. -/
def IsKupershmidt.inducedHomPreMalcev {A : HomPreMalcevAlgebra R M} (hMult : A.IsMultiplicative)
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (hBim : IsBimodule A l r β)
    {T : V →ₗ[R] M} (hKup : IsKupershmidt A l r β T) : HomPreMalcevAlgebra R V where
  mul := bimoduleKupershmidtMul l r T
  twist := β
  hom_pre_malcev a b c d := by
    let S := semidirectHomPreMalcev hMult hBim; let g : V → M × V := fun v ↦ (T v, v)
    have hg_tw (v : V) : S.twist (g v) = g (β v) :=
      Prod.ext (LinearMap.congr_fun (isKupershmidt_iff.mp hKup).1 v).symm rfl
    have hg_mul (u v : V) : S.mul (g u) (g v) = g (bimoduleKupershmidtMul l r T u v) :=
      Prod.ext ((isKupershmidt_iff.mp hKup).2 u v) rfl
    have hg_comm (u v : V) : S.toHomAlgebra.commutator (g u) (g v) =
        g (({ mul := bimoduleKupershmidtMul l r T, twist := β } :
          HomAlgebra R V).commutator u v) := by
      simp only [HomAlgebra.commutator_apply, hg_mul]; ext <;> simp [g]
    simpa only [hpmDefect_apply, hg_comm, hg_tw, hg_mul, Prod.snd_add, Prod.snd_sub,
      Prod.snd_zero] using congrArg Prod.snd (S.hom_pre_malcev (g a) (g b) (g c) (g d))
/-- Definitional unfolding of `IsKupershmidt.inducedHomPreMalcev`. -/
theorem IsKupershmidt.inducedHomPreMalcev_def {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hBim : IsBimodule A l r β) {T : V →ₗ[R] M} (hKup : IsKupershmidt A l r β T) :
    (hKup.inducedHomPreMalcev hMult hBim).toHomAlgebra =
      { mul := bimoduleKupershmidtMul l r T, twist := β } := by rfl
/-- Evaluation formula for `(hKup.inducedHomPreMalcev hMult hBim).mul`. -/
@[simp, grind =] theorem IsKupershmidt.inducedHomPreMalcev_mul_apply {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hBim : IsBimodule A l r β) {T : V →ₗ[R] M} (hKup : IsKupershmidt A l r β T) (a b : V) :
    (hKup.inducedHomPreMalcev hMult hBim).mul a b = l (T a) b + r (T b) a := by rfl
/-- Twisting map of `hKup.inducedHomPreMalcev hMult hBim` is `β`. -/
@[simp, grind =] theorem IsKupershmidt.inducedHomPreMalcev_twist {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hBim : IsBimodule A l r β) {T : V →ₗ[R] M} (hKup : IsKupershmidt A l r β T) :
    (hKup.inducedHomPreMalcev hMult hBim).twist = β := by rfl

/-- `hKup.inducedHomPreMalcev hMult hBim` is multiplicative and `T` is a Hom-pre-Malcev morphism
to `A` whose commutator `_root_.HomBracketAlgebra` agrees with `kupershmidtAssociatedHomBracket`. -/
theorem IsKupershmidt.inducedHomPreMalcev_isMultiplicative_and_hom {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (hBim : IsBimodule A l r β) {T : V →ₗ[R] M} (hKup : IsKupershmidt A l r β T) :
    (hKup.inducedHomPreMalcev hMult hBim).IsMultiplicative ∧
      (∃ f : HomPreMalcevHom (hKup.inducedHomPreMalcev hMult hBim) A, f.toLinearMap = T) ∧
      (hKup.inducedHomPreMalcev hMult hBim).toHomBracketAlgebra =
        kupershmidtAssociatedHomBracket (hBim.isRepresentation_sub hMult) hKup.toHomBracket := by
  obtain ⟨hTβ, hTmul⟩ := isKupershmidt_iff.mp hKup
  have hMultV : (hKup.inducedHomPreMalcev hMult hBim).IsMultiplicative := by
    rw [HomPreMalcevAlgebra.isMultiplicative_iff]; intro a b
    have hl := LinearMap.congr_fun (hBim.intertwine_left (T a)) b
    have hr := LinearMap.congr_fun (hBim.intertwine_right (T b)) a
    have hTa := LinearMap.congr_fun hTβ a; have hTb := LinearMap.congr_fun hTβ b
    simp only [LinearMap.comp_apply] at hl hr hTa hTb
    simp only [inducedHomPreMalcev_twist, inducedHomPreMalcev_mul_apply, map_add, hl, hr, hTa, hTb]
  refine ⟨hMultV, ⟨⟨⟨T, fun a ↦ by
      change T ((hKup.inducedHomPreMalcev hMult hBim).twist a) = A.twist (T a)
      rw [inducedHomPreMalcev_twist]; exact LinearMap.congr_fun hTβ a⟩,
      fun a b ↦ by rw [inducedHomPreMalcev_mul_apply]; exact hTmul a b⟩, rfl⟩,
    _root_.HomBracketAlgebra.ext (by simp) (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_)⟩
  simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply,
    inducedHomPreMalcev_mul_apply, kupershmidtAssociatedHomBracket_bracket_apply,
    LinearMap.sub_apply]; abel

end KupershmidtSection

/-- Two-dimensional twisted non-abelian Hom-pre-Malcev algebra on `Fin 2 → R` with
`u · v = ![0, u 0 * v 1]` and `twist u = ![u 0, 2 * u 1]`. -/
def twistedAff2HPM (R : Type*) [CommRing R] : HomPreMalcevAlgebra R (Fin 2 → R) where
  mul := LinearMap.mk₂ R (fun u v ↦ ![0, u 0 * v 1])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])
  twist := HomMalcev.nonMultSemidirectEnd R
  hom_pre_malcev _ _ _ _ := by
    ext i; fin_cases i <;> simp [hpmDefect_apply, HomAlgebra.commutator_apply]; ring
/-- Definitional unfolding of `(twistedAff2HPM R).mul`. -/
theorem twistedAff2HPM_def (R : Type*) [CommRing R] (u v : Fin 2 → R) :
    (twistedAff2HPM R).mul u v = ![0, u 0 * v 1] := by rfl
/-- Evaluation formula for `(twistedAff2HPM R).mul`. -/
@[simp, grind =] theorem twistedAff2HPM_mul_apply {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    (twistedAff2HPM R).mul u v = ![0, u 0 * v 1] := by rfl
/-- Evaluation formula for `(twistedAff2HPM R).twist`. -/
@[simp, grind =] theorem twistedAff2HPM_twist_apply {R : Type*} [CommRing R] (u : Fin 2 → R) :
    (twistedAff2HPM R).twist u = ![u 0, 2 * u 1] := by simp [twistedAff2HPM]

/-- Non-degenerate intended-domain witness on `twistedAff2HPM K`: `twist ≠ id`, `l ≠ 0`, `r ≠ 0`,
`l ≠ r`, `T ≠ 0`, and `T ≠ id` jointly instantiate `IsBimodule` and `HomPreMalcev.IsKupershmidt`
with non-zero induced multiplication on `V`. -/
theorem twistedAff2HPM_nontrivial_witness (K : Type*) [Field K] [CharZero K] :
    ∃ (l r : (Fin 2 → K) →ₗ[K] Module.End K (Fin 2 → K)) (β : Module.End K (Fin 2 → K))
      (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) (hMult : (twistedAff2HPM K).IsMultiplicative)
      (hBim : IsBimodule (twistedAff2HPM K) l r β)
      (hKup : IsKupershmidt (twistedAff2HPM K) l r β T),
      (twistedAff2HPM K).twist ≠ LinearMap.id ∧ l ≠ 0 ∧ r ≠ 0 ∧ l ≠ r ∧
        T ≠ 0 ∧ T ≠ LinearMap.id ∧ (hKup.inducedHomPreMalcev hMult hBim).mul ≠ 0 := by
  let A := twistedAff2HPM K
  have hMult : A.IsMultiplicative := HomPreMalcevAlgebra.isMultiplicative_iff.mpr fun _ _ ↦ by
    ext i; fin_cases i <;> simp [A]; ring
  let T : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := ⟨⟨fun u ↦ ![u 0, 0],
    fun _ _ ↦ by ext i; fin_cases i <;> simp⟩, fun _ _ ↦ by ext i; fin_cases i <;> simp⟩
  have hBim := A.isBimodule_leftRightMul hMult
  have hKup : IsKupershmidt A A.toHomAlgebra.leftMul A.toHomAlgebra.rightMul A.twist T :=
    isKupershmidt_iff.mpr ⟨by ext u i; fin_cases i <;> simp [A, T],
      fun _ _ ↦ by ext i; fin_cases i <;> simp [A, T]⟩
  refine ⟨A.toHomAlgebra.leftMul, A.toHomAlgebra.rightMul, A.twist, T, hMult, hBim, hKup,
    fun hId ↦ ?_, fun hl ↦ ?_, fun hr ↦ ?_, fun hlr ↦ ?_, fun hT0 ↦ ?_, fun hTId ↦ ?_,
    fun hMul0 ↦ ?_⟩
  · have h := congrFun (LinearMap.congr_fun hId ![0, 1]) 1; simp at h
  · have h := congrFun (LinearMap.congr_fun (LinearMap.congr_fun hl ![1, 0]) ![0, 1]) 1
    simp [A] at h
  · have h := congrFun (LinearMap.congr_fun (LinearMap.congr_fun hr ![0, 1]) ![1, 0]) 1
    simp [A] at h
  · have h := congrFun (LinearMap.congr_fun (LinearMap.congr_fun hlr ![1, 0]) ![0, 1]) 1
    simp [A] at h
  · have h := congrFun (LinearMap.congr_fun hT0 ![1, 0]) 0; simp [T] at h
  · have h := congrFun (LinearMap.congr_fun hTId ![0, 1]) 1; simp [T] at h
  · have h := congrFun (LinearMap.congr_fun (LinearMap.congr_fun hMul0 ![1, 0]) ![0, 1]) 1
    simp [A, T] at h

section AlphaTwist
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

/-- The `α²`-twisted action `ρ^α(x) = ρ(α² x)` of a Hom-pre-Malcev algebra `A` on `V`. -/
def alphaTwistedAction (A : HomPreMalcevAlgebra R M) (ρ : M →ₗ[R] Module.End R V) :
    M →ₗ[R] Module.End R V := ρ.comp (A.twist ∘ₗ A.twist)
/-- Definitional unfolding of `HomPreMalcev.alphaTwistedAction`. -/
theorem alphaTwistedAction_def (A : HomPreMalcevAlgebra R M) (ρ : M →ₗ[R] Module.End R V) :
    alphaTwistedAction A ρ = ρ.comp (A.twist ∘ₗ A.twist) := by rfl
/-- Evaluation formula `alphaTwistedAction A ρ x = ρ (A.twist (A.twist x))`. -/
@[simp, grind =] theorem alphaTwistedAction_apply (A : HomPreMalcevAlgebra R M)
    (ρ : M →ₗ[R] Module.End R V) (x : M) :
    alphaTwistedAction A ρ x = ρ (A.twist (A.twist x)) := by rfl

/-- Difference compatibility `alphaTwistedAction A (l - r) = alphaTwistedAction A l -
alphaTwistedAction A r`. -/
theorem alphaTwistedAction_sub (A : HomPreMalcevAlgebra R M) (l r : M →ₗ[R] Module.End R V) :
    alphaTwistedAction A (l - r) = alphaTwistedAction A l - alphaTwistedAction A r := by
  ext x a; simp

/-- Twisting both actions `(l, r)` of a bimodule `(V, l, r, β)` over multiplicative `A` by `α²`
yields a bimodule `(V, l^α, r^α, β)` of `A`. -/
theorem IsBimodule.alphaTwisted {A : HomPreMalcevAlgebra R M} (hMult : A.IsMultiplicative)
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} (h : IsBimodule A l r β) :
    IsBimodule A (alphaTwistedAction A l) (alphaTwistedAction A r) β := by
  have hm := HomPreMalcevAlgebra.isMultiplicative_iff.mp hMult
  have hm2 (u v : M) : A.twist (A.twist (A.mul u v)) =
      A.mul (A.twist (A.twist u)) (A.twist (A.twist v)) := by rw [hm, hm]
  have hmc2 (u v : M) : A.twist (A.twist (A.toHomAlgebra.commutator u v)) =
      A.toHomAlgebra.commutator (A.twist (A.twist u)) (A.twist (A.twist v)) := by
    rw [hMult.twist_commutator, hMult.twist_commutator]
  rw [isBimodule_iff, ← alphaTwistedAction_sub]
  refine ⟨fun x ↦ h.intertwine_left (A.twist (A.twist x)),
    fun x ↦ h.intertwine_right (A.twist (A.twist x)),
    fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simpa only [alphaTwistedAction_apply, hm2, hmc2, hm] using
      h.rep2 (A.twist (A.twist x)) (A.twist (A.twist y)) (A.twist (A.twist z))
  · simpa only [alphaTwistedAction_apply, hm2, hmc2, hm] using
      h.rep3 (A.twist (A.twist x)) (A.twist (A.twist y)) (A.twist (A.twist z))
  · simpa only [alphaTwistedAction_apply, hm2, hmc2, hm] using
      h.rep4 (A.twist (A.twist x)) (A.twist (A.twist y)) (A.twist (A.twist z))
  · simpa only [alphaTwistedAction_apply, hm2, hmc2, hm] using
      h.rep5 (A.twist (A.twist x)) (A.twist (A.twist y)) (A.twist (A.twist z))

/-- For a bimodule `(V, l, r, β)` over multiplicative `A`, `(V, l^α, β)` is a representation of
`A.toHomBracketAlgebra`. -/
theorem IsBimodule.isRepresentation_alphaTwisted_left {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsBimodule A l r β) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra (alphaTwistedAction A l) β :=
  (h.alphaTwisted hMult).isRepresentation_left

/-- For a bimodule `(V, l, r, β)` over multiplicative `A`, `(V, l^α - r^α, β)` is a representation
of `A.toHomBracketAlgebra`. -/
theorem IsBimodule.isRepresentation_alphaTwisted_sub {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsBimodule A l r β) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra
      (alphaTwistedAction A l - alphaTwistedAction A r) β :=
  (h.alphaTwisted hMult).isRepresentation_sub hMult

/-- For a bimodule `(V, l, r, β)` over multiplicative `A`, both `(V, l^α, β)` and
`(V, l^α - r^α, β)` are representations of `A.toHomBracketAlgebra`. -/
theorem IsBimodule.isRepresentation_alphaTwisted_left_and_sub {A : HomPreMalcevAlgebra R M}
    (hMult : A.IsMultiplicative) {l r : M →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsBimodule A l r β) :
    HomMalcev.IsRepresentation A.toHomBracketAlgebra (alphaTwistedAction A l) β ∧
      HomMalcev.IsRepresentation A.toHomBracketAlgebra
        (alphaTwistedAction A l - alphaTwistedAction A r) β :=
  ⟨h.isRepresentation_alphaTwisted_left hMult, h.isRepresentation_alphaTwisted_sub hMult⟩
end AlphaTwist
end HomPreMalcev
end Papers.arxiv_2205_03762
end
