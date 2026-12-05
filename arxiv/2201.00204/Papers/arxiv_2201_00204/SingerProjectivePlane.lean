module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goldwyn Millar, Michel Kulhandjian,
   Ayse Alaca, Saban Alaca, Claude D'Amours, Halim Yanikomeroglu, "Low-Density Spreading
   Design Based on an Algebraic Scheme for NOMA Systems", arXiv:2201.00204 (v1),
   https://arxiv.org/abs/2201.00204. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.Configuration.Desargues
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Papers.arxiv_2201_00204.ProjectivePlanesAndSinger

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Singer's Projective-Plane Realization on $P(\mathbb{F}_q^3)$ and $\mathbf{I}_{13}$

This module formalizes Section IV.B (lines 673–697, Theorem IV.1 and Eq. (3) ) of
Millar, Kulhandjian, A. Alaca, S. Alaca, D'Amours, and Yanikomeroglu, *Low-Density Spreading
Design Based on an Algebraic Scheme for NOMA Systems* (`arXiv:2201.00204v1`):

- **Singer's Theorem on $P(\mathbb{F}_q^3) =
  \mathrm{Projectivization}\ F\ (\mathrm{Fin}\ 3 \to F)$** (line 673): explicit point and line
  labellings `singerPointEquiv` and `singerLineEquiv` from $\mathbb{Z}/(q^2+q+1)\mathbb{Z}$ onto
  `Projectivization F (Fin 3 → F)`, proof that the submatrixed `Configuration.incidenceMatrix ℕ`
  equals `singerTraceIncidenceMatrix (Fintype.card F) α` (and `Matrix.circulant`), and sharp
  transitivity of `singerCollineation` on points and lines (line 695).
- **Explicit construction of $\mathbb{F}_{3^3} = \mathbb{F}_3[x]/\langle x^3 + 2x + 1\rangle$ and
  $\mathbf{I}_{13}$** (lines 680–697): irreducibility of $x^3 + 2x + 1$ over $\mathbb{F}_3$
  (`irreducible_f3PrimPoly`), coordinate field carrier `F27` with explicit ring isomorphism
  `f3QuotientEquivF27 : (Polynomial (ZMod 3) ⧸ Ideal.span {f3PrimPoly}) ≃+* F27` mapping `X` to
  `f27Alpha`, primitive generator `f27AlphaUnit` of order $26$, the 13-entry trace table
  `f27TracePow_table`, and the $13 \times 13$ incidence matrix `i13IncidenceMatrix` of
  $P(\mathbb{F}_3^3)$.

All results are proved under standard Lean axioms.

## Source correspondence

- `LDS_Algebraic_Letters.tex`, Section IV.B (lines 673–697).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_00204

open Finset

/-! ### Section IV.B (Part 1): Singer's Theorem on $P(\mathbb{F}_q^3)$ -/

section SingerProjectivePlane

private lemma card_base_gt_one {F : Type*} [Field F] [Fintype F] : 1 < Fintype.card F :=
  Fintype.one_lt_card

private lemma card_ext_eq_cube {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (b : Module.Basis (Fin 3) F E) :
    Fintype.card E = Fintype.card F ^ 3 := by
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]

private lemma card_ext_eq_mul_add_one {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (b : Module.Basis (Fin 3) F E) :
    Fintype.card E = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1) + 1 := by
  have h1 : 1 ≤ Fintype.card F := (card_base_gt_one (F := F)).le
  rw [card_ext_eq_cube b]; zify [h1]; ring

private lemma exists_ringChar_pow_card_base (F : Type*) [Field F] [Fintype F] :
    ∃ k : ℕ, Nat.Prime (ringChar F) ∧ 0 < k ∧ Fintype.card F = (ringChar F) ^ k := by
  rcases FiniteField.card F (ringChar F) with ⟨n, hp, hcard⟩
  have hpos : 0 < (n : ℕ) := by
    by_contra h0
    have hn0 : (n : ℕ) = 0 := by omega
    rw [hn0, pow_zero] at hcard
    have := card_base_gt_one (F := F); omega
  exact ⟨n, hp, hpos, hcard⟩

private lemma algebraMap_mem_traceSubfield {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (c : F) :
    algebraMap F E c ∈ traceSubfield E (Fintype.card F) := by
  rw [mem_traceSubfield, ← map_pow, FiniteField.pow_card]

private lemma exists_unique_algebraMap_galoisTrace {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (x : E) : ∃! c : F, algebraMap F E c = galoisTrace (Fintype.card F) x := by
  classical
  cases nonempty_fintype E
  rcases exists_ringChar_pow_card_base F with ⟨k, hp, _, hq_eq⟩
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  have hsub : univ.image (algebraMap F E) = traceSubfield E (Fintype.card F) :=
    eq_of_subset_of_card_le
      (fun y hy ↦ by rcases mem_image.mp hy with ⟨c, _, rfl⟩; exact algebraMap_mem_traceSubfield c)
      (by rw [card_image_of_injective _ (algebraMap F E).injective, card_univ,
            card_traceSubfield card_base_gt_one hord (card_ext_eq_mul_add_one b)])
  have hpow3 : x ^ (Fintype.card F ^ 3) = x := card_ext_eq_cube b ▸ FiniteField.pow_card x
  have hmem : galoisTrace (Fintype.card F) x ∈ traceSubfield E (Fintype.card F) := by
    rw [mem_traceSubfield, hq_eq] at *
    exact pow_q_galoisTrace (ringChar F) k (hq_eq ▸ hpow3)
  rcases mem_image.mp (hsub ▸ hmem) with ⟨c, _, hc⟩
  exact ⟨c, hc, fun c' hc' ↦ (algebraMap F E).injective (hc'.trans hc.symm)⟩

/-- Ground-field projection `galoisTraceBase b hord x : F` of `galoisTrace (Fintype.card F) x`,
characterized by `algebraMap F E (galoisTraceBase b hord x) = galoisTrace (Fintype.card F) x`. -/
noncomputable def galoisTraceBase {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (x : E) : F :=
  (exists_unique_algebraMap_galoisTrace b hord x).choose

@[simp, grind =]
lemma algebraMap_galoisTraceBase {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (x : E) :
    algebraMap F E (galoisTraceBase b hord x) = galoisTrace (Fintype.card F) x :=
  (exists_unique_algebraMap_galoisTrace b hord x).choose_spec.1

lemma galoisTraceBase_eq_zero_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (x : E) :
    galoisTraceBase b hord x = 0 ↔ galoisTrace (Fintype.card F) x = 0 := by
  rw [← map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective, algebraMap_galoisTraceBase]

private noncomputable def galoisTraceBaseLinear {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    E →ₗ[F] F where
  toFun := galoisTraceBase b hord
  map_add' x y := by
    apply (algebraMap F E).injective
    rcases exists_ringChar_pow_card_base F with ⟨k, hp, _, hq_eq⟩
    have : Fact (ringChar F).Prime := ⟨hp⟩
    have : CharP E (ringChar F) :=
      charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
    simp only [map_add, algebraMap_galoisTraceBase, hq_eq]
    exact galoisTrace_add (ringChar F) k x y
  map_smul' c x := by
    classical
    cases nonempty_fintype E
    apply (algebraMap F E).injective
    simp only [RingHom.id_apply, map_mul, algebraMap_galoisTraceBase, Algebra.smul_def]
    exact galoisTrace_smul_subfield (mem_traceSubfield.mp (algebraMap_mem_traceSubfield c)) x

private noncomputable def singerPointVec {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (b : Module.Basis (Fin 3) F E) (α : Eˣ)
    (i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) : Fin 3 → F :=
  b.equivFun ((α ^ i.val : Eˣ) : E)

private lemma singerPointVec_ne_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (b : Module.Basis (Fin 3) F E) (α : Eˣ)
    (i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    singerPointVec b α i ≠ 0 := fun h ↦
  Units.ne_zero (α ^ i.val) (b.equivFun.injective (h.trans (map_zero b.equivFun).symm))

/-- Point labelling `ZMod (q ^ 2 + q + 1) → Projectivization F (Fin 3 → F)` sending `i` to
`[b.equivFun (α ^ i.val)]` (Section IV.B, Theorem IV.1, line 673). -/
noncomputable def singerPoint {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (b : Module.Basis (Fin 3) F E) (α : Eˣ)
    (i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F (singerPointVec b α i) (singerPointVec_ne_zero b α i)

/-- Unfolding lemma for `singerPoint` in terms of `Projectivization.mk`. -/
lemma singerPoint_def {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (b : Module.Basis (Fin 3) F E) (α : Eˣ)
    (i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    singerPoint b α i = Projectivization.mk F (b.equivFun ((α ^ i.val : Eˣ) : E))
      (fun h ↦ Units.ne_zero (α ^ i.val)
        (b.equivFun.injective (h.trans (map_zero b.equivFun).symm))) := by
  rfl

lemma singerPoint_injective {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    Function.Injective (singerPoint b α) := by
  classical
  cases nonempty_fintype E
  intro i₁ i₂ heq
  rcases (Projectivization.mk_eq_mk_iff F _ _ _ _).mp heq with ⟨c, hc⟩
  have hvec := congrArg b.equivFun.symm hc
  dsimp only [singerPointVec] at hvec
  rw [Units.smul_def, map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    Algebra.smul_def] at hvec
  by_contra hne
  exact orbit_pow_ne_mul_of_ne (card_base_gt_one (F := F)) hord (card_ext_eq_mul_add_one b)
    (fun h ↦ hne h.symm) (algebraMap_mem_traceSubfield (c : F)) hvec.symm

/-- Explicit bijection `ZMod (q ^ 2 + q + 1) ≃ Projectivization F (Fin 3 → F)` on points of
$P(\mathbb{F}_q^3)$ induced by `α : Eˣ` (Theorem IV.1, line 673). -/
@[expose] noncomputable def singerPointEquiv {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    ZMod (Fintype.card F ^ 2 + Fintype.card F + 1) ≃ Projectivization F (Fin 3 → F) :=
  let : Fintype (Projectivization F (Fin 3 → F)) :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
      rw [Configuration.ofField.card_points_eq]; positivity))
  Equiv.ofBijective (singerPoint b α)
    ((Fintype.bijective_iff_injective_and_card (singerPoint b α)).mpr
      ⟨singerPoint_injective b hord, by
        rw [ZMod.card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Configuration.ofField.card_points_eq]⟩)

lemma singerPointEquiv_apply {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    singerPointEquiv b hord i = singerPoint b α i := rfl

private noncomputable def singerLineVec {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (j : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) : Fin 3 → F :=
  fun m ↦ galoisTraceBase b hord (((α ^ (-j).val : Eˣ) : E) * b m)

private lemma dotProduct_singerLineVec {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (j : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) (x : E) :
    b.equivFun x ⬝ᵥ singerLineVec b hord j =
      galoisTraceBase b hord (((α ^ (-j).val : Eˣ) : E) * x) := by
  simp only [dotProduct, singerLineVec, Module.Basis.equivFun_apply]
  have hlin : ∀ m : Fin 3,
      b.repr x m * galoisTraceBase b hord (((α ^ (-j).val : Eˣ) : E) * b m) =
      galoisTraceBaseLinear b hord (((α ^ (-j).val : Eˣ) : E) * (b.repr x m • b m)) := fun m ↦ by
    rw [mul_smul_comm, map_smul, smul_eq_mul]; rfl
  simp_rw [hlin, ← map_sum, ← mul_sum, b.sum_repr]; rfl

private lemma singerLineVec_ne_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (j : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    singerLineVec b hord j ≠ 0 := by
  classical
  cases nonempty_fintype E
  intro h
  have hm : 1 < Fintype.card F ^ 2 + Fintype.card F + 1 := by
    have := card_base_gt_one (F := F); nlinarith
  rcases exists_galoisTrace_ne_zero (card_base_gt_one (F := F)) hm hord (card_ext_eq_cube b) with
    ⟨x₀, hx₀⟩
  have hdot := dotProduct_singerLineVec b hord j (((α ^ (-j).val)⁻¹ : Eˣ) * x₀)
  rw [h, dotProduct_zero, eq_comm, galoisTraceBase_eq_zero_iff, ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul] at hdot
  exact hx₀ hdot

/-- Line labelling `ZMod (q ^ 2 + q + 1) → Projectivization F (Fin 3 → F)` sending `j` to the dual
projective line `{[b.equivFun x] | Tr_{E/F}(α^(-j) * x) = 0}` (Theorem IV.1, line 673). -/
noncomputable def singerLine {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (j : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) : Projectivization F (Fin 3 → F) :=
  Projectivization.mk F (singerLineVec b hord j) (singerLineVec_ne_zero b hord j)

lemma singerLine_injective {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    Function.Injective (singerLine b hord) := by
  classical
  cases nonempty_fintype E
  intro j₁ j₂ heq
  rcases (Projectivization.mk_eq_mk_iff F _ _ _ _).mp heq with ⟨c, hc⟩
  set d := ((α ^ (-j₁).val : Eˣ) : E) - algebraMap F E (c : F) * ((α ^ (-j₂).val : Eˣ) : E)
  have hdiff : d = 0 := by
    by_contra hd0
    have hm : 1 < Fintype.card F ^ 2 + Fintype.card F + 1 := by
      have := card_base_gt_one (F := F); nlinarith
    rcases exists_galoisTrace_ne_zero (card_base_gt_one (F := F)) hm hord (card_ext_eq_cube b) with
      ⟨x₀, hx₀⟩
    have hdot₁ := dotProduct_singerLineVec b hord j₁ (d⁻¹ * x₀)
    have hdot₂ := dotProduct_singerLineVec b hord j₂ (d⁻¹ * x₀)
    have hsub_zero : galoisTraceBase b hord (d * (d⁻¹ * x₀)) = 0 := by
      have h1 : galoisTraceBase b hord
          (((α ^ (-j₁).val : Eˣ) : E) * (d⁻¹ * x₀) -
            (c : F) • (((α ^ (-j₂).val : Eˣ) : E) * (d⁻¹ * x₀))) =
          galoisTraceBase b hord (((α ^ (-j₁).val : Eˣ) : E) * (d⁻¹ * x₀)) -
            (c : F) * galoisTraceBase b hord (((α ^ (-j₂).val : Eˣ) : E) * (d⁻¹ * x₀)) := by
        have h1' := (galoisTraceBaseLinear b hord).map_sub
          (((α ^ (-j₁).val : Eˣ) : E) * (d⁻¹ * x₀))
          ((c : F) • (((α ^ (-j₂).val : Eˣ) : E) * (d⁻¹ * x₀)))
        rw [(galoisTraceBaseLinear b hord).map_smul, smul_eq_mul] at h1'
        exact h1'
      have harg : d * (d⁻¹ * x₀) = ((α ^ (-j₁).val : Eˣ) : E) * (d⁻¹ * x₀) -
          (c : F) • (((α ^ (-j₂).val : Eˣ) : E) * (d⁻¹ * x₀)) := by
        simp only [d, Algebra.smul_def]; ring
      rw [harg, h1, ← hdot₁, ← hdot₂, ← hc, dotProduct_smul, Units.smul_def, smul_eq_mul, sub_self]
    rw [galoisTraceBase_eq_zero_iff, mul_inv_cancel_left₀ hd0] at hsub_zero
    exact hx₀ hsub_zero
  by_contra hne
  exact orbit_pow_ne_mul_of_ne (card_base_gt_one (F := F)) hord (card_ext_eq_mul_add_one b)
    (fun h ↦ hne (neg_injective h.symm)) (algebraMap_mem_traceSubfield (c : F))
    (sub_eq_zero.mp hdiff)

/-- Explicit bijection `ZMod (q ^ 2 + q + 1) ≃ Projectivization F (Fin 3 → F)` on lines of
$P(\mathbb{F}_q^3)$ induced by `α : Eˣ` (Theorem IV.1, line 673). -/
@[expose] noncomputable def singerLineEquiv {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    ZMod (Fintype.card F ^ 2 + Fintype.card F + 1) ≃ Projectivization F (Fin 3 → F) :=
  let : Fintype (Projectivization F (Fin 3 → F)) :=
    @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
      rw [Configuration.ofField.card_points_eq]; positivity))
  Equiv.ofBijective (singerLine b hord)
    ((Fintype.bijective_iff_injective_and_card (singerLine b hord)).mpr
      ⟨singerLine_injective b hord, by
        rw [ZMod.card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Configuration.ofField.card_points_eq]⟩)

lemma singerLineEquiv_apply {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (j : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    singerLineEquiv b hord j = singerLine b hord j := rfl

/-- Incidence characterization in $P(\mathbb{F}_q^3)$: point `i` lies on line `j` iff
`i - j ∈ singerTraceSet (Fintype.card F) α` (Theorem IV.1, line 673). -/
@[simp, grind =]
theorem singerPointEquiv_mem_singerLineEquiv_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (i j : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    singerPointEquiv b hord i ∈ singerLineEquiv b hord j ↔
      i - j ∈ singerTraceSet (Fintype.card F) α := by
  classical
  cases nonempty_fintype E
  rw [singerPointEquiv_apply, singerLineEquiv_apply, singerPoint, singerLine,
    Configuration.ofField.mem_iff, Projectivization.orthogonal_mk,
    singerPointVec, dotProduct_singerLineVec, galoisTraceBase_eq_zero_iff, ← mem_traceKernel,
    mul_pow_mem_traceKernel_iff (card_base_gt_one (F := F)) hord (-j) i, ← sub_eq_add_neg]

/-- Under `singerPointEquiv` and `singerLineEquiv`, the incidence matrix of $P(\mathbb{F}_q^3)$
equals `singerTraceIncidenceMatrix (Fintype.card F) α` (Theorem IV.1, line 673). -/
theorem incidenceMatrix_submatrix_singerEquiv_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (Configuration.incidenceMatrix ℕ (Projectivization F (Fin 3 → F))
        (Projectivization F (Fin 3 → F))).submatrix
        (singerPointEquiv b hord) (singerLineEquiv b hord) =
      singerTraceIncidenceMatrix (Fintype.card F) α := by
  classical
  ext i j
  simp only [Matrix.submatrix_apply, Configuration.incidenceMatrix_apply,
    singerTraceIncidenceMatrix_def, circulantIncidenceMatrix_apply,
    singerPointEquiv_mem_singerLineEquiv_iff]

private noncomputable def mulPowLinearEquiv {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (b : Module.Basis (Fin 3) F E) (α : Eˣ)
    (d : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
  b.equivFun.symm.trans
    (({ toFun := fun x ↦ ((α ^ d.val : Eˣ) : E) * x
        invFun := fun x ↦ ((α ^ d.val)⁻¹ : Eˣ) * x
        left_inv := fun x ↦ by
          dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        right_inv := fun x ↦ by
          dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        map_add' := mul_add _
        map_smul' := fun c x ↦ by simp only [RingHom.id_apply, Algebra.smul_def]; ring } :
        E ≃ₗ[F] E).trans b.equivFun)

private noncomputable def singerCollineationMatrix {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (b : Module.Basis (Fin 3) F E) (α : Eˣ)
    (d : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    Matrix.GeneralLinearGroup (Fin 3) F where
  val := LinearMap.toMatrix' (mulPowLinearEquiv b α d).toLinearMap
  inv := LinearMap.toMatrix' (mulPowLinearEquiv b α d).symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]

/-- The cyclic Singer collineation of $P(\mathbb{F}_q^3)$ induced by multiplication by $\alpha^d$
(Section IV.B, line 695). -/
noncomputable def singerCollineation {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (b : Module.Basis (Fin 3) F E) (α : Eˣ)
    (d : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    Configuration.Collineation (Projectivization F (Fin 3 → F)) (Projectivization F (Fin 3 → F)) :=
  Configuration.ofField.collineationOfMatrix (singerCollineationMatrix b α d)

/-- `singerCollineation b α d` shifts point label `i` to `i + d`. -/
theorem singerCollineation_pointEquiv_singerPointEquiv {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (d i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (singerCollineation b α d).pointEquiv (singerPointEquiv b hord i) =
      singerPointEquiv b hord (i + d) := by
  classical
  cases nonempty_fintype E
  let q := Fintype.card F; let m := q ^ 2 + q + 1; let r := (ZMod.val i + ZMod.val d) / m
  have hdiv : ZMod.val d + ZMod.val i = r * m + ZMod.val (i + d) := by
    rw [add_comm (ZMod.val d), ZMod.val_add, mul_comm r m]
    exact (Nat.div_add_mod (ZMod.val i + ZMod.val d) m).symm
  have hcK : ((α ^ (r * m) : Eˣ) : E) ∈ traceSubfield E q :=
    (pow_mem_traceSubfield_iff_dvd (card_base_gt_one (F := F)) hord (r * m)).mpr
      (dvd_mul_left m r)
  have hsub : univ.image (algebraMap F E) = traceSubfield E q :=
    eq_of_subset_of_card_le
      (fun y hy ↦ by rcases mem_image.mp hy with ⟨c, _, rfl⟩; exact algebraMap_mem_traceSubfield c)
      (by rw [card_image_of_injective _ (algebraMap F E).injective, card_univ,
            card_traceSubfield (card_base_gt_one (F := F)) hord (card_ext_eq_mul_add_one b)])
  rcases mem_image.mp (hsub ▸ hcK) with ⟨c, _, hc⟩
  have hc0 : c ≠ 0 := fun h0 ↦ Units.ne_zero (α ^ (r * m)) (by rw [← hc, h0, map_zero])
  rw [singerPointEquiv_apply, singerPointEquiv_apply, singerPoint, singerPoint,
    singerCollineation, Configuration.ofField.collineationOfMatrix_pointEquiv_mk]
  refine (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨Units.mk0 c hc0, ?_⟩
  have hmulVec : (singerCollineationMatrix b α d).val.mulVec (singerPointVec b α i) =
      mulPowLinearEquiv b α d (singerPointVec b α i) := by
    rw [← Matrix.toLin'_apply]
    exact LinearMap.congr_fun (Matrix.toLin'_toMatrix' (mulPowLinearEquiv b α d).toLinearMap) _
  rw [hmulVec, Units.smul_def, Units.val_mk0]
  apply b.equivFun.symm.injective
  dsimp only [mulPowLinearEquiv, singerPointVec, LinearEquiv.trans_apply, LinearEquiv.coe_mk]
  rw [map_smul, b.equivFun.symm_apply_apply, b.equivFun.symm_apply_apply, Algebra.smul_def, hc,
    ← Units.val_mul, ← pow_add, ← hdiv, pow_add, Units.val_mul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, b.equivFun.symm_apply_apply]

/-- `singerCollineation b α d` shifts line label `j` to `j + d`. -/
theorem singerCollineation_lineEquiv_singerLineEquiv {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (d j : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (singerCollineation b α d).lineEquiv (singerLineEquiv b hord j) =
      singerLineEquiv b hord (j + d) := by
  classical
  cases nonempty_fintype E
  let _ := Configuration.ofField.projectivePlane F
  rcases exists_ringChar_pow_card_base F with ⟨k, hp, hk, hq_eq⟩
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  have hgt1 : 1 < #(singerTraceSet (Fintype.card F) α) := by
    rw [card_singerTraceSet (ringChar F) hk hq_eq hord (card_ext_eq_cube b)]
    have := card_base_gt_one (F := F); omega
  rcases Finset.one_lt_card.mp hgt1 with ⟨r₁, _, r₂, _, hrne⟩
  set p₁ := singerPointEquiv b hord (r₁ + (j + d))
  set p₂ := singerPointEquiv b hord (r₂ + (j + d))
  have hpne : p₁ ≠ p₂ := fun h ↦ hrne (add_right_cancel ((singerPointEquiv b hord).injective h))
  have hmem_iff : ∀ i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1),
      singerPointEquiv b hord i ∈
        (singerCollineation b α d).lineEquiv (singerLineEquiv b hord j) ↔
        singerPointEquiv b hord i ∈ singerLineEquiv b hord (j + d) := fun i ↦ by
    have hpt : singerPointEquiv b hord i =
        (singerCollineation b α d).pointEquiv (singerPointEquiv b hord (i - d)) := by
      rw [singerCollineation_pointEquiv_singerPointEquiv, sub_add_cancel]
    conv_lhs => rw [hpt]
    rw [(singerCollineation b α d).mem_iff, singerPointEquiv_mem_singerLineEquiv_iff,
      singerPointEquiv_mem_singerLineEquiv_iff, sub_sub, add_comm d j]
  have hp₁_mem : p₁ ∈ (singerCollineation b α d).lineEquiv (singerLineEquiv b hord j) :=
    (hmem_iff _).mpr ((singerPointEquiv_mem_singerLineEquiv_iff b hord _ _).mpr
      (by rwa [add_sub_cancel_right]))
  have hp₂_mem : p₂ ∈ (singerCollineation b α d).lineEquiv (singerLineEquiv b hord j) :=
    (hmem_iff _).mpr ((singerPointEquiv_mem_singerLineEquiv_iff b hord _ _).mpr
      (by rwa [add_sub_cancel_right]))
  have hp₁_mem' : p₁ ∈ singerLineEquiv b hord (j + d) :=
    (singerPointEquiv_mem_singerLineEquiv_iff b hord _ _).mpr (by rwa [add_sub_cancel_right])
  have hp₂_mem' : p₂ ∈ singerLineEquiv b hord (j + d) :=
    (singerPointEquiv_mem_singerLineEquiv_iff b hord _ _).mpr (by rwa [add_sub_cancel_right])
  obtain ⟨_, _, huniq⟩ := Configuration.HasLines.existsUnique_line
    (P := Projectivization F (Fin 3 → F)) (L := Projectivization F (Fin 3 → F)) p₁ p₂ hpne
  exact (huniq _ ⟨hp₁_mem, hp₂_mem⟩).trans (huniq _ ⟨hp₁_mem', hp₂_mem'⟩).symm

/-- Sharp transitivity of the cyclic Singer action on points of $P(\mathbb{F}_q^3)$
(Section IV.B, line 695). -/
theorem singerCollineation_point_sharplyTransitive {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (p₁ p₂ : Projectivization F (Fin 3 → F)) :
    ∃! d : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1),
      (singerCollineation b α d).pointEquiv p₁ = p₂ := by
  let eP := singerPointEquiv b hord
  refine ⟨eP.symm p₂ - eP.symm p₁, ?_, fun d hd ↦ ?_⟩
  · dsimp only
    conv_lhs => arg 2; rw [← (singerPointEquiv b hord).apply_symm_apply p₁]
    dsimp only [eP]
    rw [singerCollineation_pointEquiv_singerPointEquiv, add_sub_cancel,
      (singerPointEquiv b hord).apply_symm_apply]
  · have h1 : eP (eP.symm p₁ + d) = eP (eP.symm p₂) := by
      dsimp only [eP]
      rw [← singerCollineation_pointEquiv_singerPointEquiv,
        (singerPointEquiv b hord).apply_symm_apply, hd, (singerPointEquiv b hord).apply_symm_apply]
    exact eq_sub_of_add_eq' (eP.injective h1)

/-- Sharp transitivity of the cyclic Singer action on lines (hyperplanes) of $P(\mathbb{F}_q^3)$
(Section IV.B, line 695). -/
theorem singerCollineation_line_sharplyTransitive {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (l₁ l₂ : Projectivization F (Fin 3 → F)) :
    ∃! d : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1),
      (singerCollineation b α d).lineEquiv l₁ = l₂ := by
  let eL := singerLineEquiv b hord
  refine ⟨eL.symm l₂ - eL.symm l₁, ?_, fun d hd ↦ ?_⟩
  · dsimp only
    conv_lhs => arg 2; rw [← (singerLineEquiv b hord).apply_symm_apply l₁]
    dsimp only [eL]
    rw [singerCollineation_lineEquiv_singerLineEquiv, add_sub_cancel,
      (singerLineEquiv b hord).apply_symm_apply]
  · have h1 : eL (eL.symm l₁ + d) = eL (eL.symm l₂) := by
      dsimp only [eL]
      rw [← singerCollineation_lineEquiv_singerLineEquiv,
        (singerLineEquiv b hord).apply_symm_apply, hd, (singerLineEquiv b hord).apply_symm_apply]
    exact eq_sub_of_add_eq' (eL.injective h1)

/-- **Theorem IV.1 (Singer's Theorem on $P(\mathbb{F}_q^3)$)** (line 673): for any finite field
$F$ of order $q$, cubic extension $E/F$ with basis `b : Module.Basis (Fin 3) F E`, and generator
`α : Eˣ`, there exist labellings `eP, eL : ZMod (q^2 + q + 1) ≃ Projectivization F (Fin 3 → F)`
such that the permuted incidence matrix of $P(\mathbb{F}_q^3)$ is circulant, is a projective
plane incidence matrix of order $q$, and has first column `1` iff `galoisTrace q (α^i) = 0`. -/
theorem singer_theorem_projectivePlane {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    ∃ (eP eL : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1) ≃
        Projectivization F (Fin 3 → F)),
      let B := (Configuration.incidenceMatrix ℕ (Projectivization F (Fin 3 → F))
        (Projectivization F (Fin 3 → F))).submatrix eP eL
      IsCirculantMatrix B ∧
        IsProjectivePlaneIncidenceMatrix (Fintype.card F) B ∧
        (∀ i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1),
          B i 0 = by
            classical
            exact if galoisTrace (Fintype.card F) ((α ^ i.val : Eˣ) : E) = 0 then 1 else 0) := by
  classical
  cases nonempty_fintype E
  rcases exists_ringChar_pow_card_base F with ⟨k, hp, hk, hq_eq⟩
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  refine ⟨singerPointEquiv b hord, singerLineEquiv b hord, ?_⟩
  dsimp only; rw [incidenceMatrix_submatrix_singerEquiv_eq b hord]
  exact singer_theorem_circulant_incidenceMatrix (ringChar F) hk hq_eq hord (card_ext_eq_cube b)

end SingerProjectivePlane

/-! ### Section IV.B (Part 2): $\mathbb{F}_{3^3} =
  \mathbb{F}_3[x]/\langle x^3 + 2x + 1\rangle$ and $\mathbf{I}_{13}$ -/

/-- The primitive cubic polynomial $x^3 + 2x + 1 \in \mathbb{F}_3[x]$ (Section IV.B, line 695). -/
@[expose] noncomputable def f3PrimPoly : Polynomial (ZMod 3) :=
  Polynomial.X ^ 3 + 2 * Polynomial.X + 1

@[simp, grind =]
lemma eval_f3PrimPoly (x : ZMod 3) : f3PrimPoly.eval x = x ^ 3 + 2 * x + 1 := by
  simp [f3PrimPoly]

theorem eval_f3PrimPoly_ne_zero (x : ZMod 3) : f3PrimPoly.eval x ≠ 0 := by
  rw [eval_f3PrimPoly]; revert x; decide

private lemma coeff_f3PrimPoly_three : f3PrimPoly.coeff 3 = 1 := by
  have h2 : ((2 : Polynomial (ZMod 3)) * Polynomial.X).coeff 3 = 0 := by
    rw [← map_ofNat Polynomial.C 2, Polynomial.coeff_C_mul, Polynomial.coeff_X]; simp
  simp [f3PrimPoly, h2, Polynomial.coeff_X_pow, Polynomial.coeff_one]

private lemma coeff_f3PrimPoly_of_gt_three {n : ℕ} (hn : 3 < n) : f3PrimPoly.coeff n = 0 := by
  have h2 : ((2 : Polynomial (ZMod 3)) * Polynomial.X).coeff n = 0 := by
    rw [← map_ofNat Polynomial.C 2, Polynomial.coeff_C_mul, Polynomial.coeff_X]; simp [show 1 ≠
      n by omega]
  simp [f3PrimPoly, h2, Polynomial.coeff_X_pow, Polynomial.coeff_one, show n ≠ 3 by omega,
    show n ≠ 0 by omega]

private lemma f3PrimPoly_ne_zero : f3PrimPoly ≠ 0 := fun h ↦ by
  have h3 := coeff_f3PrimPoly_three; rw [h, Polynomial.coeff_zero] at h3; exact zero_ne_one h3

@[simp, grind =]
lemma natDegree_f3PrimPoly : f3PrimPoly.natDegree = 3 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_f3PrimPoly_of_gt_three hn)
    (coeff_f3PrimPoly_three ▸ one_ne_zero)

/-- Irreducibility of $x^3 + 2x + 1$ over $\mathbb{F}_3$ (Section IV.B, line 695). -/
theorem irreducible_f3PrimPoly : Irreducible f3PrimPoly := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine Irreducible.mk (fun hu ↦ by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [natDegree_f3PrimPoly] at hdeg; omega)
    fun a b hab ↦ ?_
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact f3PrimPoly_ne_zero hab
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact f3PrimPoly_ne_zero hab
  have hdeg : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, natDegree_f3PrimPoly]
  rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0 ∨ a.natDegree = 1 ∨ b.natDegree = 1) with
    ha_deg | hb_deg | ha_deg | hb_deg
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
    exact (IsUnit.mk0 (a.coeff 0) fun hc ↦ ha0 <| by
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, hc, map_zero]).map Polynomial.C
  · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
    exact (IsUnit.mk0 (b.coeff 0) fun hc ↦ hb0 <| by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, hc, map_zero]).map Polynomial.C
  · exfalso
    have hc1 : a.coeff 1 ≠ 0 := ha_deg ▸ Polynomial.leadingCoeff_ne_zero.mpr ha0
    let r : ZMod 3 := -(a.coeff 0) * (a.coeff 1)⁻¹
    have ha_eval : a.eval r = 0 := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one ha_deg.le]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
      calc a.coeff 1 * (-a.coeff 0 * (a.coeff 1)⁻¹) + a.coeff 0
          = -a.coeff 0 * (a.coeff 1 * (a.coeff 1)⁻¹) + a.coeff 0 := by ring
        _ = -a.coeff 0 * 1 + a.coeff 0 := by rw [mul_inv_cancel₀ hc1]
        _ = 0 := by ring
    exact eval_f3PrimPoly_ne_zero r (by rw [hab, Polynomial.eval_mul, ha_eval, zero_mul])
  · exfalso
    have hc1 : b.coeff 1 ≠ 0 := hb_deg ▸ Polynomial.leadingCoeff_ne_zero.mpr hb0
    let r : ZMod 3 := -(b.coeff 0) * (b.coeff 1)⁻¹
    have hb_eval : b.eval r = 0 := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hb_deg.le]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
      calc b.coeff 1 * (-b.coeff 0 * (b.coeff 1)⁻¹) + b.coeff 0
          = -b.coeff 0 * (b.coeff 1 * (b.coeff 1)⁻¹) + b.coeff 0 := by ring
        _ = -b.coeff 0 * 1 + b.coeff 0 := by rw [mul_inv_cancel₀ hc1]
        _ = 0 := by ring
    exact eval_f3PrimPoly_ne_zero r (by rw [hab, Polynomial.eval_mul, hb_eval, mul_zero])

/-- Explicit coordinate carrier for
$\mathbb{F}_{3^3} = \mathbb{F}_3[x]/\langle x^3 + 2x + 1\rangle$, where `⟨c0, c1, c2⟩` represents
$c_0 + c_1 \alpha + c_2 \alpha^2$ with $\alpha^3 = \alpha + 2$ (Section IV.B, lines 695–697). -/
@[ext]
structure F27 where
  /-- Constant coefficient $c_0 \in \mathbb{F}_3$. -/
  c0 : ZMod 3
  /-- Linear coefficient $c_1 \in \mathbb{F}_3$ of $\alpha$. -/
  c1 : ZMod 3
  /-- Quadratic coefficient $c_2 \in \mathbb{F}_3$ of $\alpha^2$. -/
  c2 : ZMod 3
  deriving DecidableEq, Repr

/-- Equivalence between `F27` and `(ZMod 3 × ZMod 3) × ZMod 3`. -/
def f27EquivProd : F27 ≃ (ZMod 3 × ZMod 3) × ZMod 3 where
  toFun x := ((x.c0, x.c1), x.c2)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

instance instFintypeF27 : Fintype F27 :=
  Fintype.ofEquiv ((ZMod 3 × ZMod 3) × ZMod 3) f27EquivProd.symm

@[simp, grind =]
theorem card_f27 : Fintype.card F27 = 27 := by decide

instance : Zero F27 := ⟨⟨0, 0, 0⟩⟩
instance : One F27 := ⟨⟨1, 0, 0⟩⟩
instance : Add F27 := ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg F27 := ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub F27 := ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Mul F27 :=
  ⟨fun a b ↦
    ⟨a.c0 * b.c0 + 2 * a.c2 * b.c1 + 2 * a.c1 * b.c2,
     a.c1 * b.c0 + a.c0 * b.c1 + a.c2 * b.c1 + a.c1 * b.c2 + 2 * a.c2 * b.c2,
     a.c2 * b.c0 + a.c1 * b.c1 + a.c0 * b.c2 + a.c2 * b.c2⟩⟩

@[simp] private lemma f27_zero_c0 : (0 : F27).c0 = 0 := rfl
@[simp] private lemma f27_zero_c1 : (0 : F27).c1 = 0 := rfl
@[simp] private lemma f27_zero_c2 : (0 : F27).c2 = 0 := rfl
@[simp] private lemma f27_one_c0 : (1 : F27).c0 = 1 := rfl
@[simp] private lemma f27_one_c1 : (1 : F27).c1 = 0 := rfl
@[simp] private lemma f27_one_c2 : (1 : F27).c2 = 0 := rfl
@[simp] private lemma f27_add_c0 (a b : F27) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private lemma f27_add_c1 (a b : F27) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private lemma f27_add_c2 (a b : F27) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] private lemma f27_mul_c0 (a b : F27) :
    (a * b).c0 = a.c0 * b.c0 + 2 * a.c2 * b.c1 + 2 * a.c1 * b.c2 := rfl
@[simp] private lemma f27_mul_c1 (a b : F27) :
    (a * b).c1 = a.c1 * b.c0 + a.c0 * b.c1 + a.c2 * b.c1 + a.c1 * b.c2 + 2 * a.c2 * b.c2 := rfl
@[simp] private lemma f27_mul_c2 (a b : F27) :
    (a * b).c2 = a.c2 * b.c0 + a.c1 * b.c1 + a.c0 * b.c2 + a.c2 * b.c2 := rfl

instance instCommRingF27 : CommRing F27 where
  zero := 0; one := 1; add := (· + ·); neg := Neg.neg; sub := Sub.sub; mul := (· * ·)
  nsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2⟩
  zsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2⟩
  natCast n := ⟨(n : ZMod 3), 0, 0⟩
  intCast n := ⟨(n : ZMod 3), 0, 0⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  add_comm a b := by ext <;> exact add_comm _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero a := by ext <;> exact zero_smul ℕ _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ n
  zsmul_zero' a := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := F27.ext (Int.cast_natCast n) rfl rfl
  intCast_negSucc n := F27.ext (Int.cast_negSucc n) neg_zero.symm neg_zero.symm
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring

/-- Multiplicative inverse $x^{25}$ in `F27` computed by repeated squaring. -/
@[expose] def f27Inv (x : F27) : F27 :=
  let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; let x16 := x8 * x8
  x * x8 * x16

lemma f27_mul_f27Inv (x : F27) (hx : x ≠ 0) : x * f27Inv x = 1 := by revert hx x; decide

instance instFieldF27 : Field F27 where
  inv := f27Inv
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := f27_mul_f27Inv
  inv_zero := by decide
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

instance instCharPF27 : CharP F27 3 where
  cast_eq_zero_iff n :=
    ⟨fun h ↦ (ZMod.natCast_eq_zero_iff n 3).mp (congrArg F27.c0 h),
     fun h ↦ F27.ext ((ZMod.natCast_eq_zero_iff n 3).mpr h) rfl rfl⟩

instance instAlgebraZModThreeF27 : Algebra (ZMod 3) F27 where
  algebraMap := ZMod.castHom dvd_rfl F27
  smul c x := ZMod.castHom dvd_rfl F27 c * x
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl

@[simp] private lemma algebraMap_zmodThree_f27 (c : ZMod 3) :
    algebraMap (ZMod 3) F27 c = ⟨c, 0, 0⟩ := by fin_cases c <;> decide

/-- The primitive element $\alpha = x + \langle x^3 + 2x + 1\rangle = \langle 0, 1, 0\rangle$ in
`F27` (Section IV.B, line 695). -/
@[expose] def f27Alpha : F27 := ⟨0, 1, 0⟩

theorem f27Alpha_root_primPoly : f27Alpha ^ 3 + 2 * f27Alpha + 1 = 0 := by decide

/-- The primitive generator $\alpha \in \mathbb{F}_{3^3}^\times$ as a unit `F27ˣ`. -/
@[expose] def f27AlphaUnit : F27ˣ where
  val := f27Alpha
  inv := ⟨1, 0, 2⟩
  val_inv := by decide
  inv_val := by decide

@[simp, grind =]
lemma coe_f27AlphaUnit : ((f27AlphaUnit : F27ˣ) : F27) = f27Alpha := rfl

private lemma f27Alpha_pow_4 : f27Alpha ^ 4 = ⟨0, 2, 1⟩ := by
  have h4 : (4 : ℕ) = 2 + 2 := rfl; rw [h4, pow_add, sq]; decide

private lemma f27Alpha_pow_13 : f27Alpha ^ 13 = ⟨2, 0, 0⟩ := by
  have h13 : (13 : ℕ) = 4 + 4 + 4 + 1 := rfl
  rw [h13, pow_add, pow_add, pow_add, pow_one, f27Alpha_pow_4]; decide

private lemma f27AlphaUnit_pow_26 : f27AlphaUnit ^ ((3 - 1) * (3 ^ 2 + 3 + 1)) = 1 := by
  apply Units.ext; have h26 : (3 - 1) * (3 ^ 2 + 3 + 1) = 13 + 13 := rfl
  rw [Units.val_pow_eq_pow_val, coe_f27AlphaUnit, h26, pow_add, f27Alpha_pow_13]; decide

/-- `f27AlphaUnit` has multiplicative order $26 = (3 - 1)(3^2 + 3 + 1)$ (line 695). -/
theorem orderOf_f27AlphaUnit : orderOf f27AlphaUnit = (3 - 1) * (3 ^ 2 + 3 + 1) := by
  refine orderOf_eq_of_pow_and_pow_div_prime f27AlphaUnit_pow_26 fun p hp hdvd ↦ ?_
  have hp_cases : p = 2 ∨ p = 13 := by
    rw [show (3 - 1) * (3 ^ 2 + 3 + 1) = 2 * 13 from rfl] at hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | h13
    · left; exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one
    · right; exact (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13 |>.resolve_left hp.ne_one
  rcases hp_cases with rfl | rfl
  · intro h; have hval := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, coe_f27AlphaUnit,
      show (3 - 1) * (3 ^ 2 + 3 + 1) / 2 = 13 from rfl, f27Alpha_pow_13] at hval
    revert hval; decide
  · intro h; have hval := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, coe_f27AlphaUnit,
      show (3 - 1) * (3 ^ 2 + 3 + 1) / 13 = 2 from rfl, sq] at hval
    revert hval; decide

private noncomputable def f3PolyEvalToF27 : Polynomial (ZMod 3) →+* F27 :=
  Polynomial.eval₂RingHom (algebraMap (ZMod 3) F27) f27Alpha

private lemma f3PolyEvalToF27_f3PrimPoly : f3PolyEvalToF27 f3PrimPoly = 0 := by
  simp only [f3PolyEvalToF27, f3PrimPoly, map_add, map_mul, map_pow, map_one, map_ofNat,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact f27Alpha_root_primPoly

private noncomputable def f3QuotientToF27 :
    (Polynomial (ZMod 3) ⧸ Ideal.span {f3PrimPoly}) →+* F27 :=
  Ideal.Quotient.lift (Ideal.span {f3PrimPoly}) f3PolyEvalToF27 fun a ha ↦ by
    rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
    rw [map_mul, f3PolyEvalToF27_f3PrimPoly, zero_mul]

/-- Explicit ring isomorphism $\mathbb{F}_3[x]/\langle x^3 + 2x + 1\rangle \simeq+* \mathbb{F}_{27}$
mapping $x + \langle x^3 + 2x + 1\rangle$ to `f27Alpha` (Section IV.B, line 695). -/
noncomputable def f3QuotientEquivF27 :
    (Polynomial (ZMod 3) ⧸ Ideal.span {f3PrimPoly}) ≃+* F27 := by
  have : Ideal.IsMaximal (Ideal.span {f3PrimPoly}) :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_f3PrimPoly
  let : Field (Polynomial (ZMod 3) ⧸ Ideal.span {f3PrimPoly}) := Ideal.Quotient.field _
  refine RingEquiv.ofBijective f3QuotientToF27 ⟨RingHom.injective f3QuotientToF27, fun y ↦ ?_⟩
  refine ⟨Ideal.Quotient.mk _ (Polynomial.C y.c0 + Polynomial.C y.c1 * Polynomial.X +
      Polynomial.C y.c2 * Polynomial.X ^ 2), ?_⟩
  simp only [f3QuotientToF27, Ideal.Quotient.lift_mk, f3PolyEvalToF27, map_add, map_mul, map_pow,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, algebraMap_zmodThree_f27]
  ext <;> simp [f27Alpha, sq]

@[simp, grind =]
theorem f3QuotientEquivF27_mk_X :
    f3QuotientEquivF27 (Ideal.Quotient.mk (Ideal.span {f3PrimPoly}) Polynomial.X) = f27Alpha := by
  simp [f3QuotientEquivF27, f3QuotientToF27, f3PolyEvalToF27]

/-- The Galois trace value $\mathrm{Tr}(\alpha^i) \in \mathbb{F}_3$ for $0 \le i \le 12$
(Section IV.B, line 697). -/
@[expose] def f27TracePow (i : Fin 13) : ZMod 3 :=
  (galoisTrace 3 (f27Alpha ^ i.val)).c0

theorem galoisTrace_f27Alpha_pow_eq (i : Fin 13) :
    galoisTrace 3 (f27Alpha ^ i.val) = ⟨f27TracePow i, 0, 0⟩ := by revert i; decide

/-- Verification of $\mathrm{Tr}(\alpha^0), \dots, \mathrm{Tr}(\alpha^{12})$ (line 697). -/
theorem f27TracePow_table :
    List.ofFn f27TracePow = [0, 0, 2, 0, 2, 1, 2, 2, 1, 0, 2, 2, 2] := by decide

/-- First-column support set `{0, 1, 3, 9}` in `ZMod 13` of $\mathbf{I}_{13}$ (Eq. (3)). -/
@[expose] def i13FirstColSet : Finset (ZMod 13) := {0, 1, 3, 9}

@[simp, grind =]
lemma mem_i13FirstColSet {x : ZMod 13} :
    x ∈ i13FirstColSet ↔ x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 9 := by simp [i13FirstColSet]

private lemma f27TracePow_eq_zero_iff (k : Fin 13) :
    f27TracePow k = 0 ↔ (k.val : ZMod 13) ∈ i13FirstColSet := by revert k; decide

theorem singerTraceSet_f27_eq_i13FirstColSet :
    singerTraceSet 3 f27AlphaUnit = i13FirstColSet := by
  ext i; rw [mem_singerTraceSet, Units.val_pow_eq_pow_val, coe_f27AlphaUnit]
  let k : Fin 13 := ⟨i.val, ZMod.val_lt i⟩
  rw [show f27Alpha ^ i.val = f27Alpha ^ k.val from rfl, galoisTrace_f27Alpha_pow_eq k, F27.ext_iff]
  simp only [f27_zero_c0, f27_zero_c1, f27_zero_c2, and_true]
  rw [f27TracePow_eq_zero_iff k, ZMod.natCast_zmod_val i]

/-- The $13 \times 13$ projective plane incidence matrix $\mathbf{I}_{13}$ for $P(\mathbb{F}_3^3)$
(Eq. (3) , lines 680–693). -/
@[expose] def i13IncidenceMatrix : Matrix (ZMod 13) (ZMod 13) ℕ :=
  circulantIncidenceMatrix i13FirstColSet

theorem singerTraceIncidenceMatrix_f27_eq_i13IncidenceMatrix :
    singerTraceIncidenceMatrix 3 f27AlphaUnit = i13IncidenceMatrix := by
  rw [singerTraceIncidenceMatrix_def, singerTraceSet_f27_eq_i13FirstColSet, i13IncidenceMatrix]

theorem isProjectivePlaneIncidenceMatrix_i13IncidenceMatrix :
    IsProjectivePlaneIncidenceMatrix 3 i13IncidenceMatrix := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine isProjectivePlaneIncidenceMatrix_circulantIncidenceMatrix (by decide) rfl ?_
  rw [← singerTraceSet_f27_eq_i13FirstColSet]
  exact isDifferenceSet_singerTraceSet 3 Nat.zero_lt_one (pow_one 3).symm
    orderOf_f27AlphaUnit card_f27

theorem i13IncidenceMatrix_col_zero :
    List.ofFn (fun i : Fin 13 ↦ i13IncidenceMatrix (i.val : ZMod 13) 0) =
      [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0] := by decide

theorem i13IncidenceMatrix_eq_table :
    List.ofFn (fun i : Fin 13 ↦
      List.ofFn (fun j : Fin 13 ↦ i13IncidenceMatrix (i.val : ZMod 13) (j.val : ZMod 13))) =
      [[1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
       [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
       [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0],
       [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0],
       [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0],
       [0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0],
       [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1]] := by decide

/-- Coordinate `ZMod 3`-basis `{1, α, α²}` of `F27`. -/
noncomputable def f27Basis : Module.Basis (Fin 3) (ZMod 3) F27 :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x.c0, x.c1, x.c2]
      invFun := fun v ↦ ⟨v 0, v 1, v 2⟩
      left_inv := fun x ↦ by cases x; rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun a b ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp [Algebra.smul_def] }

/-- Realization of $\mathbf{I}_{13}$ as the incidence matrix of $P(\mathbb{F}_3^3)$ under
`singerPointEquiv` and `singerLineEquiv` (Section IV.B, lines 680–697). -/
theorem i13_realizes_projectivePlane_zmodThree :
    (Configuration.incidenceMatrix ℕ (Projectivization (ZMod 3) (Fin 3 → ZMod 3))
        (Projectivization (ZMod 3) (Fin 3 → ZMod 3))).submatrix
      (singerPointEquiv f27Basis
        (orderOf_f27AlphaUnit : orderOf f27AlphaUnit =
          (Fintype.card (ZMod 3) - 1) * (Fintype.card (ZMod 3) ^ 2 + Fintype.card (ZMod 3) + 1)))
      (singerLineEquiv f27Basis
        (orderOf_f27AlphaUnit : orderOf f27AlphaUnit =
          (Fintype.card (ZMod 3) - 1) * (Fintype.card (ZMod 3) ^ 2 + Fintype.card (ZMod 3) + 1))) =
      i13IncidenceMatrix := by
  have hord26 : orderOf f27AlphaUnit =
      (Fintype.card (ZMod 3) - 1) * (Fintype.card (ZMod 3) ^ 2 + Fintype.card (ZMod 3) + 1) :=
    orderOf_f27AlphaUnit
  rw [incidenceMatrix_submatrix_singerEquiv_eq f27Basis hord26]
  exact singerTraceIncidenceMatrix_f27_eq_i13IncidenceMatrix

end Papers.arxiv_2201_00204
