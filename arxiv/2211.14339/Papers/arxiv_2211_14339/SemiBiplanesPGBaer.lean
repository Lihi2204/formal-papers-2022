module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2211_14339.GeneralBounds
public import Papers.arxiv_2211_14339.ProjectiveSpace
public import Papers.arxiv_2211_14339.SemiBiplanes
public import Papers.arxiv_2211_14339.SemiBiplanesPG

import PaperLib.Combinatorics.Configuration.BlockDesign
import PaperLib.Combinatorics.Configuration.LeviGraph
import PaperLib.Combinatorics.Domination.EdgeDomination
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_14339.SymmetricMatching

/-!
# Divisible Semi-Biplanes from Baer Involutions in `PG(2, q^2)`

Formalizes Case 3 of Section 6.3.2 of *Incidence-free sets and edge domination in incidence
graphs* (`arXiv:2211.14339v1`, `main.tex`, lines 1189–1242): the
Baer involution `(x₀, x₁, x₂) ↦ (x₀^q, x₁^q, x₂^q)` on `PG(2, F)` for `|F| = q ^ 2`
(`baerInvolution`), proof that its Hughes–Leonard–Wilson quotient is an
`sbp(q * (q ^ 3 - 1) / 2, q ^ 2)` (`isDivisibleSemiBiplane_baerInvolution`), and two-sided edge
domination bounds for `q ≥ 11` (`edgeDominationNumber_baerInvolution_bounds`).

## Main declarations

- **Baer involution**: `Papers.arxiv_2211_14339.baerFrobenius`,
  `Papers.arxiv_2211_14339.baerSemilinear`, `Papers.arxiv_2211_14339.baerInvolution`,
  `Papers.arxiv_2211_14339.baerInvolution_pointMap_mk`,
  `Papers.arxiv_2211_14339.baerInvolution_lineMap_lineOfPoint`.
- **Divisible semi-biplane and bounds**:
  `Papers.arxiv_2211_14339.isDivisibleSemiBiplane_baerInvolution`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_baerInvolution_bounds`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_baerInvolution_bounds_galoisField_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 6.3.2 Case 3 (lines 1189–1242).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph

/-! ### Case 3: Baer Involution Definition and Action -/

section BaerInvolutionDef

private lemma card_base_ge_two {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) : 2 ≤ q := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  by_contra h; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : q ≤ 1) with rfl | rfl <;>
    simp [hF] at h1

private lemma exists_prime_pow_of_card_sq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) :
    ∃ (p k : ℕ), p.Prime ∧ CharP F p ∧ 1 ≤ k ∧ q = p ^ k := by
  obtain ⟨p, hp_char, m, hp_prime, hcard_p⟩ := FiniteField.card' F
  obtain ⟨k, -, hq_pk⟩ := (Nat.dvd_prime_pow hp_prime).mp
    (hcard_p ▸ hF ▸ dvd_pow_self q two_ne_zero)
  have hq2 := card_base_ge_two hF
  refine ⟨p, k, hp_prime, hp_char, ?_, hq_pk⟩
  by_contra hk0; rw [show k = 0 by omega, pow_zero] at hq_pk; omega

/-- The `q`-power Frobenius involution `x ↦ x ^ q` on a finite field `F` of cardinality `q ^ 2`.
-/
def baerFrobenius (F : Type*) [Field F] [Fintype F] {q : ℕ} (hF : Fintype.card F = q ^ 2) :
    F →+* F where
  toFun x := x ^ q
  map_one' := one_pow q
  map_mul' x y := mul_pow x y q
  map_zero' := zero_pow (by have := card_base_ge_two hF; omega)
  map_add' x y := by
    obtain ⟨p, k, hp_prime, hp_char, -, hq_pk⟩ := exists_prime_pow_of_card_sq hF
    have : Fact p.Prime := ⟨hp_prime⟩
    exact hq_pk ▸ add_pow_char_pow (R := F) x y p k

/-- Evaluation of `baerFrobenius F hF`. -/
@[simp] lemma baerFrobenius_apply {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (x : F) : baerFrobenius F hF x = x ^ q := rfl

/-- `baerFrobenius F hF` is an involution. -/
lemma baerFrobenius_invol (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (x : F) :
    baerFrobenius F hF (baerFrobenius F hF x) = x := by
  rw [baerFrobenius_apply, baerFrobenius_apply, ← pow_mul, ← sq, ← hF, FiniteField.pow_card]

/-- The `baerFrobenius`-semilinear coordinate map `(x₀, x₁, x₂) ↦ (x₀^q, x₁^q, x₂^q)` on
`Fin 3 → F`. -/
def baerSemilinear (F : Type*) [Field F] [Fintype F] {q : ℕ} (hF : Fintype.card F = q ^ 2) :
    (Fin 3 → F) →ₛₗ[baerFrobenius F hF] (Fin 3 → F) where
  toFun v i := (v i) ^ q
  map_add' u v := by ext i; exact (baerFrobenius F hF).map_add (u i) (v i)
  map_smul' c v := by ext i; exact (baerFrobenius F hF).map_mul c (v i)

/-- Coordinate evaluation of `baerSemilinear F hF`. -/
@[simp] lemma baerSemilinear_apply {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (v : Fin 3 → F) (i : Fin 3) :
    baerSemilinear F hF v i = (v i) ^ q := rfl

/-- `baerSemilinear F hF` is an involution on `Fin 3 → F`. -/
lemma baerSemilinear_invol (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (v : Fin 3 → F) :
    baerSemilinear F hF (baerSemilinear F hF v) = v :=
  funext fun i ↦ baerFrobenius_invol F hF (v i)

/-- Dot-product semilinearity for `baerSemilinear F hF`. -/
lemma baerSemilinear_dot (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (v b : Fin 3 → F) :
    (∑ i : Fin 3, baerSemilinear F hF v i * baerSemilinear F hF b i) =
      baerFrobenius F hF (∑ i : Fin 3, v i * b i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_mul (baerFrobenius F hF) (v i) (b i)).symm

/-- The canonical Baer involution `(x₀, x₁, x₂) ↦ (x₀^q, x₁^q, x₂^q)` on `PG(2, F)` when
`Fintype.card F = q ^ 2`. -/
noncomputable def baerInvolution (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) : ProjPlaneInvolution F :=
  projPlaneInvolutionOfSemilinear (baerFrobenius F hF) (baerSemilinear F hF)
    (baerSemilinear F hF) (baerSemilinear_invol F hF) (baerSemilinear_invol F hF)
    (baerSemilinear_dot F hF)

/-- Point action of `baerInvolution F hF` on homogeneous representatives. -/
@[simp] lemma baerInvolution_pointMap_mk {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) {v : Fin 3 → F} (hv : v ≠ 0) :
    (baerInvolution F hF).pointMap (Projectivization.mk F v hv) =
      Projectivization.mk F (baerSemilinear F hF v)
        (map_zero (baerSemilinear F hF) ▸
          (Function.Involutive.injective (baerSemilinear_invol F hF)).ne hv) := rfl

/-- Line action of `baerInvolution F hF` on `lineOfPoint F (Projectivization.mk ...)`. -/
@[simp] lemma baerInvolution_lineMap_lineOfPoint {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) {b : Fin 3 → F} (hb : b ≠ 0) :
    (baerInvolution F hF).lineMap (lineOfPoint F (Projectivization.mk F b hb)) =
      lineOfPoint F (Projectivization.mk F (baerSemilinear F hF b)
        (map_zero (baerSemilinear F hF) ▸
          (Function.Involutive.injective (baerSemilinear_invol F hF)).ne hb)) :=
  projPlaneInvolutionOfSemilinear_lineMap_lineOfPoint _ _ _ _ _ _ hb

private lemma baerInvolution_lineMap_lineOfPoint_eq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (p : ProjPoint F 2) :
    (baerInvolution F hF).lineMap (lineOfPoint F p) =
      lineOfPoint F ((baerInvolution F hF).pointMap p) := by
  induction p using Projectivization.ind with | h b hb =>
  rw [baerInvolution_lineMap_lineOfPoint, baerInvolution_pointMap_mk]

private lemma baer_mem_lineMap_iff {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) {p : ProjPoint F 2} {l : ProjLine F} :
    p ∈ (baerInvolution F hF).lineMap l ↔ (baerInvolution F hF).pointMap p ∈ l := by
  simpa only [(baerInvolution F hF).pointMap_invol] using
    (baerInvolution F hF).mem_iff (p := (baerInvolution F hF).pointMap p) (l := l)

private lemma proj_mk_eq_iff_smul {F : Type*} [Field F] {n : ℕ} {v w : Fin (n + 1) → F}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk F v hv = Projectivization.mk F w hw ↔
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i = w i := by
  rw [eq_comm, Projectivization.mk_eq_mk_iff F]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, c.ne_zero, fun i ↦ by
      simpa [Units.smul_def, smul_eq_mul] using congrFun hc i⟩,
    fun ⟨c, hc0, hc⟩ ↦ ⟨Units.mk0 c hc0, funext fun i ↦ by
      simpa [Units.smul_def, smul_eq_mul] using hc i⟩⟩

end BaerInvolutionDef

/-! ### Divisible Semi-Biplane Structure of the Baer Quotient -/

section BaerSemiBiplane

private lemma exists_baerSubfield {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) :
    ∃ K : Subfield F, Nat.card K = q ∧ ∀ x : F, x ∈ K ↔ x ^ q = x := by
  obtain ⟨p, k, hp_prime, hp_char, -, hq_pk⟩ := exists_prime_pow_of_card_sq hF
  have : Fact p.Prime := ⟨hp_prime⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hdim : Module.finrank (ZMod p) F = 2 * k :=
    finrank_zmod_of_fintypeCard_eq_prime_pow (by rw [hF, hq_pk, ← pow_mul, mul_comm])
  let K : IntermediateField (ZMod p) F := IntermediateField.frobeniusPow (ZMod p) F k
  refine ⟨K.toSubfield, ?_, fun x ↦ ?_⟩
  · rw [show Nat.card K.toSubfield = Nat.card K from rfl,
      IntermediateField.natCard_frobeniusPow_of_dvd ⟨2, by omega⟩, Nat.card_zmod, hq_pk]
  · change x ∈ K ↔ x ^ q = x; rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod, hq_pk]

private noncomputable def liftKPoint {F : Type*} [Field F] (K : Subfield F) {n : ℕ} :
    ProjPoint K n → ProjPoint F n :=
  Projectivization.lift
    (fun v ↦ Projectivization.mk F (fun i ↦ (v.1 i : F))
      (fun h0 ↦ v.2 (funext fun i ↦ Subtype.ext (congrFun h0 i))))
    (fun a b t hab ↦ by
      rw [eq_comm, proj_mk_eq_iff_smul]
      exact ⟨(t : F), fun h0 ↦ a.2 (by simpa [show t = 0 from Subtype.ext h0] using hab),
        fun i ↦ by simpa [smul_eq_mul] using (congrArg Subtype.val (congrFun hab i)).symm⟩)

private lemma liftKPoint_mk {F : Type*} [Field F] (K : Subfield F) {n : ℕ}
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    liftKPoint K (Projectivization.mk K v hv) =
      Projectivization.mk F (fun i ↦ (v i : F))
        (fun h0 ↦ hv (funext fun i ↦ Subtype.ext (congrFun h0 i))) := rfl

private lemma liftKPoint_injective {F : Type*} [Field F] (K : Subfield F) {n : ℕ} :
    Function.Injective (liftKPoint K (n := n)) := by
  intro u v huv
  induction u using Projectivization.ind with | h a ha =>
  induction v using Projectivization.ind with | h b hb =>
  rw [liftKPoint_mk, liftKPoint_mk, Projectivization.mk_eq_mk_iff' F] at huv
  obtain ⟨c, hc⟩ := huv
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), b i₀ ≠ 0 := Function.ne_iff.mp hb
  have hcK : c ∈ K := (eq_div_of_mul_eq (fun h0 ↦ hi₀ (Subtype.ext h0))
    (by simpa using congrFun hc i₀)) ▸ K.div_mem (a i₀).2 (b i₀).2
  rw [Projectivization.mk_eq_mk_iff' K]
  exact ⟨⟨c, hcK⟩, funext fun i ↦ Subtype.ext (by simpa using congrFun hc i)⟩

private lemma baer_pointMap_fixed_iff {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (p : ProjPoint F 2) :
    (baerInvolution F hF).pointMap p = p ↔ ∃ u : ProjPoint K 2, liftKPoint K u = p := by
  constructor
  · intro hfix; induction p using Projectivization.ind with | h v hv =>
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, v i₀ ≠ 0 := Function.ne_iff.mp hv
    let u : Fin 3 → F := fun i ↦ v i / v i₀
    have hu_ne : u ≠ 0 := fun h0 ↦ by simpa [u, div_self hi₀] using congrFun h0 i₀
    have hu_mk : Projectivization.mk F u hu_ne = Projectivization.mk F v hv :=
      proj_mk_div_eq hv hi₀ hu_ne fun _ ↦ rfl
    rw [← hu_mk, baerInvolution_pointMap_mk, proj_mk_eq_iff_smul] at hfix
    obtain ⟨c, -, hc⟩ := hfix
    have hc_one : c = 1 := by simpa [u, div_self hi₀, baerSemilinear, one_pow] using hc i₀
    let w : Fin 3 → K := fun i ↦
      ⟨u i, (hK_mem _).mpr (by simpa [hc_one, baerSemilinear] using hc i)⟩
    exact ⟨Projectivization.mk K w
      (fun h0 ↦ hu_ne (funext fun i ↦ congrArg Subtype.val (congrFun h0 i))), hu_mk⟩
  · rintro ⟨u, rfl⟩; induction u using Projectivization.ind with | h w hw =>
    rw [liftKPoint_mk, baerInvolution_pointMap_mk]; congr 1; ext i; exact (hK_mem _).mp (w i).2

private lemma finrank_sup_eq_two {F : Type*} [Field F] {p₁ p₂ : ProjPoint F 2} (hne : p₁ ≠ p₂) :
    Module.finrank F ↥(p₁.submodule ⊔ p₂.submodule) = 2 := by
  have hinf : p₁.submodule ⊓ p₂.submodule = ⊥ := by
    by_contra hne_bot
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hne_bot
    have hpos : 0 < Module.finrank F ↥(p₁.submodule ⊓ p₂.submodule) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
    have hle₁ : Module.finrank F ↥(p₁.submodule ⊓ p₂.submodule) ≤ 1 :=
      (Submodule.finrank_mono inf_le_left).trans_eq p₁.finrank_submodule
    have hdim1 : Module.finrank F ↥(p₁.submodule ⊓ p₂.submodule) = 1 := by omega
    have he₁ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (hdim1.trans p₁.finrank_submodule.symm)
    have he₂ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (hdim1.trans p₂.finrank_submodule.symm)
    exact hne (Projectivization.submodule_injective (he₁.symm.trans he₂))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq p₁.submodule p₂.submodule
  rwa [hinf, finrank_bot, add_zero, p₁.finrank_submodule, p₂.finrank_submodule] at hsum

private noncomputable def joinLine {F : Type*} [Field F] {p₁ p₂ : ProjPoint F 2}
    (hne : p₁ ≠ p₂) : ProjLine F :=
  ProjSubspace.ofSubmodule (p₁.submodule ⊔ p₂.submodule) (finrank_sup_eq_two hne)

private lemma mem_joinLine {F : Type*} [Field F] {p₁ p₂ : ProjPoint F 2} (hne : p₁ ≠ p₂) :
    p₁ ∈ joinLine hne ∧ p₂ ∈ joinLine hne := by
  rw [joinLine, ProjSubspace.mem_ofSubmodule_iff, ProjSubspace.mem_ofSubmodule_iff]
  exact ⟨le_sup_left, le_sup_right⟩

private lemma eq_joinLine_of_mem {F : Type*} [Field F] {p₁ p₂ : ProjPoint F 2} (hne : p₁ ≠ p₂)
    {l : ProjLine F} (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) : l = joinLine hne := by
  have hle : p₁.submodule ⊔ p₂.submodule ≤ l.toSubspace.submodule :=
    sup_le (mem_projSubspace_iff_submodule_le.mp h₁) (mem_projSubspace_iff_submodule_le.mp h₂)
  have hsub := Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_sup_eq_two hne, l.finrank_eq])
  ext : 1; apply Projectivization.Subspace.submodule.injective
  rw [joinLine, ProjSubspace.submodule_ofSubmodule, hsub]

private lemma baerOrbitLine_fixed {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2)
    (p : {p : ProjPoint F 2 // (baerInvolution F hF).pointMap p ≠ p}) :
    (baerInvolution F hF).lineMap (joinLine p.2.symm) = joinLine p.2.symm :=
  eq_joinLine_of_mem p.2.symm
    (by rw [baer_mem_lineMap_iff]; exact (mem_joinLine p.2.symm).2)
    (by rw [baer_mem_lineMap_iff, (baerInvolution F hF).pointMap_invol]
        exact (mem_joinLine p.2.symm).1)

private lemma eq_baerOrbitLine_of_mem_of_fixed {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2)
    (p : {p : ProjPoint F 2 // (baerInvolution F hF).pointMap p ≠ p}) {l : ProjLine F}
    (h1 : p.1 ∈ l) (hfix : (baerInvolution F hF).lineMap l = l) :
    l = joinLine p.2.symm :=
  eq_joinLine_of_mem p.2.symm h1
    (by rwa [← hfix, baer_mem_lineMap_iff, (baerInvolution F hF).pointMap_invol])

private noncomputable def baerSelfDual {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) :
    InvolutionOrbitPoint (baerInvolution F hF) ≃
      InvolutionOrbitLine (baerInvolution F hF) where
  toFun p := Quotient.liftOn p.toQuot
    (fun q ↦ (⟨⟦⟨lineOfPoint F q.1, fun h ↦ q.2 ((lineOfPoint F).injective (by
      rw [← baerInvolution_lineMap_lineOfPoint_eq, h]))⟩⟧⟩ :
      InvolutionOrbitLine (baerInvolution F hF)))
    (fun p₁ _ hrel ↦ congrArg InvolutionOrbitLine.mk (Quotient.sound
      (hrel.elim (fun h ↦ Or.inl (congrArg (lineOfPoint F) h))
        (fun h ↦ Or.inr ((congrArg (lineOfPoint F) h).trans
          (baerInvolution_lineMap_lineOfPoint_eq hF p₁.1).symm)))))
  invFun l := Quotient.liftOn l.toQuot
    (fun q ↦ (⟨⟦⟨(lineOfPoint F).symm q.1, fun h ↦ q.2 (by
      have h1 := congrArg (lineOfPoint F) h
      rwa [← baerInvolution_lineMap_lineOfPoint_eq, (lineOfPoint F).apply_symm_apply] at h1)⟩⟧⟩ :
      InvolutionOrbitPoint (baerInvolution F hF)))
    (fun _ _ hrel ↦ congrArg InvolutionOrbitPoint.mk (Quotient.sound
      (hrel.elim (fun h ↦ Or.inl ((lineOfPoint F).symm.congr_arg h)) fun h ↦ Or.inr
        ((lineOfPoint F).injective (by rwa [(lineOfPoint F).apply_symm_apply,
          ← baerInvolution_lineMap_lineOfPoint_eq, (lineOfPoint F).apply_symm_apply])))))
  left_inv p := by
    obtain ⟨q⟩ := p; induction q using Quotient.ind with | _ r =>
    exact InvolutionOrbitPoint.ext
      (Quotient.sound (Or.inl ((lineOfPoint F).symm_apply_apply r.1).symm))
  right_inv l := by
    obtain ⟨q⟩ := l; induction q using Quotient.ind with | _ r =>
    exact InvolutionOrbitLine.ext
      (Quotient.sound (Or.inl ((lineOfPoint F).apply_symm_apply r.1).symm))

private lemma mem_baerSelfDual_comm {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2)
    (p q : InvolutionOrbitPoint (baerInvolution F hF)) :
    p ∈ baerSelfDual hF q ↔ q ∈ baerSelfDual hF p := by
  obtain ⟨pq⟩ := p; obtain ⟨qq⟩ := q
  induction pq using Quotient.ind with | _ p₀ =>
  induction qq using Quotient.ind with | _ q₀ =>
  change (p₀.1 ∈ lineOfPoint F q₀.1 ∨ (baerInvolution F hF).pointMap p₀.1 ∈ lineOfPoint F q₀.1) ↔
    q₀.1 ∈ lineOfPoint F p₀.1 ∨ (baerInvolution F hF).pointMap q₀.1 ∈ lineOfPoint F p₀.1
  refine or_congr mem_lineOfPoint_comm ?_
  rw [mem_lineOfPoint_comm (p := (baerInvolution F hF).pointMap p₀.1),
    ← baerInvolution_lineMap_lineOfPoint_eq, baer_mem_lineMap_iff, mem_lineOfPoint_comm]

private lemma baer_lineCount_eq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2)
    (p : InvolutionOrbitPoint (baerInvolution F hF)) :
    lineCount (InvolutionOrbitLine (baerInvolution F hF)) p = q ^ 2 := by
  classical
  obtain ⟨pq⟩ := p; induction pq using Quotient.ind with | _ p₀ =>
  let L₀ := {l : ProjLine F // p₀.1 ∈ l ∧ l ≠ joinLine p₀.2.symm}
  let toOrb : L₀ →
      {o : InvolutionOrbitLine (baerInvolution F hF) // (⟨⟦p₀⟧⟩ : InvolutionOrbitPoint _) ∈ o} :=
    fun l ↦ ⟨⟨⟦⟨l.1, fun hfix ↦
      l.2.2 (eq_baerOrbitLine_of_mem_of_fixed hF p₀ l.2.1 hfix)⟩⟧⟩, Or.inl l.2.1⟩
  have hbij : Function.Bijective toOrb := ⟨fun l₁ l₂ heq ↦ by
      rcases Quotient.exact (InvolutionOrbitLine.ext_iff.mp (congrArg Subtype.val heq)) with h | h
      · exact Subtype.ext h.symm
      · have hp : p₀.1 ∈ (baerInvolution F hF).lineMap l₁.1 := h ▸ l₂.2.1
        rw [baer_mem_lineMap_iff] at hp
        exact absurd (eq_joinLine_of_mem p₀.2.symm l₁.2.1 hp) l₁.2.2,
    fun ⟨⟨oq⟩, ho⟩ ↦ by
      induction oq using Quotient.ind with | _ l =>
      rcases (show p₀.1 ∈ l.1 ∨ (baerInvolution F hF).pointMap p₀.1 ∈ l.1 from ho) with hp | hp
      · exact ⟨⟨l.1, hp, fun h ↦ l.2 (h ▸ baerOrbitLine_fixed hF p₀)⟩, rfl⟩
      · refine ⟨⟨(baerInvolution F hF).lineMap l.1, (baer_mem_lineMap_iff hF).mpr hp,
          fun h ↦ l.2 (by
            have h1 := congrArg (baerInvolution F hF).lineMap h
            rw [(baerInvolution F hF).lineMap_invol, baerOrbitLine_fixed] at h1
            exact h1 ▸ baerOrbitLine_fixed hF p₀)⟩,
          Subtype.ext (InvolutionOrbitLine.ext (Quotient.sound
            (Or.inr ((baerInvolution F hF).lineMap_invol l.1).symm)))⟩⟩
  have hlines : Nat.card {l : ProjLine F // p₀.1 ∈ l} = q ^ 2 + 1 := by
    have he2 : {l : ProjLine F // p₀.1 ∈ l} ≃ {x : ProjPoint F 2 // x ∈ lineOfPoint F p₀.1} :=
      ⟨fun l ↦ ⟨(lineOfPoint F).symm l.1, by
          rw [mem_lineOfPoint_comm, (lineOfPoint F).apply_symm_apply]; exact l.2⟩,
        fun x ↦ ⟨lineOfPoint F x.1, mem_lineOfPoint_comm.mp x.2⟩,
        fun l ↦ Subtype.ext ((lineOfPoint F).apply_symm_apply l.1),
        fun x ↦ Subtype.ext ((lineOfPoint F).symm_apply_apply x.1)⟩
    rw [Nat.card_congr he2, ← pointCount, pointCount_projSubspace F (lineOfPoint F p₀.1),
      theta_one, Nat.card_eq_fintype_card, hF]
  let _ : Fintype {l : ProjLine F // p₀.1 ∈ l} := Fintype.ofFinite _
  have he3 : L₀ ≃ {x : {l : ProjLine F // p₀.1 ∈ l} // x.1 ≠ joinLine p₀.2.symm} :=
    ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [lineCount, ← Nat.card_congr (Equiv.ofBijective toOrb hbij), Nat.card_congr he3,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : {l : ProjLine F // p₀.1 ∈ l} ↦
      x.1 = joinLine p₀.2.symm)]
  have h1 : Fintype.card {x : {l : ProjLine F // p₀.1 ∈ l} // x.1 = joinLine p₀.2.symm} = 1 := by
    convert Fintype.card_subtype_eq
      (⟨joinLine p₀.2.symm, (mem_joinLine p₀.2.symm).1⟩ : {l : ProjLine F // p₀.1 ∈ l}) using 2
    simp [Subtype.ext_iff]
  rw [h1, ← Nat.card_eq_fintype_card, hlines]; omega

private lemma baer_pairLineCount_eq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2)
    (baerProj : InvolutionOrbitPoint (baerInvolution F hF) → ProjLine F)
    (hproj_mk : ∀ p, baerProj ⟨⟦p⟧⟩ = joinLine p.2.symm)
    {p₁ p₂ : InvolutionOrbitPoint (baerInvolution F hF)} (hne : p₁ ≠ p₂) :
    pairLineCount (InvolutionOrbitLine (baerInvolution F hF)) p₁ p₂ =
      @ite _ (baerProj p₁ = baerProj p₂) (Classical.propDecidable _) 0 2 := by
  classical
  obtain ⟨q₁⟩ := p₁; obtain ⟨q₂⟩ := p₂
  induction q₁ using Quotient.ind with | _ p₁ =>
  induction q₂ using Quotient.ind with | _ p₂ =>
  rw [hproj_mk p₁, hproj_mk p₂]
  have hp_ne₁ : p₁.1 ≠ p₂.1 := fun h ↦ hne (congrArg InvolutionOrbitPoint.mk
    (Quotient.sound (Or.inl h.symm)))
  have hp_ne₂ : p₁.1 ≠ (baerInvolution F hF).pointMap p₂.1 := fun h ↦ hne (congrArg
    InvolutionOrbitPoint.mk (Quotient.sound (Or.inr (by
      rw [h, (baerInvolution F hF).pointMap_invol]))))
  split_ifs with hproj
  · have hEmpty : IsEmpty {l : InvolutionOrbitLine (baerInvolution F hF) //
        (⟨⟦p₁⟧⟩ : InvolutionOrbitPoint _) ∈ l ∧ (⟨⟦p₂⟧⟩ : InvolutionOrbitPoint _) ∈ l} := by
      refine ⟨fun ⟨⟨lq⟩, h1, h2⟩ ↦ ?_⟩; induction lq using Quotient.ind with | _ l =>
      have hbad : ∀ x₁ x₂ : ProjPoint F 2, x₁ ≠ x₂ → x₁ ∈ l.1 → x₂ ∈ l.1 →
          x₁ ∈ joinLine p₁.2.symm → x₂ ∈ joinLine p₁.2.symm → False :=
        fun x₁ x₂ hx hxl hxr hxb1 hxb2 ↦ l.2 (by
          rw [eq_joinLine_of_mem hx hxl hxr, ← eq_joinLine_of_mem hx hxb1 hxb2,
            baerOrbitLine_fixed])
      rcases (show p₁.1 ∈ l.1 ∨ (baerInvolution F hF).pointMap p₁.1 ∈ l.1 from h1) with
          h1 | h1 <;>
        rcases (show p₂.1 ∈ l.1 ∨ (baerInvolution F hF).pointMap p₂.1 ∈ l.1 from h2) with h2 | h2
      · exact hbad _ _ hp_ne₁ h1 h2 (mem_joinLine p₁.2.symm).1
          (hproj ▸ (mem_joinLine p₂.2.symm).1)
      · exact hbad _ _ hp_ne₂ h1 h2 (mem_joinLine p₁.2.symm).1
          (hproj ▸ (mem_joinLine p₂.2.symm).2)
      · exact hbad _ _ (fun h ↦ hp_ne₂ (by rw [h, (baerInvolution F hF).pointMap_invol]))
          h2 h1 (hproj ▸ (mem_joinLine p₂.2.symm).1) (mem_joinLine p₁.2.symm).2
      · exact hbad _ _ ((baerInvolution F hF).pointMap.injective.ne hp_ne₁) h1 h2
          (mem_joinLine p₁.2.symm).2 (hproj ▸ (mem_joinLine p₂.2.symm).2)
    rw [pairLineCount_def]; exact Nat.card_eq_zero.mpr (Or.inl hEmpty)
  · let l₁ := joinLine hp_ne₁; let l₂ := joinLine hp_ne₂
    have hl₁_nf : (baerInvolution F hF).lineMap l₁ ≠ l₁ := fun hfix ↦ hproj
      ((eq_baerOrbitLine_of_mem_of_fixed hF p₁ (mem_joinLine hp_ne₁).1 hfix).symm.trans
        (eq_baerOrbitLine_of_mem_of_fixed hF p₂ (mem_joinLine hp_ne₁).2 hfix))
    have hl₂_nf : (baerInvolution F hF).lineMap l₂ ≠ l₂ := fun hfix ↦ hproj
      ((eq_baerOrbitLine_of_mem_of_fixed hF p₁ (mem_joinLine hp_ne₂).1 hfix).symm.trans
        (eq_joinLine_of_mem p₂.2.symm (by
          rw [show joinLine hp_ne₂ = l₂ from rfl, ← hfix, baer_mem_lineMap_iff]
          exact (mem_joinLine hp_ne₂).2) (mem_joinLine hp_ne₂).2))
    let o₁ : InvolutionOrbitLine (baerInvolution F hF) := ⟨⟦⟨l₁, hl₁_nf⟩⟧⟩
    let o₂ : InvolutionOrbitLine (baerInvolution F hF) := ⟨⟦⟨l₂, hl₂_nf⟩⟧⟩
    have ho_ne : o₁ ≠ o₂ := fun heq ↦ by
      rcases Quotient.exact (InvolutionOrbitLine.ext_iff.mp heq) with h | h
      · have h' : l₂ = l₁ := h
        have hl₂ : l₂ = joinLine p₂.2.symm := eq_joinLine_of_mem p₂.2.symm
          (by rw [h']; exact (mem_joinLine hp_ne₁).2) (mem_joinLine hp_ne₂).2
        exact hl₂_nf (hl₂.symm ▸ baerOrbitLine_fixed hF p₂)
      · have h' : l₂ = (baerInvolution F hF).lineMap l₁ := h
        have hfix : (baerInvolution F hF).lineMap l₁ = joinLine p₁.2.symm :=
          eq_joinLine_of_mem p₁.2.symm (by rw [← h']; exact (mem_joinLine hp_ne₂).1)
            (by rw [baer_mem_lineMap_iff, (baerInvolution F hF).pointMap_invol]
                exact (mem_joinLine hp_ne₁).1)
        have hl₁_fix := congrArg (baerInvolution F hF).lineMap hfix
        rw [(baerInvolution F hF).lineMap_invol, baerOrbitLine_fixed] at hl₁_fix
        exact hl₁_nf (hl₁_fix.symm ▸ baerOrbitLine_fixed hF p₁)
    have e : Bool ≃ {l : InvolutionOrbitLine (baerInvolution F hF) //
        (⟨⟦p₁⟧⟩ : InvolutionOrbitPoint _) ∈ l ∧ (⟨⟦p₂⟧⟩ : InvolutionOrbitPoint _) ∈ l} :=
      { toFun
          | false => ⟨o₁, Or.inl (mem_joinLine hp_ne₁).1, Or.inl (mem_joinLine hp_ne₁).2⟩
          | true => ⟨o₂, Or.inl (mem_joinLine hp_ne₂).1, Or.inr (mem_joinLine hp_ne₂).2⟩
        invFun := fun l ↦ decide (l.1 = o₂)
        left_inv := fun b ↦ by cases b <;> simp [ho_ne]
        right_inv := fun ⟨⟨lq⟩, h1, h2⟩ ↦ by
          induction lq using Quotient.ind with | _ l =>
          have hsol : (⟨⟦l⟧⟩ : InvolutionOrbitLine (baerInvolution F hF)) = o₁ ∨
              (⟨⟦l⟧⟩ : InvolutionOrbitLine (baerInvolution F hF)) = o₂ := by
            rcases (show p₁.1 ∈ l.1 ∨ (baerInvolution F hF).pointMap p₁.1 ∈ l.1 from h1) with
                h1 | h1 <;>
              rcases (show p₂.1 ∈ l.1 ∨ (baerInvolution F hF).pointMap p₂.1 ∈ l.1 from h2) with
                h2 | h2
            · exact Or.inl (InvolutionOrbitLine.ext
                (Quotient.sound (Or.inl (eq_joinLine_of_mem hp_ne₁ h1 h2).symm)))
            · exact Or.inr (InvolutionOrbitLine.ext
                (Quotient.sound (Or.inl (eq_joinLine_of_mem hp_ne₂ h1 h2).symm)))
            · exact Or.inr (InvolutionOrbitLine.ext (Quotient.sound (Or.inr
                (eq_joinLine_of_mem hp_ne₂ (by rwa [baer_mem_lineMap_iff])
                  (by rwa [baer_mem_lineMap_iff, (baerInvolution F hF).pointMap_invol])).symm)))
            · exact Or.inl (InvolutionOrbitLine.ext (Quotient.sound (Or.inr
                (eq_joinLine_of_mem hp_ne₁ (by rwa [baer_mem_lineMap_iff])
                  (by rwa [baer_mem_lineMap_iff])).symm)))
          rcases hsol with h | h <;> simp only [h, ho_ne, decide_false, decide_true] }
    rw [pairLineCount_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The Hughes–Leonard–Wilson Baer involution quotient of `PG(2, F)` for `|F| = q ^ 2` is a
divisible semi-biplane of order `(q * (q ^ 3 - 1) / 2, q ^ 2)`. -/
theorem isDivisibleSemiBiplane_baerInvolution (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) :
    IsDivisibleSemiBiplane (InvolutionOrbitPoint (baerInvolution F hF))
      (InvolutionOrbitLine (baerInvolution F hF)) (q * (q ^ 3 - 1) / 2) (q ^ 2) := by
  classical
  have hq2 := card_base_ge_two hF
  obtain ⟨K, hK_card, hK_mem⟩ := exists_baerSubfield hF
  have hfix_equiv : ProjPoint K 2 ≃
      {p : ProjPoint F 2 // (baerInvolution F hF).pointMap p = p} :=
    Equiv.ofBijective
      (fun u ↦ ⟨liftKPoint K u, (baer_pointMap_fixed_iff hF K hK_mem _).mpr ⟨u, rfl⟩⟩)
      ⟨fun _ _ h ↦ liftKPoint_injective K (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦
        let ⟨u, hu⟩ := (baer_pointMap_fixed_iff hF K hK_mem p).mp hp; ⟨u, Subtype.ext hu⟩⟩
  have hnonfix_card : Nat.card {p : ProjPoint F 2 // (baerInvolution F hF).pointMap p ≠ p} =
      q * (q ^ 3 - 1) := by
    let _ : Fintype (ProjPoint F 2) := Fintype.ofFinite _
    have hsplit : Fintype.card {p : ProjPoint F 2 // (baerInvolution F hF).pointMap p ≠ p} +
        Fintype.card {p : ProjPoint F 2 // (baerInvolution F hF).pointMap p = p} =
        Fintype.card (ProjPoint F 2) := by
      rw [Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le _)]
    have htot : Fintype.card (ProjPoint F 2) = q ^ 4 + q ^ 2 + 1 := by
      rw [← Nat.card_eq_fintype_card, natCard_projPoint_two F, Nat.card_eq_fintype_card, hF]; ring
    have hfix : Fintype.card {p : ProjPoint F 2 // (baerInvolution F hF).pointMap p = p} =
        q ^ 2 + q + 1 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_congr hfix_equiv, natCard_projPoint_two K,
        hK_card]
    have hsub : q * (q ^ 3 - 1) = q ^ 4 - q := by
      zify [show 1 ≤ q ^ 3 by nlinarith, show q ≤ q ^ 4 by nlinarith]; ring
    rw [Nat.card_eq_fintype_card, hsub]; omega
  have hcard : Nat.card (InvolutionOrbitPoint (baerInvolution F hF)) = q * (q ^ 3 - 1) / 2 := by
    have he : InvolutionOrbitPoint (baerInvolution F hF) ≃
        Quotient (involutionPointSetoid (baerInvolution F hF)) :=
      ⟨InvolutionOrbitPoint.toQuot, InvolutionOrbitPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h2 := natCard_quotient_freeInvolution (involutionPointSetoid (baerInvolution F hF))
      (fun p ↦ ⟨(baerInvolution F hF).pointMap p.1, fun h ↦ p.2 (by
        rw [(baerInvolution F hF).pointMap_invol] at h; exact h.symm)⟩)
      (fun p h ↦ p.2 (congrArg Subtype.val h))
      (fun _ _ ↦ by change (_ = _ ∨ _ = _) ↔ _; rw [Subtype.ext_iff, Subtype.ext_iff])
    rw [Nat.card_congr he]; rw [hnonfix_card] at h2; omega
  let baerProj : InvolutionOrbitPoint (baerInvolution F hF) → ProjLine F := fun p ↦
    Quotient.liftOn p.toQuot (fun p ↦ joinLine p.2.symm) fun p₁ p₂ h ↦ by
      rcases h with h | h
      · rw [Subtype.ext h]
      · refine eq_joinLine_of_mem p₂.2.symm ?_ ?_
        · rw [(h : p₂.1 = _)]; exact (mem_joinLine p₁.2.symm).2
        · rw [(h : p₂.1 = _), (baerInvolution F hF).pointMap_invol]
          exact (mem_joinLine p₁.2.symm).1
  have hex : ∃ p₁ p₂ : InvolutionOrbitPoint (baerInvolution F hF), baerProj p₁ ≠ baerProj p₂ := by
    obtain ⟨a, ha⟩ : ∃ a : F, a ∉ K := by
      by_contra hno; push Not at hno
      have hcard_eq : Nat.card K = Nat.card F := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_congr ⟨fun x ↦ x.1, fun x ↦ ⟨x, hno x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hK_card, Nat.card_eq_fintype_card, hF] at hcard_eq; nlinarith
    have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ K.zero_mem)
    have haq : a ^ q ≠ a := fun hq ↦ ha ((hK_mem a).mpr hq)
    have hnf : ∀ (b c : F) (hbc : b ^ q ≠ b ∨ c ^ q ≠ c),
        (baerInvolution F hF).pointMap
            (Projectivization.mk F ![1, b, c] (mk_fin3_0_ne_zero b c)) ≠
          Projectivization.mk F ![1, b, c] (mk_fin3_0_ne_zero b c) := fun b c hbc heq ↦ by
      rw [baerInvolution_pointMap_mk, proj_mk_eq_iff_smul] at heq; obtain ⟨t, -, ht⟩ := heq
      have ht0 : t = 1 := by simpa [baerSemilinear, one_pow] using ht 0
      exact hbc.elim (fun hb ↦ hb (by simpa [baerSemilinear, ht0] using ht 1))
        (fun hc ↦ hc (by simpa [baerSemilinear, ht0] using ht 2))
    let p₁ : {p : ProjPoint F 2 // (baerInvolution F hF).pointMap p ≠ p} :=
      ⟨Projectivization.mk F ![1, a, 0] (mk_fin3_0_ne_zero a 0), hnf a 0 (Or.inl haq)⟩
    let p₂ : {p : ProjPoint F 2 // (baerInvolution F hF).pointMap p ≠ p} :=
      ⟨Projectivization.mk F ![1, 0, a] (mk_fin3_0_ne_zero 0 a), hnf 0 a (Or.inr haq)⟩
    refine ⟨⟨⟦p₁⟧⟩, ⟨⟦p₂⟧⟩, fun heq ↦ ?_⟩
    change joinLine p₁.2.symm = joinLine p₂.2.symm at heq
    have hsub :
        joinLine p₂.2.symm = lineOfPoint F (Projectivization.mk F ![0, 1, 0] (by simp)) := by
      refine (eq_joinLine_of_mem p₂.2.symm ?_ ?_).symm
      · rw [mem_lineOfPoint_iff]; simp [Fin.sum_univ_three]
      · rw [baerInvolution_pointMap_mk, mem_lineOfPoint_iff]
        simp [Fin.sum_univ_three, baerSemilinear, zero_pow (by omega : q ≠ 0)]
    have hmem_l2 : p₁.1 ∈ lineOfPoint F (Projectivization.mk F ![0, 1, 0] (by simp)) :=
      hsub ▸ heq ▸ (mem_joinLine p₁.2.symm).1
    rw [mem_lineOfPoint_iff] at hmem_l2
    exact ha0 (by simpa [Fin.sum_univ_three] using hmem_l2)
  refine isDivisibleSemiBiplane_of_selfDual_proj (baerSelfDual hF) (mem_baerSelfDual_comm hF)
    baerProj (by positivity) hcard (fun _ ↦ inferInstance) (baer_lineCount_eq hF)
    (fun _ ↦ inferInstance) (baer_pairLineCount_eq hF baerProj fun _ ↦ rfl) hex

end BaerSemiBiplane

/-! ### Edge Domination Bounds for the Baer Semi-Biplane (`q ≥ 11`) -/

section BaerBounds

private lemma baer_pow_q_sq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (x : F) : (x ^ q) ^ q = x := by
  rw [← pow_mul, ← sq, ← hF, FiniteField.pow_card]

private lemma baer_pow_q_mul {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (hq : 1 ≤ q) {y : F} (hy0 : y ≠ 0) :
    (y ^ q) ^ (q - 1) * y ^ (q - 1) = 1 := by
  rw [← pow_mul, ← pow_add, show q * (q - 1) + (q - 1) = q ^ 2 - 1 by
    zify [show 1 ≤ q ^ 2 by nlinarith, hq]; ring, ← hF]
  exact FiniteField.pow_card_sub_one_eq_one y hy0

private lemma baer_ord_ζ {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (hq : 2 ≤ q) (g : Fˣ)
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    orderOf g = q ^ 2 - 1 ∧ orderOf (g ^ (q - 1)) = q + 1 := by
  have hord_g : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hF]
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]; ring
  exact ⟨hord_g, by
    rw [orderOf_pow, hord_g, hfac, Nat.gcd_eq_right (dvd_mul_right (q - 1) (q + 1)),
      Nat.mul_div_cancel_left (q + 1) (by omega)]⟩

private lemma baer_card_projPoint_one {F : Type*} [Field F] [Finite F] (K : Subfield F)
    [Fintype (ProjPoint K 1)] {q : ℕ} (hK_card : Nat.card K = q) :
    (Finset.univ : Finset (ProjPoint K 1)).card = q + 1 := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_projPoint K 1, theta_one, hK_card]

private lemma two_dvd_mul_sub_cube {q : ℕ} : 2 ∣ q * (q ^ 3 - 1) :=
  (Nat.even_or_odd q).elim (fun ⟨m, hm⟩ ↦ ⟨m * (q ^ 3 - 1), by rw [hm]; ring⟩)
    fun ⟨m, hm⟩ ↦ dvd_mul_of_dvd_right (by
      have : q ^ 3 = 2 * (4 * m ^ 3 + 6 * m ^ 2 + 3 * m) + 1 := by rw [hm]; ring
      omega) q

private lemma baer_v_real {q : ℕ} (hq : 1 ≤ q) :
    ((q * (q ^ 3 - 1) / 2 : ℕ) : ℝ) = ((q : ℝ) ^ 4 - (q : ℝ)) / 2 := by
  have h2 : (2 : ℝ) * ((q * (q ^ 3 - 1) / 2 : ℕ) : ℝ) = ((q * (q ^ 3 - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (two_dvd_mul_sub_cube (q := q))
  rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow 3 q hq)] at h2; push_cast at h2; linarith

private def baerS {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (q : ℕ) (ζ : Fˣ) (I : Finset ℕ) : Finset F :=
  Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ ∃ i ∈ I, x ^ (q - 1) = (ζ : F) ^ i

private lemma card_baerS {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (hq : 2 ≤ q) (g : Fˣ)
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) (I : Finset ℕ) (hI : ∀ i ∈ I, i < q + 1) :
    (baerS q (g ^ (q - 1)) I).card = I.card * (q - 1) := by
  classical
  obtain ⟨hord_g, hord_ζ⟩ := baer_ord_ζ hF hq g hg
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]; ring
  let ζ : Fˣ := g ^ (q - 1)
  have hpow : ∀ i a : ℕ, (g ^ (i + a * (q + 1))) ^ (q - 1) = ζ ^ i := fun i a ↦ by
    have hga : (g ^ (a * (q + 1))) ^ (q - 1) = 1 := by
      rw [← pow_mul, show a * (q + 1) * (q - 1) = (q ^ 2 - 1) * a by rw [hfac]; ring,
        pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
    rw [pow_add, mul_pow, hga, mul_one, ← pow_mul, mul_comm i, pow_mul]
  let powVal : ℕ × ℕ → F := fun ia ↦ ((g ^ (ia.1 + ia.2 * (q + 1)) : Fˣ) : F)
  have heq : baerS q ζ I = (I ×ˢ Finset.range (q - 1)).image powVal := by
    ext z; simp only [baerS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hz0, i, hi, hp⟩; obtain ⟨n, hn⟩ := hg (Units.mk0 z hz0)
      have hmod := Int.emod_nonneg n (Nat.cast_pos.mpr (orderOf_pos g)).ne'
      set m := (n % (orderOf g : ℤ)).toNat
      have hm_lt : m < (q - 1) * (q + 1) := by
        rw [← hfac, ← hord_g]
        exact (Int.toNat_lt hmod).mpr (Int.emod_lt_of_pos n (Nat.cast_pos.mpr (orderOf_pos g)))
      have hgm : (g ^ m : Fˣ) = Units.mk0 z hz0 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod, zpow_mod_orderOf]; exact hn
      have hm_eq : m % (q + 1) + m / (q + 1) * (q + 1) = m := by
        rw [mul_comm (m / (q + 1)), Nat.mod_add_div]
      have hζ : ζ ^ (m % (q + 1)) = ζ ^ i := Units.ext (by
        have h1 := congrArg Units.val (hpow (m % (q + 1)) (m / (q + 1)))
        rwa [hm_eq, Units.val_pow_eq_pow_val, hgm, Units.val_mk0, hp, eq_comm] at h1)
      have hi_eq : m % (q + 1) = i := Nat.ModEq.eq_of_lt_of_lt
        (hord_ζ ▸ pow_eq_pow_iff_modEq.mp (by rwa [hord_ζ])) (Nat.mod_lt m (by omega)) (hI i hi)
      refine ⟨(i, m / (q + 1)), ⟨hi, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, ?_⟩
      dsimp only [powVal]; rw [← hi_eq, hm_eq]; exact congrArg Units.val hgm
    · rintro ⟨⟨i, a⟩, ⟨hi, _⟩, rfl⟩; refine ⟨Units.ne_zero _, i, hi, ?_⟩
      dsimp only [powVal]; rw [← Units.val_pow_eq_pow_val, hpow i a, Units.val_pow_eq_pow_val]
  have hinj : Set.InjOn powVal (I ×ˢ Finset.range (q - 1) : Finset (ℕ × ℕ)) := by
    rintro ⟨i₁, a₁⟩ h₁ ⟨i₂, a₂⟩ h₂ heq'
    obtain ⟨hi₁', ha₁'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨hi₂', ha₂'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    have hlt : ∀ i a, i < q + 1 → a < q - 1 → i + a * (q + 1) < orderOf g := fun i a hi ha ↦ by
      rw [hord_g, hfac]
      have := Nat.mul_le_mul_right (q + 1) (by omega : a + 1 ≤ q - 1); nlinarith
    have hexp := pow_injOn_Iio_orderOf (hlt i₁ a₁ (hI i₁ hi₁') (Finset.mem_range.mp ha₁'))
      (hlt i₂ a₂ (hI i₂ hi₂') (Finset.mem_range.mp ha₂')) (Units.ext heq')
    have hmod := congrArg (· % (q + 1)) hexp
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (hI i₁ hi₁'), Nat.mod_eq_of_lt (hI i₂ hi₂')] at hmod
    exact Prod.ext hmod (by nlinarith)
  change (baerS q ζ I).card = _
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]

private lemma baerS_notK {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : 1 ≤ q) (K : Subfield F) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    {ζ : Fˣ} (hord_ζ : orderOf ζ = q + 1) {I : Finset ℕ}
    (hI : ∀ i ∈ I, 1 ≤ i ∧ i < q + 1) : ∀ x ∈ baerS q ζ I, x ∉ K := by
  intro x hx hxK; obtain ⟨hx0, i, hi, hp⟩ := (Finset.mem_filter.mp hx).2
  have hx1 : x ^ (q - 1) = 1 := mul_right_cancel₀ hx0 (by
    rw [← pow_succ, Nat.sub_add_cancel hq, (hK_mem x).mp hxK, one_mul])
  have hζ1 : ζ ^ i = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, ← hp, hx1, Units.val_one])
  have hi' := hI i hi
  exact absurd (Nat.le_of_dvd hi'.1 (hord_ζ ▸ orderOf_dvd_of_pow_eq_one hζ1)) (by omega)

private lemma baerS_pow_ne_q {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (hq : 1 ≤ q) {ζ : Fˣ} (hord_ζ : orderOf ζ = q + 1)
    {I J : Finset ℕ} (hI : ∀ i ∈ I, 1 ≤ i) (hIJ : ∀ i ∈ I, ∀ j ∈ J, i + j < q + 1) :
    ∀ x ∈ baerS q ζ I, ∀ y ∈ baerS q ζ J, x ≠ y ^ q := by
  intro x hx y hy heq
  obtain ⟨_, i, hi, hxi⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨hy0, j, hj, hyj⟩ := (Finset.mem_filter.mp hy).2
  have hζ1 : ζ ^ (i + j) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, pow_add, ← hxi, ← hyj, heq,
      baer_pow_q_mul hF hq hy0, Units.val_one])
  exact absurd (Nat.le_of_dvd (by have := hI i hi; omega)
    (hord_ζ ▸ orderOf_dvd_of_pow_eq_one hζ1)) (not_le_of_gt (hIJ i hi j hj))

private lemma card_image_of_free_invol {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : s → s) (hf_ne : ∀ x, f x ≠ x) (hf_invol : ∀ x, f (f x) = x)
    (g : s → β) (hg : ∀ x y, g x = g y ↔ y = x ∨ y = f x) :
    2 * (s.attach.image g).card = s.card := by
  classical
  let rel : Setoid s := ⟨fun x y ↦ y = x ∨ y = f x, ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (by rw [h, hf_invol]),
    fun {x y z} hxy hyz ↦ by
      rcases hxy with rfl | hxy <;> rcases hyz with rfl | hyz
      exacts [Or.inl rfl, Or.inr hyz, Or.inr hxy, Or.inl (by rw [hyz, hxy, hf_invol])]⟩⟩
  have h2q := natCard_quotient_freeInvolution rel f hf_ne (fun _ _ ↦ Iff.rfl)
  let eQ : Quotient rel ≃ {b : β // b ∈ s.attach.image g} :=
    { toFun := Quotient.lift (fun x ↦ ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩)
        fun x y h ↦ Subtype.ext ((hg x y).mpr h)
      invFun := fun b ↦ ⟦(Finset.mem_image.mp b.2).choose⟧
      left_inv := fun q ↦ by
        induction q using Quotient.ind with | _ x =>
        apply Quotient.sound; change _ = _ ∨ _ = _
        exact (hg _ x).mp (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩)).choose_spec.2
      right_inv := fun ⟨_, hb⟩ ↦ Subtype.ext (Finset.mem_image.mp hb).choose_spec.2 }
  rwa [Nat.card_congr eQ, Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_eq_fintype_card, Fintype.card_coe] at h2q

private lemma baerEmbedVec_ne_zero {F : Type*} [Field F] (K : Subfield F)
    (p₁ : ProjPoint K 1) (x₂ : F) :
    (![(p₁.rep 0 : F), (p₁.rep 1 : F), x₂] : Fin 3 → F) ≠ 0 := fun h0 ↦
  p₁.rep_ne_zero (funext fun i ↦ by
    fin_cases i; exacts [Subtype.ext (congrFun h0 0), Subtype.ext (congrFun h0 1)])

private lemma baer_pointMap_baerEmbedVec {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (p₁ : ProjPoint K 1) (x₂ : F) :
    (baerInvolution F hF).pointMap
        (Projectivization.mk F ![(p₁.rep 0 : F), (p₁.rep 1 : F), x₂]
          (baerEmbedVec_ne_zero K p₁ x₂)) =
      Projectivization.mk F ![(p₁.rep 0 : F), (p₁.rep 1 : F), x₂ ^ q]
        (baerEmbedVec_ne_zero K p₁ (x₂ ^ q)) := by
  rw [baerInvolution_pointMap_mk]; congr 1; ext i
  fin_cases i <;> simp [baerSemilinear, (hK_mem _).mp (p₁.rep 0).2, (hK_mem _).mp (p₁.rep 1).2]

private noncomputable def mkBaerOrbitPt {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (p₁ : ProjPoint K 1) {x₂ : F} (hx₂ : x₂ ∉ K) :
    InvolutionOrbitPoint (baerInvolution F hF) :=
  ⟨⟦⟨Projectivization.mk F ![(p₁.rep 0 : F), (p₁.rep 1 : F), x₂] (baerEmbedVec_ne_zero K p₁ x₂),
    by
      rw [baer_pointMap_baerEmbedVec hF K hK_mem, ne_eq, proj_mk_eq_iff_smul]; rintro ⟨c, -, hc⟩
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, p₁.rep i₀ ≠ 0 := Function.ne_iff.mp p₁.rep_ne_zero
      have h0 : c * (p₁.rep i₀ : F) = (p₁.rep i₀ : F) := by
        fin_cases i₀; exacts [by simpa using hc 0, by simpa using hc 1]
      have hc1 : c = 1 :=
        mul_right_cancel₀ (fun h ↦ hi₀ (Subtype.ext h)) (h0.trans (one_mul _).symm)
      exact hx₂ ((hK_mem x₂).mpr (by simpa [hc1] using hc 2))⟩⟧⟩

private lemma mkBaerOrbitPt_eq_iff {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (p₁ p₁' : ProjPoint K 1) {x₂ x₂' : F} (hx₂ : x₂ ∉ K) (hx₂' : x₂' ∉ K) :
    mkBaerOrbitPt hF K hK_mem p₁ hx₂ = mkBaerOrbitPt hF K hK_mem p₁' hx₂' ↔
      p₁ = p₁' ∧ (x₂ = x₂' ∨ x₂ = x₂' ^ q) := by
  have heq_proj : ∀ y₂ y₂' : F,
      Projectivization.mk F ![(p₁'.rep 0 : F), (p₁'.rep 1 : F), y₂']
          (baerEmbedVec_ne_zero K p₁' y₂') =
        Projectivization.mk F ![(p₁.rep 0 : F), (p₁.rep 1 : F), y₂]
          (baerEmbedVec_ne_zero K p₁ y₂) → p₁ = p₁' ∧ y₂ = y₂' := fun y₂ y₂' heq ↦ by
    rw [proj_mk_eq_iff_smul] at heq; obtain ⟨c, -, hc⟩ := heq
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, p₁'.rep i₀ ≠ 0 := Function.ne_iff.mp p₁'.rep_ne_zero
    have hci : ∀ i : Fin 2, c * (p₁'.rep i : F) = (p₁.rep i : F) := fun i ↦ by
      fin_cases i; exacts [by simpa using hc 0, by simpa using hc 1]
    have hi₀F : (p₁'.rep i₀ : F) ≠ 0 := fun h ↦ hi₀ (Subtype.ext h)
    have hcK : c ∈ K := (eq_div_of_mul_eq hi₀F (hci i₀)) ▸ K.div_mem (p₁.rep i₀).2 (p₁'.rep i₀).2
    have hp_eq : p₁ = p₁' := by
      rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₁',
        Projectivization.mk_eq_mk_iff' K]
      exact ⟨⟨c, hcK⟩, funext fun i ↦ Subtype.ext (hci i)⟩
    subst hp_eq
    have hc1 : c = 1 := mul_right_cancel₀ hi₀F ((hci i₀).trans (one_mul _).symm)
    exact ⟨rfl, by simpa [hc1] using (hc 2).symm⟩
  constructor
  · rintro heq; rcases Quotient.exact (InvolutionOrbitPoint.ext_iff.mp heq) with h | h
    · obtain ⟨hp, hx⟩ := heq_proj x₂ x₂' h; exact ⟨hp, Or.inl hx⟩
    · obtain ⟨hp, hx⟩ :=
        heq_proj (x₂ ^ q) x₂' (h.trans (baer_pointMap_baerEmbedVec hF K hK_mem p₁ x₂))
      exact ⟨hp, Or.inr (by have hxq := congrArg (· ^ q) hx; rwa [baer_pow_q_sq hF] at hxq)⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · exact InvolutionOrbitPoint.ext (Quotient.sound (Or.inr (by
        rw [baer_pointMap_baerEmbedVec hF K hK_mem, baer_pow_q_sq hF])))

private lemma mem_baerSelfDual_mkBaerOrbitPt_iff {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (p₁ p₁' : ProjPoint K 1) {x₂ c : F} (hx₂ : x₂ ∉ K) (hc : c ∉ K) :
    mkBaerOrbitPt hF K hK_mem p₁ hx₂ ∈ baerSelfDual hF (mkBaerOrbitPt hF K hK_mem p₁' hc) ↔
      (p₁'.rep 0 : F) * (p₁.rep 0 : F) + (p₁'.rep 1 : F) * (p₁.rep 1 : F) + c * x₂ = 0 ∨
        (p₁'.rep 0 : F) * (p₁.rep 0 : F) + (p₁'.rep 1 : F) * (p₁.rep 1 : F) +
          c * x₂ ^ q = 0 := by
  change _ ∈ lineOfPoint F _ ∨ _ ∈ lineOfPoint F _ ↔ _
  rw [baer_pointMap_baerEmbedVec hF K hK_mem, mem_lineOfPoint_iff, mem_lineOfPoint_iff]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linear_combination h

private noncomputable def baerPtSet {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [Fintype (ProjPoint K 1)]
    (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x) (S : Finset F) (hS : ∀ x ∈ S, x ∉ K) :
    Finset (InvolutionOrbitPoint (baerInvolution F hF)) :=
  (Finset.univ ×ˢ S.attach).image fun pc ↦ mkBaerOrbitPt hF K hK_mem pc.1 (hS pc.2.1 pc.2.2)

private noncomputable def baerLnSet {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [Fintype (ProjPoint K 1)]
    (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x) (S : Finset F) (hS : ∀ x ∈ S, x ∉ K) :
    Finset (InvolutionOrbitLine (baerInvolution F hF)) :=
  (baerPtSet hF K hK_mem S hS).image (baerSelfDual hF)

private lemma mem_baerPtSet_iff {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [Fintype (ProjPoint K 1)]
    (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x) (S : Finset F) (hS : ∀ x ∈ S, x ∉ K)
    {p : InvolutionOrbitPoint (baerInvolution F hF)} :
    p ∈ baerPtSet hF K hK_mem S hS ↔
      ∃ (p₁ : ProjPoint K 1) (x₂ : F) (hx : x₂ ∈ S),
        p = mkBaerOrbitPt hF K hK_mem p₁ (hS x₂ hx) := by
  dsimp only [baerPtSet]; rw [Finset.mem_image]
  exact ⟨fun ⟨⟨p₁, ⟨x₂, hx⟩⟩, _, h⟩ ↦ ⟨p₁, x₂, hx, h.symm⟩,
    fun ⟨p₁, x₂, hx, h⟩ ↦ ⟨(p₁, ⟨x₂, hx⟩),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩, h.symm⟩⟩

private lemma mem_baerLnSet_iff {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [Fintype (ProjPoint K 1)]
    (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x) (S : Finset F) (hS : ∀ x ∈ S, x ∉ K)
    {l : InvolutionOrbitLine (baerInvolution F hF)} :
    l ∈ baerLnSet hF K hK_mem S hS ↔
      ∃ (p₁ : ProjPoint K 1) (c : F) (hc : c ∈ S),
        l = baerSelfDual hF (mkBaerOrbitPt hF K hK_mem p₁ (hS c hc)) := by
  dsimp only [baerLnSet]; rw [Finset.mem_image]
  exact ⟨fun ⟨_, hp, hl⟩ ↦ let ⟨p₁, c, hc, h⟩ := (mem_baerPtSet_iff hF K hK_mem S hS).mp hp
      ⟨p₁, c, hc, hl.symm.trans (congrArg _ h)⟩,
    fun ⟨p₁, c, hc, hl⟩ ↦ ⟨_, (mem_baerPtSet_iff hF K hK_mem S hS).mpr ⟨p₁, c, hc, rfl⟩, hl.symm⟩⟩

private lemma card_baerPtSet_eq {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [Fintype (ProjPoint K 1)]
    (hK_card : Nat.card K = q) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (S : Finset F) (hS : ∀ x ∈ S, x ∉ K) (hS_ne : ∀ x ∈ S, ∀ y ∈ S, x ≠ y ^ q) :
    (baerPtSet hF K hK_mem S hS).card = (q + 1) * S.card := by
  have hinj : Function.Injective (fun pc : ProjPoint K 1 × {x : F // x ∈ S} ↦
      mkBaerOrbitPt hF K hK_mem pc.1 (hS pc.2.1 pc.2.2)) := by
    rintro ⟨p₁, ⟨x₁, hx₁⟩⟩ ⟨p₂, ⟨x₂, hx₂⟩⟩ heq
    rw [mkBaerOrbitPt_eq_iff] at heq
    rcases heq with ⟨rfl, rfl | hxq⟩; exacts [rfl, absurd hxq (hS_ne x₁ hx₁ x₂ hx₂)]
  dsimp only [baerPtSet]
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
    baer_card_projPoint_one K hK_card, Finset.card_attach]

private lemma card_baerPtSet_Ico {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q a b : ℕ}
    (hF : Fintype.card F = q ^ 2) (hq : 2 ≤ q) (K : Subfield F) [Fintype (ProjPoint K 1)]
    (hK_card : Nat.card K = q) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x) (g : Fˣ)
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) (hord_ζ : orderOf (g ^ (q - 1)) = q + 1)
    (ha : 1 ≤ a) (hb : 2 * b ≤ q + 2)
    (hS : ∀ x ∈ baerS q (g ^ (q - 1)) (Finset.Ico a b), x ∉ K) :
    (baerPtSet hF K hK_mem (baerS q (g ^ (q - 1)) (Finset.Ico a b)) hS).card =
      (q ^ 2 - 1) * (b - a) := by
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]; ring
  have hne := baerS_pow_ne_q hF (by omega) hord_ζ (I := Finset.Ico a b) (J := Finset.Ico a b)
    (fun i hi ↦ by have := Finset.mem_Ico.mp hi; omega)
    (fun i hi j hj ↦ by have := Finset.mem_Ico.mp hi; have := Finset.mem_Ico.mp hj; omega)
  have hSc : (baerS q (g ^ (q - 1)) (Finset.Ico a b)).card = (b - a) * (q - 1) := by
    rw [card_baerS hF hq g hg _ fun i hi ↦ by have := Finset.mem_Ico.mp hi; omega, Nat.card_Ico]
  rw [card_baerPtSet_eq hF K hK_card hK_mem _ hS hne, hSc, hfac]; ring

private lemma baer_incFree_Ico {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q f : ℕ}
    (hF : Fintype.card F = q ^ 2) (hq : 1 ≤ q) (hf4 : 4 * f ≤ q + 1)
    (K : Subfield F) [Fintype (ProjPoint K 1)] (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    {ζ : Fˣ} (hord_ζ : orderOf ζ = q + 1)
    (hSX : ∀ x ∈ baerS q ζ (Finset.Ico 1 (f + 1)), x ∉ K)
    (hSY : ∀ c ∈ baerS q ζ (Finset.Ico (f + 1) (2 * f + 1)), c ∉ K) :
    IsIncidenceFree (InvolutionOrbitPoint (baerInvolution F hF))
      (InvolutionOrbitLine (baerInvolution F hF))
      (baerPtSet hF K hK_mem (baerS q ζ (Finset.Ico 1 (f + 1))) hSX : Set _)
      (baerLnSet hF K hK_mem (baerS q ζ (Finset.Ico (f + 1) (2 * f + 1))) hSY : Set _) := by
  intro p hp l hl hmem
  obtain ⟨p₁, x₂, hxS, rfl⟩ := (mem_baerPtSet_iff hF K hK_mem _ hSX).mp (Finset.mem_coe.mp hp)
  obtain ⟨p₁', c, hcS, rfl⟩ := (mem_baerLnSet_iff hF K hK_mem _ hSY).mp (Finset.mem_coe.mp hl)
  rw [mem_baerSelfDual_mkBaerOrbitPt_iff] at hmem
  let s : F := (p₁'.rep 0 : F) * (p₁.rep 0 : F) + (p₁'.rep 1 : F) * (p₁.rep 1 : F)
  have hsK : s ∈ K := K.add_mem (K.mul_mem (p₁'.rep 0).2 (p₁.rep 0).2)
    (K.mul_mem (p₁'.rep 1).2 (p₁.rep 1).2)
  obtain ⟨hx₂_ne, i, hi, hxi⟩ := (Finset.mem_filter.mp hxS).2
  obtain ⟨hc_ne, j, hj, hcj⟩ := (Finset.mem_filter.mp hcS).2
  have hi' := Finset.mem_Ico.mp hi; have hj' := Finset.mem_Ico.mp hj
  have hpow1 : ∀ y : F, y ≠ 0 → c * y + s = 0 → (c * y) ^ (q - 1) = 1 := fun y hy hcy ↦
    mul_right_cancel₀ (mul_ne_zero hc_ne hy) (by
      have hcyK : c * y ∈ K := (show c * y = -s by linear_combination hcy) ▸ K.neg_mem hsK
      rw [← pow_succ, Nat.sub_add_cancel hq, (hK_mem _).mp hcyK, one_mul])
  rcases hmem with h | h
  · have h1 := hpow1 x₂ hx₂_ne (by linear_combination h)
    rw [mul_pow, hxi, hcj, mul_comm ((ζ : F) ^ j), ← pow_add] at h1
    have hζ1 : ζ ^ (i + j) = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)
    exact absurd (Nat.le_of_dvd (by omega) (hord_ζ ▸ orderOf_dvd_of_pow_eq_one hζ1)) (by omega)
  · have h1 := hpow1 (x₂ ^ q) (pow_ne_zero q hx₂_ne) (by linear_combination h)
    have hζ_eq : ζ ^ i = ζ ^ j := Units.ext (by
      have hmul : (c * x₂ ^ q) ^ (q - 1) * x₂ ^ (q - 1) = x₂ ^ (q - 1) := by rw [h1, one_mul]
      rw [mul_pow, mul_assoc, baer_pow_q_mul hF hq hx₂_ne, mul_one] at hmul
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← hxi, ← hcj, hmul])
    exact absurd (pow_injOn_Iio_orderOf (hord_ζ ▸ (by omega : i < q + 1))
      (hord_ζ ▸ (by omega : j < q + 1)) hζ_eq) (by omega)

private lemma card_baerLnSet_filter_mem_le {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [Fintype (ProjPoint K 1)]
    (hK_card : Nat.card K = q) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (S : Finset F) (hS_notK : ∀ c ∈ S, c ∉ K)
    (u : InvolutionOrbitPoint (baerInvolution F hF)) :
    ((baerLnSet hF K hK_mem S hS_notK).filter (u ∈ ·)).card ≤ q + 1 := by
  classical
  have hq0 : q ≠ 0 := by have := card_base_ge_two hF; omega
  obtain ⟨uq⟩ := u; induction uq using Quotient.ind with | _ u₀ =>
  rcases u₀ with ⟨u₀, hu₀⟩; induction u₀ using Projectivization.ind with | h v hv =>
  by_cases hv2 : v 2 = 0
  · have hEmpty : ((baerLnSet hF K hK_mem S hS_notK).filter
        (⟨⟦⟨Projectivization.mk F v hv, hu₀⟩⟧⟩ ∈ ·)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro l hl hmem
      obtain ⟨p₁, c, hcS, rfl⟩ := (mem_baerLnSet_iff hF K hK_mem S hS_notK).mp hl
      change _ ∈ lineOfPoint F _ ∨ _ ∈ lineOfPoint F _ at hmem
      rw [baerInvolution_pointMap_mk, mem_lineOfPoint_iff, mem_lineOfPoint_iff] at hmem
      simp only [Fin.sum_univ_three, baerSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv2, zero_mul, add_zero,
        zero_pow hq0] at hmem
      have hdot : v 0 * (p₁.rep 0 : F) + v 1 * (p₁.rep 1 : F) = 0 := hmem.elim id fun h ↦ by
        have hq := congrArg (baerFrobenius F hF) h
        simpa only [map_add, map_mul, map_zero, baerFrobenius_apply, (hK_mem _).mp (p₁.rep 0).2,
          (hK_mem _).mp (p₁.rep 1).2, baer_pow_q_sq hF] using hq
      apply hu₀; rw [baer_pointMap_fixed_iff hF K hK_mem]
      let w : Fin 3 → K := ![p₁.rep 1, -p₁.rep 0, 0]
      have hw : w ≠ 0 := fun h0 ↦ p₁.rep_ne_zero (funext fun i ↦ by
        fin_cases i; exacts [neg_eq_zero.mp (congrFun h0 1), congrFun h0 0])
      refine ⟨Projectivization.mk K w hw, ?_⟩
      rw [liftKPoint_mk, eq_comm, Projectivization.mk_eq_mk_iff' F]
      by_cases hp1 : (p₁.rep 1 : F) = 0
      · have hp0 : (p₁.rep 0 : F) ≠ 0 := fun h0 ↦ p₁.rep_ne_zero (funext fun i ↦ by
          fin_cases i <;> exact Subtype.ext (by simp [h0, hp1]))
        have hv0 : v 0 = 0 := by
          rw [hp1, mul_zero, add_zero, mul_eq_zero] at hdot; exact hdot.resolve_right hp0
        refine ⟨-v 1 / (p₁.rep 0 : F), funext fun i ↦ ?_⟩
        fin_cases i <;> simp [w, hv0, hp1, hv2, div_mul_cancel₀ _ hp0]
      · refine ⟨v 0 / (p₁.rep 1 : F), funext fun i ↦ ?_⟩
        fin_cases i
        · change (v 0 / (p₁.rep 1 : F)) * (p₁.rep 1 : F) = v 0; exact div_mul_cancel₀ _ hp1
        · change (v 0 / (p₁.rep 1 : F)) * (-(p₁.rep 0 : F)) = v 1
          apply mul_right_cancel₀ hp1; field_simp [hp1]; linear_combination -hdot
        · simp [w, hv2]
    rw [hEmpty, Finset.card_empty]; omega
  · let uorb : InvolutionOrbitPoint (baerInvolution F hF) :=
      ⟨⟦⟨Projectivization.mk F v hv, hu₀⟩⟧⟩
    let f : ProjPoint K 1 → InvolutionOrbitLine (baerInvolution F hF) := fun p₁ ↦
      let c₀ := -((p₁.rep 0 : F) * v 0 + (p₁.rep 1 : F) * v 1) / v 2
      if hc₀ : c₀ ∉ K then baerSelfDual hF (mkBaerOrbitPt hF K hK_mem p₁ hc₀)
      else baerSelfDual hF uorb
    have hsub : ((baerLnSet hF K hK_mem S hS_notK).filter (uorb ∈ ·)) ⊆ Finset.univ.image f := by
      intro l hl; obtain ⟨hl_img, hmem⟩ := Finset.mem_filter.mp hl
      obtain ⟨p₁, c, hcS, rfl⟩ := (mem_baerLnSet_iff hF K hK_mem S hS_notK).mp hl_img
      let c₀ := -((p₁.rep 0 : F) * v 0 + (p₁.rep 1 : F) * v 1) / v 2
      have hsol : c = c₀ ∨ c = c₀ ^ q := by
        change _ ∈ lineOfPoint F _ ∨ _ ∈ lineOfPoint F _ at hmem
        rw [baerInvolution_pointMap_mk, mem_lineOfPoint_iff, mem_lineOfPoint_iff] at hmem
        simp only [Fin.sum_univ_three, baerSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmem
        rcases hmem with h | h
        · exact Or.inl (eq_div_of_mul_eq hv2 (by linear_combination h))
        · have hc₀q : c₀ ^ q =
              -((p₁.rep 0 : F) * v 0 ^ q + (p₁.rep 1 : F) * v 1 ^ q) / v 2 ^ q := by
            rw [← baerFrobenius_apply hF]
            simp only [c₀, map_div₀, map_neg, map_add, map_mul, baerFrobenius_apply,
              (hK_mem _).mp (p₁.rep 0).2, (hK_mem _).mp (p₁.rep 1).2]
          exact Or.inr ((eq_div_of_mul_eq (pow_ne_zero q hv2)
            (by linear_combination h)).trans hc₀q.symm)
      have hc₀ : c₀ ∉ K := fun hc₀K ↦ hS_notK c hcS (by
        rcases hsol with rfl | rfl; exacts [hc₀K, by rwa [(hK_mem c₀).mp hc₀K]])
      refine Finset.mem_image.mpr ⟨p₁, Finset.mem_univ _, ?_⟩
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hc₀)]
      congr 1; rw [mkBaerOrbitPt_eq_iff]
      exact ⟨rfl, hsol.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (by rw [h, baer_pow_q_sq hF])⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (baer_card_projPoint_one K hK_card).le)

private lemma card_baerPtSet_filter_mem_le {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [Fintype (ProjPoint K 1)]
    (hK_card : Nat.card K = q) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (S : Finset F) (hS_notK : ∀ x ∈ S, x ∉ K)
    (l : InvolutionOrbitLine (baerInvolution F hF)) :
    ((baerPtSet hF K hK_mem S hS_notK).filter (· ∈ l)).card ≤ q + 1 := by
  refine (Finset.card_le_card_of_injOn (baerSelfDual hF) (fun p hp ↦ ?_)
    (baerSelfDual hF).injective.injOn).trans
    (card_baerLnSet_filter_mem_le hF K hK_card hK_mem S hS_notK ((baerSelfDual hF).symm l))
  obtain ⟨hpX, hpl⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpX, ?_⟩)
  rw [mem_baerSelfDual_comm, Equiv.apply_symm_apply]; exact hpl

private noncomputable def mkBaerBOrb {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    {a : F} (ha : a ∉ K) : InvolutionOrbitLine (baerInvolution F hF) :=
  baerSelfDual hF ⟨⟦⟨Projectivization.mk F ![a, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)), by
    rw [baerInvolution_pointMap_mk, ne_eq, proj_mk_eq_iff_smul]; rintro ⟨c, -, hc⟩
    have hc1 : c = 1 := by simpa [baerSemilinear, one_pow] using hc 1
    exact ha ((hK_mem a).mpr (by simpa [baerSemilinear, hc1] using hc 0))⟩⟧⟩

private lemma mkBaerBOrb_eq_iff {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    {a₁ a₂ : F} (ha₁ : a₁ ∉ K) (ha₂ : a₂ ∉ K) :
    mkBaerBOrb hF K hK_mem ha₁ = mkBaerBOrb hF K hK_mem ha₂ ↔ a₂ = a₁ ∨ a₂ = a₁ ^ q := by
  have hq0 : q ≠ 0 := by have := card_base_ge_two hF; omega
  simp only [mkBaerBOrb, (baerSelfDual hF).injective.eq_iff, InvolutionOrbitPoint.ext_iff,
    Quotient.eq_iff_equiv]
  constructor
  · rintro (h | h)
    · rw [proj_mk_eq_iff_smul] at h; obtain ⟨c, -, hc⟩ := h
      exact Or.inl (by simpa [show c = 1 by simpa using hc 1] using hc 0)
    · have hv : Projectivization.mk F ![a₂, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)) =
          (baerInvolution F hF).pointMap (Projectivization.mk F ![a₁, 1, 0] _) := h
      rw [baerInvolution_pointMap_mk, proj_mk_eq_iff_smul] at hv; obtain ⟨c, -, hc⟩ := hv
      have hc1 : c = 1 := by simpa [baerSemilinear, one_pow] using hc 1
      exact Or.inr (by simpa [baerSemilinear, hc1] using hc 0)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      change Projectivization.mk F ![a₁ ^ q, 1, 0] _ =
        (baerInvolution F hF).pointMap (Projectivization.mk F ![a₁, 1, 0] _)
      rw [baerInvolution_pointMap_mk]
      congr 1; ext i; fin_cases i <;> simp [baerSemilinear, one_pow, zero_pow hq0]

private def baerKCompl {F : Type*} [Field F] [Fintype F] (K : Subfield F)
    [DecidablePred (· ∈ K)] : Finset F :=
  Finset.univ.filter fun x : F ↦ ¬ (x ∈ K)

private lemma mem_baerKCompl_iff {F : Type*} [Field F] [Fintype F] (K : Subfield F)
    [DecidablePred (· ∈ K)] {x : F} : x ∈ baerKCompl K ↔ x ∉ K := by simp [baerKCompl]

private noncomputable def baerBSet {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [DecidablePred (· ∈ K)]
    (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x) :
    Finset (InvolutionOrbitLine (baerInvolution F hF)) :=
  (baerKCompl K).attach.image fun a ↦ mkBaerBOrb hF K hK_mem ((mem_baerKCompl_iff K).mp a.2)

private lemma mem_baerBSet_iff {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [DecidablePred (· ∈ K)]
    (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    {l : InvolutionOrbitLine (baerInvolution F hF)} :
    l ∈ baerBSet hF K hK_mem ↔
      ∃ (a : F) (ha : a ∉ K), l = mkBaerBOrb hF K hK_mem ha := by
  dsimp only [baerBSet]; rw [Finset.mem_image]
  exact ⟨fun ⟨⟨a, ha⟩, _, h⟩ ↦ ⟨a, (mem_baerKCompl_iff K).mp ha, h.symm⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨⟨a, (mem_baerKCompl_iff K).mpr ha⟩, Finset.mem_attach _ _, h.symm⟩⟩

private lemma baer_block_B_card {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [DecidablePred (· ∈ K)]
    (hK_card : Nat.card K = q) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x) :
    2 * (baerBSet hF K hK_mem).card = q ^ 2 - q := by
  have hfB_mem : ∀ x : baerKCompl K, x.1 ^ q ∈ baerKCompl K := fun ⟨a, ha⟩ ↦
    (mem_baerKCompl_iff K).mpr fun hq ↦ (mem_baerKCompl_iff K).mp ha (by
      have hq' := (hK_mem _).mp hq; rw [baer_pow_q_sq hF] at hq'; exact (hK_mem a).mpr hq'.symm)
  have h2 := card_image_of_free_invol (baerKCompl K) (fun x ↦ ⟨x.1 ^ q, hfB_mem x⟩)
    (fun ⟨a, ha⟩ h ↦ (mem_baerKCompl_iff K).mp ha ((hK_mem a).mpr (congrArg Subtype.val h)))
    (fun ⟨_, _⟩ ↦ Subtype.ext (baer_pow_q_sq hF _))
    (fun x ↦ mkBaerBOrb hF K hK_mem ((mem_baerKCompl_iff K).mp x.2))
    (fun x y ↦ by rw [mkBaerBOrb_eq_iff, Subtype.ext_iff, Subtype.ext_iff])
  have hK_fin : (Finset.univ.filter fun x : F ↦ x ∈ K).card = q := by
    rw [← Fintype.card_subtype (fun x : F ↦ x ∈ K), Fintype.card_congr (Equiv.refl K),
      ← Nat.card_eq_fintype_card, hK_card]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (p := fun x : F ↦ x ∈ K)
  rw [Finset.card_univ, hF, hK_fin] at hsplit
  change 2 * (baerBSet hF K hK_mem).card = (baerKCompl K).card at h2
  dsimp only [baerKCompl] at h2; omega

private lemma baer_block_B_filter_mem_le {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [DecidablePred (· ∈ K)]
    (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (u : InvolutionOrbitPoint (baerInvolution F hF)) :
    ((baerBSet hF K hK_mem).filter (u ∈ ·)).card ≤ 1 := by
  have hq0 : q ≠ 0 := by have := card_base_ge_two hF; omega
  obtain ⟨uq⟩ := u; induction uq using Quotient.ind with | _ u₀ =>
  rcases u₀ with ⟨u₀, hu₀⟩; induction u₀ using Projectivization.ind with | h v hv =>
  refine Finset.card_le_one.mpr fun l₁ hl₁ l₂ hl₂ ↦ ?_
  obtain ⟨hl₁B, hm₁⟩ := Finset.mem_filter.mp hl₁; obtain ⟨hl₂B, hm₂⟩ := Finset.mem_filter.mp hl₂
  obtain ⟨a₁, ha₁K, rfl⟩ := (mem_baerBSet_iff hF K hK_mem).mp hl₁B
  obtain ⟨a₂, ha₂K, rfl⟩ := (mem_baerBSet_iff hF K hK_mem).mp hl₂B
  by_cases hv0 : v 0 = 0
  · exfalso
    have hv1 : v 1 ≠ 0 := fun hv1 ↦ hu₀ (by
      rw [baerInvolution_pointMap_mk, proj_mk_eq_iff_smul]
      have hv2 : v 2 ≠ 0 := fun h2 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1, h2])
      refine ⟨v 2 / v 2 ^ q, div_ne_zero hv2 (pow_ne_zero q hv2), fun i ↦ ?_⟩
      fin_cases i <;> simp [baerSemilinear, hv0, hv1, zero_pow hq0,
        div_mul_cancel₀ _ (pow_ne_zero q hv2)])
    change _ ∈ lineOfPoint F _ ∨ _ ∈ lineOfPoint F _ at hm₁
    rw [baerInvolution_pointMap_mk, mem_lineOfPoint_iff, mem_lineOfPoint_iff] at hm₁
    simp only [Fin.sum_univ_three, baerSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv0, zero_mul,
      zero_pow hq0, mul_zero, zero_add, add_zero, mul_one] at hm₁
    exact hm₁.elim hv1 (fun h ↦ pow_ne_zero q hv1 h)
  · have hsolve : ∀ (a : F) (ha : a ∉ K),
        ⟨⟦⟨Projectivization.mk F v hv, hu₀⟩⟧⟩ ∈ mkBaerBOrb hF K hK_mem ha →
        a = -v 1 / v 0 ∨ a = (-v 1 / v 0) ^ q := fun a _ hm ↦ by
      change _ ∈ lineOfPoint F _ ∨ _ ∈ lineOfPoint F _ at hm
      rw [baerInvolution_pointMap_mk, mem_lineOfPoint_iff, mem_lineOfPoint_iff] at hm
      simp only [Fin.sum_univ_three, baerSemilinear, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
        add_zero] at hm
      rcases hm with h | h
      · exact Or.inl (eq_div_of_mul_eq hv0 (by linear_combination h))
      · have hc₀q : (-v 1 / v 0) ^ q = -(v 1 ^ q) / v 0 ^ q := by
          rw [← baerFrobenius_apply hF]; simp only [map_div₀, map_neg, baerFrobenius_apply]
        exact Or.inr ((eq_div_of_mul_eq (pow_ne_zero q hv0)
          (by linear_combination h)).trans hc₀q.symm)
    have hs1 := hsolve a₁ ha₁K hm₁; have hs2 := hsolve a₂ ha₂K hm₂
    have ha0 : -v 1 / v 0 ∉ K := fun hK ↦ ha₁K (by
      rcases hs1 with rfl | rfl; exacts [hK, by rwa [(hK_mem _).mp hK]])
    exact ((mkBaerBOrb_eq_iff hF K hK_mem ha0 ha₁K).mpr hs1).symm.trans
      ((mkBaerBOrb_eq_iff hF K hK_mem ha0 ha₂K).mpr hs2)

private lemma baer_disjoint_lnSet_B {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [DecidablePred (· ∈ K)]
    [Fintype (ProjPoint K 1)] (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (S : Finset F) (hS_notK : ∀ c ∈ S, c ∉ K) (hS_ne0 : ∀ c ∈ S, c ≠ 0) :
    Disjoint (baerLnSet hF K hK_mem S hS_notK) (baerBSet hF K hK_mem) := by
  refine Finset.disjoint_left.mpr fun l hlY hlB ↦ ?_
  obtain ⟨p₁, c, hcS, rfl⟩ := (mem_baerLnSet_iff hF K hK_mem S hS_notK).mp hlY
  obtain ⟨a, _, heq⟩ := (mem_baerBSet_iff hF K hK_mem).mp hlB
  rcases Quotient.exact (InvolutionOrbitPoint.ext_iff.mp ((baerSelfDual hF).injective heq)) with
      h | h
  · rw [proj_mk_eq_iff_smul] at h; obtain ⟨u, -, hu⟩ := h
    exact hS_ne0 c hcS (by simpa using (hu 2).symm)
  · have hv : Projectivization.mk F ![a, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)) =
        (baerInvolution F hF).pointMap
          (Projectivization.mk F ![(p₁.rep 0 : F), (p₁.rep 1 : F), c] _) := h
    rw [baer_pointMap_baerEmbedVec hF K hK_mem, proj_mk_eq_iff_smul] at hv
    obtain ⟨u, -, hu⟩ := hv; exact pow_ne_zero q (hS_ne0 c hcS) (by simpa using (hu 2).symm)

private lemma baer_incFree_ptSet_B {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hF : Fintype.card F = q ^ 2) (K : Subfield F) [DecidablePred (· ∈ K)]
    [Fintype (ProjPoint K 1)] (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    (S : Finset F) (hS_notK : ∀ x ∈ S, x ∉ K) :
    IsIncidenceFree (InvolutionOrbitPoint (baerInvolution F hF))
      (InvolutionOrbitLine (baerInvolution F hF))
      (baerPtSet hF K hK_mem S hS_notK : Set _) (baerBSet hF K hK_mem : Set _) := by
  intro p hp l hl hmem
  obtain ⟨p₁, x₂, _, rfl⟩ := (mem_baerPtSet_iff hF K hK_mem S hS_notK).mp (Finset.mem_coe.mp hp)
  obtain ⟨a, haK, rfl⟩ := (mem_baerBSet_iff hF K hK_mem).mp (Finset.mem_coe.mp hl)
  change _ ∈ lineOfPoint F _ ∨ _ ∈ lineOfPoint F _ at hmem
  rw [baer_pointMap_baerEmbedVec hF K hK_mem, mem_lineOfPoint_iff, mem_lineOfPoint_iff] at hmem
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one, mul_zero, add_zero] at hmem
  have hdot : (p₁.rep 0 : F) * a + (p₁.rep 1 : F) = 0 := hmem.elim id id
  by_cases hp0 : p₁.rep 0 = 0
  · exact p₁.rep_ne_zero (funext fun i ↦ by
      fin_cases i; exacts [hp0, Subtype.ext (by simpa [hp0] using hdot)])
  · have ha_eq : a = -(p₁.rep 1 : F) / (p₁.rep 0 : F) :=
      eq_div_of_mul_eq (fun h ↦ hp0 (Subtype.ext h)) (by linear_combination hdot)
    exact haK (ha_eq ▸ K.div_mem (K.neg_mem (p₁.rep 1).2) (p₁.rep 0).2)

private lemma baer_mod3_Y2_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q f : ℕ}
    (hF : Fintype.card F = q ^ 2) (hq : 2 ≤ q) (K : Subfield F) [Fintype (ProjPoint K 1)]
    (hK_card : Nat.card K = q) (hK_mem : ∀ x : F, x ∈ K ↔ x ^ q = x)
    {ζ : Fˣ} (hord_ζ : orderOf ζ = q + 1) (h4f : 4 * f = q + 1)
    (hS : ∀ c ∈ baerS q ζ {2 * f}, c ∉ K) :
    2 * (baerLnSet hF K hK_mem (baerS q ζ {2 * f}) hS).card =
      (q + 1) * (baerS q ζ {2 * f}).card := by
  let S₂ := baerS q ζ {2 * f}
  let s₂ : Finset (ProjPoint K 1 × {x : F // x ∈ S₂}) := Finset.univ ×ˢ S₂.attach
  have hf_mem : ∀ x : s₂, (x.1.2.1 ^ q) ∈ S₂ := fun ⟨⟨_, ⟨c, hc⟩⟩, _⟩ ↦ by
    obtain ⟨hc0, i, hi, hci⟩ := (Finset.mem_filter.mp hc).2
    rw [Finset.mem_singleton] at hi; subst hi
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, pow_ne_zero q hc0, 2 * f, Finset.mem_singleton.mpr rfl, ?_⟩
    have hprod := baer_pow_q_mul hF (by omega) hc0
    have hζsq : (ζ : F) ^ (2 * f) * (ζ : F) ^ (2 * f) = 1 := by
      rw [← pow_add, show 2 * f + 2 * f = q + 1 by omega, ← Units.val_pow_eq_pow_val,
        ← hord_ζ, pow_orderOf_eq_one, Units.val_one]
    rw [hci] at hprod; have hmul := congrArg (· * (ζ : F) ^ (2 * f)) hprod
    rwa [mul_assoc, hζsq, mul_one, one_mul] at hmul
  let f₂ : s₂ → s₂ := fun x ↦ ⟨(x.1.1, ⟨x.1.2.1 ^ q, hf_mem x⟩),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩⟩
  let g₂ : s₂ → InvolutionOrbitPoint (baerInvolution F hF) := fun x ↦
    mkBaerOrbitPt hF K hK_mem x.1.1 (hS x.1.2.1 x.1.2.2)
  have h2 := card_image_of_free_invol s₂ f₂
    (fun ⟨⟨_, ⟨c, hc⟩⟩, _⟩ h ↦ hS c hc ((hK_mem c).mpr (congrArg (fun x : s₂ ↦ x.1.2.1) h)))
    (fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (baer_pow_q_sq hF _)))) g₂
    (by
      rintro ⟨⟨p₁, ⟨c₁, _⟩⟩, _⟩ ⟨⟨p₂, ⟨c₂, _⟩⟩, _⟩
      simp only [g₂, f₂, mkBaerOrbitPt_eq_iff, Subtype.ext_iff, Prod.ext_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl ⟨h1.symm, h.symm⟩)
          (fun h ↦ Or.inr ⟨h1.symm, by rw [h, baer_pow_q_sq hF]⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, Or.inl h2.symm⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, Or.inr (by rw [h2, baer_pow_q_sq hF])⟩)⟩)
  have himg : s₂.attach.image g₂ = baerPtSet hF K hK_mem S₂ hS := by
    ext p; rw [mem_baerPtSet_iff, Finset.mem_image]
    exact ⟨fun ⟨⟨⟨p₁, ⟨c, hc⟩⟩, _⟩, _, h⟩ ↦ ⟨p₁, c, hc, h.symm⟩, fun ⟨p₁, c, hc, h⟩ ↦
      ⟨⟨(p₁, ⟨c, hc⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩⟩,
        Finset.mem_attach _ _, h.symm⟩⟩
  rw [himg] at h2
  change 2 * ((baerPtSet hF K hK_mem S₂ hS).image (baerSelfDual hF)).card = (q + 1) * S₂.card
  rw [Finset.card_image_of_injective _ (baerSelfDual hF).injective, h2, Finset.card_product,
    baer_card_projPoint_one K hK_card, Finset.card_attach]

private lemma baer_deg_split {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ} (hq11 : 11 ≤ q)
    (T : Finset α) (P : α → Prop) [DecidablePred P]
    (htot : (Finset.univ.filter P).card = q ^ 2) (hle : (T.filter P).card ≤ q + 2)
    {n : ℕ} (hn : n ≤ (q ^ 2 - 1) * ((q + 1) / 4)) :
    2 * (n : ℝ) / ((q ^ 2 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun a ↦ a ∉ T ∧ P a).card : ℝ) := by
  have hsplit : (Finset.univ.filter P).card =
      (T.filter P).card + (Finset.univ.filter fun a ↦ a ∉ T ∧ P a).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        (Finset.mem_filter.mp h₂).2.1 (Finset.mem_filter.mp h₁).1)]
    congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsub_le : q + 2 ≤ q ^ 2 := by nlinarith
  have hge_r : (q : ℝ) ^ 2 - ((q : ℝ) + 2) ≤
      ((Finset.univ.filter fun a ↦ a ∉ T ∧ P a).card : ℝ) := by
    have hr := (Nat.cast_le (α := ℝ)).mpr
      (show q ^ 2 - (q + 2) ≤ (Finset.univ.filter fun a ↦ a ∉ T ∧ P a).card by omega)
    rw [Nat.cast_sub hsub_le] at hr; push_cast at hr; exact hr
  have hcmp_nat : 2 * n ≤ q ^ 2 * (q ^ 2 - (q + 2)) := calc
    2 * n ≤ 4 * n := by omega
    _ ≤ (q ^ 2 - 1) * (4 * ((q + 1) / 4)) := by have := Nat.mul_le_mul_left 4 hn; linarith
    _ ≤ q ^ 2 * (q + 1) := Nat.mul_le_mul (Nat.sub_le (q ^ 2) 1) (Nat.mul_div_le (q + 1) 4)
    _ ≤ q ^ 2 * (q ^ 2 - (q + 2)) :=
        Nat.mul_le_mul_left (q ^ 2) (Nat.le_sub_of_add_le (by nlinarith))
  have hcmp_r : 2 * (n : ℝ) ≤ ((q : ℝ) ^ 2 - ((q : ℝ) + 2)) * (q : ℝ) ^ 2 := by
    have hr := (Nat.cast_le (α := ℝ)).mpr hcmp_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub_le] at hr; push_cast at hr; nlinarith
  rw [show ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) ^ 2 by push_cast; ring]
  exact ((div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)).mpr hcmp_r).trans hge_r

private lemma baer_upper_of_pair {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] {q : ℕ}
    (hq11 : 11 ≤ q) (hinst : IsDivisibleSemiBiplane P L (q * (q ^ 3 - 1) / 2) (q ^ 2))
    {X' : Finset P} {Y' : Finset L} (hXY' : IsEquinumerousIncidenceFree X' Y')
    (hX'_le : X'.card ≤ (q ^ 2 - 1) * ((q + 1) / 4))
    (hdegY' : ∀ p : P, (Y'.filter (p ∈ ·)).card ≤ q + 2)
    (hdegX' : ∀ l : L, (X'.filter (· ∈ l)).card ≤ q + 1) :
    (edgeDominationNumber P L : ℝ) ≤ ((q : ℝ) ^ 4 - (q : ℝ)) / 2 - (X'.card : ℝ) := by
  let _ : Fintype P := Fintype.ofFinite P; let _ : Fintype L := Fintype.ofFinite L
  let _ : DecidableEq P := Classical.decEq P; let _ : DecidableEq L := Classical.decEq L
  let _ := hinst.toIsSymmetricIncidenceType
  set v : ℕ := q * (q ^ 3 - 1) / 2
  have hv_eq : 2 * v = q * (q ^ 3 - 1) := Nat.mul_div_cancel' two_dvd_mul_sub_cube
  have hv_real : (v : ℝ) = ((q : ℝ) ^ 4 - (q : ℝ)) / 2 := baer_v_real (by omega)
  have hq2c : ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) ^ 2 := by push_cast; ring
  have hv_le : (v : ℝ) ≤ 9 / 5 * (((q ^ 2 : ℕ) : ℝ) ^ 2 / (2 : ℕ)) := by
    rw [hv_real, hq2c]; have : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have : (0 : ℝ) ≤ (q : ℝ) ^ 4 := by positivity
    nlinarith
  have hX_le_bound : (X'.card : ℝ) ≤ ((q ^ 2 : ℕ) : ℝ) ^ 2 / (10 * (2 : ℕ)) := by
    have hnat : X'.card * 20 ≤ (q ^ 2) ^ 2 := calc
      X'.card * 20 ≤ 5 * (q ^ 2 - 1) * (4 * ((q + 1) / 4)) := by
            have := Nat.mul_le_mul_left 20 hX'_le; linarith
      _ ≤ 5 * q ^ 2 * (q + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.sub_le (q ^ 2) 1)) (Nat.mul_div_le (q + 1) 4)
      _ ≤ (q ^ 2) ^ 2 := by nlinarith
    have hr : (X'.card : ℝ) * 20 ≤ ((q : ℝ) ^ 2) ^ 2 := by exact_mod_cast hnat
    rw [hq2c]; linarith
  have htac := IsIncidenceType.isTactical (P := P) (L := L) (v := v) (b := v)
    (k := q ^ 2) (r := q ^ 2) (lam := 2)
  have hsis_le := edgeDominationNumber_le_card_sub_of_sis (v := v) (k := q ^ 2) (lam := 2)
    hv_le (by nlinarith : 100 ≤ q ^ 2) hXY' hX_le_bound
    (fun p _ ↦ baer_deg_split hq11 Y' (p ∈ ·) (by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount]
      exact htac.lineCount_eq p) (hdegY' p) hX'_le)
    (fun l _ ↦ baer_deg_split hq11 X' (· ∈ l) (by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pointCount]
      exact htac.pointCount_eq l) ((hdegX' l).trans (by omega)) hX'_le)
  have hX'_le_v : X'.card ≤ v := by
    have h4X : 4 * X'.card ≤ (q ^ 2 - 1) * (q + 1) := calc
      4 * X'.card ≤ (q ^ 2 - 1) * (4 * ((q + 1) / 4)) := by
          have := Nat.mul_le_mul_left 4 hX'_le; linarith
      _ ≤ (q ^ 2 - 1) * (q + 1) := Nat.mul_le_mul_left _ (Nat.mul_div_le (q + 1) 4)
    have h4 : 4 * X'.card ≤ 4 * v := by
      zify [Nat.one_le_pow 2 q (by omega), Nat.one_le_pow 3 q (by omega)] at hv_eq h4X ⊢
      nlinarith
    omega
  rw [← hv_real, ← Nat.cast_sub hX'_le_v]; exact Nat.cast_le.mpr hsis_le

private lemma baer_mod3_arith {q f Y₁c Y₂c Bc Xc : ℕ} (hq11 : 11 ≤ q) (h4f : 4 * f = q + 1)
    (hY₁ : Y₁c = (q ^ 2 - 1) * (f - 1)) (hY₂ : 2 * Y₂c = q ^ 2 - 1)
    (hB : 2 * Bc = q ^ 2 - q) (hX : Xc = (q ^ 2 - 1) * f) :
    4 * (Y₁c + Y₂c + Bc) = q ^ 3 + q ^ 2 - 3 * q + 1 ∧ Y₁c + Y₂c + Bc ≤ Xc := by
  have h4Y₁ : 4 * Y₁c = (q ^ 2 - 1) * (q - 3) := by
    rw [hY₁, show (q ^ 2 - 1) * (f - 1) = (f - 1) * (q ^ 2 - 1) by ring, ← mul_assoc,
      show 4 * (f - 1) = q - 3 by omega, mul_comm]
  have h4X : 4 * Xc = (q ^ 2 - 1) * (q + 1) := by
    rw [hX, mul_comm (q ^ 2 - 1) f, ← mul_assoc, h4f, mul_comm]
  zify [show 1 ≤ q ^ 2 by nlinarith, show q ≤ q ^ 2 by nlinarith, show 3 ≤ q by omega,
    show 1 ≤ q by omega, show 3 * q ≤ q ^ 3 + q ^ 2 by nlinarith] at h4Y₁ hY₂ hB h4X ⊢
  constructor <;> nlinarith

private lemma baer_upper_bound {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hq11 : 11 ≤ q) (hF : Fintype.card F = q ^ 2) :
    (edgeDominationNumber (InvolutionOrbitPoint (baerInvolution F hF))
      (InvolutionOrbitLine (baerInvolution F hF)) : ℝ) ≤
      if q % 4 = 3
        then (q : ℝ) * ((q : ℝ) ^ 3 - 1) / 2 -
          (((q : ℝ) - 1) / 2) * (((q : ℝ) ^ 2 + 2 * (q : ℝ) - 1) / 2)
        else (q : ℝ) * ((q : ℝ) ^ 3 - 1) / 2 - ((q : ℝ) ^ 2 - 1) * ((q / 4 : ℕ) : ℝ) := by
  classical
  obtain ⟨K, hK_card, hK_mem⟩ := exists_baerSubfield hF
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨-, hord_ζ⟩ := baer_ord_ζ hF (by omega) g hg
  let _ : Fintype (ProjPoint K 1) := Fintype.ofFinite _
  let ζ := g ^ (q - 1); set f : ℕ := (q + 1) / 4
  let IX := Finset.Ico 1 (f + 1); let IY := Finset.Ico (f + 1) (2 * f + 1)
  have hSX_notK := baerS_notK (by omega) K hK_mem hord_ζ (I := IX)
    fun i hi ↦ by have := Finset.mem_Ico.mp hi; omega
  have hSY_notK := baerS_notK (by omega) K hK_mem hord_ζ (I := IY)
    fun i hi ↦ by have := Finset.mem_Ico.mp hi; omega
  let X := baerPtSet hF K hK_mem (baerS q ζ IX) hSX_notK
  let Y := baerLnSet hF K hK_mem (baerS q ζ IY) hSY_notK
  have hX_card : X.card = (q ^ 2 - 1) * f := by
    simpa using card_baerPtSet_Ico hF (by omega) K hK_card hK_mem g hg hord_ζ
      (by omega) (by omega) hSX_notK
  have hXY_free := baer_incFree_Ico hF (by omega) (by omega) K hK_mem hord_ζ hSX_notK hSY_notK
  have hinst := isDivisibleSemiBiplane_baerInvolution F hF
  split_ifs with hq4
  · have h4f : 4 * f = q + 1 := by omega
    let IY₁ := Finset.Ico (f + 1) (2 * f); let IY₂ : Finset ℕ := {2 * f}
    have hSY₁_notK := baerS_notK (by omega) K hK_mem hord_ζ (I := IY₁)
      fun i hi ↦ by have := Finset.mem_Ico.mp hi; omega
    have hSY₂_notK := baerS_notK (by omega) K hK_mem hord_ζ (I := IY₂)
      fun i hi ↦ by rw [Finset.mem_singleton] at hi; subst hi; omega
    let Y₁ := baerLnSet hF K hK_mem (baerS q ζ IY₁) hSY₁_notK
    let Y₂ := baerLnSet hF K hK_mem (baerS q ζ IY₂) hSY₂_notK
    have hY_eq : Y = Y₁ ∪ Y₂ := by
      ext l
      simp only [Y, Y₁, Y₂, Finset.mem_union, mem_baerLnSet_iff, baerS, Finset.mem_filter,
        Finset.mem_univ, true_and, IY, IY₁, IY₂, Finset.mem_Ico, Finset.mem_singleton]
      exact ⟨fun ⟨p₁, c, ⟨hc0, i, ⟨h1, h2⟩, hci⟩, h⟩ ↦
          (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2)).elim
            (fun hi ↦ Or.inl ⟨p₁, c, ⟨hc0, i, ⟨h1, hi⟩, hci⟩, h⟩)
            (fun hi ↦ Or.inr ⟨p₁, c, ⟨hc0, 2 * f, rfl, hi ▸ hci⟩, h⟩),
        fun h ↦ h.elim (fun ⟨p₁, c, ⟨hc0, i, ⟨h1, h2⟩, hci⟩, hl⟩ ↦
            ⟨p₁, c, ⟨hc0, i, ⟨h1, by omega⟩, hci⟩, hl⟩)
          (fun ⟨p₁, c, ⟨hc0, i, hi, hci⟩, hl⟩ ↦
            ⟨p₁, c, ⟨hc0, 2 * f, ⟨by omega, by omega⟩, hi ▸ hci⟩, hl⟩)⟩
    have hY_disj : Disjoint Y₁ Y₂ := Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ by
      obtain ⟨p₁, c₁, hc₁, rfl⟩ := (mem_baerLnSet_iff hF K hK_mem _ hSY₁_notK).mp hl₁
      obtain ⟨p₂, c₂, hc₂, heq⟩ := (mem_baerLnSet_iff hF K hK_mem _ hSY₂_notK).mp hl₂
      rcases (mkBaerOrbitPt_eq_iff hF K hK_mem p₁ p₂ _ _).mp
          ((baerSelfDual hF).injective heq) with ⟨-, rfl | hcq⟩
      · obtain ⟨_, i, hi, hci⟩ := (Finset.mem_filter.mp hc₁).2
        obtain ⟨_, j, hj, hcj⟩ := (Finset.mem_filter.mp hc₂).2
        rw [Finset.mem_singleton] at hj; subst hj; have := Finset.mem_Ico.mp hi
        have := pow_injOn_Iio_orderOf (hord_ζ ▸ (by omega : i < q + 1))
          (hord_ζ ▸ (by omega : 2 * f < q + 1))
          (Units.ext (by simp only [Units.val_pow_eq_pow_val]; exact hci.symm.trans hcj))
        omega
      · exact baerS_pow_ne_q hF (by omega) hord_ζ (I := IY₁) (J := IY₂)
          (fun i hi ↦ by have := Finset.mem_Ico.mp hi; omega) (fun i hi j hj ↦ by
            have := Finset.mem_Ico.mp hi; rw [Finset.mem_singleton] at hj; subst hj; omega)
          c₁ hc₁ c₂ hc₂ hcq
    have hY₁_card : Y₁.card = (q ^ 2 - 1) * (f - 1) := by
      have hpt := card_baerPtSet_Ico hF (by omega) K hK_card hK_mem g hg hord_ζ
        (by omega) (by omega) hSY₁_notK
      rw [show 2 * f - (f + 1) = f - 1 by omega] at hpt
      exact (Finset.card_image_of_injective _ (baerSelfDual hF).injective).trans hpt
    have hY₂_card : 2 * Y₂.card = q ^ 2 - 1 := by
      have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]; ring
      have hS : (baerS q ζ IY₂).card = q - 1 := by
        rw [card_baerS hF (by omega) g hg IY₂ fun i hi ↦ by
          rw [Finset.mem_singleton] at hi; subst hi; omega, Finset.card_singleton, one_mul]
      rw [baer_mod3_Y2_card hF (by omega) K hK_card hK_mem hord_ζ h4f hSY₂_notK, hS, hfac,
        mul_comm]
    let B := baerBSet hF K hK_mem; let Y' := Y ∪ B
    have hY'_sum : Y'.card = Y₁.card + Y₂.card + B.card := by
      have hYB : Disjoint Y B := baer_disjoint_lnSet_B hF K hK_mem (baerS q ζ IY) hSY_notK
        fun c hc ↦ (Finset.mem_filter.mp hc).2.1
      rw [Finset.card_union_of_disjoint hYB, hY_eq, Finset.card_union_of_disjoint hY_disj]
    obtain ⟨hY'_4, hY'_le_X⟩ := baer_mod3_arith hq11 h4f hY₁_card hY₂_card
      (baer_block_B_card hF K hK_card hK_mem) hX_card
    rw [← hY'_sum] at hY'_4 hY'_le_X
    obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq hY'_le_X
    have hXB_free := baer_incFree_ptSet_B hF K hK_mem (baerS q ζ IX) hSX_notK
    have hXY' : IsEquinumerousIncidenceFree X' Y' := ⟨fun p hp l hl hmem ↦ by
      have hpX : p ∈ (X : Set _) := Finset.mem_coe.mpr (hX'sub (Finset.mem_coe.mp hp))
      exact (Finset.mem_union.mp (Finset.mem_coe.mp hl)).elim
        (fun h ↦ hXY_free p hpX l (Finset.mem_coe.mpr h) hmem)
        (fun h ↦ hXB_free p hpX l (Finset.mem_coe.mpr h) hmem), hX'card⟩
    have hY'_deg : ∀ p, (Y'.filter (p ∈ ·)).card ≤ q + 2 := fun p ↦ by
      rw [show Y'.filter (p ∈ ·) = Y.filter (p ∈ ·) ∪ B.filter (p ∈ ·) by
          ext l; simp only [Y', Finset.mem_filter, Finset.mem_union]; tauto]
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add
        (card_baerLnSet_filter_mem_le hF K hK_card hK_mem _ hSY_notK p)
        (baer_block_B_filter_mem_le hF K hK_mem p)).trans (by omega))
    refine (baer_upper_of_pair hq11 hinst hXY' ((Finset.card_le_card hX'sub).trans hX_card.le)
      hY'_deg (fun l ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hX'sub)).trans
        (card_baerPtSet_filter_mem_le hF K hK_card hK_mem _ hSX_notK l))).trans_eq ?_
    have h4r : (4 : ℝ) * (X'.card : ℝ) = ((q ^ 3 + q ^ 2 - 3 * q + 1 : ℕ) : ℝ) := by
      exact_mod_cast (hX'card ▸ hY'_4)
    rw [Nat.cast_add, Nat.cast_sub (by nlinarith : 3 * q ≤ q ^ 3 + q ^ 2), Nat.cast_add] at h4r
    push_cast at h4r; linarith
  · have hq4_eq : f = q / 4 := by omega
    have hY_card : Y.card = (q ^ 2 - 1) * f := by
      have hpt := card_baerPtSet_Ico hF (by omega) K hK_card hK_mem g hg hord_ζ
        (by omega) (by omega) hSY_notK
      rw [show 2 * f + 1 - (f + 1) = f by omega] at hpt
      exact (Finset.card_image_of_injective _ (baerSelfDual hF).injective).trans hpt
    refine (baer_upper_of_pair hq11 hinst ⟨hXY_free, hX_card.trans hY_card.symm⟩ hX_card.le
      (fun p ↦ (card_baerLnSet_filter_mem_le hF K hK_card hK_mem _ hSY_notK p).trans (by omega))
      (card_baerPtSet_filter_mem_le hF K hK_card hK_mem _ hSX_notK)).trans_eq ?_
    have hXr : (X.card : ℝ) = ((q : ℝ) ^ 2 - 1) * ((q / 4 : ℕ) : ℝ) := by
      rw [hX_card, hq4_eq, Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ q ^ 2)]; push_cast; ring
    rw [hXr]; ring

/-- **Edge-domination bounds for Baer semi-biplanes**: for a prime power `q ≥ 11` and a finite
field `F` of cardinality `q ^ 2`, the edge domination number `γ_e(D)` of the
`sbp(q * (q ^ 3 - 1) / 2, q ^ 2)` arising from a Baer involution in `PG(2, q ^ 2)` satisfies
`(q ^ 4 - q) / 2 - (q ^ 4 - q) / (2 * q + 1) ≤ γ_e(D)`, and
`γ_e(D) ≤ q * (q ^ 3 - 1) / 2 - ((q - 1) / 2) * ((q ^ 2 + 2 * q - 1) / 2)` when `q % 4 = 3`, or
`γ_e(D) ≤ q * (q ^ 3 - 1) / 2 - (q ^ 2 - 1) * ⌊q / 4⌋` otherwise. -/
theorem edgeDominationNumber_baerInvolution_bounds (F : Type*) [Field F] [Fintype F] {q : ℕ}
    (hq11 : 11 ≤ q) (hF : Fintype.card F = q ^ 2) :
    let γ : ℝ := (edgeDominationNumber (InvolutionOrbitPoint (baerInvolution F hF))
      (InvolutionOrbitLine (baerInvolution F hF)) : ℝ)
    ((q : ℝ) ^ 4 - (q : ℝ)) / 2 - ((q : ℝ) ^ 4 - (q : ℝ)) / (2 * (q : ℝ) + 1) ≤ γ ∧
      γ ≤ if q % 4 = 3
        then (q : ℝ) * ((q : ℝ) ^ 3 - 1) / 2 -
          (((q : ℝ) - 1) / 2) * (((q : ℝ) ^ 2 + 2 * (q : ℝ) - 1) / 2)
        else (q : ℝ) * ((q : ℝ) ^ 3 - 1) / 2 - ((q : ℝ) ^ 2 - 1) * ((q / 4 : ℕ) : ℝ) := by
  classical
  dsimp only; refine ⟨?_, baer_upper_bound hq11 hF⟩
  have _ := isDivisibleSemiBiplane_baerInvolution F hF
  have hb := edgeDominationNumber_ge_of_isDivisibleSemiBiplane
    (P := InvolutionOrbitPoint (baerInvolution F hF))
    (L := InvolutionOrbitLine (baerInvolution F hF)) (v := q * (q ^ 3 - 1) / 2) (k := q ^ 2)
  rw [baer_v_real (by omega), show Real.sqrt ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) by
    push_cast; exact Real.sqrt_sq (by positivity)] at hb
  have h13 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hcmp : ((q : ℝ) ^ 4 - (q : ℝ)) / 2 / ((q : ℝ) + 1) ≤
      ((q : ℝ) ^ 4 - (q : ℝ)) / (2 * (q : ℝ) + 1) := by
    rw [div_div]; exact div_le_div_of_nonneg_left (by nlinarith) (by linarith) (by linarith)
  linarith

/-- Concrete non-vacuity witness for `edgeDominationNumber_baerInvolution_bounds` on
`GaloisField 11 2` (`q = 11`, `11 % 4 = 3`) and `GaloisField 13 2` (`q = 13`, `13 % 4 ≠ 3`). -/
theorem edgeDominationNumber_baerInvolution_bounds_galoisField_witness
    (h11 : Fact (Nat.Prime 11) := ⟨by decide⟩)
    (h13 : Fact (Nat.Prime 13) := ⟨by decide⟩)
    (f11 : Fintype (GaloisField 11 2) := Fintype.ofFinite _)
    (f13 : Fintype (GaloisField 13 2) := Fintype.ofFinite _) :
    (let hF11 : Fintype.card (GaloisField 11 2) = 11 ^ 2 := by
       rw [← Nat.card_eq_fintype_card, GaloisField.card 11 2 (by decide)]
     let γ11 : ℝ := (edgeDominationNumber
       (InvolutionOrbitPoint (baerInvolution (GaloisField 11 2) (q := 11) hF11))
       (InvolutionOrbitLine (baerInvolution (GaloisField 11 2) (q := 11) hF11)) : ℝ)
     ((11 : ℝ) ^ 4 - 11) / 2 - ((11 : ℝ) ^ 4 - 11) / (2 * 11 + 1) ≤ γ11 ∧
       γ11 ≤ 11 * ((11 : ℝ) ^ 3 - 1) / 2 -
         ((11 - 1) / 2) * (((11 : ℝ) ^ 2 + 2 * 11 - 1) / 2)) ∧
    (let hF13 : Fintype.card (GaloisField 13 2) = 13 ^ 2 := by
       rw [← Nat.card_eq_fintype_card, GaloisField.card 13 2 (by decide)]
     let γ13 : ℝ := (edgeDominationNumber
       (InvolutionOrbitPoint (baerInvolution (GaloisField 13 2) (q := 13) hF13))
       (InvolutionOrbitLine (baerInvolution (GaloisField 13 2) (q := 13) hF13)) : ℝ)
     ((13 : ℝ) ^ 4 - 13) / 2 - ((13 : ℝ) ^ 4 - 13) / (2 * 13 + 1) ≤ γ13 ∧
       γ13 ≤ 13 * ((13 : ℝ) ^ 3 - 1) / 2 - ((13 : ℝ) ^ 2 - 1) * ((13 / 4 : ℕ) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_ofNat, show 11 % 4 = 3 by decide, ↓reduceIte] using
      edgeDominationNumber_baerInvolution_bounds (GaloisField 11 2) (by decide : 11 ≤ 11) _
  · simpa only [Nat.cast_ofNat, show ¬ (13 % 4 = 3) by decide, ↓reduceIte] using
      edgeDominationNumber_baerInvolution_bounds (GaloisField 13 2) (by decide : 11 ≤ 13) _

end BaerBounds

end Papers.arxiv_2211_14339

end
