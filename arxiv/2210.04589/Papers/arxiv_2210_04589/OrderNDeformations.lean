module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_04589.FormalDeformations
public import Papers.arxiv_2210_04589.TruncatedSeries
import Mathlib.Tactic.Abel

/-!
# Order-`n` Deformations and Obstruction Theory for Relative Rota–Baxter Operators

Formalization of Section 5.2 of *Deformations of relative Rota-Baxter operators on Leibniz Triple
Systems* (`arXiv:2210.04589v1`) on canonical truncated power-series quotient carriers
`TruncSeriesRing R n = R⟦X⟧ / (X^{n+1})` and `TruncSeriesModule R V n = V⟦t⟧ / (t^{n+1})`:

- **Order-`n` deformations** (Definition 5.11, Remark 5.12): `truncSeq`, `formalRBCoeffEq_congr`,
  `extendSeqAt`, `IsOrderNDeformation` formulated literally via `truncRep` and `truncExtend` on
  `TruncSeriesModule`, and the degree-by-degree equivalence `isOrderNDeformation_iff_coeff`
  (Eq. (5.8)).
- **Extendability and obstruction cochain** (Definition 5.13): `IsExtendable`,
  `obstructionEval`, `obstructionCochain`, `obstructionCochain_apply`, and the degree-`(n + 1)`
  splitting identity `coeff_extendSeqAt_eq_obstruction_add_coboundary1` (Eq. (5.10)).
- **Obstruction cohomology theory** (Theorem 5.14, Definition 5.15,
  Corollary 5.16): the `3`-cocycle theorem `obstructionCochain_mem_relRBCocycle3` derived from the
  universal Bianchi identities, the obstruction class `obstructionClass`, the vanishing criterion
  `isExtendable_iff_obstructionClass_eq_zero`, and the integration theorem
  `exists_formalDeformation_of_subsingleton_cohomology3`.

## Main declarations

- `Papers.arxiv_2210_04589.truncSeq`, `Papers.arxiv_2210_04589.truncSeq_def`,
  `Papers.arxiv_2210_04589.truncSeq_of_le`, `Papers.arxiv_2210_04589.truncSeq_of_gt`.
- `Papers.arxiv_2210_04589.formalRBCoeffEq_congr`,
  `Papers.arxiv_2210_04589.extendSeqAt`, `Papers.arxiv_2210_04589.extendSeqAt_def`,
  `Papers.arxiv_2210_04589.extendSeqAt_self`, `Papers.arxiv_2210_04589.extendSeqAt_of_le`,
  `Papers.arxiv_2210_04589.extendSeqAt_of_gt`.
- `Papers.arxiv_2210_04589.IsOrderNDeformation`,
  `Papers.arxiv_2210_04589.isOrderNDeformation_def`,
  `Papers.arxiv_2210_04589.isOrderNDeformation_iff`,
  `Papers.arxiv_2210_04589.isOrderNDeformation_iff_coeff`.
- `Papers.arxiv_2210_04589.IsExtendable`,
  `Papers.arxiv_2210_04589.isExtendable_def`,
  `Papers.arxiv_2210_04589.isExtendable_iff`.
- `Papers.arxiv_2210_04589.obstructionEval`,
  `Papers.arxiv_2210_04589.obstructionEval_def`,
  `Papers.arxiv_2210_04589.obstructionCochain`,
  `Papers.arxiv_2210_04589.obstructionCochain_apply`,
  `Papers.arxiv_2210_04589.coeff_extendSeqAt_eq_obstruction_add_coboundary1`.
- `Papers.arxiv_2210_04589.obstructionCochain_mem_relRBCocycle3`,
  `Papers.arxiv_2210_04589.obstructionClass`,
  `Papers.arxiv_2210_04589.obstructionClass_def`,
  `Papers.arxiv_2210_04589.isExtendable_iff_obstructionClass_eq_zero`,
  `Papers.arxiv_2210_04589.exists_formalDeformation_of_subsingleton_cohomology3`.

## Source correspondence

- `main.tex`, Section 5.2, Definition 5.11, Remark 5.12, and
  Eq. (5.8): `truncSeq`, `IsOrderNDeformation`, `isOrderNDeformation_iff_coeff`.
- Section 5.2, Definition 5.13: `extendSeqAt`, `IsExtendable`.
- Section 5.2, Eq. (5.10), Theorem 5.14, and Definition 5.15:
  `obstructionEval`, `obstructionCochain`, `obstructionCochain_apply`,
  `coeff_extendSeqAt_eq_obstruction_add_coboundary1`, `obstructionCochain_mem_relRBCocycle3`,
  `obstructionClass`, `isExtendable_iff_obstructionClass_eq_zero`.
- Section 5.2, Corollary 5.16: `exists_formalDeformation_of_subsingleton_cohomology3`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2210_04589

open LeibnizTriple hiding Algebra
open LeibnizTriple.Algebra Finset
open scoped PowerSeries

/-! ### Order-`n` deformations and obstruction theory (Section 5.2) -/

section OrderNDeformations

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Truncate a sequence of `R`-linear maps at degree `n` (vanishing for degrees `> n`). -/
def truncSeq (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) : ℕ → (V →ₗ[R] L) :=
  fun i ↦ if i ≤ n then Tseq i else 0

/-- Definitional unfolding of `truncSeq`. -/
theorem truncSeq_def (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) :
    truncSeq n Tseq = fun i ↦ if i ≤ n then Tseq i else 0 := by rfl

/-- Evaluation of `truncSeq n Tseq` at degrees `i ≤ n`. -/
@[simp]
theorem truncSeq_of_le (Tseq : ℕ → (V →ₗ[R] L)) {n i : ℕ} (hi : i ≤ n) :
    truncSeq n Tseq i = Tseq i := by simp [truncSeq_def, hi]

/-- Vanishing of `truncSeq n Tseq` at degrees `i > n`. -/
@[simp]
theorem truncSeq_of_gt (Tseq : ℕ → (V →ₗ[R] L)) {n i : ℕ} (hi : n < i) :
    truncSeq n Tseq i = 0 := by simp [truncSeq_def, Nat.not_le.mpr hi]

/-- Congruence lemma for `FormalRBCoeffEq ρ Tseq s`: depends only on `Tseq i` for `i ≤ s`. -/
theorem formalRBCoeffEq_congr {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {Tseq₁ Tseq₂ : ℕ → (V →ₗ[R] L)} {s : ℕ} (h : ∀ i ≤ s, Tseq₁ i = Tseq₂ i) :
    FormalRBCoeffEq ρ Tseq₁ s ↔ FormalRBCoeffEq ρ Tseq₂ s := by
  rw [formalRBCoeffEq_iff, formalRBCoeffEq_iff]
  have hL : ∀ u v w : V,
      (∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
        𝒯.triple (Tseq₁ y.1 u) (Tseq₁ y.2 v) (Tseq₁ x.2 w)) =
      ∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
        𝒯.triple (Tseq₂ y.1 u) (Tseq₂ y.2 v) (Tseq₂ x.2 w) := fun u v w ↦ by
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx hy
    rw [h y.1 (by omega), h y.2 (by omega), h x.2 (by omega)]
  have hR : ∀ u v w : V,
      (∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
        Tseq₁ y.1 (ρ.l (Tseq₁ y.2 u) (Tseq₁ x.2 v) w +
          ρ.m (Tseq₁ x.2 u) (Tseq₁ y.2 w) v + ρ.r (Tseq₁ y.2 v) (Tseq₁ x.2 w) u)) =
      ∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
        Tseq₂ y.1 (ρ.l (Tseq₂ y.2 u) (Tseq₂ x.2 v) w +
          ρ.m (Tseq₂ x.2 u) (Tseq₂ y.2 w) v + ρ.r (Tseq₂ y.2 v) (Tseq₂ x.2 w) u) := fun u v w ↦ by
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx hy
    rw [h y.1 (by omega), h y.2 (by omega), h x.2 (by omega)]
  exact forall₃_congr fun u v w ↦ by rw [hL u v w, hR u v w]

/-- Extend an order-`n` deformation sequence `Tseq` by specifying a coefficient `Tnext` at degree
`n + 1` (agreeing with `truncSeq n Tseq` at all other degrees). -/
def extendSeqAt (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) (Tnext : V →ₗ[R] L) : ℕ → (V →ₗ[R] L) :=
  fun i ↦ if i = n + 1 then Tnext else truncSeq n Tseq i

/-- Definitional unfolding of `extendSeqAt`. -/
theorem extendSeqAt_def (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) (Tnext : V →ₗ[R] L) :
    extendSeqAt n Tseq Tnext = fun i ↦ if i = n + 1 then Tnext else truncSeq n Tseq i := by rfl

/-- Evaluation of `extendSeqAt n Tseq Tnext` at degree `n + 1`. -/
@[simp]
theorem extendSeqAt_self (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) (Tnext : V →ₗ[R] L) :
    extendSeqAt n Tseq Tnext (n + 1) = Tnext := by simp [extendSeqAt_def]

/-- Agreement of `extendSeqAt n Tseq Tnext` with `Tseq` at degrees `i ≤ n`. -/
theorem extendSeqAt_of_le (Tseq : ℕ → (V →ₗ[R] L)) (Tnext : V →ₗ[R] L) {n i : ℕ}
    (hi : i ≤ n) :
    extendSeqAt n Tseq Tnext i = Tseq i := by
  have hne : i ≠ n + 1 := by omega
  simp [extendSeqAt_def, hne, hi]

/-- Vanishing of `extendSeqAt n Tseq Tnext` at degrees `i > n + 1`. -/
theorem extendSeqAt_of_gt (Tseq : ℕ → (V →ₗ[R] L)) (Tnext : V →ₗ[R] L) {n i : ℕ}
    (hi : n + 1 < i) :
    extendSeqAt n Tseq Tnext i = 0 := by
  have hne : i ≠ n + 1 := by omega
  have hgt : n < i := by omega
  simp [extendSeqAt_def, hne, hgt]

/-- Definition 5.11: a sequence `Tseq : ℕ → (V →ₗ[R] L)` defines an order-`n` deformation of a
relative Rota–Baxter operator `T` if `Tseq 0 = T` and `truncExtend n Tseq` is a relative
Rota–Baxter operator on the truncated quotient triple system `truncLTS 𝒯 n` with respect to
`truncRep ρ n` over `TruncSeriesRing R n`. -/
def IsOrderNDeformation {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) : Prop :=
  Tseq 0 = T ∧ IsRelRotaBaxter (truncRep ρ n) (truncExtend n Tseq)

/-- Definitional unfolding of `IsOrderNDeformation`. -/
theorem isOrderNDeformation_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) :
    IsOrderNDeformation ρ T n Tseq =
      (Tseq 0 = T ∧ IsRelRotaBaxter (truncRep ρ n) (truncExtend n Tseq)) := by rfl

/-- Equivalence characterization of `IsOrderNDeformation`. -/
@[simp, grind =]
theorem isOrderNDeformation_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) :
    IsOrderNDeformation ρ T n Tseq ↔
      (Tseq 0 = T ∧ IsRelRotaBaxter (truncRep ρ n) (truncExtend n Tseq)) := by rfl

/-- Eq. (5.8): `Tseq` defines an order-`n` deformation of `T` if and only if
`Tseq 0 = T` and `FormalRBCoeffEq ρ Tseq s` holds for all degrees `s ≤ n`. -/
theorem isOrderNDeformation_iff_coeff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} {n : ℕ} {Tseq : ℕ → (V →ₗ[R] L)} :
    IsOrderNDeformation ρ T n Tseq ↔
      Tseq 0 = T ∧ ∀ s ≤ n, FormalRBCoeffEq ρ Tseq s := by
  rw [isOrderNDeformation_iff, isRelRotaBaxter_iff]
  have hquot :
      (∀ u v w : TruncSeriesModule R V n,
        (truncLTS 𝒯 n).triple (truncExtend n Tseq u) (truncExtend n Tseq v)
            (truncExtend n Tseq w) =
          truncExtend n Tseq ((truncRep ρ n).l (truncExtend n Tseq u) (truncExtend n Tseq v) w +
            (truncRep ρ n).m (truncExtend n Tseq u) (truncExtend n Tseq w) v +
            (truncRep ρ n).r (truncExtend n Tseq v) (truncExtend n Tseq w) u)) ↔
        ∀ a b c : FormalSeriesModule R V, ∀ k ≤ n,
          (rbDefectTriple (formalRep ρ) (extendFormal Tseq) a b c).coeff k = 0 := by
    constructor
    · intro h a b c k hk
      have heq := h (truncMk n a) (truncMk n b) (truncMk n c)
      simp only [truncExtend_mk, truncLTS_triple_mk, truncRep_l_mk, truncRep_m_mk,
        truncRep_r_mk, ← truncMk_add] at heq
      have hzero :
          truncMk (R := R) n (rbDefectTriple (formalRep ρ) (extendFormal Tseq) a b c) = 0 := by
        rw [rbDefectTriple_apply, inducedTriple_apply, truncMk_sub, sub_eq_zero]
        exact heq
      exact (truncMk_eq_zero_iff (R := R) n _).mp hzero k hk
    · intro h u v w
      rcases truncMk_surjective (R := R) n u with ⟨a, rfl⟩
      rcases truncMk_surjective (R := R) n v with ⟨b, rfl⟩
      rcases truncMk_surjective (R := R) n w with ⟨c, rfl⟩
      simp only [truncExtend_mk, truncLTS_triple_mk, truncRep_l_mk, truncRep_m_mk,
        truncRep_r_mk, ← truncMk_add]
      rw [← sub_eq_zero, ← truncMk_sub, ← inducedTriple_apply, ← rbDefectTriple_apply,
        truncMk_eq_zero_iff]
      exact h a b c
  rw [hquot]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h a b c k hk ↦ ?_⟩
  · rw [formalRBCoeffEq_iff]
    intro u v w
    have hd := h (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
      (FormalSeriesModule.inl (R := R) w) s hs
    rw [coeff_formalDefect_inl] at hd
    exact sub_eq_zero.mp hd
  · exact coeff_trilinear_eq_zero_of_inl
      (rbDefectTriple (formalRep ρ) (extendFormal Tseq))
      (fun u v w s hs ↦ by
        rw [coeff_formalDefect_inl]
        exact sub_eq_zero.mpr ((formalRBCoeffEq_iff ρ Tseq s).mp (h s (hs.trans hk)) u v w))
      a b c

/-- Definition 5.13: an order-`n` deformation `Tseq` of `T` is extendable if there exists a
`1`-cochain `Tnext : V →ₗ[R] L` such that `extendSeqAt n Tseq Tnext` is an order-`(n + 1)`
deformation of `T`. -/
def IsExtendable {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) : Prop :=
  ∃ Tnext : V →ₗ[R] L, IsOrderNDeformation ρ T (n + 1) (extendSeqAt n Tseq Tnext)

/-- Definitional unfolding of `IsExtendable`. -/
theorem isExtendable_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) :
    IsExtendable ρ T n Tseq =
      ∃ Tnext : V →ₗ[R] L, IsOrderNDeformation ρ T (n + 1) (extendSeqAt n Tseq Tnext) := by rfl

/-- Equivalence characterization of `IsExtendable`. -/
theorem isExtendable_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) :
    IsExtendable ρ T n Tseq ↔
      ∃ Tnext : V →ₗ[R] L, IsOrderNDeformation ρ T (n + 1) (extendSeqAt n Tseq Tnext) := by rfl

/-- Raw `(n + 1)`-th degree defect evaluation `Ob_T(u, v, w)` for `obstructionCochain`. -/
noncomputable def obstructionEval {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) (u v w : V) : L :=
  (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
    (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
    (FormalSeriesModule.inl (R := R) w)).coeff (n + 1)

/-- Definitional unfolding of `obstructionEval`. -/
theorem obstructionEval_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) (u v w : V) :
    obstructionEval ρ n Tseq u v w =
      (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
        (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
        (FormalSeriesModule.inl (R := R) w)).coeff (n + 1) := by rfl

/-- The obstruction `3`-cochain `Ob_T ∈ C³_T(V, L)` associated to an order-`n` deformation `Tseq`
(Theorem 5.14): `Ob_T(u, v, w)` is the coefficient of `t^{n+1}` in
`rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))`. -/
noncomputable def obstructionCochain {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) : Rep.Cochain3 R V L where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ obstructionEval ρ n Tseq u v w
          map_add' := fun a b ↦ by
            simp only [obstructionEval, map_add, FormalSeriesModule.coeff_add]
          map_smul' := fun c a ↦ by
            simp only [obstructionEval, RingHom.id_apply]
            rw [inl_smul_C, map_smul, coeff_C_smul] }
      map_add' := fun a b ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, obstructionEval,
          map_add, FormalSeriesModule.coeff_add]
      map_smul' := fun c a ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          obstructionEval]
        rw [inl_smul_C, map_smul, LinearMap.smul_apply, coeff_C_smul] }
  map_add' a b := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, obstructionEval,
      map_add, FormalSeriesModule.coeff_add]
  map_smul' c a := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      obstructionEval]
    rw [inl_smul_C, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, coeff_C_smul]

/-- Explicit formula for `Ob_T(u, v, w)` as the `(n + 1)`-th degree defect sum over
`truncSeq n Tseq`. -/
theorem obstructionCochain_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (n : ℕ) (Tseq : ℕ → (V →ₗ[R] L)) (u v w : V) :
    obstructionCochain ρ n Tseq u v w =
      (∑ x ∈ antidiagonal (n + 1), ∑ y ∈ antidiagonal x.1,
        𝒯.triple (truncSeq n Tseq y.1 u) (truncSeq n Tseq y.2 v) (truncSeq n Tseq x.2 w)) -
      (∑ x ∈ antidiagonal (n + 1), ∑ y ∈ antidiagonal x.1,
        truncSeq n Tseq y.1 (ρ.l (truncSeq n Tseq y.2 u) (truncSeq n Tseq x.2 v) w +
          ρ.m (truncSeq n Tseq x.2 u) (truncSeq n Tseq y.2 w) v +
          ρ.r (truncSeq n Tseq y.2 v) (truncSeq n Tseq x.2 w) u)) := by
  change obstructionEval ρ n Tseq u v w = _
  exact coeff_formalDefect_inl ρ (truncSeq n Tseq) u v w (n + 1)

/-- Key algebraic splitting (Eq. (5.10)): for any `Tnext : V →ₗ[R] L`, the
degree-`(n + 1)` defect of `extendSeqAt n Tseq Tnext` equals `Ob_T + ∂¹(Tnext)`. -/
theorem coeff_extendSeqAt_eq_obstruction_add_coboundary1 {𝒯 : LeibnizTriple.Algebra R L}
    (ρ : 𝒯.Rep V) {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) {n : ℕ}
    {Tseq : ℕ → (V →ₗ[R] L)} (h0 : Tseq 0 = T) (Tnext : V →ₗ[R] L) (u v w : V) :
    (rbDefectTriple (formalRep ρ) (extendFormal (extendSeqAt n Tseq Tnext))
        (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
        (FormalSeriesModule.inl (R := R) w)).coeff (n + 1) =
      obstructionCochain ρ n Tseq u v w + relRBCoboundary1 ρ hT Tnext u v w := by
  rw [coeff_formalDefect_inl, obstructionCochain_apply, relRBCoboundary1_apply]
  set S := extendSeqAt n Tseq Tnext
  set Tr := truncSeq n Tseq
  have hS0 : S 0 = T := by
    rw [← h0]
    exact extendSeqAt_of_le Tseq Tnext (Nat.zero_le n)
  have hSn : S (n + 1) = Tnext := extendSeqAt_self n Tseq Tnext
  have hS_lt : ∀ i ≤ n, S i = Tr i := fun i hi ↦ by
    rw [show S i = Tseq i from extendSeqAt_of_le Tseq Tnext hi,
      show Tr i = Tseq i from truncSeq_of_le Tseq hi]
  have hTrn : Tr (n + 1) = 0 := truncSeq_of_gt Tseq (Nat.lt_succ_self n)
  let F : (ℕ → (V →ₗ[R] L)) → ℕ → ℕ → ℕ → L := fun G i j k ↦
    𝒯.triple (G i u) (G j v) (G k w) -
      G i (ρ.l (G j u) (G k v) w + ρ.m (G k u) (G j w) v + ρ.r (G j v) (G k w) u)
  have hdiff :
      (∑ x ∈ antidiagonal (n + 1), ∑ y ∈ antidiagonal x.1, F S y.1 y.2 x.2) -
      (∑ x ∈ antidiagonal (n + 1), ∑ y ∈ antidiagonal x.1, F Tr y.1 y.2 x.2) =
      ∑ x ∈ antidiagonal (n + 1), ∑ y ∈ antidiagonal x.1, (F S y.1 y.2 x.2 - F Tr y.1 y.2 x.2) := by
    simp only [Finset.sum_sub_distrib]
  have hboundary :
      (∑ x ∈ antidiagonal (n + 1), ∑ y ∈ antidiagonal x.1,
        (F S y.1 y.2 x.2 - F Tr y.1 y.2 x.2)) =
      F S 0 0 (n + 1) + F S 0 (n + 1) 0 + F S (n + 1) 0 0 := by
    rw [Finset.sum_sigma']
    let p1 : Σ (_ : ℕ × ℕ), ℕ × ℕ := ⟨(0, n + 1), (0, 0)⟩
    let p2 : Σ (_ : ℕ × ℕ), ℕ × ℕ := ⟨(n + 1, 0), (0, n + 1)⟩
    let p3 : Σ (_ : ℕ × ℕ), ℕ × ℕ := ⟨(n + 1, 0), (n + 1, 0)⟩
    have hvan : ∀ t ∈ (antidiagonal (n + 1)).sigma fun x ↦ antidiagonal x.1,
        t ∉ ({p1, p2, p3} : Finset _) → F S t.2.1 t.2.2 t.1.2 - F Tr t.2.1 t.2.2 t.1.2 = 0 := by
      rintro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ ht hnot
      simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hi : i ≤ n := by
        by_contra hlt
        obtain ⟨rfl, rfl, rfl, rfl⟩ : i = n + 1 ∧ j = 0 ∧ k = 0 ∧ ij = n + 1 := by omega
        exact hnot.2.2 rfl
      have hj : j ≤ n := by
        by_contra hlt
        obtain ⟨rfl, rfl, rfl, rfl⟩ : j = n + 1 ∧ i = 0 ∧ k = 0 ∧ ij = n + 1 := by omega
        exact hnot.2.1 rfl
      have hk : k ≤ n := by
        by_contra hlt
        obtain ⟨rfl, rfl, rfl, rfl⟩ : k = n + 1 ∧ i = 0 ∧ j = 0 ∧ ij = 0 := by omega
        exact hnot.1 rfl
      simp only [F, hS_lt i hi, hS_lt j hj, hS_lt k hk, sub_self]
    rw [← Finset.sum_subset (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [p1, p2, p3]) hvan]
    rw [Finset.sum_insert (by simp [p1, p2, p3]), Finset.sum_insert (by simp [p2, p3]),
      Finset.sum_singleton]
    have hTr0 : F Tr 0 0 (n + 1) = 0 ∧ F Tr 0 (n + 1) 0 = 0 ∧ F Tr (n + 1) 0 0 = 0 := by
      simp [F, hTrn]
    simp only [p1, p2, p3, hTr0.1, hTr0.2.1, hTr0.2.2, sub_zero]
    abel
  have hRHS :
      F S 0 0 (n + 1) + F S 0 (n + 1) 0 + F S (n + 1) 0 0 =
        𝒯.triple (Tnext u) (T v) (T w) -
          T (ρ.l (Tnext u) (T v) w + ρ.m (Tnext u) (T w) v) +
        (𝒯.triple (T u) (Tnext v) (T w) -
          T (ρ.l (T u) (Tnext v) w + ρ.r (Tnext v) (T w) u)) +
        (𝒯.triple (T u) (T v) (Tnext w) -
          T (ρ.m (T u) (Tnext w) v + ρ.r (T v) (Tnext w) u)) -
        Tnext (ρ.l (T u) (T v) w + ρ.m (T u) (T w) v + ρ.r (T v) (T w) u) := by
    simp only [F, hS0, hSn, map_add]
    abel
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  change (∑ x ∈ antidiagonal (n + 1), ∑ y ∈ antidiagonal x.1, F S y.1 y.2 x.2) =
    (∑ x ∈ antidiagonal (n + 1), ∑ y ∈ antidiagonal x.1, F Tr y.1 y.2 x.2) + _
  rw [← hRHS, ← hboundary, ← hdiff]
  abel

private theorem coeff_formalDefect_of_vanish {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} {n : ℕ} {Tseq : ℕ → (V →ₗ[R] L)}
    (hdef : IsOrderNDeformation ρ T n Tseq) (a b c : FormalSeriesModule R V) :
    ∀ k ≤ n, (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq)) a b c).coeff k = 0 := by
  intro k hk
  have hcoeff := ((isOrderNDeformation_iff_coeff ρ).mp hdef).2
  have htr : ∀ s ≤ n, FormalRBCoeffEq ρ (truncSeq n Tseq) s := fun s hs ↦
    (formalRBCoeffEq_congr ρ (fun i hi ↦ (truncSeq_of_le Tseq (hi.trans hs)).symm)).mp
      (hcoeff s hs)
  exact coeff_trilinear_eq_zero_of_inl
    (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq)))
    (fun u v w s hs ↦ by
      rw [coeff_formalDefect_inl]
      exact sub_eq_zero.mpr ((formalRBCoeffEq_iff ρ _ s).mp (htr s (hs.trans hk)) u v w))
    a b c

private theorem coeff_formalDefect_X_smul_eq_zero {𝒯 : LeibnizTriple.Algebra R L}
    (ρ : 𝒯.Rep V) {T : V →ₗ[R] L} {n : ℕ} {Tseq : ℕ → (V →ₗ[R] L)}
    (hdef : IsOrderNDeformation ρ T n Tseq) (a b : V) (f : FormalSeriesModule R V) :
    ∀ (slot : Fin 3),
      (match slot with
        | 0 => rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
            (f - FormalSeriesModule.inl (R := R) (f.coeff 0))
            (FormalSeriesModule.inl (R := R) a) (FormalSeriesModule.inl (R := R) b)
        | 1 => rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
            (FormalSeriesModule.inl (R := R) a)
            (f - FormalSeriesModule.inl (R := R) (f.coeff 0))
            (FormalSeriesModule.inl (R := R) b)
        | 2 => rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
            (FormalSeriesModule.inl (R := R) a) (FormalSeriesModule.inl (R := R) b)
            (f - FormalSeriesModule.inl (R := R) (f.coeff 0))).coeff (n + 1) = 0 := by
  let g : FormalSeriesModule R V := f - FormalSeriesModule.inl (R := R) (f.coeff 0)
  let g' : FormalSeriesModule R V := ⟨fun k ↦ g.coeff (k + 1)⟩
  have hg_eq : g = (PowerSeries.X : R⟦X⟧) • g' :=
    eq_X_smul_shift_of_coeff_zero (by simp [g])
  have hsingle : ∀ F : FormalSeriesModule R L, (∀ k ≤ n, F.coeff k = 0) →
      ((PowerSeries.X : R⟦X⟧) • F).coeff (n + 1) = 0 := by
    intro F hF
    rw [show (PowerSeries.X : R⟦X⟧) = (PowerSeries.X : R⟦X⟧) ^ 1 from (pow_one _).symm,
      coeff_X_pow_smul]
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    exact hF n (le_refl n)
  intro slot
  rcases slot with ⟨_ | _ | _ | k, hk⟩
  · change (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq)) g
      (FormalSeriesModule.inl (R := R) a) (FormalSeriesModule.inl (R := R) b)).coeff (n + 1) = 0
    rw [hg_eq, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    exact hsingle _ (coeff_formalDefect_of_vanish ρ hdef g' _ _)
  · change (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
      (FormalSeriesModule.inl (R := R) a) g (FormalSeriesModule.inl (R := R) b)).coeff (n + 1) = 0
    rw [hg_eq, map_smul, LinearMap.smul_apply]
    exact hsingle _ (coeff_formalDefect_of_vanish ρ hdef _ g' _)
  · change (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
      (FormalSeriesModule.inl (R := R) a) (FormalSeriesModule.inl (R := R) b) g).coeff (n + 1) = 0
    rw [hg_eq, map_smul]
    exact hsingle _ (coeff_formalDefect_of_vanish ρ hdef _ _ g')
  · omega

private theorem coeff_formalDefect_right_eq_obstruction {𝒯 : LeibnizTriple.Algebra R L}
    (ρ : 𝒯.Rep V) {T : V →ₗ[R] L} {n : ℕ} {Tseq : ℕ → (V →ₗ[R] L)}
    (hdef : IsOrderNDeformation ρ T n Tseq) (a b : V) (f : FormalSeriesModule R V) :
    (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
      (FormalSeriesModule.inl (R := R) a)
      (FormalSeriesModule.inl (R := R) b) f).coeff (n + 1) =
      obstructionCochain ρ n Tseq a b (f.coeff 0) := by
  have hfg : f = FormalSeriesModule.inl (R := R) (f.coeff 0) +
      (f - FormalSeriesModule.inl (R := R) (f.coeff 0)) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hfg]
  rw [map_add, FormalSeriesModule.coeff_add,
    coeff_formalDefect_X_smul_eq_zero ρ hdef a b f 2, add_zero]
  rfl

private theorem coeff_formalDefect_mid_eq_obstruction {𝒯 : LeibnizTriple.Algebra R L}
    (ρ : 𝒯.Rep V) {T : V →ₗ[R] L} {n : ℕ} {Tseq : ℕ → (V →ₗ[R] L)}
    (hdef : IsOrderNDeformation ρ T n Tseq) (a : V) (f : FormalSeriesModule R V) (c : V) :
    (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
      (FormalSeriesModule.inl (R := R) a) f
      (FormalSeriesModule.inl (R := R) c)).coeff (n + 1) =
      obstructionCochain ρ n Tseq a (f.coeff 0) c := by
  have hfg : f = FormalSeriesModule.inl (R := R) (f.coeff 0) +
      (f - FormalSeriesModule.inl (R := R) (f.coeff 0)) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hfg]
  rw [map_add, LinearMap.add_apply, FormalSeriesModule.coeff_add,
    coeff_formalDefect_X_smul_eq_zero ρ hdef a c f 1, add_zero]
  rfl

private theorem coeff_formalDefect_left_eq_obstruction {𝒯 : LeibnizTriple.Algebra R L}
    (ρ : 𝒯.Rep V) {T : V →ₗ[R] L} {n : ℕ} {Tseq : ℕ → (V →ₗ[R] L)}
    (hdef : IsOrderNDeformation ρ T n Tseq) (f : FormalSeriesModule R V) (b c : V) :
    (rbDefectTriple (formalRep ρ) (extendFormal (truncSeq n Tseq))
      f (FormalSeriesModule.inl (R := R) b)
      (FormalSeriesModule.inl (R := R) c)).coeff (n + 1) =
      obstructionCochain ρ n Tseq (f.coeff 0) b c := by
  have hfg : f = FormalSeriesModule.inl (R := R) (f.coeff 0) +
      (f - FormalSeriesModule.inl (R := R) (f.coeff 0)) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hfg]
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply, FormalSeriesModule.coeff_add,
    coeff_formalDefect_X_smul_eq_zero ρ hdef b c f 0, add_zero]
  rfl

/-- Key cocycle theorem for Theorem 5.14: for any order-`n` deformation of
a relative Rota–Baxter operator `T`, the obstruction `3`-cochain `Ob_T` is always a `3`-cocycle
in `Z³_T(V, L)` (`∂³₁(Ob_T) = 0` and `∂³₂(Ob_T) = 0`). Proved by extracting the coefficient of
`t^{n+1}` from the universal Bianchi identities `rbDefect_bianchi₁` and `rbDefect_bianchi₂` over
`R⟦X⟧`. -/
theorem obstructionCochain_mem_relRBCocycle3 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) {n : ℕ}
    {Tseq : ℕ → (V →ₗ[R] L)} (hdef : IsOrderNDeformation ρ T n Tseq) :
    obstructionCochain ρ n Tseq ∈ relRBCocycle3 ρ hT := by
  set Tr := truncSeq n Tseq
  set S := extendFormal Tr
  have hdef0 : Tseq 0 = T := ((isOrderNDeformation_iff ρ T n Tseq).mp hdef).1
  have hTr0 : Tr 0 = T := by simp [Tr, hdef0]
  have hB0 : ∀ a b c : V,
      (inducedTriple (formalRep ρ) S
        (FormalSeriesModule.inl (R := R) a) (FormalSeriesModule.inl (R := R) b)
        (FormalSeriesModule.inl (R := R) c)).coeff 0 = (inducedLTS ρ hT).triple a b c := by
    intro a b c
    have hanti0 : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := by decide
    simp [inducedTriple_apply, S, FormalSeriesModule.coeff_inl, hTr0, hanti0]
  have hDvan : ∀ a b c : FormalSeriesModule R V, ∀ k ≤ n,
      (rbDefectTriple (formalRep ρ) S a b c).coeff k = 0 :=
    fun a b c k hk ↦ coeff_formalDefect_of_vanish ρ hdef a b c k hk
  have hL_coeff : ∀ (a b : V) (f : FormalSeriesModule R L), (∀ k ≤ n, f.coeff k = 0) →
      (inducedL (formalRep ρ) S (FormalSeriesModule.inl (R := R) a)
        (FormalSeriesModule.inl (R := R) b) f).coeff (n + 1) =
      (inducedRep ρ hT).l a b (f.coeff (n + 1)) := by
    intro a b f hf
    have hrm_van : ∀ k ≤ n,
        ((formalRep ρ).r (S (FormalSeriesModule.inl (R := R) b)) f
            (FormalSeriesModule.inl (R := R) a) +
          (formalRep ρ).m (S (FormalSeriesModule.inl (R := R) a)) f
            (FormalSeriesModule.inl (R := R) b)).coeff k = 0 := by
      intro k hk
      simp only [FormalSeriesModule.coeff_add, formalRep_r_coeff, formalRep_m_coeff]
      have h1 : ∀ x ∈ antidiagonal k, ∀ y ∈ antidiagonal x.1,
          ρ.r ((S (FormalSeriesModule.inl (R := R) b)).coeff y.1) (f.coeff y.2)
            ((FormalSeriesModule.inl (R := R) a).coeff x.2) = 0 := fun x hx y hy ↦ by
        rw [HasAntidiagonal.mem_antidiagonal] at hx hy; simp [hf y.2 (by omega)]
      have h2 : ∀ x ∈ antidiagonal k, ∀ y ∈ antidiagonal x.1,
          ρ.m ((S (FormalSeriesModule.inl (R := R) a)).coeff y.1) (f.coeff y.2)
            ((FormalSeriesModule.inl (R := R) b).coeff x.2) = 0 := fun x hx y hy ↦ by
        rw [HasAntidiagonal.mem_antidiagonal] at hx hy; simp [hf y.2 (by omega)]
      rw [Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero (h1 x hx),
        Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero (h2 x hx), add_zero]
    rw [inducedL_apply, FormalSeriesModule.coeff_sub, formalLTS_triple_def]
    rw [coeff_liftTri_of_vanish_right 𝒯.triple n _ _ f hf,
      coeff_extendFormal_of_vanish Tr n _ hrm_van]
    simp only [FormalSeriesModule.coeff_add, formalRep_r_eq_liftTri, formalRep_m_eq_liftTri]
    rw [coeff_liftTri_of_vanish_mid ρ.r n _ f _ hf, coeff_liftTri_of_vanish_mid ρ.m n _ f _ hf]
    simp only [S, coeff_extendFormal_inl, FormalSeriesModule.coeff_inl, hTr0, ↓reduceIte,
      inducedRep_l]
  have hM_coeff : ∀ (a b : V) (f : FormalSeriesModule R L), (∀ k ≤ n, f.coeff k = 0) →
      (inducedM (formalRep ρ) S (FormalSeriesModule.inl (R := R) a)
        (FormalSeriesModule.inl (R := R) b) f).coeff (n + 1) =
      (inducedRep ρ hT).m a b (f.coeff (n + 1)) := by
    intro a b f hf
    have hlr_van : ∀ k ≤ n,
        ((formalRep ρ).l (S (FormalSeriesModule.inl (R := R) a)) f
            (FormalSeriesModule.inl (R := R) b) +
          (formalRep ρ).r f (S (FormalSeriesModule.inl (R := R) b))
            (FormalSeriesModule.inl (R := R) a)).coeff k = 0 := by
      intro k hk
      simp only [FormalSeriesModule.coeff_add, formalRep_l_coeff, formalRep_r_coeff]
      have h1 : ∀ x ∈ antidiagonal k, ∀ y ∈ antidiagonal x.1,
          ρ.l ((S (FormalSeriesModule.inl (R := R) a)).coeff y.1) (f.coeff y.2)
            ((FormalSeriesModule.inl (R := R) b).coeff x.2) = 0 := fun x hx y hy ↦ by
        rw [HasAntidiagonal.mem_antidiagonal] at hx hy; simp [hf y.2 (by omega)]
      have h2 : ∀ x ∈ antidiagonal k, ∀ y ∈ antidiagonal x.1,
          ρ.r (f.coeff y.1) ((S (FormalSeriesModule.inl (R := R) b)).coeff y.2)
            ((FormalSeriesModule.inl (R := R) a).coeff x.2) = 0 := fun x hx y hy ↦ by
        rw [HasAntidiagonal.mem_antidiagonal] at hx hy; simp [hf y.1 (by omega)]
      rw [Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero (h1 x hx),
        Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero (h2 x hx), add_zero]
    rw [inducedM_apply, FormalSeriesModule.coeff_sub, formalLTS_triple_def]
    rw [coeff_liftTri_of_vanish_mid 𝒯.triple n _ f _ hf,
      coeff_extendFormal_of_vanish Tr n _ hlr_van]
    simp only [FormalSeriesModule.coeff_add, formalRep_l_eq_liftTri, formalRep_r_eq_liftTri]
    rw [coeff_liftTri_of_vanish_mid ρ.l n _ f _ hf, coeff_liftTri_of_vanish_left ρ.r n f _ _ hf]
    simp only [S, coeff_extendFormal_inl, FormalSeriesModule.coeff_inl, hTr0, ↓reduceIte,
      inducedRep_m]
  have hR_coeff : ∀ (a b : V) (f : FormalSeriesModule R L), (∀ k ≤ n, f.coeff k = 0) →
      (inducedR (formalRep ρ) S (FormalSeriesModule.inl (R := R) a)
        (FormalSeriesModule.inl (R := R) b) f).coeff (n + 1) =
      (inducedRep ρ hT).r a b (f.coeff (n + 1)) := by
    intro a b f hf
    have hlm_van : ∀ k ≤ n,
        ((formalRep ρ).l f (S (FormalSeriesModule.inl (R := R) a))
            (FormalSeriesModule.inl (R := R) b) +
          (formalRep ρ).m f (S (FormalSeriesModule.inl (R := R) b))
            (FormalSeriesModule.inl (R := R) a)).coeff k = 0 := by
      intro k hk
      simp only [FormalSeriesModule.coeff_add, formalRep_l_coeff, formalRep_m_coeff]
      have h1 : ∀ x ∈ antidiagonal k, ∀ y ∈ antidiagonal x.1,
          ρ.l (f.coeff y.1) ((S (FormalSeriesModule.inl (R := R) a)).coeff y.2)
            ((FormalSeriesModule.inl (R := R) b).coeff x.2) = 0 := fun x hx y hy ↦ by
        rw [HasAntidiagonal.mem_antidiagonal] at hx hy; simp [hf y.1 (by omega)]
      have h2 : ∀ x ∈ antidiagonal k, ∀ y ∈ antidiagonal x.1,
          ρ.m (f.coeff y.1) ((S (FormalSeriesModule.inl (R := R) b)).coeff y.2)
            ((FormalSeriesModule.inl (R := R) a).coeff x.2) = 0 := fun x hx y hy ↦ by
        rw [HasAntidiagonal.mem_antidiagonal] at hx hy; simp [hf y.1 (by omega)]
      rw [Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero (h1 x hx),
        Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero (h2 x hx), add_zero]
    rw [inducedR_apply, FormalSeriesModule.coeff_sub, formalLTS_triple_def]
    rw [coeff_liftTri_of_vanish_left 𝒯.triple n f _ _ hf,
      coeff_extendFormal_of_vanish Tr n _ hlm_van]
    simp only [FormalSeriesModule.coeff_add, formalRep_l_eq_liftTri, formalRep_m_eq_liftTri]
    rw [coeff_liftTri_of_vanish_left ρ.l n f _ _ hf, coeff_liftTri_of_vanish_left ρ.m n f _ _ hf]
    simp only [S, coeff_extendFormal_inl, FormalSeriesModule.coeff_inl, hTr0, ↓reduceIte,
      inducedRep_r]
  rw [mem_relRBCocycle3_iff]
  constructor
  · ext v₁ v₂ v₃ v₄ v₅
    have hb := congrArg (fun f ↦ FormalSeriesModule.coeff f (n + 1))
      (rbDefect_bianchi₁ (formalRep ρ) S
        (FormalSeriesModule.inl (R := R) v₁) (FormalSeriesModule.inl (R := R) v₂)
        (FormalSeriesModule.inl (R := R) v₃) (FormalSeriesModule.inl (R := R) v₄)
        (FormalSeriesModule.inl (R := R) v₅))
    simp only [FormalSeriesModule.coeff_zero, FormalSeriesModule.coeff_add,
      FormalSeriesModule.coeff_sub] at hb
    rw [coeff_formalDefect_right_eq_obstruction ρ hdef v₁ v₂,
      coeff_formalDefect_left_eq_obstruction ρ hdef _ v₄ v₅,
      coeff_formalDefect_left_eq_obstruction ρ hdef _ v₃ v₅,
      coeff_formalDefect_left_eq_obstruction ρ hdef _ v₃ v₄,
      coeff_formalDefect_left_eq_obstruction ρ hdef _ v₄ v₃,
      hL_coeff v₁ v₂ _ (hDvan _ _ _),
      hR_coeff v₄ v₅ _ (hDvan _ _ _),
      hR_coeff v₃ v₅ _ (hDvan _ _ _),
      hR_coeff v₃ v₄ _ (hDvan _ _ _),
      hR_coeff v₄ v₃ _ (hDvan _ _ _),
      hB0 v₃ v₄ v₅, hB0 v₁ v₂ v₃, hB0 v₁ v₂ v₄, hB0 v₁ v₂ v₅] at hb
    change (inducedRep ρ hT).coboundary3₁ (obstructionCochain ρ n Tseq) v₁ v₂ v₃ v₄ v₅ = 0
    rw [Rep.coboundary3₁_apply]
    exact hb
  · ext v₁ v₂ v₃ v₄ v₅
    have hb := congrArg (fun f ↦ FormalSeriesModule.coeff f (n + 1))
      (rbDefect_bianchi₂ (formalRep ρ) S
        (FormalSeriesModule.inl (R := R) v₁) (FormalSeriesModule.inl (R := R) v₂)
        (FormalSeriesModule.inl (R := R) v₃) (FormalSeriesModule.inl (R := R) v₄)
        (FormalSeriesModule.inl (R := R) v₅))
    simp only [FormalSeriesModule.coeff_zero, FormalSeriesModule.coeff_add,
      FormalSeriesModule.coeff_sub] at hb
    rw [coeff_formalDefect_mid_eq_obstruction ρ hdef v₁ _ v₅,
      coeff_formalDefect_left_eq_obstruction ρ hdef _ v₄ v₅,
      coeff_formalDefect_left_eq_obstruction ρ hdef _ v₃ v₅,
      coeff_formalDefect_left_eq_obstruction ρ hdef _ v₂ v₅,
      hM_coeff v₁ v₅ _ (hDvan _ _ _),
      hR_coeff v₄ v₅ _ (hDvan _ _ _),
      hR_coeff v₃ v₅ _ (hDvan _ _ _),
      hR_coeff v₂ v₅ _ (hDvan _ _ _)] at hb
    rw [coeff_formalDefect_left_eq_obstruction ρ hdef _ v₄ v₅,
      hR_coeff v₄ v₅ _ (hDvan _ _ _),
      hB0 v₂ v₃ v₄, hB0 v₁ v₂ v₃, hB0 v₁ v₃ v₂, hB0 v₁ v₄ v₂, hB0 v₁ v₄ v₃] at hb
    change (inducedRep ρ hT).coboundary3₂ (obstructionCochain ρ n Tseq) v₁ v₂ v₃ v₄ v₅ = 0
    rw [Rep.coboundary3₂_apply]
    exact hb

/-- Definition 5.15: the obstruction cohomology class `[Ob_T] ∈ H³_T(V, L)` associated to an
order-`n` deformation of `T`. -/
noncomputable def obstructionClass {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) {n : ℕ}
    {Tseq : ℕ → (V →ₗ[R] L)} (hdef : IsOrderNDeformation ρ T n Tseq) :
    RelRBCohomology3 ρ hT :=
  mkRelRBCohomology3 ρ hT ⟨obstructionCochain ρ n Tseq,
    obstructionCochain_mem_relRBCocycle3 ρ hT hdef⟩

/-- Definitional unfolding of `obstructionClass`. -/
theorem obstructionClass_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) {n : ℕ}
    {Tseq : ℕ → (V →ₗ[R] L)} (hdef : IsOrderNDeformation ρ T n Tseq) :
    obstructionClass ρ hT hdef =
      mkRelRBCohomology3 ρ hT ⟨obstructionCochain ρ n Tseq,
        obstructionCochain_mem_relRBCocycle3 ρ hT hdef⟩ := by
  rfl

/-- Theorem 5.14: an order-`n` deformation `T_t` of a relative Rota–Baxter
operator `T` is extendable to an order-`(n + 1)` deformation if and only if its obstruction
cohomology class `[Ob_T] ∈ H³_T(V, L)` vanishes. -/
theorem isExtendable_iff_obstructionClass_eq_zero {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) {n : ℕ}
    {Tseq : ℕ → (V →ₗ[R] L)} (hdef : IsOrderNDeformation ρ T n Tseq) :
    IsExtendable ρ T n Tseq ↔ obstructionClass ρ hT hdef = 0 := by
  have hdef0 : Tseq 0 = T := ((isOrderNDeformation_iff_coeff ρ).mp hdef).1
  have hdefc : ∀ s ≤ n, FormalRBCoeffEq ρ Tseq s := ((isOrderNDeformation_iff_coeff ρ).mp hdef).2
  rw [isExtendable_iff, obstructionClass_def, mkRelRBCohomology3_eq_zero_iff]
  constructor
  · rintro ⟨Tnext, hnext⟩
    refine ⟨-Tnext, ?_⟩
    ext u v w
    have hcoeff := ((isOrderNDeformation_iff_coeff ρ).mp hnext).2 (n + 1) (le_refl (n + 1))
    have h0 :
        (rbDefectTriple (formalRep ρ) (extendFormal (extendSeqAt n Tseq Tnext))
          (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
          (FormalSeriesModule.inl (R := R) w)).coeff (n + 1) = 0 := by
      rw [coeff_formalDefect_inl]
      exact sub_eq_zero.mpr ((formalRBCoeffEq_iff ρ _ _).mp hcoeff u v w)
    rw [coeff_extendSeqAt_eq_obstruction_add_coboundary1 ρ hT hdef0 Tnext u v w] at h0
    simp only [map_neg, LinearMap.neg_apply]
    change -(relRBCoboundary1 ρ hT Tnext u v w) = obstructionCochain ρ n Tseq u v w
    exact neg_eq_of_add_eq_zero_right (add_comm (relRBCoboundary1 ρ hT Tnext u v w)
      (obstructionCochain ρ n Tseq u v w) ▸ h0)
  · rintro ⟨f, hf⟩
    refine ⟨-f, (isOrderNDeformation_iff_coeff ρ).mpr ⟨?_, fun s hs ↦ ?_⟩⟩
    · rw [extendSeqAt_of_le Tseq (-f) (Nat.zero_le n), hdef0]
    · rcases Nat.eq_or_lt_of_le hs with rfl | hlt
      · rw [formalRBCoeffEq_iff]
        intro u v w
        have hsum :
            (rbDefectTriple (formalRep ρ) (extendFormal (extendSeqAt n Tseq (-f)))
              (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
              (FormalSeriesModule.inl (R := R) w)).coeff (n + 1) = 0 := by
          rw [coeff_extendSeqAt_eq_obstruction_add_coboundary1 ρ hT hdef0 (-f) u v w]
          have hfu : relRBCoboundary1 ρ hT f u v w = obstructionCochain ρ n Tseq u v w :=
            DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hf u) v) w
          simp only [map_neg, LinearMap.neg_apply, hfu, add_neg_cancel]
        rw [coeff_formalDefect_inl] at hsum
        exact sub_eq_zero.mp hsum
      · have hs' : s ≤ n := Nat.lt_succ_iff.mp hlt
        refine (formalRBCoeffEq_congr ρ fun i hi ↦ ?_).mp (hdefc s hs')
        exact (extendSeqAt_of_le Tseq (-f) (hi.trans hs')).symm

/-- Corollary 5.16: if `H³_T(V, L) = 0` (`Subsingleton (RelRBCohomology3 ρ hT)`), then every
`1`-cocycle `T₁ ∈ Z¹_T(V, L)` is the infinitesimal of some formal deformation of `T`. -/
theorem exists_formalDeformation_of_subsingleton_cohomology3 {𝒯 : LeibnizTriple.Algebra R L}
    (ρ : 𝒯.Rep V) {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T)
    (hH3 : Subsingleton (RelRBCohomology3 ρ hT))
    {T₁ : V →ₗ[R] L} (h₁ : T₁ ∈ relRBCocycle1 ρ hT) :
    ∃ Tseq : ℕ → (V →ₗ[R] L), IsFormalDeformation ρ T Tseq ∧ Tseq 1 = T₁ := by
  let baseSeq : ℕ → (V →ₗ[R] L) := fun i ↦ match i with
    | 0 => T
    | 1 => T₁
    | _ + 2 => 0
  have hbase : IsOrderNDeformation ρ T 1 baseSeq := by
    refine (isOrderNDeformation_iff_coeff ρ).mpr ⟨rfl, fun s hs ↦ ?_⟩
    rw [formalRBCoeffEq_iff]
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · intro u v w
      have hcompat := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun
        ((mem_relRBCocycle1_iff ρ hT).mp h₁) u) v) w
      rw [relRBCoboundary1_apply] at hcompat
      simp only [LinearMap.zero_apply, map_add] at hcompat
      have hanti1 : (antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
      have hanti0 : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := by decide
      simp only [hanti1, Finset.sum_pair (show (0, 1) ≠ (1, 0) by decide), hanti0,
        Finset.sum_singleton, baseSeq, map_add]
      have hdiff :
          (𝒯.triple (T u) (T v) (T₁ w) +
            (𝒯.triple (T u) (T₁ v) (T w) + 𝒯.triple (T₁ u) (T v) (T w))) -
          (T (ρ.l (T u) (T₁ v) w) + T (ρ.m (T₁ u) (T w) v) + T (ρ.r (T v) (T₁ w) u) +
            (T (ρ.l (T₁ u) (T v) w) + T (ρ.m (T u) (T₁ w) v) + T (ρ.r (T₁ v) (T w) u) +
              (T₁ (ρ.l (T u) (T v) w) + T₁ (ρ.m (T u) (T w) v) +
                T₁ (ρ.r (T v) (T w) u)))) = 0 := by
        rw [← hcompat]
        abel
      exact sub_eq_zero.mp hdiff
    · have hs0 : s = 0 := by omega
      subst hs0
      intro u v w
      have hanti0 : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := by decide
      simp only [hanti0, Finset.sum_singleton, baseSeq]
      exact (isRelRotaBaxter_iff ρ T).mp hT u v w
  have hstep : ∀ (k : ℕ) (S : ℕ → (V →ₗ[R] L)),
      IsOrderNDeformation ρ T (k + 1) S →
      ∃ S' : ℕ → (V →ₗ[R] L),
        IsOrderNDeformation ρ T (k + 2) S' ∧ ∀ i ≤ k + 1, S' i = S i := by
    intro k S hS
    have hext : IsExtendable ρ T (k + 1) S :=
      (isExtendable_iff_obstructionClass_eq_zero ρ hT hS).mpr (Subsingleton.elim _ _)
    rcases (isExtendable_iff ρ T (k + 1) S).mp hext with ⟨Tnext, hnext⟩
    exact ⟨extendSeqAt (k + 1) S Tnext, hnext, fun i hi ↦ extendSeqAt_of_le S Tnext hi⟩
  let tower : (k : ℕ) → { S : ℕ → (V →ₗ[R] L) // IsOrderNDeformation ρ T (k + 1) S } :=
    Nat.rec ⟨baseSeq, hbase⟩ fun k ih ↦
      ⟨Classical.choose (hstep k ih.1 ih.2), (Classical.choose_spec (hstep k ih.1 ih.2)).1⟩
  have hcompat : ∀ k i, i ≤ k + 1 → (tower (k + 1)).1 i = (tower k).1 i := fun k i hi ↦
    (Classical.choose_spec (hstep k (tower k).1 (tower k).2)).2 i hi
  have hstable : ∀ k m i, k ≤ m → i ≤ k + 1 → (tower m).1 i = (tower k).1 i := by
    intro k m i hkm hi
    induction hkm with
    | refl => rfl
    | @step m' hkm' ih =>
      rw [hcompat m' i (Nat.le_trans hi (Nat.succ_le_succ hkm')), ih]
  let Tseq : ℕ → (V →ₗ[R] L) := fun i ↦ (tower i).1 i
  have hTseq_eq : ∀ k i, i ≤ k + 1 → Tseq i = (tower k).1 i := by
    intro k i hi
    rcases le_or_gt i k with hik | hki
    · exact (hstable i k i hik (by omega)).symm
    · have hik : i = k + 1 := by omega
      subst hik
      exact hcompat k (k + 1) (le_refl (k + 1))
  refine ⟨Tseq, ?_, ?_⟩
  · rw [isFormalDeformation_iff_coeff]
    refine ⟨?_, fun s ↦ ?_⟩
    · exact ((isOrderNDeformation_iff_coeff ρ).mp (tower 0).2).1
    · refine (formalRBCoeffEq_congr ρ fun i hi ↦ (hTseq_eq s i (by omega)).symm).mp ?_
      exact ((isOrderNDeformation_iff_coeff ρ).mp (tower s).2).2 s (by omega)
  · rw [hTseq_eq 0 1 (le_refl 1)]
    rfl

end OrderNDeformations

attribute [nolint defsWithUnderscore]
  IsExtendable IsOrderNDeformation extendSeqAt obstructionClass
  obstructionCochain obstructionEval truncSeq

end Papers.arxiv_2210_04589
