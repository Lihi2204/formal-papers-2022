module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Brandenburg, "A simple proof of the
   fundamental theorem of Galois theory", arXiv:2211.07508, https://arxiv.org/abs/2211.07508.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07508.Extension
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable

/-!
# Separable Extensions (`arXiv:2211.07508`, Section 5)

Formalizes Section 5 (*Separable extensions*) of Martin Brandenburg, *A simple proof of the
fundamental theorem of Galois theory* (`arXiv:2211.07508`), bridging Brandenburg's simple-root
definition in an algebraic closure directly to Mathlib's canonical `IsSeparable` and
`Algebra.IsSeparable`.

## Main declarations

- `Papers.«arxiv-2211.07508».IsSimpleRootSeparableElem`,
  `Papers.«arxiv-2211.07508».IsSimpleRootSeparable`: separability of an element and of an
  algebraic field extension via simple roots of the minimal polynomial in `AlgebraicClosure K`,
  together with equivalences `isSimpleRootSeparableElem_iff_isSeparable` and
  `isSimpleRootSeparable_iff_algebra_isSeparable`.
- `Papers.«arxiv-2211.07508».isSimpleRootSeparable_tower_bot`,
  `Papers.«arxiv-2211.07508».isSimpleRootSeparable_tower_top`,
  `Papers.«arxiv-2211.07508».algebra_isSeparable_tower_bot`,
  `Papers.«arxiv-2211.07508».algebra_isSeparable_tower_top`: separability passes to subextensions
  and top extensions in a tower `L / E / K`.
- `Papers.«arxiv-2211.07508».natCard_algHom_isAlgClosed_eq_finrank`,
  `Papers.«arxiv-2211.07508».natCard_algHom_algebraicClosure_eq_finrank`: for a finite separable
  extension `L / K`, `Nat.card (L →ₐ[K] AlgebraicClosure K) = Module.finrank K L`, proved by strong
  induction on `[L : K]`.
- `Papers.«arxiv-2211.07508».algebra_isSeparable_iff_natCard_algHom_eq_finrank`: a finite
  extension `L / K` is separable if and only if `#(L →ₐ[K] AlgebraicClosure K) = [L : K]`.
- `Papers.«arxiv-2211.07508».mem_range_algebraMap_of_forall_algHom_eq`,
  `Papers.«arxiv-2211.07508».mem_bot_of_forall_algHom_eq`: in a separable extension `L / K`, an
  element mapped identically by all `K`-homomorphisms `L →ₐ[K] AlgebraicClosure K` lies in `K`.

## Source correspondence

- `proof-galois-theorem.tex` (`arXiv:2211.07508v2`):
  - Section 5 definition of separable elements and extensions: `IsSimpleRootSeparableElem`,
    `IsSimpleRootSeparable`, `isSimpleRootSeparableElem_iff_isSeparable`,
    `isSimpleRootSeparable_iff_algebra_isSeparable`.
  - `\label{sepsub}`: `isSimpleRootSeparable_tower_bot`, `isSimpleRootSeparable_tower_top`,
    `algebra_isSeparable_tower_bot`, `algebra_isSeparable_tower_top`.
  - `\label{counthom}`: `natCard_algHom_adjoinSimple_eq_finrank`,
    `natCard_algHom_isAlgClosed_eq_finrank`, `natCard_algHom_algebraicClosure_eq_finrank`.
  - Remark following `\label{counthom}`: `algebra_isSeparable_iff_natCard_algHom_eq_finrank`.
  - `\label{ground}`: `mem_range_algebraMap_of_forall_algHom_eq`,
    `mem_bot_of_forall_algHom_eq`.
-/

public section

namespace Papers.arxiv_2211_07508

open Polynomial Module
open scoped IntermediateField

section Definitions

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]

/-- An element `a : L` is separable over `K` (in the simple-root sense) if `a` is algebraic over
`K` and the image of `minpoly K a` in `AlgebraicClosure K` has only simple roots. -/
def IsSimpleRootSeparableElem (a : L) : Prop :=
  IsAlgebraic K a ∧ ((minpoly K a).map (algebraMap K (AlgebraicClosure K))).roots.Nodup

theorem isSimpleRootSeparableElem_def (a : L) :
    IsSimpleRootSeparableElem K a ↔
      IsAlgebraic K a ∧ ((minpoly K a).map (algebraMap K (AlgebraicClosure K))).roots.Nodup := by
  rfl

end Definitions

section ExtensionDefinition

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- An algebraic extension `L / K` is separable (in the simple-root sense) if every element of `L`
is separable over `K`. -/
def IsSimpleRootSeparable : Prop :=
  ∀ a : L, IsSimpleRootSeparableElem K a

theorem isSimpleRootSeparable_def :
    IsSimpleRootSeparable K L ↔ ∀ a : L, IsSimpleRootSeparableElem K a := by
  rfl

variable {K L}

/-- `IsSimpleRootSeparableElem K a` is equivalent to Mathlib's canonical `IsSeparable K a`. -/
@[simp]
theorem isSimpleRootSeparableElem_iff_isSeparable {a : L} :
    IsSimpleRootSeparableElem K a ↔ IsSeparable K a := by
  rw [isSimpleRootSeparableElem_def, IsSeparable]
  constructor
  · rintro ⟨ha, hnodup⟩
    have hf_ne : minpoly K a ≠ 0 := minpoly.ne_zero ha.isIntegral
    have hsplit : ((minpoly K a).map (algebraMap K (AlgebraicClosure K))).Splits :=
      IsAlgClosed.splits _
    exact (Polynomial.nodup_aroots_iff_of_splits hf_ne hsplit).mp hnodup
  · intro hsep
    have hf_ne : minpoly K a ≠ 0 := hsep.ne_zero
    have ha_int : IsIntegral K a := by
      by_contra hni
      exact hf_ne (minpoly.eq_zero hni)
    exact ⟨ha_int.isAlgebraic, Polynomial.nodup_roots hsep.map⟩

/-- `IsSimpleRootSeparable K L` is equivalent to Mathlib's canonical `Algebra.IsSeparable K L`. -/
@[simp]
theorem isSimpleRootSeparable_iff_algebra_isSeparable :
    IsSimpleRootSeparable K L ↔ Algebra.IsSeparable K L := by
  rw [isSimpleRootSeparable_def, Algebra.isSeparable_def]
  simp

/-- Simple-root separability of `a : L` over `K` does not depend on the choice of algebraically
closed extension `M / K`. -/
theorem isSimpleRootSeparableElem_iff_nodup_roots_of_isAlgClosed {M : Type*} [Field M] [Algebra K M]
    [IsAlgClosed M] {a : L} :
    IsSimpleRootSeparableElem K a ↔
      IsAlgebraic K a ∧ ((minpoly K a).map (algebraMap K M)).roots.Nodup := by
  rw [isSimpleRootSeparableElem_iff_isSeparable, IsSeparable]
  constructor
  · intro hsep
    have ha_int : IsIntegral K a := by
      by_contra hni
      exact hsep.ne_zero (minpoly.eq_zero hni)
    exact ⟨ha_int.isAlgebraic, Polynomial.nodup_roots hsep.map⟩
  · rintro ⟨ha, hnodup⟩
    have hf_ne : minpoly K a ≠ 0 := minpoly.ne_zero ha.isIntegral
    have hsplit : ((minpoly K a).map (algebraMap K M)).Splits := IsAlgClosed.splits _
    exact (Polynomial.nodup_aroots_iff_of_splits hf_ne hsplit).mp hnodup

end ExtensionDefinition

section Tower

variable {K E L : Type*} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]

/-- In a tower `L / E / K` of field extensions, if `L / K` is separable then the subextension
`E / K` is separable. -/
theorem isSimpleRootSeparable_tower_bot (h : IsSimpleRootSeparable K L) :
    IsSimpleRootSeparable K E := by
  intro e
  have heL := h (algebraMap E L e)
  rw [isSimpleRootSeparableElem_def] at heL ⊢
  have hmp : minpoly K (algebraMap E L e) = minpoly K e :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom K E L) (algebraMap E L).injective e
  have he_alg : IsAlgebraic K e := by
    have he_int_L : IsIntegral K (algebraMap E L e) := heL.1.isIntegral
    exact (isIntegral_algebraMap_iff.mp he_int_L).isAlgebraic
  exact ⟨he_alg, hmp ▸ heL.2⟩

/-- In a tower `L / E / K` of field extensions, if `L / K` is separable then the top extension
`L / E` is separable, proved via `minpoly E a ∣ (minpoly K a).map (algebraMap K E)`. -/
theorem isSimpleRootSeparable_tower_top (h : IsSimpleRootSeparable K L) :
    IsSimpleRootSeparable E L := by
  intro a
  have haK := h a
  have ha_int_K : IsIntegral K a := ((isSimpleRootSeparableElem_def K a).mp haK).1.isIntegral
  have ha_int_E : IsIntegral E a := ha_int_K.tower_top
  let _ : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  have hnodup_K : ((minpoly K a).map (algebraMap K (AlgebraicClosure E))).roots.Nodup :=
    ((isSimpleRootSeparableElem_iff_nodup_roots_of_isAlgClosed (M := AlgebraicClosure E)).mp haK).2
  have hdvd_E : minpoly E a ∣ (minpoly K a).map (algebraMap K E) :=
    minpoly.dvd_map_of_isScalarTower K E a
  have hdvd_alg : (minpoly E a).map (algebraMap E (AlgebraicClosure E)) ∣
      (minpoly K a).map (algebraMap K (AlgebraicClosure E)) := by
    have hmap := Polynomial.map_dvd (algebraMap E (AlgebraicClosure E)) hdvd_E
    rwa [Polynomial.map_map] at hmap
  have hne_K : (minpoly K a).map (algebraMap K (AlgebraicClosure E)) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero ha_int_K)
  have hle : ((minpoly E a).map (algebraMap E (AlgebraicClosure E))).roots ≤
      ((minpoly K a).map (algebraMap K (AlgebraicClosure E))).roots :=
    Polynomial.roots.le_of_dvd hne_K hdvd_alg
  exact ⟨ha_int_E.isAlgebraic, Multiset.nodup_of_le hle hnodup_K⟩

/-- Canonical-typeclass form: if `L / K` is separable then `E / K` is separable. -/
theorem algebra_isSeparable_tower_bot [h : Algebra.IsSeparable K L] :
    Algebra.IsSeparable K E :=
  isSimpleRootSeparable_iff_algebra_isSeparable.mp
    (isSimpleRootSeparable_tower_bot (L := L) (isSimpleRootSeparable_iff_algebra_isSeparable.mpr h))

/-- Canonical-typeclass form: if `L / K` is separable then `L / E` is separable. -/
theorem algebra_isSeparable_tower_top [h : Algebra.IsSeparable K L] :
    Algebra.IsSeparable E L :=
  isSimpleRootSeparable_iff_algebra_isSeparable.mp
    (isSimpleRootSeparable_tower_top (K := K) (isSimpleRootSeparable_iff_algebra_isSeparable.mpr h))

end Tower

section CountHom

/-- For a simple algebraic extension `K⟮a⟯ / K` with `a` separable over `K` and any algebraically
closed extension `M / K`, there are exactly `[K⟮a⟯ : K]` `K`-homomorphisms `K⟮a⟯ →ₐ[K] M`. -/
theorem natCard_algHom_adjoinSimple_eq_finrank {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [IsAlgClosed M] {a : L} (ha : IsSimpleRootSeparableElem K a) :
    Nat.card (K⟮a⟯ →ₐ[K] M) = Module.finrank K K⟮a⟯ := by
  classical
  obtain ⟨ha_alg, hnodup⟩ :=
    (isSimpleRootSeparableElem_iff_nodup_roots_of_isAlgClosed (M := M)).mp ha
  let f := minpoly K a
  have hf_ne : f ≠ 0 := minpoly.ne_zero ha_alg.isIntegral
  have hf_map_ne : f.map (algebraMap K M) ≠ 0 := Polynomial.map_ne_zero hf_ne
  have hsplit : (f.map (algebraMap K M)).Splits := IsAlgClosed.splits _
  let e_roots : { m : M // aeval m f = 0 } ≃ (f.map (algebraMap K M)).roots.toFinset :=
    { toFun := fun m ↦ ⟨m.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_map_ne).mpr (by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact m.2))⟩
      invFun := fun m ↦ ⟨m.1, by
        have hm := (Polynomial.mem_roots hf_map_ne).mp (Multiset.mem_toFinset.mp m.2)
        rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hm
        exact hm⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  calc
    Nat.card (K⟮a⟯ →ₐ[K] M)
        = Nat.card { m : M // aeval m f = 0 } :=
      Nat.card_congr (simpleAlgHomEquivRootSet (M := M) ha_alg)
    _ = Nat.card ((f.map (algebraMap K M)).roots.toFinset) := Nat.card_congr e_roots
    _ = (f.map (algebraMap K M)).roots.toFinset.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = (f.map (algebraMap K M)).roots.card := Multiset.toFinset_card_of_nodup hnodup
    _ = (f.map (algebraMap K M)).natDegree := hsplit.natDegree_eq_card_roots.symm
    _ = f.natDegree := Polynomial.natDegree_map _
    _ = Module.finrank K K⟮a⟯ := (IntermediateField.adjoin.finrank ha_alg.isIntegral).symm

private lemma natCard_algHom_eq_finrank_intermediateField_ind
    {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [IsAlgClosed M] :
    ∀ n : ℕ, ∀ E : IntermediateField K L, [FiniteDimensional E L] →
      IsSimpleRootSeparable E L →
      Module.finrank E L = n →
      ∀ (σ : E →ₐ[K] M),
      Nat.card (@AlgHom E L M _ _ _ _ σ.toRingHom.toAlgebra) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ hsep hn σ
    let _ : Algebra E M := σ.toRingHom.toAlgebra
    have hpos : 0 < n := hn ▸ Module.finrank_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | hn1
    · have htop : (⊥ : IntermediateField E L) = ⊤ :=
        IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr hn
      have hbij : Function.Bijective (algebraMap E L) := by
        refine ⟨(algebraMap E L).injective, fun x ↦ ?_⟩
        exact IntermediateField.mem_bot.mp (htop ▸ IntermediateField.mem_top)
      let e : (L →ₐ[E] M) ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ (Algebra.ofId E M).comp
            ((AlgEquiv.ofBijective (Algebra.ofId E L) hbij).symm.toAlgHom)
          left_inv := fun τ ↦ by
            apply AlgHom.ext
            intro x
            obtain ⟨c, rfl⟩ := hbij.2 x
            change (Algebra.ofId E M) ((AlgEquiv.ofBijective (Algebra.ofId E L) hbij).symm
              (AlgEquiv.ofBijective (Algebra.ofId E L) hbij c)) = τ (algebraMap E L c)
            rw [AlgEquiv.symm_apply_apply]
            exact (τ.commutes c).symm
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e]
      simp
    · have hnot_bot : (⊥ : IntermediateField E L) ≠ ⊤ := by
        intro heq
        have h1 : Module.finrank E L = 1 :=
          IntermediateField.bot_eq_top_iff_finrank_eq_one.mp heq
        omega
      obtain ⟨a, -, ha_not_bot⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hnot_bot)
      have ha_sep : IsSimpleRootSeparableElem E a := hsep a
      have ha_alg : IsAlgebraic E a := ((isSimpleRootSeparableElem_def E a).mp ha_sep).1
      have hEa_gt : 1 < Module.finrank E E⟮a⟯ := by
        have hpos_Ea : 0 < Module.finrank E E⟮a⟯ := Module.finrank_pos
        have hne1 : Module.finrank E E⟮a⟯ ≠ 1 := fun h1 ↦
          ha_not_bot ((IntermediateField.finrank_eq_one_iff.mp h1) ▸
            IntermediateField.mem_adjoin_simple_self E a)
        omega
      let d := Module.finrank E E⟮a⟯
      let E' : IntermediateField K L := E⟮a⟯.restrictScalars K
      have _ : FiniteDimensional E' L := by
        change FiniteDimensional E⟮a⟯ L
        exact Module.Finite.of_restrictScalars_finite E E⟮a⟯ L
      have hsep_E' : IsSimpleRootSeparable E' L := by
        change IsSimpleRootSeparable E⟮a⟯ L
        exact isSimpleRootSeparable_tower_top (K := E) hsep
      let m := Module.finrank E' L
      have hmul : d * m = n := by
        rw [← hn]
        exact Module.finrank_mul_finrank E E⟮a⟯ L
      have hm_lt : m < n := by
        have hm_pos : 0 < m := Module.finrank_pos
        nlinarith
      let eqv : (L →ₐ[E] M) ≃ Σ f : E⟮a⟯ →ₐ[E] M,
          @AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra := algHomEquivSigma
      have _ : Finite (E⟮a⟯ →ₐ[E] M) := finite_algHom_adjoinSimple ha_alg
      have hfib_fin : ∀ f : E⟮a⟯ →ₐ[E] M,
          Finite (@AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra) := fun f ↦ by
        let _ : Algebra E⟮a⟯ M := f.toRingHom.toAlgebra
        exact finite_algHom_of_finiteDimensional E⟮a⟯ L M
      have hfib_card : ∀ f : E⟮a⟯ →ₐ[E] M,
          Nat.card (@AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra) = m := by
        intro f
        let f' : E' →ₐ[K] M :=
          { toRingHom := f.toRingHom
            commutes' := fun c ↦ by
              change f (algebraMap E E⟮a⟯ (algebraMap K E c)) = algebraMap K M c
              rw [f.commutes]
              exact σ.commutes c }
        exact ih m hm_lt E' hsep_E' rfl f'
      have hcard_Ea : Nat.card (E⟮a⟯ →ₐ[E] M) = d :=
        natCard_algHom_adjoinSimple_eq_finrank ha_sep
      rw [Nat.card_congr eqv, Nat.card_sigma]
      classical
      have hsum : ∑ f : E⟮a⟯ →ₐ[E] M,
          Nat.card (@AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra) =
          ∑ _f : E⟮a⟯ →ₐ[E] M, m :=
        Finset.sum_congr rfl fun f _ ↦ hfib_card f
      rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        hcard_Ea, hmul]

/-- If `L / K` is a finite separable field extension and `M / K` is any algebraically closed
extension, then `L →ₐ[K] M` has cardinality `[L : K]`, proved by strong induction on `[L : K]`. -/
theorem natCard_algHom_isAlgClosed_eq_finrank (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [FiniteDimensional K L] [hsep : Algebra.IsSeparable K L]
    [IsAlgClosed M] : Nat.card (L →ₐ[K] M) = Module.finrank K L := by
  let e_bot := (IntermediateField.botEquiv K L).symm
  have _ : FiniteDimensional (⊥ : IntermediateField K L) L :=
    Module.Finite.of_restrictScalars_finite K (⊥ : IntermediateField K L) L
  have hsep_bot : IsSimpleRootSeparable (⊥ : IntermediateField K L) L :=
    isSimpleRootSeparable_tower_top (K := K)
      (isSimpleRootSeparable_iff_algebra_isSeparable.mpr hsep)
  let σ₀ : (⊥ : IntermediateField K L) →ₐ[K] M :=
    (Algebra.ofId K M).comp (IntermediateField.botEquiv K L).toAlgHom
  have hbot := natCard_algHom_eq_finrank_intermediateField_ind
    (K := K) (L := L) (M := M) (Module.finrank (⊥ : IntermediateField K L) L) ⊥ hsep_bot rfl σ₀
  let _ : Algebra (⊥ : IntermediateField K L) M := σ₀.toRingHom.toAlgebra
  let eqv : (L →ₐ[K] M) ≃ (L →ₐ[(⊥ : IntermediateField K L)] M) :=
    { toFun := fun φ ↦
        { toRingHom := φ.toRingHom
          commutes' := fun x ↦ by
            obtain ⟨c, rfl⟩ := e_bot.surjective x
            have hL : (algebraMap (⊥ : IntermediateField K L) L) (e_bot c) = algebraMap K L c :=
              rfl
            have hM : (algebraMap (⊥ : IntermediateField K L) M) (e_bot c) = algebraMap K M c := by
              change σ₀ (e_bot c) = algebraMap K M c
              simp [σ₀, e_bot]
            change φ ((algebraMap (⊥ : IntermediateField K L) L) (e_bot c)) = _
            rw [hL, hM, φ.commutes] }
      invFun := fun φ ↦
        { toRingHom := φ.toRingHom
          commutes' := fun c ↦ by
            have hL : (algebraMap (⊥ : IntermediateField K L) L) (e_bot c) = algebraMap K L c :=
              rfl
            have hM : (algebraMap (⊥ : IntermediateField K L) M) (e_bot c) = algebraMap K M c := by
              change σ₀ (e_bot c) = algebraMap K M c
              simp [σ₀, e_bot]
            change φ (algebraMap K L c) = algebraMap K M c
            rw [← hL, ← hM]
            exact φ.commutes (e_bot c) }
      left_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
  rw [Nat.card_congr eqv, ← IntermediateField.finrank_bot' (F := K) (E := L)]
  exact hbot

/-- If `L / K` is a finite separable field extension, then `L →ₐ[K] AlgebraicClosure K` has
cardinality `[L : K]`. -/
theorem natCard_algHom_algebraicClosure_eq_finrank (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Nat.card (L →ₐ[K] AlgebraicClosure K) = Module.finrank K L :=
  natCard_algHom_isAlgClosed_eq_finrank K L (AlgebraicClosure K)

/-- A finite field extension `L / K` is separable if and only if
`Nat.card (L →ₐ[K] AlgebraicClosure K) = Module.finrank K L`. -/
theorem algebra_isSeparable_iff_natCard_algHom_eq_finrank (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    Algebra.IsSeparable K L ↔ Nat.card (L →ₐ[K] AlgebraicClosure K) = Module.finrank K L := by
  refine ⟨fun hsep ↦ natCard_algHom_algebraicClosure_eq_finrank K L, fun hcard ↦ ?_⟩
  rw [← isSimpleRootSeparable_iff_algebra_isSeparable]
  intro a
  by_contra hnot
  classical
  have ha_int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have ha_alg : IsAlgebraic K a := ha_int.isAlgebraic
  have hnot_nodup : ¬ ((minpoly K a).map (algebraMap K (AlgebraicClosure K))).roots.Nodup :=
    fun hnd ↦ hnot ⟨ha_alg, hnd⟩
  let f := minpoly K a
  have hf_ne : f ≠ 0 := minpoly.ne_zero ha_int
  have hf_map_ne : f.map (algebraMap K (AlgebraicClosure K)) ≠ 0 := Polynomial.map_ne_zero hf_ne
  have hsplit : (f.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
  let e_roots : { m : AlgebraicClosure K // aeval m f = 0 } ≃
      (f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset :=
    { toFun := fun m ↦ ⟨m.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_map_ne).mpr (by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact m.2))⟩
      invFun := fun m ↦ ⟨m.1, by
        have hm := (Polynomial.mem_roots hf_map_ne).mp (Multiset.mem_toFinset.mp m.2)
        rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hm
        exact hm⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hlt_toFinset : (f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.card <
      (f.map (algebraMap K (AlgebraicClosure K))).roots.card := by
    refine lt_of_le_of_ne (Multiset.toFinset_card_le _) ?_
    intro heq
    exact hnot_nodup (Multiset.toFinset_card_eq_card_iff_nodup.mp heq)
  have hlt_Ka : Nat.card (K⟮a⟯ →ₐ[K] AlgebraicClosure K) < Module.finrank K K⟮a⟯ := by
    calc
      Nat.card (K⟮a⟯ →ₐ[K] AlgebraicClosure K)
          = Nat.card { m : AlgebraicClosure K // aeval m f = 0 } :=
        Nat.card_congr (simpleAlgHomEquivRootSet (M := AlgebraicClosure K) ha_alg)
      _ = Nat.card ((f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset) :=
        Nat.card_congr e_roots
      _ = (f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ < (f.map (algebraMap K (AlgebraicClosure K))).roots.card := hlt_toFinset
      _ = (f.map (algebraMap K (AlgebraicClosure K))).natDegree :=
        hsplit.natDegree_eq_card_roots.symm
      _ = f.natDegree := Polynomial.natDegree_map _
      _ = Module.finrank K K⟮a⟯ := (IntermediateField.adjoin.finrank ha_int).symm
  have _ : FiniteDimensional K⟮a⟯ L := Module.Finite.of_restrictScalars_finite K K⟮a⟯ L
  let eqv : (L →ₐ[K] AlgebraicClosure K) ≃ Σ g : K⟮a⟯ →ₐ[K] AlgebraicClosure K,
      @AlgHom K⟮a⟯ L (AlgebraicClosure K) _ _ _ _ g.toRingHom.toAlgebra := algHomEquivSigma
  have _ : Finite (K⟮a⟯ →ₐ[K] AlgebraicClosure K) := finite_algHom_adjoinSimple ha_alg
  have _ : ∀ g : K⟮a⟯ →ₐ[K] AlgebraicClosure K,
      Finite (@AlgHom K⟮a⟯ L (AlgebraicClosure K) _ _ _ _ g.toRingHom.toAlgebra) := fun g ↦ by
    let _ : Algebra K⟮a⟯ (AlgebraicClosure K) := g.toRingHom.toAlgebra
    exact finite_algHom_of_finiteDimensional K⟮a⟯ L (AlgebraicClosure K)
  have hfib_le : ∀ g : K⟮a⟯ →ₐ[K] AlgebraicClosure K,
      Nat.card (@AlgHom K⟮a⟯ L (AlgebraicClosure K) _ _ _ _ g.toRingHom.toAlgebra) ≤
        Module.finrank K⟮a⟯ L := fun g ↦ by
    let _ : Algebra K⟮a⟯ (AlgebraicClosure K) := g.toRingHom.toAlgebra
    exact natCard_algHom_le_finrank K⟮a⟯ L (AlgebraicClosure K)
  have hL_lt : Nat.card (L →ₐ[K] AlgebraicClosure K) < Module.finrank K L := by
    rw [Nat.card_congr eqv, Nat.card_sigma]
    have hsum_le : ∑ g : K⟮a⟯ →ₐ[K] AlgebraicClosure K,
        Nat.card (@AlgHom K⟮a⟯ L (AlgebraicClosure K) _ _ _ _ g.toRingHom.toAlgebra) ≤
        ∑ _g : K⟮a⟯ →ₐ[K] AlgebraicClosure K, Module.finrank K⟮a⟯ L :=
      Finset.sum_le_sum fun g _ ↦ hfib_le g
    have hconst : (∑ _g : K⟮a⟯ →ₐ[K] AlgebraicClosure K, Module.finrank K⟮a⟯ L) =
        Nat.card (K⟮a⟯ →ₐ[K] AlgebraicClosure K) * Module.finrank K⟮a⟯ L := by
      rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
    have hpos_top : 0 < Module.finrank K⟮a⟯ L := Module.finrank_pos
    calc
      ∑ g : K⟮a⟯ →ₐ[K] AlgebraicClosure K,
          Nat.card (@AlgHom K⟮a⟯ L (AlgebraicClosure K) _ _ _ _ g.toRingHom.toAlgebra)
          ≤ Nat.card (K⟮a⟯ →ₐ[K] AlgebraicClosure K) * Module.finrank K⟮a⟯ L :=
        hsum_le.trans_eq hconst
      _ < Module.finrank K K⟮a⟯ * Module.finrank K⟮a⟯ L :=
        Nat.mul_lt_mul_of_pos_right hlt_Ka hpos_top
      _ = Module.finrank K L := Module.finrank_mul_finrank K K⟮a⟯ L
  exact hL_lt.ne hcard

end CountHom

section Ground

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Let `L / K` be a separable field extension and `a : L`. If every pair of `K`-homomorphisms
`σ, τ : L →ₐ[K] AlgebraicClosure K` satisfies `σ a = τ a`, then `a` lies in the image of
`algebraMap K L`. -/
theorem mem_range_algebraMap_of_forall_algHom_eq [hsep : Algebra.IsSeparable K L] {a : L}
    (h : ∀ σ τ : L →ₐ[K] AlgebraicClosure K, σ a = τ a) :
    a ∈ Set.range (algebraMap K L) := by
  have ha_sep : IsSimpleRootSeparableElem K a :=
    (isSimpleRootSeparable_iff_algebra_isSeparable.mpr hsep) a
  have ha_alg : IsAlgebraic K a := ((isSimpleRootSeparableElem_def K a).mp ha_sep).1
  have _ : Algebra.IsAlgebraic K L :=
    ⟨fun x ↦ ((isSimpleRootSeparableElem_def K x).mp
      ((isSimpleRootSeparable_iff_algebra_isSeparable.mpr hsep) x)).1⟩
  have hsub : Subsingleton (K⟮a⟯ →ₐ[K] AlgebraicClosure K) := by
    refine ⟨fun σ₀ τ₀ ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := exists_algHom_extension_of_isAlgClosed σ₀
    obtain ⟨τ, hτ⟩ := exists_algHom_extension_of_isAlgClosed τ₀
    apply algHom_adjoinSimple_injective_eval_gen ha_alg
    have hσa : σ₀ (IntermediateField.AdjoinSimple.gen K a) = σ a := by
      have h1 := AlgHom.congr_fun hσ (IntermediateField.AdjoinSimple.gen K a)
      exact h1.symm
    have hτa : τ₀ (IntermediateField.AdjoinSimple.gen K a) = τ a := by
      have h1 := AlgHom.congr_fun hτ (IntermediateField.AdjoinSimple.gen K a)
      exact h1.symm
    dsimp only
    rw [hσa, hτa, h σ τ]
  have hcard_eq : Nat.card (K⟮a⟯ →ₐ[K] AlgebraicClosure K) = Module.finrank K K⟮a⟯ :=
    natCard_algHom_adjoinSimple_eq_finrank ha_sep
  have _ : Finite (K⟮a⟯ →ₐ[K] AlgebraicClosure K) := finite_algHom_adjoinSimple ha_alg
  let _ : Fintype (K⟮a⟯ →ₐ[K] AlgebraicClosure K) := Fintype.ofFinite _
  have hcard_le : Nat.card (K⟮a⟯ →ₐ[K] AlgebraicClosure K) ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hfinrank_pos : 0 < Module.finrank K K⟮a⟯ := Module.finrank_pos
  have hfinrank_one : Module.finrank K K⟮a⟯ = 1 := by omega
  have hbot : K⟮a⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfinrank_one
  have ha_bot : a ∈ (⊥ : IntermediateField K L) :=
    hbot ▸ IntermediateField.mem_adjoin_simple_self K a
  exact IntermediateField.mem_bot.mp ha_bot

/-- Intermediate-field form: if all `K`-homomorphisms `L →ₐ[K] AlgebraicClosure K` agree on `a`,
then `a ∈ (⊥ : IntermediateField K L)`. -/
theorem mem_bot_of_forall_algHom_eq [Algebra.IsSeparable K L] {a : L}
    (h : ∀ σ τ : L →ₐ[K] AlgebraicClosure K, σ a = τ a) :
    a ∈ (⊥ : IntermediateField K L) :=
  IntermediateField.mem_bot.mpr (mem_range_algebraMap_of_forall_algHom_eq h)

end Ground

end Papers.arxiv_2211_07508
