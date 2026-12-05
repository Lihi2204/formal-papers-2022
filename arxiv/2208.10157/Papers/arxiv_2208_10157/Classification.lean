module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Shamsaki, P. Niroomand, "Characterizing
   nilpotent Lie algebras that satisfy on converse of the Schur's theorem", arXiv:2208.10157,
   https://arxiv.org/abs/2208.10157, DOI: https://doi.org/10.1007/s13398-023-01448-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10157.FiliformTower

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of Nilpotent Lie Algebras with `t(L) ∈ {0, 1, 2}`

This module formalizes all lemmas, propositions, theorems, and corollaries of A. Shamsaki and
P. Niroomand, *"Characterizing nilpotent Lie algebras that satisfy on converse of the Schur's
theorem"* (`arXiv:2208.10157v1`), over an **arbitrary field `K` of any characteristic**:

1. **Section 1 preliminaries (`lemma_1_1`, `prop_1_2`) and non-nilpotent counterexample**:
   - `Aff1` and `lemma_1_1_counterexample_nonnilpotent`: explicit $(k + 2)$-dimensional solvable
     non-nilpotent Lie algebra $\mathfrak{aff}(1) \times A(k)$ with $\dim_K L^2 = 1$ that is not
     isomorphic to any $H(m) \times A(r)$, showing that nilpotency (present in
     `\cite[Lemma 3.3]{N1}` and at all call sites in the paper) is essential in Lemma 1.1.
   - `lemma_1_1` (`\label{l0}`, repaired with `[LieRing.IsNilpotent L]`): $n$-dimensional nilpotent
     Lie algebras with $\dim_K L^2 = 1$ are isomorphic to $H(m) \times A(n - 2m - 1)$ ($m \ge 1$).
   - `prop_1_2`: $d(L) = \dim_K(L / L^2) = n - m$ for $n$-dimensional nilpotent
     $L$ with $\dim_K L^2 = m$.
2. **Stem reduction (`lemma_2_1_stem`, `lemma_2_1_nonabelian`, `lemma_2_2`) and abelian
   counterexample**:
   - `lemma_2_1_counterexample_abelian`: when $L = A(n)$ is abelian, no direct-sum decomposition
     $L \cong T \times A$ can have $T$ non-abelian.
   - `lemma_2_1_stem` and `lemma_2_1_nonabelian`: stem--abelian decomposition for
     every Lie algebra over $K$, with $T$ non-abelian whenever `¬ IsLieAbelian L`.
   - `lemma_2_2`: stem reduction $L \cong T \times A(k)$ preserving $t(L) = t(T)$
     and the additive deficiency equation.
3. **Derived-dimension lower bounds (`prop_2_3`, `prop_2_5`, `prop_2_7`, `cor_2_9`)**:
   - $\dim_K L^2 \ge 2 \implies t(L) > 0$, $\dim_K L^2 \ge 3 \implies t(L) \ge 2$, and
     $\dim_K L^2 \ge 4 \implies t(L) \ge 3$.
4. **Complete isomorphism classifications for `t(L) = 0, 1, 2` (`thm_2_4`, `thm_2_6`, `thm_2_8`,
   `main_theorem`)**:
   - $t(L) = 0 \iff L \cong A(n)$ or $L \cong H(m) \times A(n - 2m - 1)$ ($m \ge 1, 2m + 1 \le n$).
   - $t(L) = 1 \iff 4 \le n \land L \cong L_{4,3} \times A(n - 4)$.
   - $t(L) = 2 \iff 5 \le n \land (L \cong L_{5,5} \times A(n - 5) \lor
     L \cong L_{5,6} \times A(n - 5) \lor L \cong L_{5,7} \times A(n - 5))$.

## Main declarations

* `Papers.arxiv_2208_10157.Aff1`,
  `Papers.arxiv_2208_10157.lemma_1_1_counterexample_nonnilpotent`,
  `Papers.arxiv_2208_10157.lemma_1_1`,
  `Papers.arxiv_2208_10157.prop_1_2`.
* `Papers.arxiv_2208_10157.lemma_2_1_counterexample_abelian`,
  `Papers.arxiv_2208_10157.lemma_2_1_stem`,
  `Papers.arxiv_2208_10157.lemma_2_1_nonabelian`,
  `Papers.arxiv_2208_10157.lemma_2_2`.
* `Papers.arxiv_2208_10157.prop_2_3`,
  `Papers.arxiv_2208_10157.thm_2_4`,
  `Papers.arxiv_2208_10157.prop_2_5`,
  `Papers.arxiv_2208_10157.thm_2_6`,
  `Papers.arxiv_2208_10157.prop_2_7`,
  `Papers.arxiv_2208_10157.thm_2_8`,
  `Papers.arxiv_2208_10157.main_theorem`,
  `Papers.arxiv_2208_10157.cor_2_9`.

## Source correspondence

* `\label{l0}` (`main.tex:148-153`): `lemma_1_1_counterexample_nonnilpotent`, `lemma_1_1`.
* `\label{prop0}` (`main.tex:154-159`): `prop_1_2`.
* `\label{L1}` (`main.tex:222-224`): `lemma_2_1_counterexample_abelian`, `lemma_2_1_stem`,
  `lemma_2_1_nonabelian`.
* `\label{l1}` (`main.tex:225-232`): `lemma_2_2`.
* `\label{prop1}` (`main.tex:233-305`): `prop_2_3`.
* `\label{th1}` (`main.tex:306-311`): `thm_2_4`.
* `\label{prop2}` (`main.tex:312-330`): `prop_2_5`.
* `\label{th2}` (`main.tex:331-338`): `thm_2_6`.
* `\label{prop3}` (`main.tex:339-386`): `prop_2_7`.
* `\label{th3}` (`main.tex:387-399`): `thm_2_8`.
* Main Theorem (`main.tex:400-412`): `main_theorem`.
* Corollary 2.9 (`main.tex:414-416`): `cor_2_9`.
* Theorem 2.10 (`main.tex:450-480`): `thm_2_10` (in `Papers/arxiv_2208_10157/FiliformTower.lean`).

## Formalization notes

* Lemma 1.1 (`main.tex:148-153`) omits `[LieRing.IsNilpotent L]` (counterexample `Aff1 K × A(k)` in
  `lemma_1_1_counterexample_nonnilpotent`); repaired in `lemma_1_1`.
* Lemma 2.1 (`main.tex:222-224`) states that $T$ is non-abelian without excluding abelian $L$
  (counterexample in `lemma_2_1_counterexample_abelian`); repaired both as `IsStem K T` for all $L$
  (`lemma_2_1_stem`) and with `¬ IsLieAbelian T` when `¬ IsLieAbelian L` (`lemma_2_1_nonabelian`).
  See `Papers/arxiv_2208_10157/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2208_10157

open LieAlgebra PaperLib.LieAlgebra

private lemma mkQ_eq_zero_iff_mem_cls {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {I : LieIdeal R L} {x : L} :
    I.mkQ x = 0 ↔ x ∈ I := by
  rw [← LieHom.mem_ker, LieIdeal.mkQ_ker]

private lemma derivedSeries_one_eq_lcs_one_cls {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    derivedSeries R L 1 = LieModule.lowerCentralSeries R L L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]

/-! ### 1. Preliminaries: Lemma 1.1 (+ Non-Nilpotent Counterexample) and Proposition 1.2 -/

/-- **The 2-dimensional non-nilpotent affine Lie algebra**
$\mathfrak{aff}(1) = \langle x, y \mid [x, y] = y \rangle$, providing a counterexample to Lemma 1.1
(`main.tex`, lines 148--153) when nilpotency is omitted. -/
@[ext]
structure Aff1 (R : Type*) where
  /-- Coordinate along $x$. -/
  x : R
  /-- Coordinate along $y = [x, y]$. -/
  y : R

namespace Aff1

/-- Coordinate bijection `Aff1 R ≃ R × R`. -/
@[expose] def toProdEquiv (R : Type*) : Aff1 R ≃ R × R where
  toFun u := (u.x, u.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Ring

variable {R : Type*} [CommRing R]

/-- Componentwise additive commutative group structure on `Aff1 R`. -/
instance instAddCommGroup : AddCommGroup (Aff1 R) :=
  (toProdEquiv R).addCommGroup

/-- Componentwise `R`-module structure on `Aff1 R`. -/
instance instModule : Module R (Aff1 R) :=
  ({ toProdEquiv R with map_add' := fun _ _ ↦ rfl } : Aff1 R ≃+ R × R).module R

variable (R) in
/-- Canonical `R`-linear equivalence `Aff1 R ≃ₗ[R] R × R`. -/
def toProdLinearEquiv : Aff1 R ≃ₗ[R] R × R where
  toEquiv := toProdEquiv R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Aff1 R` is finitely generated as an `R`-module. -/
instance instModuleFinite : Module.Finite R (Aff1 R) :=
  Module.Finite.equiv (toProdLinearEquiv R).symm

@[simp] theorem zero_x : (0 : Aff1 R).x = 0 := rfl
@[simp] theorem zero_y : (0 : Aff1 R).y = 0 := rfl
@[simp] theorem add_x (a b : Aff1 R) : (a + b).x = a.x + b.x := rfl
@[simp] theorem add_y (a b : Aff1 R) : (a + b).y = a.y + b.y := rfl
@[simp] theorem smul_x (r : R) (a : Aff1 R) : (r • a).x = r * a.x := rfl
@[simp] theorem smul_y (r : R) (a : Aff1 R) : (r • a).y = r * a.y := rfl

/-- Lie ring structure on `Aff1 R` with `[x, y] = y`. -/
instance instLieRing : LieRing (Aff1 R) where
  bracket a b := ⟨0, a.x * b.y - b.x * a.y⟩
  add_lie a b c := Aff1.ext (by simp) (by simp; ring)
  lie_add a b c := Aff1.ext (by simp) (by simp; ring)
  lie_self a := by ext <;> simp
  leibniz_lie a b c := Aff1.ext (by simp) (by simp; ring)

@[simp] theorem lie_x (a b : Aff1 R) : ⁅a, b⁆.x = 0 := rfl
@[simp] theorem lie_y (a b : Aff1 R) : ⁅a, b⁆.y = a.x * b.y - b.x * a.y := rfl

/-- `R`-Lie algebra structure on `Aff1 R`. -/
instance instLieAlgebra : LieAlgebra R (Aff1 R) where
  lie_smul r a b := Aff1.ext (by simp) (by simp; ring)

end Ring

end Aff1

/-- **Counterexample to the literal non-nilpotent wording of Lemma 1.1** (`main.tex`, lines
148--153): over any field `K` and any `k : ℕ`, `L = Aff1 K × AbelianLieAlg K k` has dimension
`n = k + 2` and `finrank K (derivedSeries K L 1) = 1`, yet `L` is not nilpotent and is therefore
not isomorphic to `HeisenbergLieAlg K m × AbelianLieAlg K (n - 2 * m - 1)` for any `1 ≤ m`. -/
theorem lemma_1_1_counterexample_nonnilpotent (K : Type*) [Field K] (k : ℕ) :
    let L := Aff1 K × AbelianLieAlg K k
    have _ : FiniteDimensional K L :=
      @Module.Finite.prod K (Aff1 K) (AbelianLieAlg K k) _ _ _ _ _ inferInstance
        (moduleFinite_abelianLieAlg K k)
    Module.finrank K L = k + 2 ∧
      Module.finrank K (derivedSeries K L 1) = 1 ∧
      ¬ LieRing.IsNilpotent L ∧
      ¬ ∃ m : ℕ, 1 ≤ m ∧
        Nonempty (L ≃ₗ⁅K⁆ HeisenbergLieAlg K m × AbelianLieAlg K (k + 2 - 2 * m - 1)) := by
  intro L hfdL
  have hfdA : FiniteDimensional K (AbelianLieAlg K k) := moduleFinite_abelianLieAlg K k
  have hfrL : Module.finrank K L = k + 2 := by
    rw [Module.finrank_prod, (Aff1.toProdLinearEquiv K).finrank_eq, Module.finrank_prod,
      Module.finrank_self, finrank_abelianLieAlg K k]
    omega
  have hmemD : ∀ u : Aff1 K, u ∈ derivedSeries K (Aff1 K) 1 ↔ u.x = 0 := by
    intro u
    rw [derivedSeries_one_eq_lcs_one_cls, ← LieSubmodule.mem_toSubmodule,
      LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    constructor
    · intro hu
      induction hu using Submodule.span_induction with
      | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; rfl
      | zero => rfl
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul r _ _ ha => simp [ha]
    · intro hx
      have heq : u = u.y • ⁅(⟨1, 0⟩ : Aff1 K), ⟨0, 1⟩⁆ := by
        ext <;> simp [hx]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩)
  have hfrD : Module.finrank K (derivedSeries K L 1) = 1 := by
    rw [finrank_derived_prod_abelian]
    let e : derivedSeries K (Aff1 K) 1 ≃ₗ[K] K :=
      { toFun := fun u ↦ u.1.y
        invFun := fun c ↦ ⟨⟨0, c⟩, (hmemD _).mpr rfl⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun u ↦ Subtype.ext (Aff1.ext ((hmemD u.1).mp u.2).symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  have hnotNil : ¬ LieRing.IsNilpotent L := by
    intro hnil
    obtain ⟨r, hr⟩ := (LieModule.isNilpotent_iff K L L).mp hnil
    have hmem : ∀ s : ℕ, ((⟨0, 1⟩ : Aff1 K), (0 : AbelianLieAlg K k)) ∈
        LieModule.lowerCentralSeries K L L s := by
      intro s
      induction s with
      | zero => trivial
      | succ s ih =>
        have hbr : ⁅((⟨1, 0⟩ : Aff1 K), (0 : AbelianLieAlg K k)),
            ((⟨0, 1⟩ : Aff1 K), (0 : AbelianLieAlg K k))⁆ =
            ((⟨0, 1⟩ : Aff1 K), (0 : AbelianLieAlg K k)) := by
          apply Prod.ext
          · ext <;> simp
          · rfl
        rw [← hbr, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ih
    have hbot : ((⟨0, 1⟩ : Aff1 K), (0 : AbelianLieAlg K k)) ∈ (⊥ : LieIdeal K L) :=
      hr ▸ hmem r
    have hzero : ((⟨0, 1⟩ : Aff1 K), (0 : AbelianLieAlg K k)) = 0 :=
      (LieSubmodule.mem_bot _).mp hbot
    exact one_ne_zero (congrArg (fun p ↦ p.1.y) hzero)
  refine ⟨hfrL, hfrD, hnotNil, ?_⟩
  rintro ⟨m, -, ⟨e⟩⟩
  have hnilH : LieRing.IsNilpotent (HeisenbergLieAlg K m) := isNilpotent_heisenbergLieAlg K m
  have hnilP : LieRing.IsNilpotent
      (HeisenbergLieAlg K m × AbelianLieAlg K (k + 2 - 2 * m - 1)) :=
    @isNilpotent_prod K (HeisenbergLieAlg K m) (AbelianLieAlg K (k + 2 - 2 * m - 1))
      _ _ _ _ _ hnilH inferInstance
  exact hnotNil (e.nilpotent_iff_equiv_nilpotent.mpr hnilP)

/-- **Lemma 1.1** (`\label{l0}`, `main.tex`, lines 148--153; Niroomand 2011 `\cite[Lemma 3.3]{N1}`,
with the nilpotency hypothesis restored): every `n`-dimensional nilpotent Lie algebra `L` over any
field `K` with `finrank K (derivedSeries K L 1) = 1` is isomorphic to
`HeisenbergLieAlg K m × AbelianLieAlg K (n - 2 * m - 1)` for some `1 ≤ m` with `2 * m + 1 ≤ n`. -/
theorem lemma_1_1 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] {n : ℕ}
    (hn : Module.finrank K L = n) (hL2 : Module.finrank K (derivedSeries K L 1) = 1) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ n ∧
      Nonempty (L ≃ₗ⁅K⁆ HeisenbergLieAlg K m × AbelianLieAlg K (n - 2 * m - 1)) :=
  exists_heisenberg_prod_abelian_of_finrank_derived_eq_one hn hL2

/-- **Proposition 1.2** (`\label{prop0}`, `main.tex`, lines 154--159): for an `n`-dimensional
nilpotent Lie algebra `L` over a field `K` with `finrank K (derivedSeries K L 1) = m`, the minimal
number of Lie generators `d = minGen K L` satisfies `d = finrank K (L ⧸ derivedSeries K L 1)` and
`finrank K (L ⧸ derivedSeries K L 1) = n - m`. -/
theorem prop_1_2 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] {n m : ℕ}
    (hn : Module.finrank K L = n) (hm : Module.finrank K (derivedSeries K L 1) = m) :
    minGen K L = Module.finrank K (L ⧸ derivedSeries K L 1) ∧
      Module.finrank K (L ⧸ derivedSeries K L 1) = n - m := by
  have h1 := minGen_eq_finrank_quotient_derived K L
  have h2 := minGen_eq_finrank_sub_finrank_derived K L
  rw [hn, hm] at h2
  exact ⟨h1, h1.symm.trans h2⟩

/-! ### 2. Stem Reduction: Lemmas 2.1 (+ Abelian Counterexample) and 2.2 -/

/-- **Counterexample to the literal non-abelian clause of Lemma 2.1** (`main.tex`, lines 222--224):
on any abelian Lie algebra `L = AbelianLieAlg K n`, no direct-sum decomposition `L ≃ₗ⁅K⁆ T × A`
into Lie ideals `T, A` can have `¬ IsLieAbelian T`. -/
theorem lemma_2_1_counterexample_abelian (K : Type*) [Field K] (n : ℕ) :
    let L := AbelianLieAlg K n
    ¬ ∃ (T A : LieIdeal K L), IsLieAbelian A ∧ ¬ IsLieAbelian T ∧ Nonempty (L ≃ₗ⁅K⁆ T × A) := by
  intro L
  rintro ⟨T, _, _, hnotAb, _⟩
  apply hnotAb
  exact ⟨fun a b ↦ Subtype.ext (LieModule.IsTrivial.trivial a.1 b.1)⟩

private theorem exists_isStem_isCompl_abelian (K L : Type*) [Field K] [LieRing L]
    [LieAlgebra K L] :
    ∃ (T A : LieIdeal K L),
      IsStem K T ∧ IsLieAbelian A ∧ IsCompl T A ∧ Nonempty (L ≃ₗ⁅K⁆ T × A) ∧
      (center K T).toSubmodule.map T.toSubmodule.subtype =
        (derivedSeries K L 1 ⊓ center K L).toSubmodule := by
  let Zsub : Submodule K L := (center K L).toSubmodule
  let Dsub : Submodule K L := (derivedSeries K L 1).toSubmodule
  let W₀ : Submodule K Zsub := Dsub.comap Zsub.subtype
  obtain ⟨A₀, hA₀⟩ := Submodule.exists_isCompl W₀
  let Asub : Submodule K L := A₀.map Zsub.subtype
  have hA_le_Z : Asub ≤ Zsub := Submodule.map_subtype_le Zsub A₀
  have hdisj_DA : Disjoint Dsub Asub := by
    rw [Submodule.disjoint_def]
    rintro x hxD ⟨z, hzA, rfl⟩
    have hzW : z ∈ W₀ := hxD
    have hz0 : z = 0 := Submodule.disjoint_def.mp hA₀.disjoint z hzW hzA
    simp [hz0]
  obtain ⟨Tsub, hD_le_T, hCompl⟩ := hdisj_DA.exists_isCompl
  let A : LieIdeal K L :=
    { toSubmodule := Asub
      lie_mem := fun {x a} ha ↦ by
        rw [(hA_le_Z ha : a ∈ center K L) x]
        exact Asub.zero_mem }
  let T : LieIdeal K L :=
    { toSubmodule := Tsub
      lie_mem := fun {x t} _ ↦ by
        refine hD_le_T ?_
        change ⁅x, t⁆ ∈ (derivedSeries K L 1).toSubmodule
        rw [derivedSeries_one_eq_lcs_one_cls, LieSubmodule.mem_toSubmodule,
          LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top t) }
  have hComplTA : IsCompl T A := LieSubmodule.isCompl_toSubmodule.mp hCompl
  let prodSub := Tsub.prodEquivOfIsCompl Asub hCompl
  let lieEquiv : (T × A) ≃ₗ⁅K⁆ L :=
    { toFun := fun p ↦ (p.1 : L) + (p.2 : L)
      invFun := fun x ↦
        let q := prodSub.symm x
        (⟨q.1.1, q.1.2⟩, ⟨q.2.1, q.2.2⟩)
      map_add' := fun p q ↦ by
        change ((p.1 : L) + (q.1 : L)) + ((p.2 : L) + (q.2 : L)) =
          ((p.1 : L) + (p.2 : L)) + ((q.1 : L) + (q.2 : L))
        abel
      map_smul' := fun r p ↦ by
        change r • (p.1 : L) + r • (p.2 : L) = r • ((p.1 : L) + (p.2 : L))
        rw [smul_add]
      map_lie' := fun {p q} ↦ by
        change (⁅p.1, q.1⁆ : T).1 + (⁅p.2, q.2⁆ : A).1 =
          ⁅(p.1 : L) + (p.2 : L), (q.1 : L) + (q.2 : L)⁆
        have hp2 : (p.2 : L) ∈ center K L := hA_le_Z p.2.2
        have hq2 : (q.2 : L) ∈ center K L := hA_le_Z q.2.2
        have ha_br : (⁅p.2, q.2⁆ : A).1 = 0 := hq2 p.2.1
        rw [ha_br, add_zero, add_lie, lie_add, lie_add, hq2 p.1.1, hq2 p.2.1,
          ← lie_skew (p.2 : L), hp2 q.1.1, neg_zero, add_zero, add_zero, add_zero]
        rfl
      left_inv := fun ⟨⟨t, ht⟩, ⟨a, ha⟩⟩ ↦ by
        have h := prodSub.left_inv (⟨t, ht⟩, ⟨a, ha⟩)
        exact Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
          (Subtype.ext (congrArg (fun z ↦ z.2.1) h))
      right_inv := fun x ↦ prodSub.right_inv x }
  have hAb : IsLieAbelian A := ⟨fun a b ↦ Subtype.ext ((hA_le_Z b.2) a.1)⟩
  have hDerived_eq : (derivedSeries K T 1).toSubmodule.map T.toSubmodule.subtype = Dsub := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      rw [derivedSeries_one_eq_lcs_one_cls] at hu
      change u ∈ (LieModule.lowerCentralSeries K T T 1).toSubmodule at hu
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, -, b, -, rfl⟩
        change ⁅(a : L), (b : L)⁆ ∈ (derivedSeries K L 1).toSubmodule
        rw [derivedSeries_one_eq_lcs_one_cls, LieSubmodule.mem_toSubmodule,
          LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      | zero => exact zero_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | smul r _ _ ha => exact Submodule.smul_mem _ r ha
    · change (derivedSeries K L 1).toSubmodule ≤
        (derivedSeries K T 1).toSubmodule.map T.toSubmodule.subtype
      rw [derivedSeries_one_eq_lcs_one_cls, LieModule.lowerCentralSeries_succ,
        LieModule.lowerCentralSeries_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨x, -, y, -, rfl⟩
      obtain ⟨⟨tx, ax⟩, rfl⟩ := lieEquiv.surjective x
      obtain ⟨⟨ty, ay⟩, rfl⟩ := lieEquiv.surjective y
      have hbr : ⁅lieEquiv (tx, ax), lieEquiv (ty, ay)⁆ = (⁅tx, ty⁆ : T).1 := by
        rw [← lieEquiv.map_lie]
        have ha0 : ⁅ax, ay⁆ = 0 := Subtype.ext ((hA_le_Z ay.2) ax.1)
        change (⁅tx, ty⁆ : T).1 + (⁅ax, ay⁆ : A).1 = (⁅tx, ty⁆ : T).1
        rw [ha0]
        simp
      change ⁅lieEquiv (tx, ax), lieEquiv (ty, ay)⁆ ∈
        (derivedSeries K T 1).toSubmodule.map T.toSubmodule.subtype
      rw [hbr]
      refine ⟨⁅tx, ty⁆, ?_, rfl⟩
      change ⁅tx, ty⁆ ∈ LieModule.lowerCentralSeries K T T 1
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top tx) (LieSubmodule.mem_top ty)
  have hCenter_eq : (center K T).toSubmodule.map T.toSubmodule.subtype =
      (derivedSeries K L 1 ⊓ center K L).toSubmodule := by
    apply le_antisymm
    · rintro _ ⟨t, htZ, rfl⟩
      have htZL : (t : L) ∈ center K L := by
        intro x
        obtain ⟨⟨tx, ax⟩, rfl⟩ := lieEquiv.surjective x
        change ⁅(tx : L) + (ax : L), (t : L)⁆ = 0
        have hax : (ax : L) ∈ center K L := hA_le_Z ax.2
        have h1 : ⁅(tx : L), (t : L)⁆ = (⁅tx, t⁆ : T).1 := rfl
        have h2 : ⁅(ax : L), (t : L)⁆ = 0 := by rw [← lie_skew, hax t.1, neg_zero]
        rw [add_lie, h1, htZ tx, ZeroMemClass.coe_zero, zero_add, h2]
      have hz_sup : (⟨(t : L), htZL⟩ : Zsub) ∈ W₀ ⊔ A₀ := by rw [hA₀.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hz_sup with ⟨w, hw, a, ha, hwa⟩
      have hval : w.1 + a.1 = (t : L) := congrArg Subtype.val hwa
      have haT : a.1 ∈ Tsub := by
        have hsub_mem : (t : L) - w.1 ∈ Tsub := sub_mem t.2 (hD_le_T hw)
        rwa [← hval, add_sub_cancel_left] at hsub_mem
      have ha0 : a.1 = 0 := Submodule.disjoint_def.mp hCompl.disjoint a.1 haT ⟨a, ha, rfl⟩
      have htD : (t : L) ∈ Dsub := by rw [← hval, ha0, add_zero]; exact hw
      exact ⟨htD, htZL⟩
    · rintro x ⟨hxD, hxZ⟩
      exact ⟨⟨x, hD_le_T hxD⟩, fun s ↦ Subtype.ext (hxZ s.1), rfl⟩
  have hStem : IsStem K T := by
    rw [isStem_iff]
    intro t ht
    have ht_map : (t : L) ∈ (center K T).toSubmodule.map T.toSubmodule.subtype := ⟨t, ht, rfl⟩
    rw [hCenter_eq] at ht_map
    obtain ⟨u, hu, hut⟩ := hDerived_eq.ge ht_map.1
    exact Subtype.ext hut ▸ hu
  exact ⟨T, A, hStem, hAb, hComplTA, ⟨lieEquiv.symm⟩, hCenter_eq⟩

/-- **Lemma 2.1 (stem version)** (`\label{L1}`, `main.tex`, lines 222--224): every Lie algebra `L`
over a field `K` decomposes into complementary Lie ideals `T, A : LieIdeal K L` (`IsCompl T A`,
inducing `L ≃ₗ⁅K⁆ T × A`) such that `T` is a stem Lie algebra
(`center K T ≤ derivedSeries K T 1`), `A` is abelian, and `Z(T) = L² ∩ Z(L)` as subspaces of
`L`. -/
theorem lemma_2_1_stem (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    ∃ (T A : LieIdeal K L),
      IsStem K T ∧ IsLieAbelian A ∧ IsCompl T A ∧ Nonempty (L ≃ₗ⁅K⁆ T × A) ∧
      (center K T).toSubmodule.map T.toSubmodule.subtype =
        (derivedSeries K L 1 ⊓ center K L).toSubmodule :=
  exists_isStem_isCompl_abelian K L

/-- **Lemma 2.1 (non-abelian version)** (`\label{L1}`, `main.tex`, lines 222--224): when `L` is a
non-abelian Lie algebra over `K`, `L` decomposes into complementary Lie ideals `T, A`
(`IsCompl T A`, inducing `L ≃ₗ⁅K⁆ T × A`) where `T` is both stem and non-abelian, `A` is abelian,
and `Z(T) = L² ∩ Z(L)`. -/
theorem lemma_2_1_nonabelian {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (hL : ¬ IsLieAbelian L) :
    ∃ (T A : LieIdeal K L),
      IsStem K T ∧ ¬ IsLieAbelian T ∧ IsLieAbelian A ∧ IsCompl T A ∧
      Nonempty (L ≃ₗ⁅K⁆ T × A) ∧
      (center K T).toSubmodule.map T.toSubmodule.subtype =
        (derivedSeries K L 1 ⊓ center K L).toSubmodule := by
  obtain ⟨T, A, hS, hAb, hCompl, ⟨e⟩, hZ⟩ := exists_isStem_isCompl_abelian K L
  refine ⟨T, A, hS, ?_, hAb, hCompl, ⟨e⟩, hZ⟩
  intro hAbT
  apply hL
  refine ⟨fun x y ↦ e.toLinearEquiv.injective ?_⟩
  change e ⁅x, y⁆ = e 0
  rw [e.map_lie, map_zero]
  exact Prod.ext (@LieModule.IsTrivial.trivial T T _ _ hAbT (e x).1 (e y).1)
    (@LieModule.IsTrivial.trivial A A _ _ hAb (e x).2 (e y).2)

private noncomputable def abelianLieEquivAbelianLieAlg {K A : Type*} [Field K]
    [LieRing A] [LieAlgebra K A] [IsLieAbelian A] [FiniteDimensional K A] :
    A ≃ₗ⁅K⁆ AbelianLieAlg K (Module.finrank K A) := by
  let lin : A ≃ₗ[K] AbelianLieAlg K (Module.finrank K A) :=
    (Module.finBasis K A).equivFun.trans
      (AbelianLie.linearEquiv K (Fin (Module.finrank K A) → K))
  exact
    { toFun := lin
      invFun := lin.symm
      map_add' := lin.map_add
      map_smul' := lin.map_smul
      map_lie' := fun {a b} ↦ by
        rw [LieModule.IsTrivial.trivial a b, map_zero]
        rfl
      left_inv := lin.left_inv
      right_inv := lin.right_inv }

private def prodCongrRightLieEquiv {K T A B : Type*} [CommRing K]
    [LieRing T] [LieAlgebra K T] [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B]
    (eA : A ≃ₗ⁅K⁆ B) : (T × A) ≃ₗ⁅K⁆ (T × B) where
  toFun p := (p.1, eA p.2)
  invFun q := (q.1, eA.symm q.2)
  map_add' p q := Prod.ext rfl (eA.map_add p.2 q.2)
  map_smul' r p := Prod.ext rfl (eA.map_smul r p.2)
  map_lie' {p q} := Prod.ext rfl (eA.map_lie (x := p.2) (y := q.2))
  left_inv p := Prod.ext rfl (eA.left_inv p.2)
  right_inv q := Prod.ext rfl (eA.right_inv q.2)

private def prodCongrLeftLieEquiv {K T M A : Type*} [CommRing K]
    [LieRing T] [LieAlgebra K T] [LieRing M] [LieAlgebra K M] [LieRing A] [LieAlgebra K A]
    (eT : T ≃ₗ⁅K⁆ M) : (T × A) ≃ₗ⁅K⁆ (M × A) where
  toFun p := (eT p.1, p.2)
  invFun q := (eT.symm q.1, q.2)
  map_add' p q := Prod.ext (eT.map_add p.1 q.1) rfl
  map_smul' r p := Prod.ext (eT.map_smul r p.1) rfl
  map_lie' {p q} := Prod.ext (eT.map_lie (x := p.1) (y := q.1)) rfl
  left_inv p := Prod.ext (eT.left_inv p.1) rfl
  right_inv q := Prod.ext (eT.right_inv q.1) rfl

/-- **Lemma 2.2** (`\label{l1}`, `main.tex`, lines 225--232): every `n`-dimensional nilpotent Lie
algebra `L` over a field `K` decomposes as `L ≃ₗ⁅K⁆ T × AbelianLieAlg K k` for a stem nilpotent Lie
ideal `T : LieIdeal K L` and `k : ℕ` with `finrank K T + k = n`, `schurDeficiency K L =
schurDeficiency K T`, and for every `t : ℕ`,
`finrank K (L ⧸ center K L) + t = minGen K (L ⧸ center K L) * finrank K (derivedSeries K L 1) ↔
finrank K (T ⧸ center K T) + t = minGen K (T ⧸ center K T) * finrank K (derivedSeries K T 1)`. -/
theorem lemma_2_2 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] {n : ℕ} (hn : Module.finrank K L = n) :
    ∃ (T : LieIdeal K L) (k : ℕ),
      IsStem K T ∧ LieRing.IsNilpotent T ∧ Module.finrank K T + k = n ∧
      Nonempty (L ≃ₗ⁅K⁆ T × AbelianLieAlg K k) ∧
      schurDeficiency K L = schurDeficiency K T ∧
      ∀ t : ℕ,
        (Module.finrank K (L ⧸ center K L) + t =
          minGen K (L ⧸ center K L) * Module.finrank K (derivedSeries K L 1) ↔
        Module.finrank K (T ⧸ center K T) + t =
          minGen K (T ⧸ center K T) * Module.finrank K (derivedSeries K T 1)) := by
  obtain ⟨T, A, -, hStem, hAbA, ⟨e⟩, -⟩ := exists_isStem_prod_abelian K L
  have hnilT : LieRing.IsNilpotent T :=
    (Subtype.val_injective (p := (· ∈ T))).lieAlgebra_isNilpotent (f := T.incl)
  let k := Module.finrank K A
  let eA : A ≃ₗ⁅K⁆ AbelianLieAlg K k := @abelianLieEquivAbelianLieAlg K A _ _ _ hAbA _
  let eTot : L ≃ₗ⁅K⁆ T × AbelianLieAlg K k := e.trans (prodCongrRightLieEquiv eA)
  have hfr : Module.finrank K T + k = n := by
    have h := e.toLinearEquiv.finrank_eq
    rw [hn, Module.finrank_prod] at h
    exact h.symm
  have ht_eq : schurDeficiency K L = schurDeficiency K T :=
    (schurDeficiency_congr eTot).trans (schurDeficiency_prod_abelian K T (AbelianLieAlg K k))
  refine ⟨T, k, hStem, hnilT, hfr, ⟨eTot⟩, ht_eq, fun t ↦ ?_⟩
  rw [← schurDeficiency_eq_iff, ← schurDeficiency_eq_iff, ht_eq]

/-! ### 3. Derived-Dimension Lower Bounds and `t(L) = 0` Classification -/

/-- **Proposition 2.3** (`\label{prop1}`, `main.tex`, lines 233--305): for any finite-dimensional
nilpotent Lie algebra `L` over a field `K` with `2 ≤ finrank K (derivedSeries K L 1)`,
`0 < schurDeficiency K L`. -/
theorem prop_2_3 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L]
    (h : 2 ≤ Module.finrank K (derivedSeries K L 1)) :
    0 < schurDeficiency K L := by
  have hle := finrank_derived_sub_one_le_schurDeficiency (K := K) (L := L)
  omega

/-- **Theorem 2.4** (`\label{th1}`, `main.tex`, lines 306--311): every `n`-dimensional nilpotent
Lie algebra `L` over any field `K` satisfying `schurDeficiency K L = 0` is isomorphic either to
`AbelianLieAlg K n` or to `HeisenbergLieAlg K m × AbelianLieAlg K (n - 2 * m - 1)` for some
`1 ≤ m` with `2 * m + 1 ≤ n`. -/
theorem thm_2_4 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] {n : ℕ}
    (hn : Module.finrank K L = n) (ht : schurDeficiency K L = 0) :
    Nonempty (L ≃ₗ⁅K⁆ AbelianLieAlg K n) ∨
      ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ n ∧
        Nonempty (L ≃ₗ⁅K⁆ HeisenbergLieAlg K m × AbelianLieAlg K (n - 2 * m - 1)) := by
  have hle : Module.finrank K (derivedSeries K L 1) ≤ 1 := by
    by_contra hgt
    have hpos := prop_2_3 (K := K) (L := L) (by omega)
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left
    have hbot : (derivedSeries K L 1).toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hAb : IsLieAbelian L := by
      have hd : derivedSeries K L 1 = ⊥ := LieSubmodule.toSubmodule_injective hbot
      rw [derivedSeries_one_eq_lcs_one_cls] at hd
      exact (LieModule.trivial_iff_lower_central_eq_bot K L L).mpr hd
    have he := @abelianLieEquivAbelianLieAlg K L _ _ _ hAb _
    exact ⟨hn ▸ he⟩
  · right
    exact lemma_1_1 hn h1

/-- **Proposition 2.5** (`\label{prop2}`, `main.tex`, lines 312--330): for any finite-dimensional
nilpotent Lie algebra `L` over a field `K` with `3 ≤ finrank K (derivedSeries K L 1)`,
`2 ≤ schurDeficiency K L`. -/
theorem prop_2_5 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L]
    (h : 3 ≤ Module.finrank K (derivedSeries K L 1)) :
    2 ≤ schurDeficiency K L := by
  have hle := finrank_derived_sub_one_le_schurDeficiency (K := K) (L := L)
  omega

/-- **Proposition 2.7** (`\label{prop3}`, `main.tex`, lines 339--386): for any finite-dimensional
nilpotent Lie algebra `L` over a field `K` with `4 ≤ finrank K (derivedSeries K L 1)`,
`3 ≤ schurDeficiency K L`. -/
theorem prop_2_7 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L]
    (h : 4 ≤ Module.finrank K (derivedSeries K L 1)) :
    3 ≤ schurDeficiency K L := by
  have hle := finrank_derived_sub_one_le_schurDeficiency (K := K) (L := L)
  omega

/-! ### 4. Direct Stem Classifications for `t(L) = 1` and `t(L) = 2` (Theorems 2.6 and 2.8) -/

private lemma ideal_eq_bot_of_inf_center_eq_bot {K M : Type*} [Field K] [LieRing M]
    [LieAlgebra K M] [LieRing.IsNilpotent M] {I : LieIdeal K M}
    (hinf : I ⊓ center K M = ⊥) : I = ⊥ := by
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff K M M).mp inferInstance
  let ilcs : ℕ → LieIdeal K M := fun r ↦ Nat.rec I (fun _ J ↦ ⁅(⊤ : LieIdeal K M), J⁆) r
  have hlcs_le : ∀ r : ℕ, ilcs r ≤ LieModule.lowerCentralSeries K M M r := by
    intro r
    induction r with
    | zero => rw [LieModule.lowerCentralSeries_zero]; exact le_top
    | succ r ih =>
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.mono_lie le_rfl ih
  have hle_I : ∀ r : ℕ, ilcs r ≤ I := by
    intro r
    induction r with
    | zero => exact le_rfl
    | succ r ih => exact (LieSubmodule.lie_le_right _ _).trans ih
  have hbot : ∀ r : ℕ, ilcs r = ⊥ → I = ⊥ := by
    intro r
    induction r with
    | zero => exact id
    | succ r ih =>
      intro hsucc
      apply ih
      rw [eq_bot_iff]
      intro w hw
      have hwI : w ∈ I := hle_I r hw
      have hwZ : w ∈ center K M := by
        intro x
        have hxw : ⁅x, w⁆ ∈ ilcs (r + 1) := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hw
        rwa [hsucc, LieSubmodule.mem_bot] at hxw
      have hw_inf : w ∈ I ⊓ center K M := ⟨hwI, hwZ⟩
      rwa [hinf, LieSubmodule.mem_bot] at hw_inf
  exact hbot k (le_bot_iff.mp (hk ▸ hlcs_le k))

private noncomputable def lieEquivOfCentralGenerator {K M T : Type*} [Field K]
    [LieRing M] [LieAlgebra K M] [FiniteDimensional K M] [LieRing.IsNilpotent M]
    [LieRing T] [LieAlgebra K T] [FiniteDimensional K T]
    (Φ : M →ₗ⁅K⁆ T) (eZ : M) (hcenter : ∀ u ∈ center K M, ∃ c : K, u = c • eZ)
    (hne : Φ eZ ≠ 0) (hfr : Module.finrank K M = Module.finrank K T) :
    M ≃ₗ⁅K⁆ T := by
  have hinf : Φ.ker ⊓ center K M = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨huK, huZ⟩
    obtain ⟨c, rfl⟩ := hcenter u huZ
    have hc0 : c • Φ eZ = 0 := by
      rw [← map_smul Φ c eZ]
      exact LieHom.mem_ker.mp huK
    rcases smul_eq_zero.mp hc0 with rfl | h0
    · simp
    · exact absurd h0 hne
  have hker_bot : Φ.ker = ⊥ := ideal_eq_bot_of_inf_center_eq_bot hinf
  have hinj : Function.Injective Φ.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    have huK : u ∈ Φ.ker := LieHom.mem_ker.mpr hu
    rwa [hker_bot, LieSubmodule.mem_bot] at huK
  have hsurj : Function.Surjective Φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
  let lin := LinearEquiv.ofBijective Φ.toLinearMap ⟨hinj, hsurj⟩
  exact
    { toFun := lin
      invFun := lin.symm
      map_add' := lin.map_add
      map_smul' := lin.map_smul
      map_lie' := fun {x y} ↦ Φ.map_lie x y
      left_inv := lin.left_inv
      right_inv := lin.right_inv }

private lemma eq_smul_of_finrank_one {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {S : Submodule K V} (hfr : Module.finrank K S = 1)
    {z₀ : V} (hz₀ : z₀ ∈ S) (hne : z₀ ≠ 0) {w : V} (hw : w ∈ S) :
    ∃ c : K, w = c • z₀ := by
  have hspan_le : (K ∙ (⟨z₀, hz₀⟩ : S)) ≤ ⊤ := le_top
  have hne_sub : (⟨z₀, hz₀⟩ : S) ≠ 0 := fun h ↦ hne (congrArg Subtype.val h)
  have hfr_span : Module.finrank K ↥(K ∙ (⟨z₀, hz₀⟩ : S)) = 1 :=
    finrank_span_singleton hne_sub
  have hfdS : FiniteDimensional K S := Module.finite_of_finrank_pos (by omega)
  have htop : (K ∙ (⟨z₀, hz₀⟩ : S)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hfr_span.trans hfr.symm)
  have hmem : (⟨w, hw⟩ : S) ∈ (K ∙ (⟨z₀, hz₀⟩ : S)) := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

private noncomputable def mkL43Hom {K T : Type*} [Field K] [LieRing T] [LieAlgebra K T]
    (x₁ x₂ x₃ x₄ : T) (h12 : ⁅x₁, x₂⁆ = x₃) (h13 : ⁅x₁, x₃⁆ = x₄)
    (h23 : ⁅x₂, x₃⁆ = 0) (hz : x₄ ∈ center K T) :
    L43 K →ₗ⁅K⁆ T where
  toFun u := u.x1 • x₁ + u.x2 • x₂ + u.x3 • x₃ + u.x4 • x₄
  map_add' a b := by simp only [L43.add_x1, L43.add_x2, L43.add_x3, L43.add_x4, add_smul]; abel
  map_smul' r a := by
    simp only [L43.smul_x1, L43.smul_x2, L43.smul_x3, L43.smul_x4, RingHom.id_apply, smul_add,
      mul_smul]
  map_lie' {a b} := by
    have h21 : ⁅x₂, x₁⁆ = -x₃ := by rw [← lie_skew, h12]
    have h31 : ⁅x₃, x₁⁆ = -x₄ := by rw [← lie_skew, h13]
    have h32 : ⁅x₃, x₂⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
    have hz1 : ⁅x₁, x₄⁆ = 0 := hz x₁
    have hz2 : ⁅x₂, x₄⁆ = 0 := hz x₂
    have hz3 : ⁅x₃, x₄⁆ = 0 := hz x₃
    have h1z : ⁅x₄, x₁⁆ = 0 := by rw [← lie_skew, hz1, neg_zero]
    have h2z : ⁅x₄, x₂⁆ = 0 := by rw [← lie_skew, hz2, neg_zero]
    have h3z : ⁅x₄, x₃⁆ = 0 := by rw [← lie_skew, hz3, neg_zero]
    simp only [L43.lie_x1, L43.lie_x2, L43.lie_x3, L43.lie_x4, zero_smul, zero_add,
      add_lie, lie_add, smul_lie, lie_smul, lie_self,
      h12, h21, h13, h31, h23, h32, hz1, hz2, hz3, h1z, h2z, h3z,
      smul_add, smul_neg, smul_zero, add_zero, ← mul_smul, sub_smul]
    rw [mul_comm b.x2 a.x1, mul_comm b.x3 a.x1]
    abel

/-- Stem classification for `t(T) = 1`: every finite-dimensional stem nilpotent Lie algebra `T`
over any field `K` with `schurDeficiency K T = 1` is isomorphic to `L43 K`. -/
theorem isStem_equiv_l43_of_schurDeficiency_eq_one {K T : Type*} [Field K]
    [LieRing T] [LieAlgebra K T] [FiniteDimensional K T] [LieRing.IsNilpotent T] [IsStem K T]
    (ht : schurDeficiency K T = 1) :
    Nonempty (T ≃ₗ⁅K⁆ L43 K) := by
  have hnotAb : ¬ IsLieAbelian T := by
    intro hAb
    have h0 : schurDeficiency K T = 0 := @schurDeficiency_of_isLieAbelian K T _ _ _ hAb
    omega
  have hinf_eq : derivedSeries K T 1 ⊓ center K T = center K T :=
    inf_eq_right.mpr IsStem.center_le_derived
  set d := minGen K (T ⧸ center K T)
  set m := Module.finrank K (derivedSeries K T 1)
  set k₁ := Module.finrank K (center K T)
  have hd_ge : 2 ≤ d := two_le_minGen_quotient_center_of_not_isLieAbelian hnotAb
  have hk₁_ge : 1 ≤ k₁ := by
    have h1 := one_le_finrank_derived_inf_center_of_not_isLieAbelian (K := K) hnotAb
    rwa [hinf_eq] at h1
  have hm_ge : 2 ≤ m := by
    by_contra hlt
    have hm_le : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with hm0 | hm1
    · have hbot : (derivedSeries K T 1).toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hm0
      have hd0 : derivedSeries K T 1 = ⊥ := LieSubmodule.toSubmodule_injective hbot
      rw [derivedSeries_one_eq_lcs_one_cls] at hd0
      have hAb : IsLieAbelian T := (LieModule.trivial_iff_lower_central_eq_bot K T T).mpr hd0
      exact hnotAb hAb
    · obtain ⟨m', hm', -, ⟨e⟩⟩ := lemma_1_1 rfl hm1
      have h0 := (schurDeficiency_congr e).trans (schurDeficiency_heisenberg_prod_abelian K hm' _)
      omega
  have hform := schurDeficiency_eq_of_not_isLieAbelian (K := K) hnotAb
  rw [ht, hinf_eq] at hform
  change 1 = (d - 1) * (m - 1) + (k₁ - 1) at hform
  have hd2 : d = 2 := by
    by_contra hne
    have hmul : 2 * 1 ≤ (d - 1) * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hm2 : m = 2 := by
    by_contra hne
    have hmul : 1 * 2 ≤ (d - 1) * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hk₁1 : k₁ = 1 := by rw [hd2, hm2] at hform; omega
  have hfrQ : Module.finrank K (T ⧸ center K T) = 3 := by
    have h := finrank_quotient_center_add_inf_eq (K := K) (L := T)
    rw [hinf_eq] at h
    omega
  have hfrT : Module.finrank K T = 4 := by
    have hrn := Submodule.finrank_quotient_add_finrank (center K T).toSubmodule
    have hq : Module.finrank K (T ⧸ (center K T).toSubmodule) =
        Module.finrank K (T ⧸ center K T) := rfl
    have hz : Module.finrank K ↥(center K T).toSubmodule = k₁ := rfl
    omega
  have hfrQ_D : Module.finrank K (derivedSeries K (T ⧸ center K T) 1) = 1 := by
    have hrn := finrank_derived_quotient_center_add_inf (K := K) (L := T)
    rw [hinf_eq] at hrn
    omega
  have hnilQ : LieRing.IsNilpotent (T ⧸ center K T) :=
    (center K T).surjective_mkQ.lieAlgebra_isNilpotent
  obtain ⟨m', hm'1, hm'2, ⟨eQ₀⟩⟩ :=
    @lemma_1_1 K (T ⧸ center K T) _ _ _ _ hnilQ 3 hfrQ hfrQ_D
  have hm'_eq : m' = 1 := by omega
  subst hm'_eq
  let sndDrop : (HeisenbergLieAlg K 1 × AbelianLieAlg K (3 - 2 * 1 - 1)) ≃ₗ⁅K⁆
      HeisenbergLieAlg K 1 :=
    { toFun := fun p ↦ p.1
      invFun := fun h ↦ (h, 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl
      left_inv := fun ⟨h, a⟩ ↦ Prod.ext rfl (AbelianLie.ext (funext fun i ↦ Fin.elim0 i))
      right_inv := fun _ ↦ rfl }
  let π : T →ₗ⁅K⁆ HeisenbergLieAlg K 1 :=
    (eQ₀.trans sndDrop).toLieHom.comp (center K T).mkQ
  have hsurj_π : Function.Surjective π :=
    (eQ₀.trans sndDrop).surjective.comp (center K T).surjective_mkQ
  have hker_π : ∀ x : T, π x = 0 ↔ x ∈ center K T := by
    intro x
    change (eQ₀.trans sndDrop) ((center K T).mkQ x) = 0 ↔ x ∈ center K T
    rw [← map_zero (eQ₀.trans sndDrop), EquivLike.apply_eq_iff_eq, mkQ_eq_zero_iff_mem_cls]
  obtain ⟨u₁, hu₁⟩ := hsurj_π ⟨![1, 0], 0⟩
  obtain ⟨u₂, hu₂⟩ := hsurj_π ⟨![0, 1], 0⟩
  let u₃ : T := ⁅u₁, u₂⁆
  have hπ_u₃ : π u₃ = ⟨![0, 0], 1⟩ := by
    rw [π.map_lie, hu₁, hu₂]
    ext i
    · fin_cases i <;> rfl
    · simp [SymplecticHeisenbergLie.sympForm_def]
  have hspan_mod_Z : ∀ w : T,
      w - (π w).vec 0 • u₁ - (π w).vec 1 • u₂ - (π w).centerCoord • u₃ ∈ center K T := by
    intro w
    rw [← hker_π, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, hu₁, hu₂, hπ_u₃]
    ext i
    · fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
    · simp
  have hu₁₃_Z : ⁅u₁, u₃⁆ ∈ center K T := by
    rw [← hker_π, π.map_lie, hu₁, hπ_u₃]
    ext i
    · fin_cases i <;> rfl
    · simp [SymplecticHeisenbergLie.sympForm_def]
  have hu₂₃_Z : ⁅u₂, u₃⁆ ∈ center K T := by
    rw [← hker_π, π.map_lie, hu₂, hπ_u₃]
    ext i
    · fin_cases i <;> rfl
    · simp [SymplecticHeisenbergLie.sympForm_def]
  have hnot_both : ¬ (⁅u₁, u₃⁆ = 0 ∧ ⁅u₂, u₃⁆ = 0) := by
    rintro ⟨h10, h20⟩
    have hu₃Z : u₃ ∈ center K T := by
      intro w
      let z := w - (π w).vec 0 • u₁ - (π w).vec 1 • u₂ - (π w).centerCoord • u₃
      have hz : z ∈ center K T := hspan_mod_Z w
      have hw_eq : w = (π w).vec 0 • u₁ + (π w).vec 1 • u₂ + (π w).centerCoord • u₃ + z := by
        dsimp [z]; abel
      rw [hw_eq, add_lie, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
        h10, h20, lie_self, ← lie_skew z u₃, hz u₃]
      simp
    have hπ0 : π u₃ = 0 := (hker_π u₃).mpr hu₃Z
    rw [hπ_u₃] at hπ0
    exact one_ne_zero (congrArg SymplecticHeisenbergLie.centerCoord hπ0)
  have hex_v : ∃ v₁ v₂ : T,
      ⁅v₁, v₂⁆ = u₃ ∧ ⁅v₁, u₃⁆ ∈ center K T ∧ ⁅v₂, u₃⁆ ∈ center K T ∧ ⁅v₁, u₃⁆ ≠ 0 := by
    by_cases h1 : ⁅u₁, u₃⁆ = 0
    · have h2 : ⁅u₂, u₃⁆ ≠ 0 := fun h2 ↦ hnot_both ⟨h1, h2⟩
      refine ⟨u₂, -u₁, ?_, hu₂₃_Z, ?_, h2⟩
      · rw [lie_neg, ← lie_skew u₂ u₁, neg_neg]
      · rw [neg_lie, h1, neg_zero]; exact zero_mem _
    · exact ⟨u₁, u₂, rfl, hu₁₃_Z, hu₂₃_Z, h1⟩
  obtain ⟨v₁, v₂, hv12, hv13Z, hv23Z, hv13_ne⟩ := hex_v
  obtain ⟨α, hα⟩ := eq_smul_of_finrank_one hk₁1 hv13Z hv13_ne hv23Z
  let x₁ : T := v₁
  let x₂ : T := v₂ - α • v₁
  let x₃ : T := u₃
  let x₄ : T := ⁅v₁, u₃⁆
  have hx12 : ⁅x₁, x₂⁆ = x₃ := by simp [x₁, x₂, x₃, hv12]
  have hx13 : ⁅x₁, x₃⁆ = x₄ := rfl
  have hx23 : ⁅x₂, x₃⁆ = 0 := by
    change ⁅v₂ - α • v₁, u₃⁆ = 0
    rw [sub_lie, smul_lie, hα, sub_self]
  let Φ := mkL43Hom x₁ x₂ x₃ x₄ hx12 hx13 hx23 hv13Z
  have hΦ_eZ : Φ ⟨0, 0, 0, 1⟩ = x₄ := by
    change (0 : K) • x₁ + (0 : K) • x₂ + (0 : K) • x₃ + (1 : K) • x₄ = x₄
    simp
  have hZ_L43 : ∀ u ∈ center K (L43 K), ∃ c : K, u = c • (⟨0, 0, 0, 1⟩ : L43 K) := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := (L43.mem_center_iff K u).mp hu
    exact ⟨u.x4, by ext <;> simp [h1, h2, h3]⟩
  exact ⟨(lieEquivOfCentralGenerator Φ ⟨0, 0, 0, 1⟩ hZ_L43
    (hΦ_eZ.symm ▸ hv13_ne) ((L43.finrank_eq K).trans hfrT.symm)).symm⟩

/-- **Theorem 2.6** (`\label{th2}`, `main.tex`, lines 331--338): every `n`-dimensional nilpotent
Lie algebra `L` over any field `K` satisfying `schurDeficiency K L = 1` has `4 ≤ n` and is
isomorphic to `L43 K × AbelianLieAlg K (n - 4)`. -/
theorem thm_2_6 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] {n : ℕ}
    (hn : Module.finrank K L = n) (ht : schurDeficiency K L = 1) :
    4 ≤ n ∧ Nonempty (L ≃ₗ⁅K⁆ L43 K × AbelianLieAlg K (n - 4)) := by
  obtain ⟨T, k, hStem, hnilT, hfr, ⟨eL⟩, htT, -⟩ := lemma_2_2 hn
  have htT1 : schurDeficiency K T = 1 := htT.symm.trans ht
  obtain ⟨eT⟩ := @isStem_equiv_l43_of_schurDeficiency_eq_one K T _ _ _ _ hnilT hStem htT1
  have hfrT : Module.finrank K T = 4 := eT.toLinearEquiv.finrank_eq.trans (L43.finrank_eq K)
  have hn4 : 4 ≤ n := by omega
  have hk_eq : k = n - 4 := by omega
  subst hk_eq
  exact ⟨hn4, ⟨eL.trans (prodCongrLeftLieEquiv eT)⟩⟩

private noncomputable def mkL55Hom {K T : Type*} [Field K] [LieRing T] [LieAlgebra K T]
    (x₁ x₂ x₃ x₄ x₅ : T) (h12 : ⁅x₁, x₂⁆ = x₃) (h13 : ⁅x₁, x₃⁆ = x₅)
    (h14 : ⁅x₁, x₄⁆ = 0) (h23 : ⁅x₂, x₃⁆ = 0) (h24 : ⁅x₂, x₄⁆ = x₅)
    (h34 : ⁅x₃, x₄⁆ = 0) (hz : x₅ ∈ center K T) :
    L55 K →ₗ⁅K⁆ T where
  toFun u := u.x1 • x₁ + u.x2 • x₂ + u.x3 • x₃ + u.x4 • x₄ + u.x5 • x₅
  map_add' a b := by
    simp only [L55.add_x1, L55.add_x2, L55.add_x3, L55.add_x4, L55.add_x5, add_smul]
    abel
  map_smul' r a := by
    simp only [L55.smul_x1, L55.smul_x2, L55.smul_x3, L55.smul_x4, L55.smul_x5, RingHom.id_apply,
      smul_add, mul_smul]
  map_lie' {a b} := by
    have h21 : ⁅x₂, x₁⁆ = -x₃ := by rw [← lie_skew, h12]
    have h31 : ⁅x₃, x₁⁆ = -x₅ := by rw [← lie_skew, h13]
    have h41 : ⁅x₄, x₁⁆ = 0 := by rw [← lie_skew, h14, neg_zero]
    have h32 : ⁅x₃, x₂⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
    have h42 : ⁅x₄, x₂⁆ = -x₅ := by rw [← lie_skew, h24]
    have h43 : ⁅x₄, x₃⁆ = 0 := by rw [← lie_skew, h34, neg_zero]
    have hz1 : ⁅x₁, x₅⁆ = 0 := hz x₁
    have hz2 : ⁅x₂, x₅⁆ = 0 := hz x₂
    have hz3 : ⁅x₃, x₅⁆ = 0 := hz x₃
    have hz4 : ⁅x₄, x₅⁆ = 0 := hz x₄
    have h1z : ⁅x₅, x₁⁆ = 0 := by rw [← lie_skew, hz1, neg_zero]
    have h2z : ⁅x₅, x₂⁆ = 0 := by rw [← lie_skew, hz2, neg_zero]
    have h3z : ⁅x₅, x₃⁆ = 0 := by rw [← lie_skew, hz3, neg_zero]
    have h4z : ⁅x₅, x₄⁆ = 0 := by rw [← lie_skew, hz4, neg_zero]
    simp only [L55.lie_x1, L55.lie_x2, L55.lie_x3, L55.lie_x4, L55.lie_x5, zero_smul, zero_add,
      add_zero, add_lie, lie_add, smul_lie, lie_smul, lie_self,
      h12, h21, h13, h31, h14, h41, h23, h32, h24, h42, h34, h43,
      hz1, hz2, hz3, hz4, h1z, h2z, h3z, h4z,
      smul_add, smul_neg, smul_zero, ← mul_smul, add_smul, sub_smul]
    rw [mul_comm b.x2 a.x1, mul_comm b.x3 a.x1, mul_comm b.x4 a.x2]
    abel

private noncomputable def mkL56Hom {K T : Type*} [Field K] [LieRing T] [LieAlgebra K T]
    (x₁ x₂ x₃ x₄ x₅ : T) (h12 : ⁅x₁, x₂⁆ = x₃) (h13 : ⁅x₁, x₃⁆ = x₄)
    (h14 : ⁅x₁, x₄⁆ = x₅) (h23 : ⁅x₂, x₃⁆ = x₅) (h24 : ⁅x₂, x₄⁆ = 0)
    (h34 : ⁅x₃, x₄⁆ = 0) (hz : x₅ ∈ center K T) :
    L56 K →ₗ⁅K⁆ T where
  toFun u := u.x1 • x₁ + u.x2 • x₂ + u.x3 • x₃ + u.x4 • x₄ + u.x5 • x₅
  map_add' a b := by
    simp only [L56.add_x1, L56.add_x2, L56.add_x3, L56.add_x4, L56.add_x5, add_smul]
    abel
  map_smul' r a := by
    simp only [L56.smul_x1, L56.smul_x2, L56.smul_x3, L56.smul_x4, L56.smul_x5, RingHom.id_apply,
      smul_add, mul_smul]
  map_lie' {a b} := by
    have h21 : ⁅x₂, x₁⁆ = -x₃ := by rw [← lie_skew, h12]
    have h31 : ⁅x₃, x₁⁆ = -x₄ := by rw [← lie_skew, h13]
    have h41 : ⁅x₄, x₁⁆ = -x₅ := by rw [← lie_skew, h14]
    have h32 : ⁅x₃, x₂⁆ = -x₅ := by rw [← lie_skew, h23]
    have h42 : ⁅x₄, x₂⁆ = 0 := by rw [← lie_skew, h24, neg_zero]
    have h43 : ⁅x₄, x₃⁆ = 0 := by rw [← lie_skew, h34, neg_zero]
    have hz1 : ⁅x₁, x₅⁆ = 0 := hz x₁
    have hz2 : ⁅x₂, x₅⁆ = 0 := hz x₂
    have hz3 : ⁅x₃, x₅⁆ = 0 := hz x₃
    have hz4 : ⁅x₄, x₅⁆ = 0 := hz x₄
    have h1z : ⁅x₅, x₁⁆ = 0 := by rw [← lie_skew, hz1, neg_zero]
    have h2z : ⁅x₅, x₂⁆ = 0 := by rw [← lie_skew, hz2, neg_zero]
    have h3z : ⁅x₅, x₃⁆ = 0 := by rw [← lie_skew, hz3, neg_zero]
    have h4z : ⁅x₅, x₄⁆ = 0 := by rw [← lie_skew, hz4, neg_zero]
    simp only [L56.lie_x1, L56.lie_x2, L56.lie_x3, L56.lie_x4, L56.lie_x5, zero_smul, zero_add,
      add_zero, add_lie, lie_add, smul_lie, lie_smul, lie_self,
      h12, h21, h13, h31, h14, h41, h23, h32, h24, h42, h34, h43,
      hz1, hz2, hz3, hz4, h1z, h2z, h3z, h4z,
      smul_add, smul_neg, smul_zero, ← mul_smul, add_smul, sub_smul]
    rw [mul_comm b.x2 a.x1, mul_comm b.x3 a.x1, mul_comm b.x3 a.x2, mul_comm b.x4 a.x1]
    abel

private noncomputable def mkL57Hom {K T : Type*} [Field K] [LieRing T] [LieAlgebra K T]
    (x₁ x₂ x₃ x₄ x₅ : T) (h12 : ⁅x₁, x₂⁆ = x₃) (h13 : ⁅x₁, x₃⁆ = x₄)
    (h14 : ⁅x₁, x₄⁆ = x₅) (h23 : ⁅x₂, x₃⁆ = 0) (h24 : ⁅x₂, x₄⁆ = 0)
    (h34 : ⁅x₃, x₄⁆ = 0) (hz : x₅ ∈ center K T) :
    L57 K →ₗ⁅K⁆ T where
  toFun u := u.x1 • x₁ + u.x2 • x₂ + u.x3 • x₃ + u.x4 • x₄ + u.x5 • x₅
  map_add' a b := by
    simp only [L57.add_x1, L57.add_x2, L57.add_x3, L57.add_x4, L57.add_x5, add_smul]
    abel
  map_smul' r a := by
    simp only [L57.smul_x1, L57.smul_x2, L57.smul_x3, L57.smul_x4, L57.smul_x5, RingHom.id_apply,
      smul_add, mul_smul]
  map_lie' {a b} := by
    have h21 : ⁅x₂, x₁⁆ = -x₃ := by rw [← lie_skew, h12]
    have h31 : ⁅x₃, x₁⁆ = -x₄ := by rw [← lie_skew, h13]
    have h41 : ⁅x₄, x₁⁆ = -x₅ := by rw [← lie_skew, h14]
    have h32 : ⁅x₃, x₂⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
    have h42 : ⁅x₄, x₂⁆ = 0 := by rw [← lie_skew, h24, neg_zero]
    have h43 : ⁅x₄, x₃⁆ = 0 := by rw [← lie_skew, h34, neg_zero]
    have hz1 : ⁅x₁, x₅⁆ = 0 := hz x₁
    have hz2 : ⁅x₂, x₅⁆ = 0 := hz x₂
    have hz3 : ⁅x₃, x₅⁆ = 0 := hz x₃
    have hz4 : ⁅x₄, x₅⁆ = 0 := hz x₄
    have h1z : ⁅x₅, x₁⁆ = 0 := by rw [← lie_skew, hz1, neg_zero]
    have h2z : ⁅x₅, x₂⁆ = 0 := by rw [← lie_skew, hz2, neg_zero]
    have h3z : ⁅x₅, x₃⁆ = 0 := by rw [← lie_skew, hz3, neg_zero]
    have h4z : ⁅x₅, x₄⁆ = 0 := by rw [← lie_skew, hz4, neg_zero]
    simp only [L57.lie_x1, L57.lie_x2, L57.lie_x3, L57.lie_x4, L57.lie_x5, zero_smul, zero_add,
      add_zero, add_lie, lie_add, smul_lie, lie_smul, lie_self,
      h12, h21, h13, h31, h14, h41, h23, h32, h24, h42, h34, h43,
      hz1, hz2, hz3, hz4, h1z, h2z, h3z, h4z,
      smul_add, smul_neg, smul_zero, ← mul_smul, sub_smul]
    rw [mul_comm b.x2 a.x1, mul_comm b.x3 a.x1, mul_comm b.x4 a.x1]
    abel

private theorem isStem_case_l55 {K T : Type*} [Field K]
    [LieRing T] [LieAlgebra K T] [FiniteDimensional K T] [LieRing.IsNilpotent T] [IsStem K T]
    (hd : minGen K (T ⧸ center K T) = 3)
    (hm : Module.finrank K (derivedSeries K T 1) = 2)
    (hk₁ : Module.finrank K (center K T) = 1) :
    Nonempty (T ≃ₗ⁅K⁆ L55 K) := by
  have hinf_eq : derivedSeries K T 1 ⊓ center K T = center K T :=
    inf_eq_right.mpr IsStem.center_le_derived
  have hfrQ : Module.finrank K (T ⧸ center K T) = 4 := by
    have h := finrank_quotient_center_add_inf_eq (K := K) (L := T)
    rw [hinf_eq, hd, hm, hk₁] at h
    omega
  have hfrT : Module.finrank K T = 5 := by
    have hrn := Submodule.finrank_quotient_add_finrank (center K T).toSubmodule
    have hq : Module.finrank K (T ⧸ (center K T).toSubmodule) =
        Module.finrank K (T ⧸ center K T) := rfl
    have hz : Module.finrank K ↥(center K T).toSubmodule = Module.finrank K (center K T) := rfl
    omega
  have hfrQ_D : Module.finrank K (derivedSeries K (T ⧸ center K T) 1) = 1 := by
    have hrn := finrank_derived_quotient_center_add_inf (K := K) (L := T)
    rw [hinf_eq, hm, hk₁] at hrn
    omega
  have hnilQ : LieRing.IsNilpotent (T ⧸ center K T) :=
    (center K T).surjective_mkQ.lieAlgebra_isNilpotent
  obtain ⟨m', hm'1, hm'2, ⟨eQ⟩⟩ :=
    @lemma_1_1 K (T ⧸ center K T) _ _ _ _ hnilQ 4 hfrQ hfrQ_D
  have hm'_eq : m' = 1 := by omega
  subst hm'_eq
  let π : T →ₗ⁅K⁆ HeisenbergLieAlg K 1 × AbelianLieAlg K 1 :=
    eQ.toLieHom.comp (center K T).mkQ
  have hsurj_π : Function.Surjective π := eQ.surjective.comp (center K T).surjective_mkQ
  have hker_π : ∀ x : T, π x = 0 ↔ x ∈ center K T := by
    intro x
    change eQ ((center K T).mkQ x) = 0 ↔ x ∈ center K T
    rw [← map_zero eQ, EquivLike.apply_eq_iff_eq, mkQ_eq_zero_iff_mem_cls]
  obtain ⟨u₁, hu₁⟩ := hsurj_π (⟨![1, 0], 0⟩, 0)
  obtain ⟨u₂, hu₂⟩ := hsurj_π (⟨![0, 1], 0⟩, 0)
  obtain ⟨u₄, hu₄⟩ := hsurj_π (0, ⟨![1]⟩)
  let u₃ : T := ⁅u₁, u₂⁆
  have hπ_u₃ : π u₃ = (⟨![0, 0], 1⟩, 0) := by
    rw [π.map_lie, hu₁, hu₂]
    ext i
    · fin_cases i <;> rfl
    · simp [SymplecticHeisenbergLie.sympForm_def]
    · fin_cases i; rfl
  have hspan_mod_Z : ∀ w : T,
      w - (π w).1.vec 0 • u₁ - (π w).1.vec 1 • u₂ - (π w).1.centerCoord • u₃ -
        (π w).2.val 0 • u₄ ∈ center K T := by
    intro w
    rw [← hker_π]
    simp only [map_sub, map_smul, hu₁, hu₂, hπ_u₃, hu₄]
    ext i
    · fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
    · simp
    · fin_cases i; simp
  have hbr_Z : ∀ a b : T, ⁅π a, π b⁆ = 0 → ⁅a, b⁆ ∈ center K T := by
    intro a b h0
    rw [← hker_π, π.map_lie, h0]
  have hu₁₃_Z : ⁅u₁, u₃⁆ ∈ center K T := by
    refine hbr_Z u₁ u₃ ?_; rw [hu₁, hπ_u₃]; ext i
    · fin_cases i <;> rfl
    · simp [SymplecticHeisenbergLie.sympForm_def]
    · fin_cases i; rfl
  have hu₂₃_Z : ⁅u₂, u₃⁆ ∈ center K T := by
    refine hbr_Z u₂ u₃ ?_; rw [hu₂, hπ_u₃]; ext i
    · fin_cases i <;> rfl
    · simp [SymplecticHeisenbergLie.sympForm_def]
    · fin_cases i; rfl
  have hu₁₄_Z : ⁅u₁, u₄⁆ ∈ center K T := by
    refine hbr_Z u₁ u₄ ?_; rw [hu₁, hu₄]; ext i
    · fin_cases i <;> rfl
    · simp
    · fin_cases i; rfl
  have hu₂₄_Z : ⁅u₂, u₄⁆ ∈ center K T := by
    refine hbr_Z u₂ u₄ ?_; rw [hu₂, hu₄]; ext i
    · fin_cases i <;> rfl
    · simp
    · fin_cases i; rfl
  have hu₃₄_zero : ⁅u₃, u₄⁆ = 0 := by
    have hjac := leibniz_lie u₁ u₂ u₄
    have h1 : ⁅u₁, ⁅u₂, u₄⁆⁆ = 0 := hu₂₄_Z u₁
    have h2 : ⁅u₂, ⁅u₁, u₄⁆⁆ = 0 := hu₁₄_Z u₂
    rw [h1, h2, add_zero] at hjac
    exact hjac.symm
  have hnot_both : ¬ (⁅u₁, u₃⁆ = 0 ∧ ⁅u₂, u₃⁆ = 0) := by
    rintro ⟨h10, h20⟩
    have hu₃Z : u₃ ∈ center K T := by
      intro w
      let z := w - (π w).1.vec 0 • u₁ - (π w).1.vec 1 • u₂ - (π w).1.centerCoord • u₃ -
        (π w).2.val 0 • u₄
      have hz : z ∈ center K T := hspan_mod_Z w
      have hw_eq : w = (π w).1.vec 0 • u₁ + (π w).1.vec 1 • u₂ +
          (π w).1.centerCoord • u₃ + (π w).2.val 0 • u₄ + z := by dsimp [z]; abel
      have h43 : ⁅u₄, u₃⁆ = 0 := by rw [← lie_skew, hu₃₄_zero, neg_zero]
      rw [hw_eq, add_lie, add_lie, add_lie, add_lie, smul_lie, smul_lie, smul_lie, smul_lie,
        h10, h20, lie_self, h43, ← lie_skew z u₃, hz u₃]
      simp
    have hπ0 : π u₃ = 0 := (hker_π u₃).mpr hu₃Z
    rw [hπ_u₃] at hπ0
    exact one_ne_zero (congrArg (fun p ↦ p.1.centerCoord) hπ0)
  have hex_v : ∃ v₁ v₂ : T,
      ⁅v₁, v₂⁆ = u₃ ∧ ⁅v₁, u₃⁆ ∈ center K T ∧ ⁅v₂, u₃⁆ ∈ center K T ∧
        ⁅v₁, u₄⁆ ∈ center K T ∧ ⁅v₂, u₄⁆ ∈ center K T ∧ ⁅v₁, u₃⁆ ≠ 0 ∧
        (∀ w : T, ∃ c₁ c₂ c₃ c₄ : K,
          w - (c₁ • v₁ + c₂ • v₂ + c₃ • u₃ + c₄ • u₄) ∈ center K T) := by
    by_cases h1 : ⁅u₁, u₃⁆ = 0
    · have h2 : ⁅u₂, u₃⁆ ≠ 0 := fun h2 ↦ hnot_both ⟨h1, h2⟩
      refine ⟨u₂, -u₁, ?_, hu₂₃_Z, ?_, hu₂₄_Z, ?_, h2, fun w ↦ ?_⟩
      · rw [lie_neg, ← lie_skew u₂ u₁, neg_neg]
      · rw [neg_lie, h1, neg_zero]; exact zero_mem _
      · rw [neg_lie]; exact neg_mem hu₁₄_Z
      · refine ⟨(π w).1.vec 1, -(π w).1.vec 0, (π w).1.centerCoord, (π w).2.val 0, ?_⟩
        have heq : w - ((π w).1.vec 1 • u₂ + -(π w).1.vec 0 • -u₁ +
            (π w).1.centerCoord • u₃ + (π w).2.val 0 • u₄) =
            w - (π w).1.vec 0 • u₁ - (π w).1.vec 1 • u₂ - (π w).1.centerCoord • u₃ -
              (π w).2.val 0 • u₄ := by
          simp only [neg_smul, smul_neg, neg_neg]; abel
        rw [heq]; exact hspan_mod_Z w
    · refine ⟨u₁, u₂, rfl, hu₁₃_Z, hu₂₃_Z, hu₁₄_Z, hu₂₄_Z, h1, fun w ↦ ?_⟩
      refine ⟨(π w).1.vec 0, (π w).1.vec 1, (π w).1.centerCoord, (π w).2.val 0, ?_⟩
      have heq : w - ((π w).1.vec 0 • u₁ + (π w).1.vec 1 • u₂ +
          (π w).1.centerCoord • u₃ + (π w).2.val 0 • u₄) =
          w - (π w).1.vec 0 • u₁ - (π w).1.vec 1 • u₂ - (π w).1.centerCoord • u₃ -
            (π w).2.val 0 • u₄ := by abel
      rw [heq]; exact hspan_mod_Z w
  obtain ⟨v₁, v₂, hv12, hv13Z, hv23Z, hv14Z, hv24Z, hv13_ne, hspan_v⟩ := hex_v
  let z₀ : T := ⁅v₁, u₃⁆
  obtain ⟨α, hα⟩ := eq_smul_of_finrank_one hk₁ hv13Z hv13_ne hv23Z
  let x₁ : T := v₁
  let x₂ : T := v₂ - α • v₁
  let x₃ : T := u₃
  have hx12 : ⁅x₁, x₂⁆ = x₃ := by simp [x₁, x₂, x₃, hv12]
  have hx13 : ⁅x₁, x₃⁆ = z₀ := rfl
  have hx23 : ⁅x₂, x₃⁆ = 0 := by change ⁅v₂ - α • v₁, u₃⁆ = 0; rw [sub_lie, smul_lie, hα, sub_self]
  obtain ⟨β, hβ⟩ := eq_smul_of_finrank_one hk₁ hv13Z hv13_ne hv14Z
  let w₄ : T := u₄ - β • x₃
  have hx1_w4 : ⁅x₁, w₄⁆ = 0 := by
    change ⁅v₁, u₄ - β • u₃⁆ = 0
    rw [lie_sub, lie_smul, hβ]; exact sub_self _
  have hx3_w4 : ⁅x₃, w₄⁆ = 0 := by
    change ⁅u₃, u₄ - β • u₃⁆ = 0
    rw [lie_sub, lie_smul, hu₃₄_zero, lie_self, smul_zero, sub_zero]
  have hx2_w4_Z : ⁅x₂, w₄⁆ ∈ center K T := by
    change ⁅x₂, u₄ - β • x₃⁆ ∈ center K T
    rw [lie_sub, lie_smul, hx23, smul_zero, sub_zero]
    change ⁅v₂ - α • v₁, u₄⁆ ∈ center K T
    rw [sub_lie, smul_lie]
    exact sub_mem hv24Z (Submodule.smul_mem _ _ hv14Z)
  obtain ⟨γ, hγ⟩ := eq_smul_of_finrank_one hk₁ hv13Z hv13_ne hx2_w4_Z
  have hγ_ne : γ ≠ 0 := by
    intro hγ0
    have hx2_w4_0 : ⁅x₂, w₄⁆ = 0 := by rw [hγ, hγ0, zero_smul]
    have hw4_Z : w₄ ∈ center K T := by
      intro w
      obtain ⟨c₁, c₂, c₃, c₄, hzw⟩ := hspan_v w
      let z := w - (c₁ • v₁ + c₂ • v₂ + c₃ • u₃ + c₄ • u₄)
      have hw_eq : w = (c₁ + c₂ * α) • x₁ + c₂ • x₂ + (c₃ + c₄ * β) • x₃ + c₄ • w₄ + z := by
        dsimp [z, x₁, x₂, x₃, w₄]
        simp only [add_smul, smul_sub, mul_smul]
        abel
      rw [hw_eq, add_lie, add_lie, add_lie, add_lie, smul_lie, smul_lie, smul_lie, smul_lie,
        hx1_w4, hx2_w4_0, hx3_w4, lie_self, ← lie_skew z w₄, hzw w₄]
      simp
    have hπ_w4 : π w₄ = 0 := (hker_π w₄).mpr hw4_Z
    have hcoord : (π w₄).2.val 0 = 1 := by
      change (π (u₄ - β • u₃)).2.val 0 = 1
      rw [map_sub, map_smul, hu₄, hπ_u₃]
      simp
    rw [hπ_w4] at hcoord
    exact zero_ne_one hcoord
  let x₄ : T := γ⁻¹ • w₄
  have hx14 : ⁅x₁, x₄⁆ = 0 := by rw [lie_smul, hx1_w4, smul_zero]
  have hx24 : ⁅x₂, x₄⁆ = z₀ := by
    change ⁅x₂, γ⁻¹ • w₄⁆ = z₀
    rw [lie_smul, hγ, ← mul_smul, inv_mul_cancel₀ hγ_ne, one_smul]
  have hx34 : ⁅x₃, x₄⁆ = 0 := by rw [lie_smul, hx3_w4, smul_zero]
  let Φ := mkL55Hom x₁ x₂ x₃ x₄ z₀ hx12 hx13 hx14 hx23 hx24 hx34 hv13Z
  have hΦ_eZ : Φ ⟨0, 0, 0, 0, 1⟩ = z₀ := by
    change (0 : K) • x₁ + (0 : K) • x₂ + (0 : K) • x₃ + (0 : K) • x₄ + (1 : K) • z₀ = z₀
    simp
  have hZ_L55 : ∀ u ∈ center K (L55 K), ∃ c : K, u = c • (⟨0, 0, 0, 0, 1⟩ : L55 K) := by
    intro u hu
    obtain ⟨h1, h2, h3, h4⟩ := (L55.mem_center_iff K u).mp hu
    exact ⟨u.x5, by ext <;> simp [h1, h2, h3, h4]⟩
  exact ⟨(lieEquivOfCentralGenerator Φ ⟨0, 0, 0, 0, 1⟩ hZ_L55
    (hΦ_eZ.symm ▸ hv13_ne) ((L55.finrank_eq K).trans hfrT.symm)).symm⟩

private theorem isStem_case_l56_or_l57 {K T : Type*} [Field K]
    [LieRing T] [LieAlgebra K T] [FiniteDimensional K T] [LieRing.IsNilpotent T] [IsStem K T]
    (hd : minGen K (T ⧸ center K T) = 2)
    (hm : Module.finrank K (derivedSeries K T 1) = 3)
    (hk₁ : Module.finrank K (center K T) = 1) :
    Nonempty (T ≃ₗ⁅K⁆ L56 K) ∨ Nonempty (T ≃ₗ⁅K⁆ L57 K) := by
  have hinf_eq : derivedSeries K T 1 ⊓ center K T = center K T :=
    inf_eq_right.mpr IsStem.center_le_derived
  have hfrQ : Module.finrank K (T ⧸ center K T) = 4 := by
    have h := finrank_quotient_center_add_inf_eq (K := K) (L := T)
    rw [hinf_eq, hd, hm, hk₁] at h
    omega
  have hfrT : Module.finrank K T = 5 := by
    have hrn := Submodule.finrank_quotient_add_finrank (center K T).toSubmodule
    have hq : Module.finrank K (T ⧸ (center K T).toSubmodule) =
        Module.finrank K (T ⧸ center K T) := rfl
    have hz : Module.finrank K ↥(center K T).toSubmodule = Module.finrank K (center K T) := rfl
    omega
  have hfrQ_D : Module.finrank K (derivedSeries K (T ⧸ center K T) 1) = 2 := by
    have hrn := finrank_derived_quotient_center_add_inf (K := K) (L := T)
    rw [hinf_eq, hm, hk₁] at hrn
    omega
  set Q := T ⧸ center K T
  have hfrQ' : Module.finrank K Q = 4 := hfrQ
  have hfrQ_D' : Module.finrank K (derivedSeries K Q 1) = 2 := hfrQ_D
  have hnilQ : LieRing.IsNilpotent Q := (center K T).surjective_mkQ.lieAlgebra_isNilpotent
  have hnotAbQ : ¬ IsLieAbelian Q := by
    intro hAbQ
    have hbot : (derivedSeries K Q 1).toSubmodule = ⊥ := by
      have hd0 : derivedSeries K Q 1 = ⊥ := by
        rw [derivedSeries_one_eq_lcs_one_cls]
        exact (LieModule.trivial_iff_lower_central_eq_bot K Q Q).mp hAbQ
      rw [hd0]; rfl
    have h0 : Module.finrank K ↥(derivedSeries K Q 1).toSubmodule = 0 :=
      Submodule.finrank_eq_zero.mpr hbot
    have h0' : Module.finrank K (derivedSeries K Q 1) = 0 := h0
    omega
  have hfrZQ_le : Module.finrank K (center K Q) ≤ 1 := by
    by_contra hgt
    have hrn := Submodule.finrank_quotient_add_finrank (center K Q).toSubmodule
    have hq : Module.finrank K (Q ⧸ (center K Q).toSubmodule) =
        Module.finrank K (Q ⧸ center K Q) := rfl
    have hz : Module.finrank K ↥(center K Q).toSubmodule = Module.finrank K (center K Q) := rfl
    have hq_le : Module.finrank K (Q ⧸ center K Q) ≤ 2 := by omega
    have hm_bound := two_mul_finrank_derived_le_finrank_quotient_center (K := K) (L := Q)
    have hprod_le : Module.finrank K (Q ⧸ center K Q) *
        (Module.finrank K (Q ⧸ center K Q) - 1) ≤ 2 := by
      interval_cases Module.finrank K (Q ⧸ center K Q) <;> simp
    omega
  have hk₁Q_ge : 1 ≤ Module.finrank K ↥(derivedSeries K Q 1 ⊓ center K Q) :=
    @one_le_finrank_derived_inf_center_of_not_isLieAbelian K Q _ _ _ _ hnilQ hnotAbQ
  have hinf_le_Z : (derivedSeries K Q 1 ⊓ center K Q).toSubmodule ≤ (center K Q).toSubmodule :=
    inf_le_right
  have hk₁Q_le : Module.finrank K ↥(derivedSeries K Q 1 ⊓ center K Q) ≤
      Module.finrank K (center K Q) := Submodule.finrank_mono hinf_le_Z
  have hk₁Q_eq : Module.finrank K ↥(derivedSeries K Q 1 ⊓ center K Q) = 1 := by omega
  have hfrZQ_eq : Module.finrank K (center K Q) = 1 := by omega
  have hfrQQ : Module.finrank K (Q ⧸ center K Q) = 3 := by
    have hrn := Submodule.finrank_quotient_add_finrank (center K Q).toSubmodule
    have hq : Module.finrank K (Q ⧸ (center K Q).toSubmodule) =
        Module.finrank K (Q ⧸ center K Q) := rfl
    have hz : Module.finrank K ↥(center K Q).toSubmodule = Module.finrank K (center K Q) := rfl
    omega
  have hdQ : minGen K (Q ⧸ center K Q) = 2 := by
    have h := @finrank_quotient_center_add_inf_eq K Q _ _ _ _ hnilQ
    omega
  have htQ : schurDeficiency K Q = 1 := by
    rw [schurDeficiency_def, hdQ, hfrQ_D', hfrQQ]
  obtain ⟨-, ⟨eQ₀⟩⟩ := @thm_2_6 K Q _ _ _ _ hnilQ 4 hfrQ' htQ
  let sndDrop : (L43 K × AbelianLieAlg K (4 - 4)) ≃ₗ⁅K⁆ L43 K :=
    { toFun := fun p ↦ p.1
      invFun := fun v ↦ (v, 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl
      left_inv := fun ⟨v, a⟩ ↦ Prod.ext rfl (AbelianLie.ext (funext fun i ↦ Fin.elim0 i))
      right_inv := fun _ ↦ rfl }
  let π : T →ₗ⁅K⁆ L43 K := (eQ₀.trans sndDrop).toLieHom.comp (center K T).mkQ
  have hsurj_π : Function.Surjective π :=
    (eQ₀.trans sndDrop).surjective.comp (center K T).surjective_mkQ
  have hker_π : ∀ x : T, π x = 0 ↔ x ∈ center K T := by
    intro x
    change (eQ₀.trans sndDrop) ((center K T).mkQ x) = 0 ↔ x ∈ center K T
    rw [← map_zero (eQ₀.trans sndDrop), EquivLike.apply_eq_iff_eq, mkQ_eq_zero_iff_mem_cls]
  obtain ⟨u₁, hu₁⟩ := hsurj_π ⟨1, 0, 0, 0⟩
  obtain ⟨u₂, hu₂⟩ := hsurj_π ⟨0, 1, 0, 0⟩
  let u₃ : T := ⁅u₁, u₂⁆
  let u₄ : T := ⁅u₁, u₃⁆
  have hπ_u₃ : π u₃ = ⟨0, 0, 1, 0⟩ := by rw [π.map_lie, hu₁, hu₂]; ext <;> simp
  have hπ_u₄ : π u₄ = ⟨0, 0, 0, 1⟩ := by rw [π.map_lie, hu₁, hπ_u₃]; ext <;> simp
  have hspan_mod_Z : ∀ w : T,
      w - (π w).x1 • u₁ - (π w).x2 • u₂ - (π w).x3 • u₃ - (π w).x4 • u₄ ∈ center K T := by
    intro w
    rw [← hker_π]
    simp only [map_sub, map_smul, hu₁, hu₂, hπ_u₃, hπ_u₄]
    ext <;> simp
  have hu₂₃_Z : ⁅u₂, u₃⁆ ∈ center K T := by
    rw [← hker_π, π.map_lie, hu₂, hπ_u₃]; ext <;> simp
  have hu₁₄_Z : ⁅u₁, u₄⁆ ∈ center K T := by
    rw [← hker_π, π.map_lie, hu₁, hπ_u₄]; ext <;> simp
  have hu₂₄_zero : ⁅u₂, u₄⁆ = 0 := by
    have hjac := leibniz_lie u₁ u₂ u₃
    have h1 : ⁅u₁, ⁅u₂, u₃⁆⁆ = 0 := hu₂₃_Z u₁
    have h2 : ⁅⁅u₁, u₂⁆, u₃⁆ = 0 := lie_self u₃
    rw [h1, h2, zero_add] at hjac
    exact hjac.symm
  have hu₃₄_zero : ⁅u₃, u₄⁆ = 0 := by
    have hjac := leibniz_lie u₁ u₂ u₄
    rw [hu₂₄_zero, lie_zero, hu₁₄_Z u₂, add_zero] at hjac
    exact hjac.symm
  let z₀ : T := ⁅u₁, u₄⁆
  have hz₀_ne : z₀ ≠ 0 := by
    intro hz0
    change ⁅u₁, u₄⁆ = 0 at hz0
    have hu₄_Z : u₄ ∈ center K T := by
      intro w
      let z := w - (π w).x1 • u₁ - (π w).x2 • u₂ - (π w).x3 • u₃ - (π w).x4 • u₄
      have hz : z ∈ center K T := hspan_mod_Z w
      have hw_eq : w = (π w).x1 • u₁ + (π w).x2 • u₂ + (π w).x3 • u₃ + (π w).x4 • u₄ + z := by
        dsimp [z]; abel
      rw [hw_eq, add_lie, add_lie, add_lie, add_lie, smul_lie, smul_lie, smul_lie, smul_lie,
        hz0, hu₂₄_zero, hu₃₄_zero, lie_self, ← lie_skew z u₄, hz u₄]
      simp
    have hπ0 : π u₄ = 0 := (hker_π u₄).mpr hu₄_Z
    rw [hπ_u₄] at hπ0
    exact one_ne_zero (congrArg L43.x4 hπ0)
  obtain ⟨a, ha⟩ := eq_smul_of_finrank_one hk₁ hu₁₄_Z hz₀_ne hu₂₃_Z
  by_cases ha0 : a = 0
  · right
    have hu₂₃_0 : ⁅u₂, u₃⁆ = 0 := by rw [ha, ha0, zero_smul]
    let Φ := mkL57Hom u₁ u₂ u₃ u₄ z₀ rfl rfl rfl hu₂₃_0 hu₂₄_zero hu₃₄_zero hu₁₄_Z
    have hΦ_eZ : Φ ⟨0, 0, 0, 0, 1⟩ = z₀ := by
      change (0 : K) • u₁ + (0 : K) • u₂ + (0 : K) • u₃ + (0 : K) • u₄ + (1 : K) • z₀ = z₀
      simp
    have hZ_L57 : ∀ u ∈ center K (L57 K), ∃ c : K, u = c • (⟨0, 0, 0, 0, 1⟩ : L57 K) := by
      intro u hu
      obtain ⟨h1, h2, h3, h4⟩ := (L57.mem_center_iff K u).mp hu
      exact ⟨u.x5, by ext <;> simp [h1, h2, h3, h4]⟩
    exact ⟨(lieEquivOfCentralGenerator Φ ⟨0, 0, 0, 0, 1⟩ hZ_L57
      (hΦ_eZ.symm ▸ hz₀_ne) ((L57.finrank_eq K).trans hfrT.symm)).symm⟩
  · left
    let x₁ : T := u₁
    let x₂ : T := a⁻¹ • u₂
    let x₃ : T := a⁻¹ • u₃
    let x₄ : T := a⁻¹ • u₄
    let x₅ : T := a⁻¹ • z₀
    have hx12 : ⁅x₁, x₂⁆ = x₃ := by simp [x₁, x₂, x₃, u₃]
    have hx13 : ⁅x₁, x₃⁆ = x₄ := by simp [x₁, x₃, x₄, u₄]
    have hx14 : ⁅x₁, x₄⁆ = x₅ := by simp [x₁, x₄, x₅, z₀]
    have hx23 : ⁅x₂, x₃⁆ = x₅ := by
      change ⁅a⁻¹ • u₂, a⁻¹ • u₃⁆ = a⁻¹ • z₀
      rw [smul_lie, lie_smul, ha, ← mul_smul, ← mul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
    have hx24 : ⁅x₂, x₄⁆ = 0 := by simp [x₂, x₄, hu₂₄_zero]
    have hx34 : ⁅x₃, x₄⁆ = 0 := by simp [x₃, x₄, hu₃₄_zero]
    have hx5_Z : x₅ ∈ center K T := Submodule.smul_mem _ _ hu₁₄_Z
    have hx5_ne : x₅ ≠ 0 := smul_ne_zero (inv_ne_zero ha0) hz₀_ne
    let Φ := mkL56Hom x₁ x₂ x₃ x₄ x₅ hx12 hx13 hx14 hx23 hx24 hx34 hx5_Z
    have hΦ_eZ : Φ ⟨0, 0, 0, 0, 1⟩ = x₅ := by
      change (0 : K) • x₁ + (0 : K) • x₂ + (0 : K) • x₃ + (0 : K) • x₄ + (1 : K) • x₅ = x₅
      simp
    have hZ_L56 : ∀ u ∈ center K (L56 K), ∃ c : K, u = c • (⟨0, 0, 0, 0, 1⟩ : L56 K) := by
      intro u hu
      obtain ⟨h1, h2, h3, h4⟩ := (L56.mem_center_iff K u).mp hu
      exact ⟨u.x5, by ext <;> simp [h1, h2, h3, h4]⟩
    exact ⟨(lieEquivOfCentralGenerator Φ ⟨0, 0, 0, 0, 1⟩ hZ_L56
      (hΦ_eZ.symm ▸ hx5_ne) ((L56.finrank_eq K).trans hfrT.symm)).symm⟩

/-- Stem classification for `t(T) = 2`: every finite-dimensional stem nilpotent Lie algebra `T`
over any field `K` with `schurDeficiency K T = 2` is isomorphic to `L55 K`, `L56 K`, or `L57 K`. -/
theorem isStem_equiv_of_schurDeficiency_eq_two {K T : Type*} [Field K]
    [LieRing T] [LieAlgebra K T] [FiniteDimensional K T] [LieRing.IsNilpotent T] [IsStem K T]
    (ht : schurDeficiency K T = 2) :
    Nonempty (T ≃ₗ⁅K⁆ L55 K) ∨ Nonempty (T ≃ₗ⁅K⁆ L56 K) ∨ Nonempty (T ≃ₗ⁅K⁆ L57 K) := by
  have hnotAb : ¬ IsLieAbelian T := by
    intro hAb
    have h0 : schurDeficiency K T = 0 := @schurDeficiency_of_isLieAbelian K T _ _ _ hAb
    omega
  have hinf_eq : derivedSeries K T 1 ⊓ center K T = center K T :=
    inf_eq_right.mpr IsStem.center_le_derived
  set d := minGen K (T ⧸ center K T)
  set m := Module.finrank K (derivedSeries K T 1)
  set k₁ := Module.finrank K (center K T)
  have hd_ge : 2 ≤ d := two_le_minGen_quotient_center_of_not_isLieAbelian hnotAb
  have hk₁_ge : 1 ≤ k₁ := by
    have h1 := one_le_finrank_derived_inf_center_of_not_isLieAbelian (K := K) hnotAb
    rwa [hinf_eq] at h1
  have hm_le : m ≤ 3 := by
    by_contra hgt
    have := prop_2_7 (K := K) (L := T) (by omega)
    omega
  have hm_ge : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with hm0 | hm_one
    · have hbot : (derivedSeries K T 1).toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hm0
      have hd0 : derivedSeries K T 1 = ⊥ := LieSubmodule.toSubmodule_injective hbot
      rw [derivedSeries_one_eq_lcs_one_cls] at hd0
      have hAb : IsLieAbelian T := (LieModule.trivial_iff_lower_central_eq_bot K T T).mpr hd0
      exact hnotAb hAb
    · obtain ⟨m', hm', -, ⟨e⟩⟩ := lemma_1_1 rfl hm_one
      have h0 := (schurDeficiency_congr e).trans (schurDeficiency_heisenberg_prod_abelian K hm' _)
      omega
  have hform := schurDeficiency_eq_of_not_isLieAbelian (K := K) hnotAb
  rw [ht, hinf_eq] at hform
  change 2 = (d - 1) * (m - 1) + (k₁ - 1) at hform
  have hcases : (d = 2 ∧ m = 2 ∧ k₁ = 2) ∨ (d = 3 ∧ m = 2 ∧ k₁ = 1) ∨
      (d = 2 ∧ m = 3 ∧ k₁ = 1) := by
    interval_cases m
    · have hd_le : d ≤ 3 := by omega
      interval_cases d <;> omega
    · have hd_eq : d = 2 := by
        by_contra hne
        have hmul : 2 * 2 ≤ (d - 1) * 2 := Nat.mul_le_mul_right 2 (by omega)
        omega
      omega
  rcases hcases with ⟨hd2, hm2, hk2⟩ | ⟨hd3, hm2, hk1⟩ | ⟨hd2, hm3, hk1⟩
  · exfalso
    have hfrQ : Module.finrank K (T ⧸ center K T) = 2 := by
      have h := finrank_quotient_center_add_inf_eq (K := K) (L := T)
      rw [hinf_eq] at h
      omega
    have hm_bound := two_mul_finrank_derived_le_finrank_quotient_center (K := K) (L := T)
    rw [hfrQ] at hm_bound
    omega
  · left
    exact isStem_case_l55 hd3 hm2 hk1
  · right
    exact isStem_case_l56_or_l57 hd2 hm3 hk1

/-- **Theorem 2.8** (`\label{th3}`, `main.tex`, lines 387--399): every `n`-dimensional nilpotent
Lie algebra `L` over any field `K` satisfying `schurDeficiency K L = 2` has `5 ≤ n` and is
isomorphic to `L55 K × AbelianLieAlg K (n - 5)`, `L56 K × AbelianLieAlg K (n - 5)`, or
`L57 K × AbelianLieAlg K (n - 5)`. -/
theorem thm_2_8 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] {n : ℕ}
    (hn : Module.finrank K L = n) (ht : schurDeficiency K L = 2) :
    5 ≤ n ∧
      (Nonempty (L ≃ₗ⁅K⁆ L55 K × AbelianLieAlg K (n - 5)) ∨
       Nonempty (L ≃ₗ⁅K⁆ L56 K × AbelianLieAlg K (n - 5)) ∨
       Nonempty (L ≃ₗ⁅K⁆ L57 K × AbelianLieAlg K (n - 5))) := by
  obtain ⟨T, k, hStem, hnilT, hfr, ⟨eL⟩, htT, -⟩ := lemma_2_2 hn
  have htT2 : schurDeficiency K T = 2 := htT.symm.trans ht
  rcases @isStem_equiv_of_schurDeficiency_eq_two K T _ _ _ _ hnilT hStem htT2 with
    ⟨⟨eT⟩⟩ | ⟨⟨eT⟩⟩ | ⟨⟨eT⟩⟩
  · have hfrT : Module.finrank K T = 5 := eT.toLinearEquiv.finrank_eq.trans (L55.finrank_eq K)
    have hn5 : 5 ≤ n := by omega
    have hk_eq : k = n - 5 := by omega
    subst hk_eq
    exact ⟨hn5, Or.inl ⟨eL.trans (prodCongrLeftLieEquiv eT)⟩⟩
  · have hfrT : Module.finrank K T = 5 := eT.toLinearEquiv.finrank_eq.trans (L56.finrank_eq K)
    have hn5 : 5 ≤ n := by omega
    have hk_eq : k = n - 5 := by omega
    subst hk_eq
    exact ⟨hn5, Or.inr (Or.inl ⟨eL.trans (prodCongrLeftLieEquiv eT)⟩)⟩
  · have hfrT : Module.finrank K T = 5 := eT.toLinearEquiv.finrank_eq.trans (L57.finrank_eq K)
    have hn5 : 5 ≤ n := by omega
    have hk_eq : k = n - 5 := by omega
    subst hk_eq
    exact ⟨hn5, Or.inr (Or.inr ⟨eL.trans (prodCongrLeftLieEquiv eT)⟩)⟩

/-- **Main Theorem** (`main.tex`, lines 400--412): complete bidirectional characterization of all
`n`-dimensional nilpotent Lie algebras `L` over any field `K` with Schur converse deficiency
`schurDeficiency K L ∈ {0, 1, 2}`:
- **(i)** `schurDeficiency K L = 0` iff `L ≃ₗ⁅K⁆ AbelianLieAlg K n` or
  `L ≃ₗ⁅K⁆ HeisenbergLieAlg K m × AbelianLieAlg K (n - 2 * m - 1)` (`1 ≤ m`, `2 * m + 1 ≤ n`).
- **(ii)** `schurDeficiency K L = 1` iff `4 ≤ n` and `L ≃ₗ⁅K⁆ L43 K × AbelianLieAlg K (n - 4)`.
- **(iii)** `schurDeficiency K L = 2` iff `5 ≤ n` and `L` is isomorphic to
  `L55 K × AbelianLieAlg K (n - 5)`, `L56 K × AbelianLieAlg K (n - 5)`, or
  `L57 K × AbelianLieAlg K (n - 5)`. -/
theorem main_theorem {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L] {n : ℕ}
    (hn : Module.finrank K L = n) :
    (schurDeficiency K L = 0 ↔
      Nonempty (L ≃ₗ⁅K⁆ AbelianLieAlg K n) ∨
        ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 1 ≤ n ∧
          Nonempty (L ≃ₗ⁅K⁆ HeisenbergLieAlg K m × AbelianLieAlg K (n - 2 * m - 1))) ∧
    (schurDeficiency K L = 1 ↔
      4 ≤ n ∧ Nonempty (L ≃ₗ⁅K⁆ L43 K × AbelianLieAlg K (n - 4))) ∧
    (schurDeficiency K L = 2 ↔
      5 ≤ n ∧
        (Nonempty (L ≃ₗ⁅K⁆ L55 K × AbelianLieAlg K (n - 5)) ∨
         Nonempty (L ≃ₗ⁅K⁆ L56 K × AbelianLieAlg K (n - 5)) ∨
         Nonempty (L ≃ₗ⁅K⁆ L57 K × AbelianLieAlg K (n - 5)))) := by
  refine ⟨⟨thm_2_4 hn, ?_⟩, ⟨thm_2_6 hn, ?_⟩, ⟨thm_2_8 hn, ?_⟩⟩
  · rintro (⟨⟨e⟩⟩ | ⟨m, hm, -, ⟨e⟩⟩)
    · exact (schurDeficiency_congr e).trans (schurDeficiency_abelianLieAlg K n)
    · exact (schurDeficiency_congr e).trans (schurDeficiency_heisenberg_prod_abelian K hm _)
  · rintro ⟨-, ⟨e⟩⟩
    rw [schurDeficiency_congr e, schurDeficiency_prod_abelian, L43.schurDeficiency_eq_one]
  · rintro ⟨-, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩
    · rw [schurDeficiency_congr e, schurDeficiency_prod_abelian, L55.schurDeficiency_eq_two]
    · rw [schurDeficiency_congr e, schurDeficiency_prod_abelian, L56.schurDeficiency_eq_two]
    · rw [schurDeficiency_congr e, schurDeficiency_prod_abelian, L57.schurDeficiency_eq_two]

/-- **Corollary 2.9** (`main.tex`, lines 414--416): every finite-dimensional nilpotent Lie algebra
`L` over a field `K` with `4 ≤ finrank K (derivedSeries K L 1)` satisfies
`3 ≤ schurDeficiency K L`. -/
theorem cor_2_9 {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieRing.IsNilpotent L]
    (h : 4 ≤ Module.finrank K (derivedSeries K L 1)) :
    3 ≤ schurDeficiency K L :=
  prop_2_7 h

end Papers.arxiv_2208_10157
