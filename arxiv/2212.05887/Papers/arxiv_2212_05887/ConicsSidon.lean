module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Péter Nagy, "Thin Sidon sets and the
   nonlinearity of vectorial Boolean functions", arXiv:2212.05887v2,
   https://arxiv.org/abs/2212.05887. Copyright © 2022 Gábor Péter Nagy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2212_05887.SidonNonlinearity

/-!
# Affine Conics over $\mathbb{F}_{2^m}$ and Sidon Sets

Formalizes Section 5 (`sec:conics`) of Gábor Péter Nagy, *Thin Sidon sets and the nonlinearity of
vectorial Boolean functions* (`arXiv:2212.05887v2`).

## Main declarations

* `Papers.arxiv_2212_05887.hyperbolaSet`, `Papers.arxiv_2212_05887.parabolaSet`,
  `Papers.arxiv_2212_05887.ellipseSet`: standard affine conics in `F × F`.
* `Papers.arxiv_2212_05887.ncard_hyperbolaSet`, `Papers.arxiv_2212_05887.ncard_parabolaSet`,
  `Papers.arxiv_2212_05887.ncard_ellipseSet`,
  `Papers.arxiv_2212_05887.mem_ellipseSet_iff_param`: exact point counts $q - 1$, $q$, $q + 1$
  and the rational parametrization of $E_\gamma$.
* `Papers.arxiv_2212_05887.hyperbolaGroupMat`, `Papers.arxiv_2212_05887.ellipseGroupMat`,
  `Papers.arxiv_2212_05887.hyperbolaGroupHom`: the linear automorphism subgroups
  $G_H, G_E \le \mathrm{GL}_2(\mathbb{F}_q)$ fixing the nucleus $(0, 0)$ and acting regularly on
  $H$ and $E_\gamma$, and transitively on nonzero level sets.
* `Papers.arxiv_2212_05887.exists_counterexample_lm_groups_q2_hyperbola_fixedPoint`,
  `Papers.arxiv_2212_05887.exists_counterexample_rem_hyperbola_q2`: degenerate $q = 2$
  counterexamples over $\mathbb{F}_2$.
* `Papers.arxiv_2212_05887.isSidonSet_hyperbolaSet`,
  `Papers.arxiv_2212_05887.isSidonSet_ellipseSet`,
  `Papers.arxiv_2212_05887.isSidonSet_insert_zero_hyperbolaSet_iff`,
  `Papers.arxiv_2212_05887.isSidonSet_insert_zero_ellipseSet_iff`: Sidon criteria for $C$ and
  $C \cup \{N\}$.
* `Papers.arxiv_2212_05887.insert_zero_hyperbolaSet_eq_functionGraph_aesInv`,
  `Papers.arxiv_2212_05887.norm_ellipseSetToQuadExt_eq_one_iff`: identification with the AES
  inversion graph and the Carlet–Mesnager norm-$1$ subgroup.

## Source correspondence

| Source item | Declaration |
|---|---|
| Sec. 5 (`sec:conics`) standard conics | `hyperbolaSet`, `parabolaSet`, `ellipseSet` |
| Lemma `lm:groups` | `hyperbolaGroup_acts_regularly`, `ellipseGroup_acts_regularly` |
| Prop. `pr:conicsidon` | `isSidonSet_hyperbolaSet`, `isSidonSet_ellipseSet` |
| Prop. `pr:conicsidon` (ii) (hyperbola) | `isSidonSet_insert_zero_hyperbolaSet_iff` |
| Prop. `pr:conicsidon` (ii) (ellipse) | `isSidonSet_insert_zero_ellipseSet_iff` |
| Remark `rem:hyperbola` | `insert_zero_hyperbolaSet_eq_functionGraph_aesInv` |
| Remark `rem:ellipse` (a) | `norm_ellipseSetToQuadExt_eq_one_iff` |

## Formalization Notes

* Lemma `lm:groups`(i) (`apn_sidon_dist5.tex`, lines 356–360) states without excluding `q = 2`
  that the nucleus `N` is the unique fixed point of `G_H` and `G_E`. Over $\mathbb{F}_2$,
  `G_H = {I_2}` fixes all of $\mathbb{F}_2^2$, witnessed by
  `exists_counterexample_lm_groups_q2_hyperbola_fixedPoint`; for `q ≥ 3` (hence `q ≥ 4` in
  characteristic `2`), uniqueness holds (`hyperbolaGroup_unique_fixed_point`).
* Remark `rem:hyperbola` (`apn_sidon_dist5.tex`, lines 394–396) identifies
  `insert 0 (hyperbolaSet F)` with the graph of `x ↦ x ^ (q - 2)`. Over $\mathbb{F}_2$ (`q = 2`),
  Lean's totalized `ℕ`-exponent gives `0 ^ (2 - 2) = 0 ^ 0 = 1 ≠ 0 = 0⁻¹`
  (`exists_counterexample_rem_hyperbola_q2`), so `insert_zero_hyperbolaSet_eq_functionGraph_aesInv`
  explicitly guards `3 ≤ Fintype.card F`.
-/

public section

namespace Papers.arxiv_2212_05887

section Conics

open Polynomial

/-- Affine hyperbola `H = {(x, y) ∈ F × F | x * y = 1}` in `F × F`. -/
def hyperbolaSet (F : Type*) [Field F] : Set (F × F) :=
  {p : F × F | p.1 * p.2 = 1}

/-- Affine parabola `P = {(x, y) ∈ F × F | y = x ^ 2}` in `F × F`. -/
def parabolaSet (F : Type*) [Field F] : Set (F × F) :=
  {p : F × F | p.2 = p.1 ^ 2}

/-- Affine ellipse `E_γ = {(x, y) ∈ F × F | x ^ 2 + γ * x * y + y ^ 2 = 1}` in `F × F`. -/
def ellipseSet {F : Type*} [Field F] (γ : F) : Set (F × F) :=
  {p : F × F | p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2 = 1}

@[simp, grind =]
theorem mem_hyperbolaSet_iff {F : Type*} [Field F] {p : F × F} :
    p ∈ hyperbolaSet F ↔ p.1 * p.2 = 1 := Iff.rfl

@[simp, grind =]
theorem mem_parabolaSet_iff {F : Type*} [Field F] {p : F × F} :
    p ∈ parabolaSet F ↔ p.2 = p.1 ^ 2 := Iff.rfl

@[simp, grind =]
theorem mem_ellipseSet_iff {F : Type*} [Field F] {γ : F} {p : F × F} :
    p ∈ ellipseSet γ ↔ p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2 = 1 := Iff.rfl

/-- Explicit equivalence between `Fˣ` and `hyperbolaSet F` via `a ↦ (a, a⁻¹)`. -/
def hyperbolaSetEquivUnits (F : Type*) [Field F] : Fˣ ≃ hyperbolaSet F where
  toFun u := ⟨((u : F), (u⁻¹ : F)), by simp⟩
  invFun p := ⟨p.1.1, p.1.2, p.2, by rw [mul_comm]; exact p.2⟩
  left_inv u := Units.ext rfl
  right_inv p := by
    apply Subtype.ext
    ext
    · rfl
    · change (p.1.1)⁻¹ = p.1.2
      exact (eq_inv_of_mul_eq_one_right p.2).symm

/-- The hyperbola `hyperbolaSet F` over a finite field `F` has `Fintype.card F - 1` points. -/
@[simp]
theorem ncard_hyperbolaSet (F : Type*) [Field F] [Fintype F] :
    (hyperbolaSet F).ncard = Fintype.card F - 1 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Fintype.card_congr (hyperbolaSetEquivUnits F).symm, Fintype.card_units]

/-- Explicit equivalence between `F` and `parabolaSet F` via `x ↦ (x, x ^ 2)`. -/
def parabolaSetEquiv (F : Type*) [Field F] : F ≃ parabolaSet F where
  toFun x := ⟨(x, x ^ 2), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.2.symm)

/-- The parabola `parabolaSet F` over a finite field `F` has `Fintype.card F` points. -/
@[simp]
theorem ncard_parabolaSet (F : Type*) [Field F] [Fintype F] :
    (parabolaSet F).ncard = Fintype.card F := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Fintype.card_congr (parabolaSetEquiv F).symm]

/-- Helper: if `X ^ 2 + C γ * X + 1 : F[X]` is irreducible over `F`, then
`t ^ 2 + γ * t + 1 ≠ 0` for all `t : F`. -/
lemma quad_ne_zero_of_irreducible {F : Type*} [Field F] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (t : F) :
    t ^ 2 + γ * t + 1 ≠ 0 := by
  intro ht
  have hdeg : (X ^ 2 + C γ * X + 1 : F[X]).natDegree = 2 := by compute_degree!
  have hdeg1 := degree_eq_one_of_irreducible_of_root hγ (by simpa [IsRoot.def] using ht)
  rw [degree_eq_natDegree hγ.ne_zero, hdeg] at hdeg1
  norm_num at hdeg1

/-- Rational parametrization of the ellipse `ellipseSet γ` over a field `F` of characteristic `2`:
every point `(x, y) ∈ ellipseSet γ` is either `(0, 1)` or
`(γ / (t ^ 2 + γ * t + 1), (t ^ 2 + 1) / (t ^ 2 + γ * t + 1))` for a unique `t : F`. -/
def ellipseParamMap {F : Type*} [Field F] (γ : F) (t : F) : F × F :=
  (γ / (t ^ 2 + γ * t + 1), (t ^ 2 + 1) / (t ^ 2 + γ * t + 1))

/-- Definitional unfolding of `ellipseParamMap`. -/
theorem ellipseParamMap_def {F : Type*} [Field F] (γ t : F) :
    ellipseParamMap γ t = (γ / (t ^ 2 + γ * t + 1), (t ^ 2 + 1) / (t ^ 2 + γ * t + 1)) := by
  rfl

lemma ellipseParamMap_mem {F : Type*} [Field F] [CharP F 2] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (t : F) :
    ellipseParamMap γ t ∈ ellipseSet γ := by
  have hqt : t ^ 2 + γ * t + 1 ≠ 0 := quad_ne_zero_of_irreducible hγ t
  rw [mem_ellipseSet_iff, ellipseParamMap]
  have hden_sq : (t ^ 2 + γ * t + 1) ^ 2 = t ^ 4 + γ ^ 2 * t ^ 2 + 1 := by
    rw [CharTwo.add_sq, CharTwo.add_sq, one_pow, mul_pow, ← pow_mul]
  have hy_sq : (t ^ 2 + 1) ^ 2 = t ^ 4 + 1 := by
    rw [CharTwo.add_sq, one_pow, ← pow_mul]
  have hden2_ne : (t ^ 2 + γ * t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hqt
  calc (γ / (t ^ 2 + γ * t + 1)) ^ 2 +
        γ * (γ / (t ^ 2 + γ * t + 1)) * ((t ^ 2 + 1) / (t ^ 2 + γ * t + 1)) +
        ((t ^ 2 + 1) / (t ^ 2 + γ * t + 1)) ^ 2
      = (γ ^ 2 + γ ^ 2 * (t ^ 2 + 1) + (t ^ 2 + 1) ^ 2) / (t ^ 2 + γ * t + 1) ^ 2 := by
          field_simp [hqt]
    _ = ((γ ^ 2 + γ ^ 2) + (γ ^ 2 * t ^ 2 + (t ^ 4 + 1))) / (t ^ 4 + γ ^ 2 * t ^ 2 + 1) := by
          rw [hy_sq, hden_sq]; ring
    _ = (t ^ 4 + γ ^ 2 * t ^ 2 + 1) / (t ^ 4 + γ ^ 2 * t ^ 2 + 1) := by
          rw [CharTwo.add_self_eq_zero, zero_add]; ring_nf
    _ = 1 := div_self (by rw [← hden_sq]; exact hden2_ne)

/-- Explicit equivalence `Option F ≃ ellipseSet γ` when `CharP F 2` and `X ^ 2 + γ X + 1` is
irreducible over `F`, sending `none ↦ (0, 1)` and `some t ↦ ellipseParamMap γ t`. -/
noncomputable def ellipseSetEquivOption {F : Type*} [Field F] [CharP F 2] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) : Option F ≃ ellipseSet γ where
  toFun
    | none => ⟨(0, 1), by simp⟩
    | some t => ⟨ellipseParamMap γ t, ellipseParamMap_mem hγ t⟩
  invFun p := by classical exact if p.1.1 = 0 then none else some ((p.1.2 + 1) / p.1.1)
  left_inv
    | none => by simp
    | some t => by
        classical
        have hqt : t ^ 2 + γ * t + 1 ≠ 0 := quad_ne_zero_of_irreducible hγ t
        have hγ0 : γ ≠ 0 := by
          intro h0; have := quad_ne_zero_of_irreducible hγ 1
          apply this; rw [h0]; simpa [zero_mul] using CharTwo.add_self_eq_zero (1 : F)
        have hne0 : γ / (t ^ 2 + γ * t + 1) ≠ 0 := div_ne_zero hγ0 hqt
        change (if (ellipseParamMap γ t).1 = 0 then none
          else some (((ellipseParamMap γ t).2 + 1) / (ellipseParamMap γ t).1)) = some t
        rw [ellipseParamMap, ite_eq_right_iff.mpr (fun heq ↦ (hne0 heq).elim)]
        congr 1
        have hsum_num : (t ^ 2 + 1) + (t ^ 2 + γ * t + 1) = γ * t := by
          calc (t ^ 2 + 1) + (t ^ 2 + γ * t + 1)
              = (t ^ 2 + t ^ 2) + (1 + 1) + γ * t := by ring
            _ = γ * t := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add,
                zero_add]
        calc ((t ^ 2 + 1) / (t ^ 2 + γ * t + 1) + 1) / (γ / (t ^ 2 + γ * t + 1))
            = (((t ^ 2 + 1) + (t ^ 2 + γ * t + 1)) / (t ^ 2 + γ * t + 1)) /
                (γ / (t ^ 2 + γ * t + 1)) := by rw [div_add_one hqt]
          _ = ((t ^ 2 + 1) + (t ^ 2 + γ * t + 1)) / γ := div_div_div_cancel_right₀ hqt _ _
          _ = (γ * t) / γ := by rw [hsum_num]
          _ = t := mul_div_cancel_left₀ t hγ0
  right_inv p := by
    classical
    rcases p with ⟨⟨x, y⟩, hxy⟩
    rw [mem_ellipseSet_iff] at hxy
    by_cases hx : x = 0
    · subst hx
      have hy : y = 1 := by
        have hy2 : (y + 1) ^ 2 = 0 := by
          rw [CharTwo.add_sq, one_pow]
          have h' : y ^ 2 = 1 := by simpa using hxy
          rw [h', CharTwo.add_self_eq_zero]
        exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hy2)
      subst hy; simp
    · dsimp only
      rw [ite_eq_right_iff.mpr (fun heq ↦ (hx heq).elim)]
      dsimp only
      apply Subtype.ext
      dsimp only
      set t : F := (y + 1) / x
      have hqt : t ^ 2 + γ * t + 1 ≠ 0 := quad_ne_zero_of_irreducible hγ t
      have hden : (y + 1) ^ 2 + γ * x * (y + 1) + x ^ 2 = γ * x := by
        rw [CharTwo.add_sq, one_pow, mul_add, mul_one]
        calc y ^ 2 + 1 + (γ * x * y + γ * x) + x ^ 2
            = (x ^ 2 + γ * x * y + y ^ 2) + 1 + γ * x := by ring
          _ = 1 + 1 + γ * x := by rw [hxy]
          _ = γ * x := by rw [CharTwo.add_self_eq_zero, zero_add]
      have hqt_eq : x ^ 2 * (t ^ 2 + γ * t + 1) = γ * x := by
        calc x ^ 2 * (t ^ 2 + γ * t + 1)
            = (y + 1) ^ 2 + γ * x * (y + 1) + x ^ 2 := by dsimp only [t]; field_simp [hx]
          _ = γ * x := hden
      have hγ0 : γ ≠ 0 := by
        intro h0
        have hq0 : x ^ 2 * (t ^ 2 + γ * t + 1) = 0 := by rw [hqt_eq, h0, zero_mul]
        exact mul_ne_zero (pow_ne_zero 2 hx) hqt hq0
      have hqt_val : t ^ 2 + γ * t + 1 = γ / x := by
        rw [eq_div_iff hx]; exact mul_left_cancel₀ hx (by linear_combination hqt_eq)
      have hnum_y : x ^ 2 * (t ^ 2 + 1) = γ * x * y := by
        have hx2y2 : x ^ 2 + y ^ 2 + 1 = γ * x * y := by
          have hsum1 : (x ^ 2 + y ^ 2 + 1) + γ * x * y = 1 + 1 := by
            calc (x ^ 2 + y ^ 2 + 1) + γ * x * y
                = (x ^ 2 + γ * x * y + y ^ 2) + 1 := by ring
              _ = 1 + 1 := by rw [hxy]
          rw [CharTwo.add_self_eq_zero] at hsum1
          exact CharTwo.add_eq_zero.mp hsum1
        calc x ^ 2 * (t ^ 2 + 1) = (y + 1) ^ 2 + x ^ 2 := by dsimp only [t]; field_simp [hx]
          _ = x ^ 2 + y ^ 2 + 1 := by rw [CharTwo.add_sq, one_pow]; ring
          _ = γ * x * y := hx2y2
      rw [ellipseParamMap, Prod.mk.injEq]
      constructor
      · rw [hqt_val]; field_simp [hx, hγ0]
      · rw [hqt_val]; field_simp [hx, hγ0]
        calc (t ^ 2 + 1) * x = (x ^ 2 * (t ^ 2 + 1)) / x := by field_simp [hx]
          _ = (γ * x * y) / x := by rw [hnum_y]
          _ = γ * y := by field_simp [hx]

/-- Application of `ellipseSetEquivOption hγ` to `some t` coerces to `ellipseParamMap γ t`. -/
theorem ellipseSetEquivOption_apply_some {F : Type*} [Field F] [CharP F 2] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (t : F) :
    (ellipseSetEquivOption hγ (some t) : F × F) = ellipseParamMap γ t := by rfl

/-- The ellipse `ellipseSet γ` over a finite field `F` of characteristic `2` (with
`X ^ 2 + γ X + 1` irreducible) has `Fintype.card F + 1` points. -/
@[simp]
theorem ncard_ellipseSet {F : Type*} [Field F] [Fintype F] [CharP F 2] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) :
    (ellipseSet γ).ncard = Fintype.card F + 1 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Fintype.card_congr (ellipseSetEquivOption hγ).symm, Fintype.card_option]

theorem mem_ellipseSet_iff_param {F : Type*} [Field F] [CharP F 2] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (p : F × F) :
    p ∈ ellipseSet γ ↔ p = (0, 1) ∨ ∃ t : F, p = ellipseParamMap γ t := by
  constructor
  · intro hp
    obtain ⟨opt, hopt⟩ := (ellipseSetEquivOption hγ).surjective ⟨p, hp⟩
    cases opt with
    | none =>
        refine Or.inl ?_
        have hval : ((ellipseSetEquivOption hγ) none : F × F) = p := congrArg Subtype.val hopt
        simpa [ellipseSetEquivOption] using hval.symm
    | some t =>
        refine Or.inr ⟨t, ?_⟩
        have hval : ((ellipseSetEquivOption hγ) (some t) : F × F) = p := congrArg Subtype.val hopt
        simpa [ellipseSetEquivOption] using hval.symm
  · rintro (rfl | ⟨t, rfl⟩)
    · simp
    · exact ellipseParamMap_mem hγ t

end Conics

section ConicGroups

open Polynomial

/-- The matrix in $GL_2(F)$ corresponding to `a ∈ Fˣ` acting on the hyperbola `H`:
`![![a, 0], ![0, a⁻¹]]`. -/
def hyperbolaGroupMat {F : Type*} [Field F] (a : Fˣ) : Matrix (Fin 2) (Fin 2) F :=
  ![![(a : F), 0], ![0, (a⁻¹ : F)]]

/-- The matrix in $GL_2(F)$ corresponding to `(a, b) ∈ ellipseSet γ`:
`![![a, b], ![b, a + γ * b]]`. -/
def ellipseGroupMat {F : Type*} [Field F] (γ : F) (p : F × F) : Matrix (Fin 2) (Fin 2) F :=
  ![![p.1, p.2], ![p.2, p.1 + γ * p.2]]

/-- Determinant of `hyperbolaGroupMat a` equals `1`. -/
@[simp]
theorem det_hyperbolaGroupMat {F : Type*} [Field F] (a : Fˣ) :
    (hyperbolaGroupMat a).det = 1 := by
  change (Matrix.of ![![(a : F), 0], ![0, (a⁻¹ : F)]]).det = 1
  rw [Matrix.det_fin_two]
  simp

/-- Determinant of `ellipseGroupMat γ p` equals `p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2` in
characteristic `2`. -/
theorem det_ellipseGroupMat {F : Type*} [Field F] [CharP F 2] (γ : F) (p : F × F) :
    (ellipseGroupMat γ p).det = p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2 := by
  change (Matrix.of ![![p.1, p.2], ![p.2, p.1 + γ * p.2]]).det = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [CharTwo.sub_eq_add]
  ring

/-- Group homomorphism `Fˣ →* Matrix.GeneralLinearGroup (Fin 2) F` defining $G_H$. -/
def hyperbolaGroupHom (F : Type*) [Field F] :
    Fˣ →* Matrix.GeneralLinearGroup (Fin 2) F where
  toFun a :=
    { val := hyperbolaGroupMat a
      inv := hyperbolaGroupMat a⁻¹
      val_inv := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [hyperbolaGroupMat]
      inv_val := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [hyperbolaGroupMat] }
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [hyperbolaGroupMat]
  map_mul' a b := by
    apply Units.ext
    ext i j
    change (hyperbolaGroupMat (a * b)) i j = (hyperbolaGroupMat a * hyperbolaGroupMat b) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hyperbolaGroupMat, mul_comm]

theorem hyperbolaGroupHom_injective (F : Type*) [Field F] :
    Function.Injective (hyperbolaGroupHom F) := by
  intro a b hab
  have h00 : (hyperbolaGroupHom F a).val 0 0 = (hyperbolaGroupHom F b).val 0 0 :=
    congrArg (fun M ↦ M.val 0 0) hab
  exact Units.ext (by simpa [hyperbolaGroupHom, hyperbolaGroupMat] using h00)

/-- The action of `hyperbolaGroupMat a` on `(x, y)` sends `(x, y) ↦ (a * x, a⁻¹ * y)`. -/
def hyperbolaAction {F : Type*} [Field F] (a : Fˣ) (p : F × F) : F × F :=
  ((a : F) * p.1, (a⁻¹ : F) * p.2)

@[simp, grind =]
theorem hyperbolaAction_apply {F : Type*} [Field F] (a : Fˣ) (p : F × F) :
    hyperbolaAction a p = ((a : F) * p.1, (a⁻¹ : F) * p.2) := by rfl

theorem hyperbolaAction_zero {F : Type*} [Field F] (a : Fˣ) :
    hyperbolaAction a (0, 0) = (0, 0) := by simp [hyperbolaAction]

theorem hyperbolaAction_mul {F : Type*} [Field F] (a b : Fˣ) (p : F × F) :
    hyperbolaAction (a * b) p = hyperbolaAction a (hyperbolaAction b p) := by
  simp only [hyperbolaAction, Units.val_mul, mul_inv_rev, Prod.mk.injEq]
  exact ⟨mul_assoc _ _ _, by rw [mul_comm (b⁻¹ : F) (a⁻¹ : F), mul_assoc]⟩

theorem hyperbolaAction_one {F : Type*} [Field F] (p : F × F) :
    hyperbolaAction 1 p = p := by simp [hyperbolaAction]

theorem hyperbolaAction_preserves_quad {F : Type*} [Field F] (a : Fˣ) (p : F × F) :
    (hyperbolaAction a p).1 * (hyperbolaAction a p).2 = p.1 * p.2 := by
  simp only [hyperbolaAction]
  calc ((a : F) * p.1) * ((a⁻¹ : F) * p.2) = ((a : F) * (a⁻¹ : F)) * (p.1 * p.2) := by ring
    _ = p.1 * p.2 := by simp

/-- For any field `F`, `hyperbolaAction` fixes `(0, 0)` and acts regularly (sharply transitively)
on `hyperbolaSet F`. -/
theorem hyperbolaGroup_acts_regularly {F : Type*} [Field F] :
    (∀ a : Fˣ, hyperbolaAction a (0, 0) = (0, 0)) ∧
    (∀ p ∈ hyperbolaSet F, ∀ q ∈ hyperbolaSet F,
      ∃! a : Fˣ, hyperbolaAction a p = q) := by
  refine ⟨hyperbolaAction_zero, fun p hp q hq ↦ ?_⟩
  rw [mem_hyperbolaSet_iff] at hp hq
  have hp1 : p.1 ≠ 0 := left_ne_zero_of_mul (by rw [hp]; exact one_ne_zero)
  have hq1 : q.1 ≠ 0 := left_ne_zero_of_mul (by rw [hq]; exact one_ne_zero)
  let a : Fˣ := Units.mk0 (q.1 / p.1) (div_ne_zero hq1 hp1)
  refine ⟨a, ?_, fun b hb ↦ ?_⟩
  · ext
    · simp [hyperbolaAction, a, div_mul_cancel₀ _ hp1]
    · simp only [hyperbolaAction, a, Units.val_mk0, inv_div]
      calc (p.1 / q.1) * p.2 = (p.1 * p.2) / q.1 := by ring
        _ = 1 / q.1 := by rw [hp]
        _ = q.2 := by rw [← hq]; field_simp [hq1]
  · apply Units.ext
    have h1 : (b : F) * p.1 = q.1 := congrArg Prod.fst hb
    calc (b : F) = ((b : F) * p.1) / p.1 := (mul_div_cancel_right₀ _ hp1).symm
      _ = q.1 / p.1 := by rw [h1]

theorem hyperbolaGroup_unique_fixed_point {F : Type*} [Field F] [Fintype F]
    (hcard : 3 ≤ Fintype.card F) (p : F × F)
    (hfix : ∀ a : Fˣ, hyperbolaAction a p = p) : p = (0, 0) := by
  classical
  have hne : ∃ a : Fˣ, (a : F) ≠ 1 := by
    by_contra! h1
    have hinj : Function.Injective (fun a : Fˣ ↦ (a : F)) := Units.val_injective
    have hle : Fintype.card Fˣ ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
      hinj ((h1 a).trans (h1 b).symm)
    rw [Fintype.card_units] at hle
    omega
  obtain ⟨a, ha1⟩ := hne
  have ha_inv : (a⁻¹ : F) ≠ 1 := fun h ↦ ha1 (by
    have hmul := congrArg ((a : F) * ·) h
    simpa using hmul.symm)
  have hp1 : p.1 = 0 := by
    have h : (a : F) * p.1 = p.1 := congrArg Prod.fst (hfix a)
    have hmul : ((a : F) - 1) * p.1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha1)
  have hp2 : p.2 = 0 := by
    have h : (a⁻¹ : F) * p.2 = p.2 := congrArg Prod.snd (hfix a)
    have hmul : ((a⁻¹ : F) - 1) * p.2 = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha_inv)
  exact Prod.ext hp1 hp2

/-- Over `ZMod 2`, `(1, 1)` is fixed by `hyperbolaAction a` for every `a : (ZMod 2)ˣ`, so `(0, 0)`
is not the unique fixed point of $G_H$ when `Fintype.card F = 2`. -/
theorem exists_counterexample_lm_groups_q2_hyperbola_fixedPoint :
    ∃ p : ZMod 2 × ZMod 2, p ≠ (0, 0) ∧ ∀ a : (ZMod 2)ˣ, hyperbolaAction a p = p :=
  ⟨(1, 1), by decide, fun a ↦ by
    have ha : a = 1 := Subsingleton.elim a 1
    rw [ha, hyperbolaAction_one]⟩

theorem hyperbolaGroup_levelSet_orbit {F : Type*} [Field F] {s : F} (hs : s ≠ 0) :
    ∀ p : F × F, p.1 * p.2 = s → ∀ q : F × F, q.1 * q.2 = s →
      ∃ a : Fˣ, hyperbolaAction a p = q := by
  intro p hp q hq
  have hp1 : p.1 ≠ 0 := left_ne_zero_of_mul (hp ▸ hs)
  have hq1 : q.1 ≠ 0 := left_ne_zero_of_mul (hq ▸ hs)
  refine ⟨Units.mk0 (q.1 / p.1) (div_ne_zero hq1 hp1), Prod.ext ?_ ?_⟩
  · simp [hyperbolaAction, div_mul_cancel₀ _ hp1]
  · simp only [hyperbolaAction, Units.val_mk0, inv_div]
    calc (p.1 / q.1) * p.2 = (p.1 * p.2) / q.1 := by ring
      _ = s / q.1 := by rw [hp]
      _ = q.2 := by rw [← hq]; field_simp [hq1]

theorem hyperbolaGroup_zeroLevel_orbits (F : Type*) [Field F] :
    {p : F × F | p.1 * p.2 = 0} =
      {(0, 0)} ∪ {p : F × F | p.1 = 0 ∧ p.2 ≠ 0} ∪ {p : F × F | p.1 ≠ 0 ∧ p.2 = 0} ∧
    (∀ p q, p ∈ {p : F × F | p.1 = 0 ∧ p.2 ≠ 0} → q ∈ {p : F × F | p.1 = 0 ∧ p.2 ≠ 0} →
      ∃ a : Fˣ, hyperbolaAction a p = q) ∧
    (∀ p q, p ∈ {p : F × F | p.1 ≠ 0 ∧ p.2 = 0} → q ∈ {p : F × F | p.1 ≠ 0 ∧ p.2 = 0} →
      ∃ a : Fˣ, hyperbolaAction a p = q) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq,
      mul_eq_zero]
    tauto
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨rfl, hy₁⟩ ⟨rfl, hy₂⟩
    refine ⟨Units.mk0 (y₁ / y₂) (div_ne_zero hy₁ hy₂), Prod.ext (by simp [hyperbolaAction]) ?_⟩
    simp only [hyperbolaAction, Units.val_mk0, inv_div]
    field_simp [hy₁]
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx₁, rfl⟩ ⟨hx₂, rfl⟩
    refine ⟨Units.mk0 (x₂ / x₁) (div_ne_zero hx₂ hx₁), Prod.ext ?_ (by simp [hyperbolaAction])⟩
    simp [hyperbolaAction, div_mul_cancel₀ _ hx₁]

/-- Commutative group structure on `ellipseSet γ` over a field `F` of characteristic `2`,
corresponding to multiplying matrices `ellipseGroupMat γ (a, b)` (isomorphic to the norm-1
subgroup of `(F[δ])ˣ` where `δ ^ 2 + γ * δ + 1 = 0`). -/
def ellipseMul {F : Type*} (γ : F) [Field F] (p q : F × F) : F × F :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + γ * p.2 * q.2)

/-- Group action of `(a, b) ∈ ellipseSet γ` on `(x, y) ∈ F × F` via
`ellipseGroupMat γ (a, b) *ᵥ ![x, y]`. -/
def ellipseAction {F : Type*} [Field F] (γ : F) (g p : F × F) : F × F :=
  (g.1 * p.1 + g.2 * p.2, g.2 * p.1 + (g.1 + γ * g.2) * p.2)

@[simp, grind =]
theorem ellipseAction_apply {F : Type*} [Field F] (γ : F) (g p : F × F) :
    ellipseAction γ g p = (g.1 * p.1 + g.2 * p.2, g.2 * p.1 + (g.1 + γ * g.2) * p.2) := by rfl

theorem ellipseAction_zero {F : Type*} [Field F] (γ : F) (g : F × F) :
    ellipseAction γ g (0, 0) = (0, 0) := by simp [ellipseAction]

private lemma ellipseAction_quad_mul {F : Type*} [Field F] [CharP F 2] (γ : F) (g p : F × F) :
    let q := ellipseAction γ g p
    q.1 ^ 2 + γ * q.1 * q.2 + q.2 ^ 2 =
      (g.1 ^ 2 + γ * g.1 * g.2 + g.2 ^ 2) * (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  dsimp only [ellipseAction]
  have hq1 : (g.1 * p.1 + g.2 * p.2) ^ 2 = g.1 ^ 2 * p.1 ^ 2 + g.2 ^ 2 * p.2 ^ 2 := by
    rw [CharTwo.add_sq, mul_pow, mul_pow]
  have hq2 : (g.2 * p.1 + (g.1 + γ * g.2) * p.2) ^ 2 =
      g.2 ^ 2 * p.1 ^ 2 + (g.1 ^ 2 + γ ^ 2 * g.2 ^ 2) * p.2 ^ 2 := by
    rw [CharTwo.add_sq, mul_pow, mul_pow, CharTwo.add_sq, mul_pow, add_mul]
  rw [hq1, hq2]
  have hdiff :
      (g.1 ^ 2 * p.1 ^ 2 + g.2 ^ 2 * p.2 ^ 2) +
        γ * (g.1 * p.1 + g.2 * p.2) * (g.2 * p.1 + (g.1 + γ * g.2) * p.2) +
        (g.2 ^ 2 * p.1 ^ 2 + (g.1 ^ 2 + γ ^ 2 * g.2 ^ 2) * p.2 ^ 2) -
      (g.1 ^ 2 + γ * g.1 * g.2 + g.2 ^ 2) * (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) =
      2 * (g.2 ^ 2 * p.2 ^ 2 * γ ^ 2) := by ring
  rw [h2, zero_mul, sub_eq_zero] at hdiff
  exact hdiff

theorem ellipseAction_preserves_quad {F : Type*} [Field F] [CharP F 2] (γ : F)
    {g : F × F} (hg : g ∈ ellipseSet γ) (p : F × F) :
    let q := ellipseAction γ g p
    q.1 ^ 2 + γ * q.1 * q.2 + q.2 ^ 2 = p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2 := by
  rw [mem_ellipseSet_iff] at hg
  dsimp only
  rw [ellipseAction_quad_mul, hg, one_mul]

theorem ellipseMul_mem {F : Type*} [Field F] [CharP F 2] {γ : F}
    {g₁ g₂ : F × F} (hg₁ : g₁ ∈ ellipseSet γ) (hg₂ : g₂ ∈ ellipseSet γ) :
    ellipseMul γ g₁ g₂ ∈ ellipseSet γ := by
  have hq := ellipseAction_preserves_quad γ hg₁ g₂
  rw [mem_ellipseSet_iff] at hg₂ ⊢
  have heq : ellipseMul γ g₁ g₂ = ellipseAction γ g₁ g₂ := by
    ext
    · rfl
    · change g₁.1 * g₂.2 + g₁.2 * g₂.1 + γ * g₁.2 * g₂.2 =
        g₁.2 * g₂.1 + (g₁.1 + γ * g₁.2) * g₂.2
      ring
  rw [heq]; dsimp only at hq; rw [hq, hg₂]

theorem ellipseGroup_acts_regularly {F : Type*} [Field F] [CharP F 2] {γ : F} :
    (∀ g ∈ ellipseSet γ, ellipseAction γ g (0, 0) = (0, 0)) ∧
    (∀ p ∈ ellipseSet γ, ∀ q ∈ ellipseSet γ,
      ∃! g ∈ ellipseSet γ, ellipseAction γ g p = q) := by
  refine ⟨fun g _ ↦ ellipseAction_zero γ g, fun p hp q hq ↦ ?_⟩
  rw [mem_ellipseSet_iff] at hp hq
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let pinv : F × F := (p.1 + γ * p.2, p.2)
  have hpinv_mem : pinv ∈ ellipseSet γ := by
    rw [mem_ellipseSet_iff]; dsimp only [pinv]
    rw [CharTwo.add_sq, mul_pow]
    have hid : p.1 ^ 2 + γ ^ 2 * p.2 ^ 2 + γ * (p.1 + γ * p.2) * p.2 + p.2 ^ 2 -
        (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) = 2 * (γ ^ 2 * p.2 ^ 2) := by ring
    rw [h2, zero_mul, sub_eq_zero] at hid; rw [hid, hp]
  let g₀ : F × F := ellipseAction γ q pinv
  have hg₀_mem : g₀ ∈ ellipseSet γ := by
    have hpres := ellipseAction_preserves_quad γ hq pinv
    rw [mem_ellipseSet_iff] at hpinv_mem ⊢
    dsimp only [g₀]; dsimp only at hpres; rw [hpres, hpinv_mem]
  refine ⟨g₀, ⟨hg₀_mem, ?_⟩, fun g ⟨_, hgp⟩ ↦ ?_⟩
  · ext
    · dsimp only [ellipseAction, g₀, pinv]
      calc (q.1 * (p.1 + γ * p.2) + q.2 * p.2) * p.1 +
            (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2) * p.2
          = q.1 * (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) +
              2 * (q.2 * p.1 * p.2 + q.2 * γ * p.2 ^ 2) := by ring
        _ = q.1 := by rw [hp, mul_one, h2, zero_mul, add_zero]
    · dsimp only [ellipseAction, g₀, pinv]
      calc (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2) * p.1 +
            ((q.1 * (p.1 + γ * p.2) + q.2 * p.2) +
              γ * (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2)) * p.2
          = q.2 * (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) +
              2 * (q.1 * p.1 * p.2 + q.1 * γ * p.2 ^ 2 + q.2 * γ ^ 2 * p.2 ^ 2 +
                q.2 * γ * p.1 * p.2) := by ring
        _ = q.2 := by rw [hp, mul_one, h2, zero_mul, add_zero]
  · ext
    · have hf : g.1 * p.1 + g.2 * p.2 = q.1 := congrArg Prod.fst hgp
      have hs : g.2 * p.1 + (g.1 + γ * g.2) * p.2 = q.2 := congrArg Prod.snd hgp
      dsimp only [g₀, ellipseAction, pinv]
      have hid : (g.1 * p.1 + g.2 * p.2) * (p.1 + γ * p.2) +
            (g.2 * p.1 + (g.1 + γ * g.2) * p.2) * p.2 -
            g.1 * (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) =
          2 * (g.2 * p.1 * p.2 + g.2 * γ * p.2 ^ 2) := by ring
      rw [h2, zero_mul, sub_eq_zero] at hid; rw [← hf, ← hs, hid, hp, mul_one]
    · have hf : g.1 * p.1 + g.2 * p.2 = q.1 := congrArg Prod.fst hgp
      have hs : g.2 * p.1 + (g.1 + γ * g.2) * p.2 = q.2 := congrArg Prod.snd hgp
      dsimp only [g₀, ellipseAction, pinv]
      have hid : (g.2 * p.1 + (g.1 + γ * g.2) * p.2) * (p.1 + γ * p.2) +
            ((g.1 * p.1 + g.2 * p.2) + γ * (g.2 * p.1 + (g.1 + γ * g.2) * p.2)) * p.2 -
            g.2 * (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) =
          2 * (g.1 * p.1 * p.2 + g.1 * γ * p.2 ^ 2 + g.2 * γ * p.1 * p.2 +
            g.2 * γ ^ 2 * p.2 ^ 2) := by ring
      rw [h2, zero_mul, sub_eq_zero] at hid; rw [← hf, ← hs, hid, hp, mul_one]

theorem ellipseGroup_unique_fixed_point {F : Type*} [Field F] [CharP F 2] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (p : F × F)
    (hfix : ∀ g ∈ ellipseSet γ, ellipseAction γ g p = p) : p = (0, 0) := by
  have h := hfix (0, 1) (by simp)
  simp only [ellipseAction, zero_mul, zero_add, one_mul] at h
  have hfst : p.2 = p.1 := congrArg Prod.fst h
  have hsnd : p.1 + γ * p.2 = p.2 := by simpa using congrArg Prod.snd h
  have hγ0 : γ ≠ 0 := fun h0 ↦ quad_ne_zero_of_irreducible hγ 1
    (by rw [h0]; simpa [zero_mul] using CharTwo.add_self_eq_zero (1 : F))
  have hp2 : p.2 = 0 := by
    have hp_eq : p.2 + γ * p.2 = p.2 := by rwa [← hfst] at hsnd
    have hsum0 : γ * p.2 = 0 := by
      calc γ * p.2 = p.2 + (p.2 + γ * p.2) := (CharTwo.add_cancel_left p.2 (γ * p.2)).symm
        _ = p.2 + p.2 := by rw [hp_eq]
        _ = 0 := CharTwo.add_self_eq_zero p.2
    exact (mul_eq_zero.mp hsum0).resolve_left hγ0
  exact Prod.ext (hfst.symm.trans hp2) hp2

/-- Transitivity of `ellipseAction` on every nonzero level set
`{(x, y) | x ^ 2 + γ * x * y + y ^ 2 = s}` (`s ≠ 0`). -/
theorem ellipseGroup_levelSet_orbit {F : Type*} [Field F] [CharP F 2] {γ : F}
    (s : F) (hs : s ≠ 0) :
    ∀ p q : F × F, p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2 = s →
      q.1 ^ 2 + γ * q.1 * q.2 + q.2 ^ 2 = s →
      ∃ g ∈ ellipseSet γ, ellipseAction γ g p = q := by
  intro p q hp hq
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  let pinv : F × F := (p.1 + γ * p.2, p.2); let raw : F × F := ellipseAction γ q pinv
  let g : F × F := (s⁻¹ * raw.1, s⁻¹ * raw.2)
  have hpinv : pinv.1 ^ 2 + γ * pinv.1 * pinv.2 + pinv.2 ^ 2 = s := by
    dsimp only [pinv]; rw [CharTwo.add_sq, mul_pow]
    have hid : p.1 ^ 2 + γ ^ 2 * p.2 ^ 2 + γ * (p.1 + γ * p.2) * p.2 + p.2 ^ 2 -
        (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) = 2 * (γ ^ 2 * p.2 ^ 2) := by ring
    rw [h2, zero_mul, sub_eq_zero] at hid; rw [hid, hp]
  have hraw : raw.1 ^ 2 + γ * raw.1 * raw.2 + raw.2 ^ 2 = s ^ 2 := by
    dsimp only [raw]; rw [ellipseAction_quad_mul, hq, hpinv, sq]
  refine ⟨g, ?_, ?_⟩
  · rw [mem_ellipseSet_iff]; dsimp only [g]
    calc (s⁻¹ * raw.1) ^ 2 + γ * (s⁻¹ * raw.1) * (s⁻¹ * raw.2) + (s⁻¹ * raw.2) ^ 2
        = (s⁻¹) ^ 2 * (raw.1 ^ 2 + γ * raw.1 * raw.2 + raw.2 ^ 2) := by ring
      _ = (s⁻¹) ^ 2 * s ^ 2 := by rw [hraw]
      _ = 1 := by field_simp [hs]
  · ext
    · dsimp only [ellipseAction, g, raw, pinv]
      have hid : (q.1 * (p.1 + γ * p.2) + q.2 * p.2) * p.1 +
            (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2) * p.2 =
          q.1 * (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) +
            2 * (q.2 * p.1 * p.2 + q.2 * γ * p.2 ^ 2) := by ring
      calc s⁻¹ * (q.1 * (p.1 + γ * p.2) + q.2 * p.2) * p.1 +
            s⁻¹ * (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2) * p.2
          = s⁻¹ * ((q.1 * (p.1 + γ * p.2) + q.2 * p.2) * p.1 +
              (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2) * p.2) := by ring
        _ = s⁻¹ * (q.1 * s) := by rw [hid, hp, h2, zero_mul, add_zero]
        _ = q.1 := by field_simp [hs]
    · dsimp only [ellipseAction, g, raw, pinv]
      have hid : (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2) * p.1 +
            ((q.1 * (p.1 + γ * p.2) + q.2 * p.2) +
              γ * (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2)) * p.2 =
          q.2 * (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) +
            2 * (q.1 * p.1 * p.2 + q.1 * γ * p.2 ^ 2 + q.2 * γ ^ 2 * p.2 ^ 2 +
              q.2 * γ * p.1 * p.2) := by ring
      calc s⁻¹ * (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2) * p.1 +
            (s⁻¹ * (q.1 * (p.1 + γ * p.2) + q.2 * p.2) +
              γ * (s⁻¹ * (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2))) * p.2
          = s⁻¹ * ((q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2) * p.1 +
              ((q.1 * (p.1 + γ * p.2) + q.2 * p.2) +
                γ * (q.2 * (p.1 + γ * p.2) + (q.1 + γ * q.2) * p.2)) * p.2) := by ring
        _ = s⁻¹ * (q.2 * s) := by rw [hid, hp, h2, zero_mul, add_zero]
        _ = q.2 := by field_simp [hs]

theorem ellipseGroup_zeroLevel_eq_singleton {F : Type*} [Field F] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) :
    {p : F × F | p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2 = 0} = {(0, 0)} := by
  ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hxy
    by_cases hy : y = 0
    · subst hy; simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), sq_eq_zero_iff] at hxy
      exact ⟨hxy, rfl⟩
    · exfalso; apply quad_ne_zero_of_irreducible hγ (x / y)
      have hmul : y ^ 2 * ((x / y) ^ 2 + γ * (x / y) + 1) = x ^ 2 + γ * x * y + y ^ 2 := by
        field_simp [hy]
      exact (mul_eq_zero.mp (hmul.trans hxy)).resolve_left (pow_ne_zero 2 hy)
  · rintro ⟨rfl, rfl⟩; ring

/-- Cyclic structure of `G_H` and `G_E`:
* For `hyperbolaSet F`, the group of matrices is isomorphic to `Fˣ` (cyclic of order `q - 1`).
* For `ellipseSet γ`, let `K = AdjoinRoot (X ^ 2 + C γ * X + 1 : F[X])` ($\mathbb{F}_{q^2}$);
  the map `(a, b) ↦ a + b * δ` injects `ellipseSet γ` onto `{u : K | u ^ (q + 1) = 1}` inside
  `Kˣ`, which is a cyclic subgroup of order `q + 1`. -/
noncomputable def ellipseSetToQuadExt {F : Type*} [Field F] {γ : F}
    (_hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (p : F × F) :
    AdjoinRoot (X ^ 2 + C γ * X + 1 : F[X]) :=
  algebraMap F _ p.1 + algebraMap F _ p.2 * AdjoinRoot.root (X ^ 2 + C γ * X + 1 : F[X])

/-- Definitional unfolding of `ellipseSetToQuadExt`. -/
theorem ellipseSetToQuadExt_def {F : Type*} [Field F] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (p : F × F) :
    ellipseSetToQuadExt hγ p =
      algebraMap F _ p.1 + algebraMap F _ p.2 * AdjoinRoot.root (X ^ 2 + C γ * X + 1 : F[X]) := by
  rfl

end ConicGroups

section ConicSidon

open Polynomial

private lemma isSidonSet_insert_zero_of_no_three_sum_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Set V} (hS : IsSidonSet S)
    (h3 : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → p₁ + p₂ + p₃ ≠ 0) :
    IsSidonSet (insert 0 S) := by
  have h2 : ∀ u : V, u + u = 0 := ZModModule.add_self
  have hcancel : ∀ {u v : V}, u + v = 0 → u = v := fun {u v} h ↦ by
    calc u = u + (v + v) := by rw [h2 v, add_zero]
      _ = (u + v) + v := by rw [add_assoc]
      _ = v := by rw [h, zero_add]
  have hle2 : ∀ u v : V, ¬ 3 ≤ ({u, v} : Set V).ncard := fun u v h ↦ by
    have hle : ({u, v} : Set V).ncard ≤ 2 := (Set.ncard_insert_le u {v}).trans (by simp)
    omega
  have hzero_case : ∀ {a b c : V}, a ∈ insert (0 : V) S → b ∈ insert (0 : V) S →
      c ∈ insert (0 : V) S → 3 ≤ ({0, a, b, c} : Set V).ncard → 0 + a = b + c → False := by
    intro a b c ha hb hc hcard hsum
    rw [zero_add] at hsum
    have ha0 : a ≠ 0 := fun h ↦ by
      subst h; rw [hcancel hsum.symm] at hcard
      exact hle2 0 c ((by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto :
        ({(0 : V), (0 : V), c, c} : Set V) = {0, c}) ▸ hcard)
    have hb0 : b ≠ 0 := fun h ↦ by
      subst h; rw [zero_add] at hsum; subst hsum
      exact hle2 0 a ((by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto :
        ({(0 : V), a, (0 : V), a} : Set V) = {0, a}) ▸ hcard)
    have hc0 : c ≠ 0 := fun h ↦ by
      subst h; rw [add_zero] at hsum; subst hsum
      exact hle2 0 a ((by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto :
        ({(0 : V), a, a, (0 : V)} : Set V) = {0, a}) ▸ hcard)
    have haS := (Set.mem_insert_iff.mp ha).resolve_left ha0
    have hbS := (Set.mem_insert_iff.mp hb).resolve_left hb0
    have hcS := (Set.mem_insert_iff.mp hc).resolve_left hc0
    have hab : a ≠ b := fun h ↦ by
      subst h; exact hc0 (add_left_cancel (by simpa using hsum : a + 0 = a + c)).symm
    have hac : a ≠ c := fun h ↦ by
      subst h; exact hb0 (add_right_cancel (by simpa using hsum : 0 + a = b + a)).symm
    have hbc : b ≠ c := fun h ↦ by subst h; rw [h2] at hsum; exact ha0 hsum
    exact h3 a haS b hbS c hcS hab hac hbc (by rw [add_assoc, ← hsum, h2])
  rw [isSidonSet_def]
  intro x hx y hy z hz w hw hcard3 hsum
  by_cases hx0 : x = 0
  · subst hx0; exact hzero_case hy hz hw hcard3 hsum
  · by_cases hy0 : y = 0
    · subst hy0
      have hset : ({x, (0 : V), z, w} : Set V) = {0, x, z, w} := by
        ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact hzero_case hx hz hw (hset ▸ hcard3) (by rw [add_comm x 0] at hsum; exact hsum)
    · by_cases hz0 : z = 0
      · subst hz0
        have hset : ({x, y, (0 : V), w} : Set V) = {0, w, x, y} := by
          ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        exact hzero_case hw hx hy (hset ▸ hcard3) hsum.symm
      · by_cases hw0 : w = 0
        · subst hw0
          have hset : ({x, y, z, (0 : V)} : Set V) = {0, z, x, y} := by
            ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact hzero_case hz hx hy (hset ▸ hcard3)
            (by rw [add_comm z 0] at hsum; exact hsum.symm)
        · exact (isSidonSet_def _).mp hS ((Set.mem_insert_iff.mp hx).resolve_left hx0)
            ((Set.mem_insert_iff.mp hy).resolve_left hy0)
            ((Set.mem_insert_iff.mp hz).resolve_left hz0)
            ((Set.mem_insert_iff.mp hw).resolve_left hw0) hcard3 hsum

/-- For every finite field `F` of characteristic `2`, `hyperbolaSet F` is a Sidon set in
`F × F`. -/
theorem isSidonSet_hyperbolaSet {F : Type*} [Field F] [Finite F] [CharP F 2] :
    IsSidonSet (hyperbolaSet F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Module (ZMod 2) (F × F) := (ZMod.algebra (F × F) 2).toModule
  rw [isSidonSet_iff_isThinSidonSet_two, isThinSidonSet_iff]
  refine ⟨by decide, fun ⟨a, b⟩ hab ↦ ?_⟩
  let S : Finset (F × F) := Finset.univ.filter fun p : F × F ↦
    p ∈ hyperbolaSet F ∧ ∃ q ∈ hyperbolaSet F, q + (a, b) = p
  have hcoe : (S : Set (F × F)) =
      hyperbolaSet F ∩ ((· + (a, b)) '' hyperbolaSet F) := by
    ext ⟨x, y⟩
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_image, mem_hyperbolaSet_iff]
  rw [← hcoe, Set.ncard_coe_finset]
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun ha0 ↦ hab (Prod.ext ha0 rfl)
    have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hmem
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_hyperbolaSet_iff] at hmem
      rcases hmem with ⟨hxy, ⟨x', y'⟩, hx'y', hsum⟩
      have hx' : x' + a = x := congrArg Prod.fst hsum
      have hy' : y' + 0 = y := congrArg Prod.snd hsum
      rw [add_zero] at hy'; subst hy'
      have hy0 : y' ≠ 0 := right_ne_zero_of_mul (hxy ▸ one_ne_zero)
      have hx_eq : x' = x := by
        calc x' = (x' * y') / y' := (mul_div_cancel_right₀ _ hy0).symm
          _ = 1 / y' := by rw [hx'y']
          _ = (x * y') / y' := by rw [hxy]
          _ = x := mul_div_cancel_right₀ _ hy0
      rw [hx_eq] at hx'
      exact ha (add_left_cancel (by simpa using hx' : x + a = x + 0))
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · by_cases ha : a = 0
    · subst ha
      have hemp : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨x, y⟩ hmem
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_hyperbolaSet_iff] at hmem
        rcases hmem with ⟨hxy, ⟨x', y'⟩, hx'y', hsum⟩
        have hx' : x' + 0 = x := congrArg Prod.fst hsum
        have hy' : y' + b = y := congrArg Prod.snd hsum
        rw [add_zero] at hx'; subst hx'
        have hx0 : x' ≠ 0 := left_ne_zero_of_mul (hxy ▸ one_ne_zero)
        have hy_eq : y' = y := by
          calc y' = (x' * y') / x' := by rw [mul_comm]; exact (mul_div_cancel_right₀ _ hx0).symm
            _ = 1 / x' := by rw [hx'y']
            _ = (x' * y) / x' := by rw [hxy]
            _ = y := by rw [mul_comm]; exact mul_div_cancel_right₀ _ hx0
        rw [hy_eq] at hy'
        exact hb (add_left_cancel (by simpa using hy' : y + b = y + 0))
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hquad : ∀ p ∈ S, b * p.1 ^ 2 + a * b * p.1 + a = 0 := by
        rintro ⟨x, y⟩ hmem
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_hyperbolaSet_iff] at hmem
        rcases hmem with ⟨hxy, ⟨x', y'⟩, hx'y', hsum⟩
        have hx' : x' = x + a := by
          have h1 : x' + a = x := congrArg Prod.fst hsum
          exact CharTwo.eq_add_iff_add_eq.mpr h1
        have hy' : y' = y + b := by
          have h1 : y' + b = y := congrArg Prod.snd hsum
          exact CharTwo.eq_add_iff_add_eq.mpr h1
        rw [hx', hy'] at hx'y'
        have hlin : b * x + a * y + a * b = 0 := by linear_combination hx'y' - hxy
        have hmulx := congrArg (· * x) hlin; rw [zero_mul] at hmulx
        linear_combination hmulx - a * hxy
      let p : F[X] := C b * X ^ 2 + C (a * b) * X + C a
      have hp_ne : p ≠ 0 := fun h0 ↦
        hb (by simpa [p] using congrArg (fun q : F[X] ↦ q.coeff 2) h0)
      have hp_deg : p.natDegree ≤ 2 := by dsimp only [p]; compute_degree!
      have hsub : S.image Prod.fst ⊆ p.roots.toFinset := by
        intro x hx; obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def]; simpa [p] using hquad (x', y') hmem
      have hinj : (S : Set (F × F)).InjOn Prod.fst := by
        rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hfst; dsimp only at hfst; subst hfst
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_hyperbolaSet_iff] at h₁ h₂
        have hx1 : x₁ ≠ 0 := left_ne_zero_of_mul (h₁.1 ▸ one_ne_zero)
        exact Prod.ext rfl (by
          calc y₁ = (x₁ * y₁) / x₁ := by rw [mul_comm]; exact (mul_div_cancel_right₀ _ hx1).symm
            _ = 1 / x₁ := by rw [h₁.1]
            _ = (x₁ * y₂) / x₁ := by rw [h₂.1]
            _ = y₂ := by rw [mul_comm]; exact mul_div_cancel_right₀ _ hx1)
      calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ ≤ 2 := hp_deg

/-- For every finite field `F` of characteristic `2` and `γ : F` with `X ^ 2 + γ X + 1`
irreducible over `F`, `ellipseSet γ` is a Sidon set in `F × F`. -/
theorem isSidonSet_ellipseSet {F : Type*} [Field F] [Finite F] [CharP F 2] {γ : F}
    (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) :
    IsSidonSet (ellipseSet γ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Module (ZMod 2) (F × F) := (ZMod.algebra (F × F) 2).toModule
  rw [isSidonSet_iff_isThinSidonSet_two, isThinSidonSet_iff]
  refine ⟨by decide, fun ⟨a, b⟩ hab ↦ ?_⟩
  have hγ0 : γ ≠ 0 := by
    intro h0; apply quad_ne_zero_of_irreducible hγ 1
    rw [h0]; simpa [zero_mul] using CharTwo.add_self_eq_zero (1 : F)
  let S : Finset (F × F) := Finset.univ.filter fun p : F × F ↦
    p ∈ ellipseSet γ ∧ ∃ q ∈ ellipseSet γ, q + (a, b) = p
  have hcoe : (S : Set (F × F)) =
      ellipseSet γ ∩ ((· + (a, b)) '' ellipseSet γ) := by
    ext ⟨x, y⟩
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_image]
  rw [← hcoe, Set.ncard_coe_finset]
  have hlin : ∀ p ∈ S,
      γ * b * p.1 + γ * a * p.2 + (a ^ 2 + γ * a * b + b ^ 2) = 0 := by
    rintro ⟨x, y⟩ hmem
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_ellipseSet_iff] at hmem
    rcases hmem with ⟨hxy, ⟨x', y'⟩, hx'y', hsum⟩
    have hx' : x' = x + a := CharTwo.eq_add_iff_add_eq.mpr (congrArg Prod.fst hsum)
    have hy' : y' = y + b := CharTwo.eq_add_iff_add_eq.mpr (congrArg Prod.snd hsum)
    rw [hx', hy', CharTwo.add_sq, CharTwo.add_sq] at hx'y'
    have hid :
        (x ^ 2 + a ^ 2) + γ * (x + a) * (y + b) + (y ^ 2 + b ^ 2) -
          (x ^ 2 + γ * x * y + y ^ 2) =
        γ * b * x + γ * a * y + (a ^ 2 + γ * a * b + b ^ 2) := by ring
    rw [← hid, hx'y', hxy, sub_self]
  have hQab_ne : a ^ 2 + γ * a * b + b ^ 2 ≠ 0 := by
    intro h0
    have hmem0 : (a, b) ∈ ({p : F × F | p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2 = 0} : Set _) := h0
    rw [ellipseGroup_zeroLevel_eq_singleton hγ, Set.mem_singleton_iff] at hmem0
    exact hab hmem0
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext rfl hb0)
    have hx_const : ∀ p ∈ S, p.1 = b / γ := fun p hp ↦ by
      have hl := hlin p hp
      simp only [mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hl
      rw [eq_div_iff hγ0]
      have hzero : p.1 * γ + b = 0 := by
        rw [mul_comm p.1 γ]
        exact (mul_eq_zero.mp (by linear_combination hl : b * (γ * p.1 + b) = 0)).resolve_left hb
      exact CharTwo.add_eq_zero.mp hzero
    let q : F[X] := X ^ 2 + C (γ * (b / γ)) * X + C ((b / γ) ^ 2 + 1)
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      have hc2 := congrArg (fun r : F[X] ↦ r.coeff 2) h0
      simp only [q, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at hc2
      norm_num at hc2
    have hq_deg : q.natDegree ≤ 2 := by dsimp only [q]; compute_degree!
    have hsub : S.image Prod.snd ⊆ q.roots.toFinset := by
      intro y hy; obtain ⟨⟨x, y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hq_ne, IsRoot.def]
      have hxy := (Finset.mem_filter.mp hmem).2.1
      rw [mem_ellipseSet_iff, hx_const _ hmem] at hxy
      simp only [q, eval_add, eval_pow, eval_X, eval_mul, eval_C]
      calc y' ^ 2 + γ * (b / γ) * y' + ((b / γ) ^ 2 + 1)
          = ((b / γ) ^ 2 + γ * (b / γ) * y' + y' ^ 2) + 1 := by ring
        _ = 1 + 1 := by rw [hxy]
        _ = 0 := CharTwo.add_self_eq_zero 1
    have hinj : (S : Set (F × F)).InjOn Prod.snd := by
      rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hsnd; dsimp only at hsnd; subst hsnd
      exact Prod.ext ((hx_const _ h₁).trans (hx_const _ h₂).symm) rfl
    calc S.card = (S.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ 2 := hq_deg
  · have hga : γ * a ≠ 0 := mul_ne_zero hγ0 ha
    have hy_of_x : ∀ p ∈ S,
        p.2 = (γ * b * p.1 + (a ^ 2 + γ * a * b + b ^ 2)) / (γ * a) := fun p hp ↦ by
      rw [eq_div_iff hga]
      have hl : p.2 * (γ * a) + (γ * b * p.1 + (a ^ 2 + γ * a * b + b ^ 2)) = 0 := by
        linear_combination hlin p hp
      exact CharTwo.add_eq_zero.mp hl
    have hinj : (S : Set (F × F)).InjOn Prod.fst := by
      rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hfst; dsimp only at hfst; subst hfst
      exact Prod.ext rfl ((hy_of_x _ h₁).trans (hy_of_x _ h₂).symm)
    let c₀ : F := a ^ 2 + γ * a * b + b ^ 2
    let A : F := γ ^ 2 * c₀; let B : F := γ ^ 2 * a * c₀; let C₀ : F := c₀ ^ 2 + γ ^ 2 * a ^ 2
    let q : F[X] := C A * X ^ 2 + C B * X + C C₀
    have hA_ne : A ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ0) hQab_ne
    have hq_ne : q ≠ 0 := fun h0 ↦ hA_ne (by simpa [q] using congrArg (fun r : F[X] ↦ r.coeff 2) h0)
    have hq_deg : q.natDegree ≤ 2 := by dsimp only [q]; compute_degree!
    have hsub : S.image Prod.fst ⊆ q.roots.toFinset := by
      intro x hx; obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hq_ne, IsRoot.def]
      have hxy := (Finset.mem_filter.mp hmem).2.1
      rw [mem_ellipseSet_iff, hy_of_x _ hmem] at hxy
      have hmul : x' ^ 2 * (γ * a) ^ 2 + γ * x' * (γ * b * x' + c₀) * (γ * a) +
          (γ * b * x' + c₀) ^ 2 = (γ * a) ^ 2 := by
        have h' := congrArg (· * (γ * a) ^ 2) hxy
        dsimp only at h'
        calc x' ^ 2 * (γ * a) ^ 2 + γ * x' * (γ * b * x' + c₀) * (γ * a) + (γ * b * x' + c₀) ^ 2
            = (x' ^ 2 + γ * x' * ((γ * b * x' + c₀) / (γ * a)) +
                ((γ * b * x' + c₀) / (γ * a)) ^ 2) * (γ * a) ^ 2 := by field_simp [hga]
          _ = 1 * (γ * a) ^ 2 := h'
          _ = (γ * a) ^ 2 := one_mul _
      have hsq_num : (γ * b * x' + c₀) ^ 2 = γ ^ 2 * b ^ 2 * x' ^ 2 + c₀ ^ 2 := by
        rw [CharTwo.add_sq, mul_pow, mul_pow]
      rw [hsq_num] at hmul
      have hc0_eq : c₀ + a ^ 2 = γ * a * b + b ^ 2 := by
        dsimp only [c₀]
        calc a ^ 2 + γ * a * b + b ^ 2 + a ^ 2
            = (a ^ 2 + a ^ 2) + (γ * a * b + b ^ 2) := by ring
          _ = γ * a * b + b ^ 2 := by rw [CharTwo.add_self_eq_zero, zero_add]
      have hq_ev : A * x' ^ 2 + B * x' + C₀ =
          (x' ^ 2 * (γ * a) ^ 2 + γ * x' * (γ * b * x' + c₀) * (γ * a) +
            (γ ^ 2 * b ^ 2 * x' ^ 2 + c₀ ^ 2)) + (γ * a) ^ 2 := by
        dsimp only [A, B, C₀]
        have hc' : γ ^ 2 * (c₀ + a ^ 2) * x' ^ 2 + γ ^ 2 * a ^ 2 * x' ^ 2 =
            γ ^ 2 * c₀ * x' ^ 2 := by
          have h1 : γ ^ 2 * (c₀ + a ^ 2) * x' ^ 2 + γ ^ 2 * a ^ 2 * x' ^ 2 =
              γ ^ 2 * (c₀ + (a ^ 2 + a ^ 2)) * x' ^ 2 := by ring
          rw [h1, CharTwo.add_self_eq_zero, add_zero]
        calc γ ^ 2 * c₀ * x' ^ 2 + γ ^ 2 * a * c₀ * x' + (c₀ ^ 2 + γ ^ 2 * a ^ 2)
            = (γ ^ 2 * (c₀ + a ^ 2) * x' ^ 2 + γ ^ 2 * a ^ 2 * x' ^ 2) +
                γ ^ 2 * a * c₀ * x' + c₀ ^ 2 + γ ^ 2 * a ^ 2 := by rw [hc']; ring
          _ = (γ ^ 2 * (γ * a * b + b ^ 2) * x' ^ 2 + γ ^ 2 * a ^ 2 * x' ^ 2) +
                γ ^ 2 * a * c₀ * x' + c₀ ^ 2 + γ ^ 2 * a ^ 2 := by rw [hc0_eq]
          _ = (x' ^ 2 * (γ * a) ^ 2 + γ * x' * (γ * b * x' + c₀) * (γ * a) +
                (γ ^ 2 * b ^ 2 * x' ^ 2 + c₀ ^ 2)) + (γ * a) ^ 2 := by ring
      simp only [q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      rw [hq_ev, hmul, CharTwo.add_self_eq_zero]
    calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ 2 := hq_deg

private lemma not_isSidonSet_insert_zero_of_three_dvd_hyperbola
    {F : Type*} [Field F] [Fintype F] [CharP F 2] (h3 : 3 ∣ Fintype.card F - 1) :
    ¬ IsSidonSet (insert (0 : F × F) (hyperbolaSet F)) := by
  classical
  have hdvd : 3 ∣ Fintype.card Fˣ := by simpa [Fintype.card_units] using h3
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have ha3 : a ^ 3 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have ha3F : (a : F) ^ 3 = 1 := by
    have h := congrArg Units.val ha3; simpa [Units.val_pow_eq_pow_val] using h
  have ha1 : a ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ha; omega
  have ha2 : a ^ 2 ≠ 1 := fun h ↦ by
    have hd := orderOf_dvd_iff_pow_eq_one.mpr h; rw [ha] at hd; omega
  have ha_sum : (a : F) ^ 2 + (a : F) + 1 = 0 := by
    have hmul : ((a : F) - 1) * ((a : F) ^ 2 + (a : F) + 1) = 0 := by
      calc ((a : F) - 1) * ((a : F) ^ 2 + (a : F) + 1) = (a : F) ^ 3 - 1 := by ring
        _ = 0 := by rw [ha3F, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (fun h ↦ ha1 (Units.ext h)))
  have ha_inv : ((a : F))⁻¹ = (a : F) ^ 2 := by
    apply mul_left_cancel₀ a.ne_zero
    calc (a : F) * (a : F)⁻¹ = 1 := mul_inv_cancel₀ a.ne_zero
      _ = (a : F) ^ 3 := ha3F.symm
      _ = (a : F) * (a : F) ^ 2 := by ring
  have ha2_inv : ((a : F) ^ 2)⁻¹ = (a : F) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 a.ne_zero)
    calc (a : F) ^ 2 * ((a : F) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 a.ne_zero)
      _ = (a : F) ^ 3 := ha3F.symm
      _ = (a : F) ^ 2 * (a : F) := by ring
  intro hS
  let p₁ : F × F := (1, 1); let p₂ : F × F := ((a : F), (a : F)⁻¹)
  let p₃ : F × F := ((a : F) ^ 2, ((a : F) ^ 2)⁻¹)
  have hp1 : p₁ ∈ insert (0 : F × F) (hyperbolaSet F) := Set.mem_insert_of_mem _ (by simp [p₁])
  have hp2 : p₂ ∈ insert (0 : F × F) (hyperbolaSet F) := Set.mem_insert_of_mem _ (by simp [p₂])
  have hp3 : p₃ ∈ insert (0 : F × F) (hyperbolaSet F) := Set.mem_insert_of_mem _ (by simp [p₃])
  have hp0 : (0 : F × F) ∈ insert (0 : F × F) (hyperbolaSet F) := Set.mem_insert _ _
  have h12 : p₁ ≠ p₂ := fun h ↦ ha1 (Units.ext (congrArg Prod.fst h).symm)
  have h13 : p₁ ≠ p₃ := fun h ↦ ha2 (Units.ext (congrArg Prod.fst h).symm)
  have h23 : p₂ ≠ p₃ := fun h ↦ ha1 (Units.ext (by
    have h1 : (a : F) = (a : F) ^ 2 := congrArg Prod.fst h
    have h2 : (a : F) * 1 = (a : F) * (a : F) := by rw [mul_one, ← sq]; exact h1
    exact (mul_left_cancel₀ a.ne_zero h2).symm))
  have hcard : 3 ≤ ({p₁, p₂, p₃, (0 : F × F)} : Set (F × F)).ncard := by
    have hcoe : (({p₁, p₂, p₃, (0 : F × F)} : Finset (F × F)) : Set _) = {p₁, p₂, p₃, 0} := by
      simp
    rw [← hcoe, Set.ncard_coe_finset]
    have hsub : ({p₁, p₂, p₃} : Finset (F × F)) ⊆ {p₁, p₂, p₃, 0} := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hc3 : ({p₁, p₂, p₃} : Finset (F × F)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    exact hc3 ▸ Finset.card_le_card hsub
  have hsum : p₁ + p₂ = p₃ + (0 : F × F) := by
    ext <;> simp only [p₁, p₂, p₃, Prod.fst_add, Prod.snd_add, add_zero, ha_inv, ha2_inv]
    · exact CharTwo.add_eq_zero.mp (by rw [← ha_sum]; ring)
    · exact CharTwo.add_eq_zero.mp (by rw [← ha_sum]; ring)
  exact (isSidonSet_def _).mp hS hp1 hp2 hp3 hp0 hcard hsum

private lemma isSidonSet_insert_zero_hyperbolaSet_of_not_three_dvd
    {F : Type*} [Field F] [Fintype F] [CharP F 2] (h3 : ¬ 3 ∣ Fintype.card F - 1) :
    IsSidonSet (insert (0 : F × F) (hyperbolaSet F)) := by
  classical
  let _ : Module (ZMod 2) (F × F) := (ZMod.algebra (F × F) 2).toModule
  refine isSidonSet_insert_zero_of_no_three_sum_zero isSidonSet_hyperbolaSet ?_
  intro p₁ hp1 p₂ hp2 p₃ hp3 _ _ _ hadd
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  obtain ⟨g, ⟨hg, -⟩⟩ := hyperbolaGroup_acts_regularly.2 p₃ hp3 (1, 1) (by simp)
  let q₁ := hyperbolaAction g p₁; let q₂ := hyperbolaAction g p₂
  have hq1 : q₁ ∈ hyperbolaSet F := by
    rw [mem_hyperbolaSet_iff]; exact (hyperbolaAction_preserves_quad g p₁).trans hp1
  have hq2 : q₂ ∈ hyperbolaSet F := by
    rw [mem_hyperbolaSet_iff]; exact (hyperbolaAction_preserves_quad g p₂).trans hp2
  have hq_add : q₁ + q₂ + (1, 1) = (0, 0) := by
    have hlin : hyperbolaAction g (p₁ + p₂ + p₃) = q₁ + q₂ + hyperbolaAction g p₃ := by
      ext <;> simp [hyperbolaAction, q₁, q₂, mul_add]
    rw [hg, hadd] at hlin; simpa [hyperbolaAction] using hlin.symm
  have hq1_1 : q₁.1 ≠ 0 := left_ne_zero_of_mul (hq1 ▸ one_ne_zero)
  have hq2_1 : q₂.1 ≠ 0 := left_ne_zero_of_mul (hq2 ▸ one_ne_zero)
  have hfst : q₁.1 + q₂.1 + 1 = 0 := congrArg Prod.fst hq_add
  have hsnd : q₁.2 + q₂.2 + 1 = 0 := congrArg Prod.snd hq_add
  rw [eq_inv_of_mul_eq_one_right hq1, eq_inv_of_mul_eq_one_right hq2] at hsnd
  have hq2_eq : q₂.1 = q₁.1 + 1 := by
    rw [CharTwo.eq_add_iff_add_eq]
    simpa [add_assoc] using (CharTwo.add_eq_zero.mp (by rw [add_assoc] at hfst; exact hfst)).symm
  have hprod_mul : q₁.1 * q₂.1 * (q₁.1⁻¹ + q₂.1⁻¹ + 1) = 0 := by rw [hsnd, mul_zero]
  have hpoly : q₁.1 ^ 2 + q₁.1 + 1 = 0 := by
    have hne : q₁.1 + 1 ≠ 0 := hq2_eq ▸ hq2_1
    have hid : q₁.1 * (q₁.1 + 1) * (q₁.1⁻¹ + (q₁.1 + 1)⁻¹ + 1) =
        (q₁.1 ^ 2 + q₁.1 + 1) + 2 * q₁.1 := by field_simp [hq1_1, hne]; ring
    rw [← hq2_eq, hprod_mul, h2, zero_mul, add_zero] at hid; exact hid.symm
  have hcub : q₁.1 ^ 3 = 1 := by
    have hid : (q₁.1 - 1) * (q₁.1 ^ 2 + q₁.1 + 1) = q₁.1 ^ 3 - 1 := by ring
    rw [hpoly, mul_zero] at hid; exact sub_eq_zero.mp hid.symm
  have hq1_ne1 : q₁.1 ≠ 1 := fun h ↦ by
    rw [h, one_pow, CharTwo.add_self_eq_zero, zero_add] at hpoly; exact one_ne_zero hpoly
  let u : Fˣ := Units.mk0 q₁.1 hq1_1
  have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hcub)
  have hu1 : u ≠ 1 := fun h ↦ hq1_ne1 (congrArg Units.val h)
  have hord : orderOf u = 3 := by
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hu3
    have hpos := orderOf_pos u
    have hne1 : orderOf u ≠ 1 := fun h ↦ hu1 (orderOf_eq_one_iff.mp h)
    have hle : orderOf u ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    interval_cases ho : orderOf u <;> simp_all
  have hdvd_card : 3 ∣ Fintype.card Fˣ := hord ▸ orderOf_dvd_card
  exact h3 (by simpa [Fintype.card_units] using hdvd_card)

/-- `insert 0 (hyperbolaSet F)` is a Sidon set in `F × F` if and only if
`¬ 3 ∣ (hyperbolaSet F).ncard` (equivalently `¬ 3 ∣ Fintype.card F - 1`, i.e., `Odd m` when
`Fintype.card F = 2 ^ m`). -/
theorem isSidonSet_insert_zero_hyperbolaSet_iff {F : Type*} [Field F] [Finite F] [CharP F 2] :
    IsSidonSet (insert (0 : F × F) (hyperbolaSet F)) ↔ ¬ 3 ∣ (hyperbolaSet F).ncard := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [ncard_hyperbolaSet]
  exact ⟨fun h hd ↦ not_isSidonSet_insert_zero_of_three_dvd_hyperbola hd h,
    isSidonSet_insert_zero_hyperbolaSet_of_not_three_dvd⟩

@[instance_reducible]
private def ellipseGroup {F : Type*} [Field F] [CharP F 2] (γ : F) : Group (ellipseSet γ) where
  mul g₁ g₂ := ⟨ellipseMul γ g₁.1 g₂.1, ellipseMul_mem g₁.2 g₂.2⟩
  one := ⟨(1, 0), by simp⟩
  inv g := ⟨(g.1.1 + γ * g.1.2, g.1.2), by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    rw [mem_ellipseSet_iff]; have hg := g.2; rw [mem_ellipseSet_iff] at hg
    rw [CharTwo.add_sq, mul_pow]
    have hid : g.1.1 ^ 2 + γ ^ 2 * g.1.2 ^ 2 + γ * (g.1.1 + γ * g.1.2) * g.1.2 + g.1.2 ^ 2 -
        (g.1.1 ^ 2 + γ * g.1.1 * g.1.2 + g.1.2 ^ 2) = 2 * (γ ^ 2 * g.1.2 ^ 2) := by ring
    rw [h2, zero_mul, sub_eq_zero] at hid; rw [hid, hg]⟩
  mul_assoc a b c := by
    apply Subtype.ext; ext
    · change (a.1.1 * b.1.1 + a.1.2 * b.1.2) * c.1.1 +
          (a.1.1 * b.1.2 + a.1.2 * b.1.1 + γ * a.1.2 * b.1.2) * c.1.2 =
        a.1.1 * (b.1.1 * c.1.1 + b.1.2 * c.1.2) +
          a.1.2 * (b.1.1 * c.1.2 + b.1.2 * c.1.1 + γ * b.1.2 * c.1.2)
      ring
    · change (a.1.1 * b.1.1 + a.1.2 * b.1.2) * c.1.2 +
          (a.1.1 * b.1.2 + a.1.2 * b.1.1 + γ * a.1.2 * b.1.2) * c.1.1 +
          γ * (a.1.1 * b.1.2 + a.1.2 * b.1.1 + γ * a.1.2 * b.1.2) * c.1.2 =
        a.1.1 * (b.1.1 * c.1.2 + b.1.2 * c.1.1 + γ * b.1.2 * c.1.2) +
          a.1.2 * (b.1.1 * c.1.1 + b.1.2 * c.1.2) +
          γ * a.1.2 * (b.1.1 * c.1.2 + b.1.2 * c.1.1 + γ * b.1.2 * c.1.2)
      ring
  one_mul a := by
    apply Subtype.ext; ext
    · change 1 * a.1.1 + 0 * a.1.2 = a.1.1; ring
    · change 1 * a.1.2 + 0 * a.1.1 + γ * 0 * a.1.2 = a.1.2; ring
  mul_one a := by
    apply Subtype.ext; ext
    · change a.1.1 * 1 + a.1.2 * 0 = a.1.1; ring
    · change a.1.1 * 0 + a.1.2 * 1 + γ * a.1.2 * 0 = a.1.2; ring
  inv_mul_cancel g := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    apply Subtype.ext; have hg := g.2; rw [mem_ellipseSet_iff] at hg; ext
    · have hid : (g.1.1 + γ * g.1.2) * g.1.1 + g.1.2 * g.1.2 -
          (g.1.1 ^ 2 + γ * g.1.1 * g.1.2 + g.1.2 ^ 2) = 0 := by ring
      change (g.1.1 + γ * g.1.2) * g.1.1 + g.1.2 * g.1.2 = 1; rw [sub_eq_zero] at hid; rw [hid, hg]
    · have hid : (g.1.1 + γ * g.1.2) * g.1.2 + g.1.2 * g.1.1 + γ * g.1.2 * g.1.2 =
          2 * (g.1.1 * g.1.2 + γ * g.1.2 ^ 2) := by ring
      change (g.1.1 + γ * g.1.2) * g.1.2 + g.1.2 * g.1.1 + γ * g.1.2 * g.1.2 = 0
      rw [hid, h2, zero_mul]

private lemma exists_three_sum_zero_ellipse_of_three_dvd {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {γ : F} (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X]))
    (h3 : 3 ∣ Fintype.card F + 1) :
    ∃ p₁ p₂ p₃ : F × F, p₁ ∈ ellipseSet γ ∧ p₂ ∈ ellipseSet γ ∧ p₃ ∈ ellipseSet γ ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = (0, 0) := by
  let _ : Group (ellipseSet γ) := ellipseGroup γ
  let _ : Fintype (ellipseSet γ) := Fintype.ofFinite (ellipseSet γ)
  have hcard : Fintype.card (ellipseSet γ) = Fintype.card F + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_ellipseSet hγ]
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 (hcard ▸ h3)
  have hg3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg1 : g ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hg; omega
  have hg2_eq : g * g = g⁻¹ := mul_right_cancel (b := g) (calc
    g * g * g = g ^ 3 := by rw [pow_succ, pow_two]
    _ = 1 := hg3
    _ = g⁻¹ * g := (inv_mul_cancel g).symm)
  let u := g.1.1; let v := g.1.2
  have hv0 : v ≠ 0 := fun hv ↦ by
    have hu2 : u ^ 2 = 1 := by
      have hgmem := g.2; rw [mem_ellipseSet_iff] at hgmem; simpa [u, v, hv] using hgmem
    have hsq : (u + 1) ^ 2 = 0 := by
      rw [CharTwo.add_sq, one_pow, hu2, CharTwo.add_self_eq_zero]
    exact hg1 (Subtype.ext (Prod.ext (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq)) hv))
  have hgv : γ * v ^ 2 = v := by
    have hsnd := congrArg (fun x : ellipseSet γ ↦ x.1.2) hg2_eq
    change u * v + v * u + γ * v * v = v at hsnd
    have h0 : u * v + v * u = 0 := by rw [mul_comm v u]; exact CharTwo.add_self_eq_zero (u * v)
    rw [h0, zero_add, mul_assoc, ← sq] at hsnd; exact hsnd
  have hgv1 : γ * v = 1 := mul_right_cancel₀ hv0 (by linear_combination hgv)
  have h_u_ne_u1 : (u, v) ≠ (u + γ * v, v) := fun h ↦ one_ne_zero (by
    have hf : u = u + γ * v := congrArg Prod.fst h
    rw [hgv1] at hf
    calc (1 : F) = u + (u + 1) := (CharTwo.add_cancel_left u 1).symm
      _ = u + u := by rw [← hf]
      _ = 0 := CharTwo.add_self_eq_zero u)
  have h_sum_zero : (1, 0) + (u, v) + (u + γ * v, v) = (0, 0) := by
    ext
    · change 1 + u + (u + γ * v) = 0
      rw [hgv1, add_assoc]
      calc 1 + (u + (u + 1)) = 1 + 1 := by rw [CharTwo.add_cancel_left]
        _ = 0 := CharTwo.add_self_eq_zero 1
    · change 0 + v + v = 0; rw [zero_add, CharTwo.add_self_eq_zero]
  refine ⟨(1, 0), (u, v), (u + γ * v, v), by simp, g.2, g⁻¹.2,
    fun h ↦ hv0 (congrArg Prod.snd h).symm, fun h ↦ hv0 (congrArg Prod.snd h).symm,
    h_u_ne_u1, h_sum_zero⟩

/-- `insert 0 (ellipseSet γ)` is a Sidon set in `F × F` if and only if
`¬ 3 ∣ (ellipseSet γ).ncard` (equivalently `¬ 3 ∣ Fintype.card F + 1`, i.e., `Even m` when
`Fintype.card F = 2 ^ m`). -/
theorem isSidonSet_insert_zero_ellipseSet_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {γ : F} (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) :
    IsSidonSet (insert (0 : F × F) (ellipseSet γ)) ↔ ¬ 3 ∣ (ellipseSet γ).ncard := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [ncard_ellipseSet hγ]
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  constructor
  · intro hS h3
    obtain ⟨p₁, p₂, p₃, hp1, hp2, hp3, h12, h13, h23, hsum⟩ :=
      exists_three_sum_zero_ellipse_of_three_dvd hγ h3
    have hcard : 3 ≤ ({p₁, p₂, p₃, (0 : F × F)} : Set (F × F)).ncard := by
      classical
      have hcoe : (({p₁, p₂, p₃, (0 : F × F)} : Finset (F × F)) : Set _) = {p₁, p₂, p₃, 0} := by
        simp
      rw [← hcoe, Set.ncard_coe_finset]
      have hsub : ({p₁, p₂, p₃} : Finset (F × F)) ⊆ {p₁, p₂, p₃, 0} := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have hc3 : ({p₁, p₂, p₃} : Finset (F × F)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      exact hc3 ▸ Finset.card_le_card hsub
    have hsum' : p₁ + p₂ = p₃ + (0 : F × F) := by
      ext
      · have hf := congrArg Prod.fst hsum; simp only [Prod.fst_add, Prod.fst_zero] at hf ⊢
        rw [add_zero]; exact CharTwo.add_eq_zero.mp hf
      · have hs := congrArg Prod.snd hsum; simp only [Prod.snd_add, Prod.snd_zero] at hs ⊢
        rw [add_zero]; exact CharTwo.add_eq_zero.mp hs
    exact (isSidonSet_def _).mp hS (Set.mem_insert_of_mem _ hp1) (Set.mem_insert_of_mem _ hp2)
      (Set.mem_insert_of_mem _ hp3) (Set.mem_insert _ _) hcard hsum'
  · intro hnot3
    let _ : Module (ZMod 2) (F × F) := (ZMod.algebra (F × F) 2).toModule
    refine isSidonSet_insert_zero_of_no_three_sum_zero (isSidonSet_ellipseSet hγ) ?_
    intro p₁ hp1 p₂ hp2 p₃ hp3 _ h13 _ hadd
    obtain ⟨g, ⟨⟨hg, hgp3⟩, -⟩⟩ := (ellipseGroup_acts_regularly (γ := γ)).2 p₃ hp3 (1, 0) (by simp)
    have hlin : ∀ a b, ellipseAction γ g (a + b) = ellipseAction γ g a + ellipseAction γ g b :=
      fun a b ↦ by ext <;> (simp only [ellipseAction, Prod.fst_add, Prod.snd_add]; ring)
    let q₁ := ellipseAction γ g p₁; let q₂ := ellipseAction γ g p₂
    have hq1 : q₁ ∈ ellipseSet γ := by
      rw [mem_ellipseSet_iff]; have hp := ellipseAction_preserves_quad γ hg p₁
      rw [mem_ellipseSet_iff] at hp1; dsimp only [q₁]; dsimp only at hp; rw [hp, hp1]
    have hq2 : q₂ ∈ ellipseSet γ := by
      rw [mem_ellipseSet_iff]; have hp := ellipseAction_preserves_quad γ hg p₂
      rw [mem_ellipseSet_iff] at hp2; dsimp only [q₂]; dsimp only at hp; rw [hp, hp2]
    have hg_inj : Function.Injective (ellipseAction γ g) := fun a b hab ↦ by
      let ginv : F × F := (g.1 + γ * g.2, g.2)
      have hinv : ∀ x, ellipseAction γ ginv (ellipseAction γ g x) = x := fun x ↦ by
        have hgq := hg; rw [mem_ellipseSet_iff] at hgq; ext
        · dsimp only [ellipseAction, ginv]
          calc (g.1 + γ * g.2) * (g.1 * x.1 + g.2 * x.2) +
                g.2 * (g.2 * x.1 + (g.1 + γ * g.2) * x.2)
              = x.1 * (g.1 ^ 2 + γ * g.1 * g.2 + g.2 ^ 2) +
                  2 * (g.1 * g.2 * x.2 + γ * g.2 ^ 2 * x.2) := by ring
            _ = x.1 := by rw [hgq, mul_one, h2, zero_mul, add_zero]
        · dsimp only [ellipseAction, ginv]
          calc g.2 * (g.1 * x.1 + g.2 * x.2) +
                ((g.1 + γ * g.2) + γ * g.2) * (g.2 * x.1 + (g.1 + γ * g.2) * x.2)
              = x.2 * (g.1 ^ 2 + γ * g.1 * g.2 + g.2 ^ 2) +
                  2 * (g.1 * g.2 * x.1 + γ * g.2 ^ 2 * x.1 +
                    γ * g.1 * g.2 * x.2 + γ ^ 2 * g.2 ^ 2 * x.2) := by ring
            _ = x.2 := by rw [hgq, mul_one, h2, zero_mul, add_zero]
      have h1 := congrArg (ellipseAction γ ginv) hab; rwa [hinv a, hinv b] at h1
    have hq1_10 : q₁ ≠ (1, 0) := fun h ↦ h13 (hg_inj (h.trans hgp3.symm))
    have hq_add : q₁ + q₂ + (1, 0) = (0, 0) := by
      have h1 := congrArg (ellipseAction γ g) hadd; rw [hlin, hlin, hgp3] at h1
      change q₁ + q₂ + (1, 0) = ellipseAction γ g (0, 0) at h1; rwa [ellipseAction_zero] at h1
    let _ : Group (ellipseSet γ) := ellipseGroup γ
    let _ : Fintype (ellipseSet γ) := Fintype.ofFinite (ellipseSet γ)
    have hcard : Fintype.card (ellipseSet γ) = Fintype.card F + 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_ellipseSet hγ]
    have hq2_eq : q₂ = (q₁.1 + 1, q₁.2) := by
      ext
      · have hf := congrArg Prod.fst hq_add; simp only [Prod.fst_add] at hf ⊢
        rw [add_assoc] at hf
        have h1 : q₂.1 + 1 = q₁.1 := (CharTwo.add_eq_zero.mp hf).symm
        calc q₂.1 = (q₂.1 + 1) + 1 := (CharTwo.add_cancel_right q₂.1 1).symm
          _ = q₁.1 + 1 := by rw [h1]
      · have hs := congrArg Prod.snd hq_add; simp only [Prod.snd_add, add_zero] at hs ⊢
        exact (CharTwo.add_eq_zero.mp hs).symm
    rw [hq2_eq, mem_ellipseSet_iff] at hq2; rw [mem_ellipseSet_iff] at hq1
    have hγq' : γ * q₁.2 = 1 := by
      have hsq : (q₁.1 + 1) ^ 2 = q₁.1 ^ 2 + 1 := by rw [CharTwo.add_sq, one_pow]
      dsimp only at hq2; rw [hsq, mul_add, mul_one] at hq2
      have hdiff : (q₁.1 ^ 2 + γ * q₁.1 * q₁.2 + q₁.2 ^ 2) + (1 + γ * q₁.2) = 1 := by
        calc (q₁.1 ^ 2 + γ * q₁.1 * q₁.2 + q₁.2 ^ 2) + (1 + γ * q₁.2)
            = q₁.1 ^ 2 + 1 + (γ * q₁.1 + γ) * q₁.2 + q₁.2 ^ 2 := by ring
          _ = 1 := by simpa [add_mul] using hq2
      rw [hq1] at hdiff
      have hsum0 : 1 + γ * q₁.2 = 0 := by
        calc 1 + γ * q₁.2 = 1 + (1 + (1 + γ * q₁.2)) := (CharTwo.add_cancel_left 1 _).symm
          _ = 1 + 1 := by rw [hdiff]
          _ = 0 := CharTwo.add_self_eq_zero 1
      exact (CharTwo.add_eq_zero.mp hsum0).symm
    let u : ellipseSet γ := ⟨q₁, hq1⟩
    have hu2_inv : u * u = u⁻¹ := by
      apply Subtype.ext; ext
      · dsimp only [ellipseMul, u]
        calc q₁.1 * q₁.1 + q₁.2 * q₁.2
            = (q₁.1 ^ 2 + γ * q₁.1 * q₁.2 + q₁.2 ^ 2) + q₁.1 * (γ * q₁.2) -
                2 * (γ * q₁.1 * q₁.2) := by ring
          _ = 1 + q₁.1 := by rw [hq1, hγq', mul_one, h2, zero_mul, sub_zero]
          _ = q₁.1 + γ * q₁.2 := by rw [hγq', add_comm]
      · dsimp only [ellipseMul, u]
        calc q₁.1 * q₁.2 + q₁.2 * q₁.1 + γ * q₁.2 * q₁.2
            = 2 * (q₁.1 * q₁.2) + (γ * q₁.2) * q₁.2 := by ring
          _ = q₁.2 := by rw [h2, zero_mul, zero_add, hγq', one_mul]
    have hu3 : u ^ 3 = 1 := by
      calc u ^ 3 = (u * u) * u := by rw [pow_succ, pow_two]
        _ = u⁻¹ * u := by rw [hu2_inv]
        _ = 1 := inv_mul_cancel u
    have hu1 : u ≠ 1 := fun h ↦ hq1_10 (congrArg Subtype.val h)
    have hord : orderOf u = 3 := by
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hu3
      have hpos := orderOf_pos u
      have hne1 : orderOf u ≠ 1 := fun h ↦ hu1 (orderOf_eq_one_iff.mp h)
      have hle : orderOf u ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      interval_cases ho : orderOf u <;> simp_all
    exact hnot3 (hcard ▸ (hord ▸ orderOf_dvd_card))

/-- Over a finite field `F` with `q = Fintype.card F` (`3 ≤ q`), `insert 0 (hyperbolaSet F)`
equals the function graph of the AES inverse map `x ↦ x ^ (q - 2)` (which agrees with `x⁻¹` for
`x ≠ 0` and `0` at `0`). -/
theorem insert_zero_hyperbolaSet_eq_functionGraph_aesInv
    {F : Type*} [Field F] [Fintype F] (hcard : 3 ≤ Fintype.card F) :
    insert (0 : F × F) (hyperbolaSet F) =
      functionGraph (fun x : F ↦ x ^ (Fintype.card F - 2)) := by
  have hpow_inv : ∀ x : F, x ^ (Fintype.card F - 2) = x⁻¹ := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp [zero_pow (by omega : Fintype.card F - 2 ≠ 0)]
    · apply mul_left_cancel₀ hx
      rw [mul_inv_cancel₀ hx, ← pow_succ']
      rw [show Fintype.card F - 2 + 1 = Fintype.card F - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one x hx
  ext ⟨x, y⟩
  simp only [Set.mem_insert_iff, mem_hyperbolaSet_iff, mem_functionGraph_iff, hpow_inv]
  constructor
  · rintro (h0 | hxy)
    · have h1 := Prod.mk.inj h0; rw [h1.1, h1.2, inv_zero]
    · exact eq_inv_of_mul_eq_one_right hxy
  · intro hy
    by_cases hx : x = 0
    · subst hx; rw [inv_zero] at hy; exact Or.inl (Prod.ext rfl hy)
    · exact Or.inr (by rw [hy, mul_inv_cancel₀ hx])

/-- Guard illustration over `ZMod 2` (`q = 2`): under Lean's totalized `ℕ`-exponent convention,
`0 ^ (2 - 2) = 0 ^ 0 = 1`, whereas `0⁻¹ = 0`, explaining the `3 ≤ Fintype.card F` domain
guard in `insert_zero_hyperbolaSet_eq_functionGraph_aesInv`. -/
theorem exists_counterexample_rem_hyperbola_q2 :
    insert (0 : ZMod 2 × ZMod 2) (hyperbolaSet (ZMod 2)) ≠
      functionGraph (fun x : ZMod 2 ↦ x ^ (Fintype.card (ZMod 2) - 2)) := by
  intro h
  have h0 : (0 : ZMod 2 × ZMod 2) ∈
      functionGraph (fun x : ZMod 2 ↦ x ^ (Fintype.card (ZMod 2) - 2)) :=
    h ▸ Set.mem_insert _ _
  simp [mem_functionGraph_iff] at h0

/-- The $\mathbb{F}_q$-linear map `ellipseSetToQuadExt hγ` from `F × F` to
`AdjoinRoot (X ^ 2 + C γ * X + 1)` sending `(x, y) ↦ x + y * δ` maps `ellipseSet γ` onto
`{u | u ^ (q + 1) = 1}`, the multiplicative cyclic subgroup of order `q + 1` in
$\mathbb{F}_{q^2}^*$. -/
theorem norm_ellipseSetToQuadExt_eq_one_iff {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {γ : F} (hγ : Irreducible (X ^ 2 + C γ * X + 1 : F[X])) (p : F × F) :
    (ellipseSetToQuadExt hγ p) ^ (Fintype.card F + 1) = 1 ↔ p ∈ ellipseSet γ := by
  classical
  let qf : F[X] := X ^ 2 + C γ * X + 1
  let _ : Fact (Irreducible qf) := ⟨hγ⟩
  let K := AdjoinRoot qf; let δ : K := AdjoinRoot.root qf
  let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hδ_eq : δ ^ 2 + algebraMap F K γ * δ + 1 = 0 := by
    have hroot : Polynomial.aeval δ qf = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [qf, δ] using hroot
  have hcard_even : ∃ k : ℕ, Fintype.card F = 2 ^ k := by
    obtain ⟨k, _, hk⟩ := FiniteField.card F 2
    exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hcard_even
  have hadd_pow : ∀ u v : K, (u + v) ^ Fintype.card F =
      u ^ Fintype.card F + v ^ Fintype.card F := by
    rw [hk]; exact fun u v ↦ add_pow_expChar_pow u v 2 k
  have hδq_root : Polynomial.aeval (δ ^ Fintype.card F) qf = 0 := by
    have hpow : (δ ^ 2) ^ Fintype.card F = (δ ^ Fintype.card F) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hγq : (algebraMap F K γ) ^ Fintype.card F = algebraMap F K γ := by
      rw [← map_pow, FiniteField.pow_card]
    have hpow_eq := congrArg (· ^ Fintype.card F) hδ_eq
    rw [zero_pow (Fintype.card_pos.ne')] at hpow_eq
    rw [hadd_pow, hadd_pow, hpow, mul_pow, hγq, one_pow] at hpow_eq
    simpa [qf] using hpow_eq
  have hδq_ne : δ ^ Fintype.card F ≠ δ := by
    intro hfix
    have hsub : ∀ a : F, (X ^ Fintype.card F - X : K[X]).IsRoot (algebraMap F K a) := fun a ↦ by
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, ← map_pow, FiniteField.pow_card, sub_self]
    have hdvd : ∏ a : F, (X - C (algebraMap F K a)) ∣ (X ^ Fintype.card F - X : K[X]) := by
      refine Finset.prod_dvd_of_coprime ?_ fun a _ ↦ dvd_iff_isRoot.mpr (hsub a)
      exact fun a _ b _ hab ↦ pairwise_coprime_X_sub_C (algebraMap F K).injective hab
    have hdeg_prod : (∏ a : F, (X - C (algebraMap F K a))).natDegree = Fintype.card F := by
      rw [natDegree_prod _ _ fun _ _ ↦ X_sub_C_ne_zero _]; simp
    have hcard1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hne_sub : (X ^ Fintype.card F - X : K[X]) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : K[X] ↦ p.coeff 1) h0
      have hc0 : (X ^ Fintype.card F : K[X]).coeff 1 - (X : K[X]).coeff 1 = 0 := by simpa using hc
      rw [coeff_X_pow, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hcard1.ne), coeff_X_one,
        zero_sub, neg_eq_zero] at hc0
      exact one_ne_zero hc0
    have hdeg_sub : (X ^ Fintype.card F - X : K[X]).natDegree = Fintype.card F := by
      have h1 : (X ^ Fintype.card F : K[X]).natDegree = Fintype.card F := natDegree_X_pow _
      have h2' : (X : K[X]).natDegree = 1 := natDegree_X
      rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
    have hassoc : Associated (∏ a : F, (X - C (algebraMap F K a)))
        (X ^ Fintype.card F - X : K[X]) := by
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h0 ↦ hne_sub (by rw [hq, h0, mul_zero])
      have hprod0 : (∏ a : F, (X - C (algebraMap F K a))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
      have hdeg_q : q.natDegree = 0 := by
        have hsum := congrArg natDegree hq
        rw [natDegree_mul hprod0 hq0, hdeg_prod, hdeg_sub] at hsum; omega
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg_q
      have hcu : IsUnit (C c) := isUnit_C.mpr (Ne.isUnit (fun h0 ↦ by
        subst h0; simp only [map_zero, mul_zero] at hq; exact hne_sub hq))
      exact ⟨hcu.unit, hq.symm⟩
    have hev : Polynomial.eval δ (∏ a : F, (X - C (algebraMap F K a))) = 0 := by
      obtain ⟨u, hu⟩ := hassoc
      have h1 : Polynomial.eval δ (X ^ Fintype.card F - X : K[X]) = 0 := by simp [hfix]
      have hmul := congrArg (Polynomial.eval δ) hu
      rw [eval_mul, h1] at hmul
      have hu_unit : Polynomial.eval δ (u : K[X]) ≠ 0 := fun h0 ↦ by
        have hu1 := congrArg (Polynomial.eval δ) u.mul_inv
        rw [eval_mul, h0, zero_mul, eval_one] at hu1; exact zero_ne_one hu1
      exact (mul_eq_zero.mp hmul).resolve_right hu_unit
    rw [eval_prod, Finset.prod_eq_zero_iff] at hev; obtain ⟨a, -, ha⟩ := hev
    have hδ_in_F : δ = algebraMap F K a := sub_eq_zero.mp (by simpa using ha)
    have ha_root : a ^ 2 + γ * a + 1 = 0 := by
      apply (algebraMap F K).injective
      rw [map_zero, map_add, map_add, map_pow, map_mul, map_one, ← hδ_in_F]; exact hδ_eq
    exact quad_ne_zero_of_irreducible hγ a ha_root
  have hδq_eq : δ ^ Fintype.card F = δ + algebraMap F K γ := by
    have hfac : qf.map (algebraMap F K) = (X - C δ) * (X - C (δ + algebraMap F K γ)) := by
      have hδ_poly : C δ ^ 2 + C (algebraMap F K γ) * C δ + 1 = (0 : K[X]) := by
        rw [← C_pow, ← C_mul, ← C_add, ← C_1, ← C_add, hδ_eq, C_0]
      have hconst : C δ * C (δ + algebraMap F K γ) = (1 : K[X]) := by
        rw [C_add, mul_add, ← sq, mul_comm (C δ) (C (algebraMap F K γ)),
          CharTwo.add_eq_zero.mp hδ_poly]
      have hmid : C δ + C (δ + algebraMap F K γ) = C (algebraMap F K γ) := by
        rw [C_add, CharTwo.add_cancel_left]
      have hsub1 : (X ^ 2 + C (algebraMap F K γ) * X + 1) =
          (X - C δ) * (X - C (δ + algebraMap F K γ)) := by
        calc X ^ 2 + C (algebraMap F K γ) * X + 1
            = X ^ 2 + (C δ + C (δ + algebraMap F K γ)) * X +
                C δ * C (δ + algebraMap F K γ) := by rw [hmid, hconst]
          _ = (X + C δ) * (X + C (δ + algebraMap F K γ)) := by ring
          _ = (X - C δ) * (X - C (δ + algebraMap F K γ)) := by
              rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]
      simpa [qf] using hsub1
    have hev := congrArg (Polynomial.eval (δ ^ Fintype.card F)) hfac
    have hlhs : Polynomial.eval (δ ^ Fintype.card F) (qf.map (algebraMap F K)) = 0 := by
      rwa [Polynomial.eval_map_algebraMap]
    rw [hlhs, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, eq_comm, mul_eq_zero] at hev
    rcases hev with h1 | h2
    · exact (hδq_ne (sub_eq_zero.mp h1)).elim
    · exact sub_eq_zero.mp h2
  have hpow_q : (ellipseSetToQuadExt hγ p) ^ Fintype.card F =
      algebraMap F K p.1 + algebraMap F K p.2 * (δ + algebraMap F K γ) := by
    change (algebraMap F K p.1 + algebraMap F K p.2 * δ) ^ Fintype.card F = _
    rw [hadd_pow, mul_pow, ← map_pow, ← map_pow, FiniteField.pow_card, FiniteField.pow_card,
      hδq_eq]
  have hu_pow : (ellipseSetToQuadExt hγ p) ^ (Fintype.card F + 1) =
      algebraMap F K (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2) := by
    change (ellipseSetToQuadExt hγ p) ^ (Fintype.card F) * ellipseSetToQuadExt hγ p = _
    rw [hpow_q]; change (algebraMap F K p.1 + algebraMap F K p.2 * (δ + algebraMap F K γ)) *
        (algebraMap F K p.1 + algebraMap F K p.2 * δ) =
      algebraMap F K (p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2)
    have hδ_quad : δ * (δ + algebraMap F K γ) = 1 := by
      have h0 : δ ^ 2 + algebraMap F K γ * δ = 1 :=
        CharTwo.add_eq_zero.mp (by simpa [add_assoc] using hδ_eq)
      calc δ * (δ + algebraMap F K γ) = δ ^ 2 + algebraMap F K γ * δ := by ring
        _ = 1 := h0
    have h2ab : (2 : K) * (algebraMap F K p.1 * algebraMap F K p.2 * δ) = 0 := by rw [h2K, zero_mul]
    rw [map_add, map_add, map_pow, map_pow, map_mul, map_mul]
    calc (algebraMap F K p.1 + algebraMap F K p.2 * (δ + algebraMap F K γ)) *
          (algebraMap F K p.1 + algebraMap F K p.2 * δ)
        = algebraMap F K p.1 ^ 2 + algebraMap F K γ * algebraMap F K p.1 * algebraMap F K p.2 +
            algebraMap F K p.2 ^ 2 * (δ * (δ + algebraMap F K γ)) +
            2 * (algebraMap F K p.1 * algebraMap F K p.2 * δ) := by ring
      _ = algebraMap F K p.1 ^ 2 + algebraMap F K γ * algebraMap F K p.1 * algebraMap F K p.2 +
            algebraMap F K p.2 ^ 2 := by rw [hδ_quad, mul_one, h2ab, add_zero]
  rw [hu_pow, ← map_one (algebraMap F K), (algebraMap F K).injective.eq_iff, mem_ellipseSet_iff]

end ConicSidon
end Papers.arxiv_2212_05887
