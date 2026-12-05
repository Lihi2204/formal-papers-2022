module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.SemilinearActions

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Trace.Basic

/-!
# Section 2 Preliminaries: Adjoint Linear Sets and Subspace Equivalences

Formalization of the adjoint linear set lemma (`le:LS_adjoint`), subspace-to-set implication
(`lem:subeq_seteq`), and the line-179 converse separation (`not_gammaEquiv_frobPow_one`) from
Section 2 (`main.tex` lines 158--180) of Wei Tang and Yue Zhou, *Equivalence and automorphism
groups of two families of maximum scattered linear sets* (`arXiv:2212.13037`).

## Main declarations

* `Papers.arxiv_2212_13037.finrank_ker_qPolyEval_adjoint_sub` and
  `Papers.arxiv_2212_13037.card_fiber_qPolyEval_eq_adjoint` (`le:LS_adjoint`):
  equal fiber multiplicities `# {x ∈ E* : f(x)/x = b} = # {y ∈ E* : f̂(y)/y = b}`, and
  `qLinearSet E (qPolyEval F (qAdjointCoeffs F c)) = qLinearSet E (qPolyEval F c)`.
* `Papers.arxiv_2212_13037.pglEquiv_of_gammaEquiv` (`lem:subeq_seteq`):
  `ΓL`-equivalence of graph subspaces implies `PΓL`-equivalence of linear sets.
* `Papers.arxiv_2212_13037.not_gammaEquiv_id_frobeniusPow_counterexample`:
  converse separation `L_{x^q} = L_{x^{q^s}}` while `U_{x^q}` and `U_{x^{q^s}}` are not
  `ΓL`-equivalent (`main.tex` line 179).

## Formalization Notes

* `main.tex` line 174: `U_f` written with `x ∈ F_{q^n}^*` instead of `x ∈ F_{q^n}`.

## Source correspondence

* `main.tex` lines 158--180: Lemmas `le:LS_adjoint`, `lem:subeq_seteq`, and the line-179 converse
  separation remark.
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators

/-! ### 1. Adjoint $q$-Polynomials and Fiber Equicardinality (`le:LS_adjoint`) -/

section AdjointLinearSet

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma algebraMap_trace_self_ne_zero :
    (Algebra.traceForm F E).Nondegenerate := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have _ : Algebra.IsSeparable F E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact traceForm_nondegenerate F E

/-- Equal kernel dimensions $\dim_F \ker(f - b \cdot \mathrm{id}) =
\dim_F \ker(\hat{f} - b \cdot \mathrm{id})$ for $b \in E$ (`le:LS_adjoint`, line 158). -/
theorem finrank_ker_qPolyEval_adjoint_sub
    (c : Fin (Module.finrank F E) → E) (b : E) :
    Module.finrank F (LinearMap.ker (qPolyEval F c - b • (LinearMap.id : E →ₗ[F] E))) =
      Module.finrank F
        (LinearMap.ker (qPolyEval F (qAdjointCoeffs F c) - b • (LinearMap.id : E →ₗ[F] E))) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let B := Algebra.traceForm F E
  have hB : B.Nondegenerate := algebraMap_trace_self_ne_zero
  let φ : E ≃ₗ[F] Module.Dual F E := B.toDual hB
  let f₁ : E →ₗ[F] E := qPolyEval F c - b • LinearMap.id
  let f₂ : E →ₗ[F] E := qPolyEval F (qAdjointCoeffs F c) - b • LinearMap.id
  have hadj : f₂.dualMap.comp φ.toLinearMap = φ.toLinearMap.comp f₁ := by
    ext y z
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.dualMap_apply, φ, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply,
      B, f₁, f₂, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      map_sub]
    rw [← trace_mul_qPolyEval_eq F c z y]
    exact congrArg₂ (· - ·)
      (congrArg (Algebra.trace F E) (by ring))
      (congrArg (Algebra.trace F E) (by ring))
  have hker_eq : (LinearMap.ker f₂.dualMap).comap φ.toLinearMap = LinearMap.ker f₁ := by
    ext z
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_coe]
    have hpt := congrFun (congrArg DFunLike.coe hadj) z
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hpt
    rw [hpt]
    exact ⟨fun h ↦ φ.injective (h.trans (map_zero φ).symm), fun h ↦ by rw [h, map_zero]⟩
  have hrank :
      Module.finrank F (LinearMap.ker f₁) = Module.finrank F (LinearMap.ker f₂.dualMap) := by
    rw [← hker_eq]
    have heqv : ((LinearMap.ker f₂.dualMap).comap φ.toLinearMap) ≃ₗ[F]
        LinearMap.ker f₂.dualMap :=
      { toFun := fun x ↦ ⟨φ x.1, x.2⟩
        invFun := fun y ↦ ⟨φ.symm y.1, by simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
        map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul φ r x.1) }
    exact heqv.finrank_eq
  have hker_dual :
      Module.finrank F (LinearMap.ker f₂.dualMap) = Module.finrank F (LinearMap.ker f₂) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f₂.dualMap
    have h2 := LinearMap.finrank_range_add_finrank_ker f₂
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h1
    omega
  rw [hrank, hker_dual]

/-- Fiber equicardinality (`le:LS_adjoint`, line 162): for any $b \in E$,
`#{x ∈ E* : f(x)/x = b} = #{y ∈ E* : f̂(y)/y = b}`. -/
theorem card_fiber_qPolyEval_eq_adjoint
    (c : Fin (Module.finrank F E) → E) (b : E) :
    Nat.card {x : Eˣ // qPolyEval F c x / (x : E) = b} =
      Nat.card {y : Eˣ // qPolyEval F (qAdjointCoeffs F c) y / (y : E) = b} := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have heq : ∀ (f : E →ₗ[F] E),
      {x : Eˣ // f x / (x : E) = b} ≃
        {x : LinearMap.ker (f - b • (LinearMap.id : E →ₗ[F] E)) // x.1 ≠ 0} :=
    fun f ↦
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨⟨x, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              smul_eq_mul, sub_eq_zero, ← hx, div_mul_cancel₀ _ x.ne_zero]⟩, x.ne_zero⟩
        invFun := fun ⟨⟨x, hx⟩, hx0⟩ ↦
          ⟨Units.mk0 x hx0, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              smul_eq_mul, sub_eq_zero] at hx
            rw [Units.val_mk0, hx, mul_div_cancel_right₀ _ hx0]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Units.ext rfl)
        right_inv := fun ⟨⟨x, _⟩, _⟩ ↦ rfl }
  have hsub : ∀ (K : Submodule F E),
      Nat.card {x : K // x.1 ≠ 0} = Nat.card F ^ Module.finrank F K - 1 := by
    intro K
    classical
    let _ := Fintype.ofFinite K
    have h1 : Nat.card {x : K // x.1 ≠ 0} + 1 = Nat.card K := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hsub_eq : {x : K // x.1 ≠ 0} ≃ {x : K // x ≠ 0} :=
        Equiv.subtypeEquivRight fun x ↦
          ⟨fun h h0 ↦ h (congrArg Subtype.val h0), fun h h0 ↦ h (Subtype.ext h0)⟩
      rw [Fintype.card_congr hsub_eq, Fintype.card_subtype_compl,
        show Fintype.card {x : K // x = 0} = 1 from Fintype.card_unique]
      exact Nat.sub_add_cancel Fintype.card_pos
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K)] at h1
    omega
  rw [Nat.card_congr (heq (qPolyEval F c)), Nat.card_congr (heq (qPolyEval F (qAdjointCoeffs F c))),
    hsub, hsub, finrank_ker_qPolyEval_adjoint_sub c b]

/-- Slope-set equality between `qPolyEval F c` and its adjoint
`qPolyEval F (qAdjointCoeffs F c)`. -/
@[simp]
theorem slopeSet_qPolyEval_adjoint (c : Fin (Module.finrank F E) → E) :
    slopeSet (qPolyEval F (qAdjointCoeffs F c)) = slopeSet (qPolyEval F c) := by
  ext b
  rw [mem_slopeSet_iff, mem_slopeSet_iff]
  have hiff : ∀ (f : E →ₗ[F] E),
      (∃ x : E, x ≠ 0 ∧ f x / x = b) ↔
        Nonempty {x : Eˣ // f x / (x : E) = b} := fun f ↦
    ⟨fun ⟨x, hx0, hfx⟩ ↦ ⟨⟨Units.mk0 x hx0, hfx⟩⟩,
      fun ⟨⟨x, hfx⟩⟩ ↦ ⟨x, x.ne_zero, hfx⟩⟩
  rw [hiff, hiff]
  have hcard := card_fiber_qPolyEval_eq_adjoint (F := F) c b
  constructor
  · rintro ⟨y⟩
    have hpos : 0 < Nat.card {y : Eˣ // qPolyEval F (qAdjointCoeffs F c) y / (y : E) = b} :=
      @Nat.card_pos _ ⟨y⟩ _
    rw [← hcard] at hpos
    exact Nat.card_pos_iff.mp hpos |>.1
  · rintro ⟨x⟩
    have hpos : 0 < Nat.card {x : Eˣ // qPolyEval F c x / (x : E) = b} :=
      @Nat.card_pos _ ⟨x⟩ _
    rw [hcard] at hpos
    exact Nat.card_pos_iff.mp hpos |>.1

/-- Adjoint linear set identity $L_f = L_{\hat{f}}$ (`le:LS_adjoint`, line 164). -/
@[simp]
theorem qLinearSet_qPolyEval_adjoint (c : Fin (Module.finrank F E) → E) :
    qLinearSet E (qPolyEval F (qAdjointCoeffs F c)) = qLinearSet E (qPolyEval F c) :=
  (qLinearSet_eq_iff_slopeSet_eq _ _).mpr (slopeSet_qPolyEval_adjoint c)

end AdjointLinearSet

/-! ### 2. Subspace Equivalence Implies Linear-Set Equivalence (`lem:subeq_seteq`) & Separation -/

section SubspaceToSet

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- `lem:subeq_seteq` (`main.tex` line 175): if $U_f$ and $U_g$ are
$\Gamma\mathrm{L}(2, E)$-equivalent, then $L_f$ and $L_g$ are
$\mathrm{P\Gamma L}(2, E)$-equivalent. -/
theorem pglEquiv_of_gammaEquiv {f g : E →ₗ[F] E}
    (h : gammaEquiv F (graphSubmodule F f) (graphSubmodule F g)) :
    pglEquiv (qLinearSet E f) (qLinearSet E g) := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨Matrix.mkProjectiveGammaLinear 2 E γ, ?_⟩
  rw [qLinearSet_def, qLinearSet_def, pglAct_image_linearSet, hγ]

/-- Relative version of `lem:subeq_seteq`: `galGammaEquiv` implies `galPglEquiv`. -/
theorem galPglEquiv_of_galGammaEquiv {f g : E →ₗ[F] E}
    (h : galGammaEquiv F (graphSubmodule F f) (graphSubmodule F g)) :
    galPglEquiv F (qLinearSet E f) (qLinearSet E g) := by
  obtain ⟨γ, hγ_fix, hγ⟩ := h
  refine ⟨γ, hγ_fix, ?_⟩
  rw [qLinearSet_def, qLinearSet_def, pglAct_image_linearSet, hγ]

variable (F E) in
/-- Helper for `main.tex` line 179: `qPolyEval F (Pi.single ⟨s, hs⟩ 1)` evaluates to
`x ↦ x ^ (Nat.card F ^ s)`. -/
@[expose]
noncomputable def frobPowMap {s : ℕ} (hs : s < Module.finrank F E) : E →ₗ[F] E :=
  qPolyEval F (Pi.single ⟨s, hs⟩ 1)

/-- Evaluation formula for `frobPowMap`. -/
@[simp]
theorem frobPowMap_apply {s : ℕ} (hs : s < Module.finrank F E) (x : E) :
    frobPowMap F E hs x = x ^ (Nat.card F ^ s) := by
  simp [frobPowMap, qPolyEval_apply, Pi.single_apply]

private lemma frob_geom_pow {m s : ℕ} (x : Eˣ) :
    ((∏ i ∈ Finset.range m, x ^ (Nat.card F ^ (i * s))) ^ (Nat.card F ^ s) : Eˣ) *
        (∏ i ∈ Finset.range m, x ^ (Nat.card F ^ (i * s)))⁻¹ =
      x ^ (Nat.card F ^ (m * s)) * x⁻¹ := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  induction m with
  | zero => simp
  | succ m ih =>
    set P : Eˣ := ∏ i ∈ Finset.range m, x ^ (Nat.card F ^ (i * s))
    have h1 : (P * x ^ (Nat.card F ^ (m * s))) ^ (Nat.card F ^ s) *
          (P * x ^ (Nat.card F ^ (m * s)))⁻¹ =
        (P ^ (Nat.card F ^ s) * P⁻¹) *
          (x ^ (Nat.card F ^ ((m + 1) * s)) * (x ^ (Nat.card F ^ (m * s)))⁻¹) := by
      rw [mul_pow, mul_inv, ← pow_mul, ← pow_add, show m * s + s = (m + 1) * s by ring]
      rw [mul_assoc (P ^ (Nat.card F ^ s)),
        mul_left_comm (x ^ (Nat.card F ^ ((m + 1) * s))) P⁻¹ (x ^ (Nat.card F ^ (m * s)))⁻¹,
        ← mul_assoc (P ^ (Nat.card F ^ s)) P⁻¹]
    rw [Finset.prod_range_succ]
    change (P * x ^ (Nat.card F ^ (m * s))) ^ (Nat.card F ^ s) *
        (P * x ^ (Nat.card F ^ (m * s)))⁻¹ = _
    rw [h1, ih]
    set A : Eˣ := x ^ (Nat.card F ^ (m * s))
    set B : Eˣ := x ^ (Nat.card F ^ ((m + 1) * s))
    rw [mul_assoc A x⁻¹ (B * A⁻¹), mul_comm x⁻¹ (B * A⁻¹), mul_assoc B A⁻¹ x⁻¹,
      ← mul_assoc A B (A⁻¹ * x⁻¹), mul_comm A B, mul_assoc B A (A⁻¹ * x⁻¹),
      ← mul_assoc A A⁻¹ x⁻¹, mul_inv_cancel, one_mul]

/-- `L_{x^{q^s}} = L_{x^q}` whenever `0 < s < Module.finrank F E` and `Nat.Coprime s n`. -/
theorem qLinearSet_frobPow_eq {s : ℕ} (hs_pos : 0 < s) (hs : s < Module.finrank F E)
    (hcop : Nat.Coprime s (Module.finrank F E)) :
    qLinearSet E (frobPowMap F E hs) =
      qLinearSet E (frobPowMap F E (by omega : 1 < Module.finrank F E)) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set n := Module.finrank F E
  set q := Nat.card F
  rw [qLinearSet_eq_iff_slopeSet_eq]
  ext d
  simp only [mem_slopeSet_iff, frobPowMap_apply]
  constructor
  · rintro ⟨x, hx0, rfl⟩
    let y : Eˣ := ∏ i ∈ Finset.range s, (Units.mk0 x hx0) ^ (q ^ i)
    refine ⟨(y : E), y.ne_zero, ?_⟩
    have hprod : (y ^ q : Eˣ) * y⁻¹ = (Units.mk0 x hx0) ^ (q ^ s) * (Units.mk0 x hx0)⁻¹ := by
      simpa only [mul_one, pow_one] using (frob_geom_pow (F := F) (m := s) (s := 1)
        (Units.mk0 x hx0))
    have hval := congrArg Units.val hprod
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0] at hval
    change (y : E) ^ q * (y : E)⁻¹ = x ^ (q ^ s) * x⁻¹ at hval
    change (y : E) ^ (q ^ 1) / (y : E) = x ^ (q ^ s) / x
    rw [pow_one, div_eq_mul_inv, div_eq_mul_inv, hval]
  · rintro ⟨x, hx0, rfl⟩
    obtain ⟨u, _, hu_mod⟩ : ∃ u : ℕ, 0 < u ∧ (u * s) % n = 1 % n := by
      have hn : 0 < n := Module.finrank_pos
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn1
      · refine ⟨1, one_pos, ?_⟩
        rw [← hn1, Nat.mod_one, Nat.mod_one]
      · have hgcd : Nat.gcd s n = 1 := hcop
        have hbez := Nat.gcd_eq_gcd_ab s n
        rw [hgcd, Nat.cast_one] at hbez
        set k : ℤ := Nat.gcdA s n % (n : ℤ)
        have hk0 : 0 ≤ k := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn.ne')
        have hk_lt : k < n := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hn)
        let u := if k = 0 then n else k.toNat
        have hu_pos : 0 < u := by
          dsimp [u]
          split_ifs with hz
          · exact hn
          · omega
        refine ⟨u, hu_pos, ?_⟩
        have hcong : ((u * s : ℕ) : ℤ) % (n : ℤ) = (1 : ℤ) % (n : ℤ) := by
          have hk_eq : (u : ℤ) % (n : ℤ) = Nat.gcdA s n % (n : ℤ) := by
            dsimp [u]
            split_ifs with hz
            · rw [Int.emod_self, ← hz]
            · rw [Int.ofNat_toNat, max_eq_left hk0, Int.emod_emod]
          calc ((u * s : ℕ) : ℤ) % (n : ℤ)
              = (((u : ℤ) % (n : ℤ)) * ((s : ℤ) % (n : ℤ))) % (n : ℤ) := by
                  rw [Nat.cast_mul, Int.mul_emod]
            _ = (((Nat.gcdA s n % (n : ℤ)) * ((s : ℤ) % (n : ℤ)))) % (n : ℤ) := by rw [hk_eq]
            _ = ((s : ℤ) * Nat.gcdA s n) % (n : ℤ) := by rw [← Int.mul_emod, mul_comm]
            _ = (1 + (n : ℤ) * (-Nat.gcdB s n)) % (n : ℤ) := by
                  congr 1; linarith
            _ = (1 : ℤ) % (n : ℤ) := by
                  rw [Int.add_mul_emod_self_left]
        rw [← Int.natCast_emod, ← Nat.cast_one (R := ℤ), ← Int.natCast_emod] at hcong
        exact Int.ofNat.inj hcong
    let y : Eˣ := ∏ i ∈ Finset.range u, (Units.mk0 x hx0) ^ (q ^ (i * s))
    refine ⟨(y : E), y.ne_zero, ?_⟩
    have hprod := frob_geom_pow (F := F) (m := u) (s := s) (Units.mk0 x hx0)
    have hval := congrArg Units.val hprod
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0] at hval
    change (y : E) ^ (q ^ s) * (y : E)⁻¹ = x ^ (q ^ (u * s)) * x⁻¹ at hval
    change (y : E) ^ (q ^ s) / (y : E) = x ^ (q ^ 1) / x
    rw [div_eq_mul_inv, div_eq_mul_inv, hval, pow_natCard_pow_of_mod_eq (F := F) hu_mod x,
      pow_one]

/-- Non-$\Gamma\mathrm{L}$-equivalence of `U_{x^q}` and `U_{x^{q^s}}` whenever `1 < s` and
`s + 1 < Module.finrank F E` (`main.tex` line 179). -/
theorem not_gammaEquiv_frobPow_one {s : ℕ} (hs1 : 1 < s) (hs_lt : s + 1 < Module.finrank F E) :
    ¬ gammaEquiv F (graphSubmodule F (frobPowMap F E (by omega : 1 < Module.finrank F E)))
        (graphSubmodule F (frobPowMap F E (by omega : s < Module.finrank F E))) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set n := Module.finrank F E
  set q := Nat.card F
  rintro ⟨⟨M, τ⟩, hγ⟩
  have hfn := (gammaLinearMapSubmoduleF_graphSubmodule_eq_iff M τ _ _).mp hγ
  have hconj : ∀ (k : ℕ) (hk : k < n),
      conjRingAut F τ (frobPowMap F E hk) = frobPowMap F E hk := by
    intro k hk
    ext x
    rw [conjRingAut_apply, frobPowMap_apply, map_pow, τ.apply_symm_apply, frobPowMap_apply]
  have hpoly : ∀ y : E,
      M.val 1 0 * y + M.val 1 1 * y ^ (q ^ 1) =
        (M.val 0 0 * y + M.val 0 1 * y ^ (q ^ 1)) ^ (q ^ s) := by
    intro y
    have hy := hfn y
    rw [hconj 1 (by omega), frobPowMap_apply, frobPowMap_apply] at hy
    exact hy
  have hqpow_add : ∀ a b : E, (a + b) ^ (q ^ s) = a ^ (q ^ s) + b ^ (q ^ s) := by
    intro a b
    rw [← Projectivization.qFrob_pow_apply F E s, map_add,
      Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]
  have hqpow_mul : ∀ a b : E, (a * b) ^ (q ^ s) = a ^ (q ^ s) * b ^ (q ^ s) := by
    intro a b; exact mul_pow _ _ _
  let c₁ : Fin n → E := fun i ↦
    if i.1 = 0 then M.val 1 0 else if i.1 = 1 then M.val 1 1 else 0
  let c₂ : Fin n → E := fun i ↦
    if i.1 = s then M.val 0 0 ^ (q ^ s) else if i.1 = s + 1 then M.val 0 1 ^ (q ^ s) else 0
  have hc_eq : c₁ = c₂ := by
    apply qPolyEval_injective F
    ext y
    have hy := hpoly y
    rw [hqpow_add, hqpow_mul, hqpow_mul, ← pow_mul, ← pow_add, pow_one,
      show 1 + s = s + 1 by omega] at hy
    have hL : qPolyEval F c₁ y = M.val 1 0 * y + M.val 1 1 * y ^ q := by
      rw [qPolyEval_apply]
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
      · simp [c₁, q]
      · intro i _ ⟨hi0, hi1⟩
        have h0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have h1' : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
        simp [c₁, h0', h1']
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hR : qPolyEval F c₂ y =
        M.val 0 0 ^ (q ^ s) * y ^ (q ^ s) + M.val 0 1 ^ (q ^ s) * y ^ (q ^ (s + 1)) := by
      rw [qPolyEval_apply]
      have hs1' : (⟨s, by omega⟩ : Fin n) ≠ ⟨s + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      rw [Finset.sum_eq_add ⟨s, by omega⟩ ⟨s + 1, by omega⟩ hs1']
      · simp [c₂, q]
      · intro i _ ⟨his, his1⟩
        have hs' : i.1 ≠ s := fun h ↦ his (Fin.ext h)
        have hs1'' : i.1 ≠ s + 1 := fun h ↦ his1 (Fin.ext h)
        simp [c₂, hs', hs1'']
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hL, hR]
    exact hy
  have hv0 := congrFun hc_eq ⟨0, by omega⟩
  have hv1 := congrFun hc_eq ⟨1, by omega⟩
  have hv_s := congrFun hc_eq ⟨s, by omega⟩
  have hv_s1 := congrFun hc_eq ⟨s + 1, by omega⟩
  simp only [c₁, c₂, show (0 : ℕ) ≠ s by omega, show (0 : ℕ) ≠ s + 1 by omega,
    show (1 : ℕ) ≠ s by omega, show (1 : ℕ) ≠ s + 1 by omega,
    show s ≠ 0 by omega, show s ≠ 1 by omega,
    show s + 1 ≠ 0 by omega, show s + 1 ≠ 1 by omega, show s + 1 ≠ s by omega,
    ite_true, ite_false] at hv0 hv1 hv_s hv_s1
  have hM10 : M.val 1 0 = 0 := hv0
  have hM11 : M.val 1 1 = 0 := hv1
  have hdet := gl2_det_ne_zero M
  rw [hM10, hM11, mul_zero, mul_zero, sub_self] at hdet
  exact hdet rfl

/-- Converse separation witness (`main.tex` line 179): for $F = \mathbb{F}_2$,
$E = \mathbb{F}_{2^5}$, $s = 2$, $f(x) = x^2$, and $g(x) = x^4$, we have $L_f = L_g$ while
$\neg \mathrm{gammaEquiv}\;F\;U_f\;U_g$. -/
theorem not_gammaEquiv_id_frobeniusPow_counterexample :
    ∃ (F : Type) (E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite E)
      (f g : E →ₗ[F] E),
      qLinearSet E f = qLinearSet E g ∧
        ¬ gammaEquiv F (graphSubmodule F f) (graphSubmodule F g) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfinr : Module.finrank (ZMod 2) (GaloisField 2 5) = 5 :=
    GaloisField.finrank 2 (by norm_num)
  have h1 : 1 < Module.finrank (ZMod 2) (GaloisField 2 5) := by omega
  have h2 : 2 < Module.finrank (ZMod 2) (GaloisField 2 5) := by omega
  refine ⟨ZMod 2, GaloisField 2 5, inferInstance, inferInstance, inferInstance, inferInstance,
    frobPowMap (ZMod 2) (GaloisField 2 5) h1,
    frobPowMap (ZMod 2) (GaloisField 2 5) h2, ?_, ?_⟩
  · exact (qLinearSet_frobPow_eq (F := ZMod 2) (E := GaloisField 2 5) (s := 2)
      (by omega) h2 (by rw [hfinr]; decide)).symm
  · exact not_gammaEquiv_frobPow_one (F := ZMod 2) (E := GaloisField 2 5) one_lt_two
      (by omega : 2 + 1 < Module.finrank (ZMod 2) (GaloisField 2 5))

end SubspaceToSet

end Papers.arxiv_2212_13037
