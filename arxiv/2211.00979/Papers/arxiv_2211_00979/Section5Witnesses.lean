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

public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Papers.arxiv_2211_00979.Section5
public import TauCeti.Algebra.Lie.Weights.Sl2System
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.RootSystem.RootLength
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange

import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis
import TauCeti.LinearAlgebra.RootSystem.Duality
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# Section 5 Concrete Table 1 Witnesses on `lieAlgebraBaseChange`

Non-vacuity instantiations of the repaired Table 1 results from
`Papers/arxiv_2211_00979/Section5.lean` on the concrete split complex simple Lie algebras
`TauCeti.DynkinType.lieAlgebraBaseChange t ht ℂ` across all 13 rows (types `Aₙ`, `Bₙ` long/short,
`Cₙ` long/short including rank-2 `C₂ ≅ B₂`, `Dₙ`, `G₂` long/short, `F₄` long/short, `E₆`, `E₇`,
`E₈`), proved under standard Lean axioms.

## Main declarations

* `lieAlgebraBaseChange_isSimple`, `lieAlgebraBaseChange_classifiedDynkinType_eq`:
  simplicity, finite-dimensionality, and Dynkin type identification for
  `TauCeti.DynkinType.lieAlgebraBaseChange`.
* `table1_lieAlgebraBaseChange_A`, `table1_lieAlgebraBaseChange_B_long`,
  `table1_lieAlgebraBaseChange_B_short`, `table1_lieAlgebraBaseChange_C_long`,
  `table1_lieAlgebraBaseChange_C_short`, `table1_lieAlgebraBaseChange_C_two_long`,
  `table1_lieAlgebraBaseChange_C_two_short`, `table1_lieAlgebraBaseChange_D`,
  `table1_lieAlgebraBaseChange_G2_long`, `table1_lieAlgebraBaseChange_G2_short`,
  `table1_lieAlgebraBaseChange_F4_long`, `table1_lieAlgebraBaseChange_F4_short`,
  `table1_lieAlgebraBaseChange_E6`, `table1_lieAlgebraBaseChange_E7`,
  `table1_lieAlgebraBaseChange_E8`:
  concrete non-vacuity witnesses for every row of Table 1.
-/

public section

namespace Papers.arxiv_2211_00979

open LieAlgebra LieModule

section ConcreteBaseChange

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma geck_isSimple_of_eq (t : TauCeti.DynkinType) (ht : t.Valid)
    (S : LieSubalgebra ℂ (Matrix ((t.baseChangeBase ht ℂ).support ⊕ Fin t.numRoots)
      ((t.baseChangeBase ht ℂ).support ⊕ Fin t.numRoots) ℂ))
    (hS : S = RootPairing.GeckConstruction.lieAlgebra (t.baseChangeBase ht ℂ)) :
    LieAlgebra.IsSimple ℂ S := by subst hS; infer_instance

/-- For any valid Dynkin type `t`, `t.lieAlgebraBaseChange ht ℂ` is simple. -/
theorem lieAlgebraBaseChange_isSimple (t : TauCeti.DynkinType) (ht : t.Valid) :
    LieAlgebra.IsSimple ℂ (t.lieAlgebraBaseChange ht ℂ) :=
  geck_isSimple_of_eq t ht (t.lieAlgebraBaseChange ht ℂ) (t.lieAlgebraBaseChange_def ht ℂ)

private lemma geck_exists_cartan_classifiedDynkinType (t : TauCeti.DynkinType) (ht : t.Valid)
    (S : LieSubalgebra ℂ (Matrix ((t.baseChangeBase ht ℂ).support ⊕ Fin t.numRoots)
      ((t.baseChangeBase ht ℂ).support ⊕ Fin t.numRoots) ℂ))
    (hS : S = RootPairing.GeckConstruction.lieAlgebra (t.baseChangeBase ht ℂ)) :
    ∃ (hS_simple : LieAlgebra.IsSimple ℂ S)
      (H : LieSubalgebra ℂ S) (_ : H.IsCartanSubalgebra),
      let _ := hS_simple
      ∃ b : (IsKilling.rootSystem H).Base, TauCeti.classifiedDynkinType b = t := by
  subst hS
  refine ⟨inferInstance, RootPairing.GeckConstruction.cartanSubalgebra' _, inferInstance, ?_⟩
  refine ⟨(t.baseChangeBase ht ℂ).map (RootPairing.GeckConstruction.equivRootSystem _), ?_⟩
  rw [RootPairing.Equiv.classifiedDynkinType_map]
  exact (t.hasCartanType_baseChange ht ℂ).classifiedDynkinType_eq ht

/-- For any valid Dynkin type `t`, `t.lieAlgebraBaseChange ht ℂ` is finite-dimensional and simple,
and admits a Cartan subalgebra `H` and base `b` whose classified Dynkin type equals `t`. -/
theorem lieAlgebraBaseChange_classifiedDynkinType_eq (t : TauCeti.DynkinType) (ht : t.Valid) :
    FiniteDimensional ℂ (t.lieAlgebraBaseChange ht ℂ) ∧
    ∃ (H : LieSubalgebra ℂ (t.lieAlgebraBaseChange ht ℂ)) (_ : H.IsCartanSubalgebra),
      let _ := lieAlgebraBaseChange_isSimple t ht
      ∃ b : (IsKilling.rootSystem H).Base, TauCeti.classifiedDynkinType b = t := by
  obtain ⟨_, H, hH, b, hb⟩ := geck_exists_cartan_classifiedDynkinType t ht
    (t.lieAlgebraBaseChange ht ℂ) (t.lieAlgebraBaseChange_def ht ℂ)
  exact ⟨inferInstance, H, hH, b, hb⟩

private lemma exists_long_root_witness {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base) {t : TauCeti.DynkinType}
    (ht : TauCeti.classifiedDynkinType b = t) : ∃ α : H.root, IsLongRoot (H := H) α := by
  have htv : t.Valid := ht ▸ TauCeti.valid_classifiedDynkinType b
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp
    (ht ▸ TauCeti.hasCartanType_classifiedDynkinType b)
  obtain ⟨j, hj⟩ := TauCeti.DynkinType.exists_isLongSimpleRoot htv
  exact ⟨(e.symm j).1,
    (finrank_eigenspace_coroot_simple_eq_pairingMult b htv e he _).1.mpr (by simpa using hj)⟩

private lemma exists_short_root_witness {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base) {t : TauCeti.DynkinType}
    (ht : TauCeti.classifiedDynkinType b = t) (hnsl : ¬ t.IsSimplyLaced) :
    ∃ α : H.root, ¬ IsLongRoot (H := H) α := by
  have htv : t.Valid := ht ▸ TauCeti.valid_classifiedDynkinType b
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t).mp
    (ht ▸ TauCeti.hasCartanType_classifiedDynkinType b)
  have hna : ¬ ∀ j, t.IsLongSimpleRoot j :=
    mt (TauCeti.DynkinType.forall_isLongSimpleRoot_iff_isSimplyLaced htv).mp hnsl
  push Not at hna; obtain ⟨j, hj⟩ := hna
  exact ⟨(e.symm j).1, fun hl ↦
    hj (by simpa using (finrank_eigenspace_coroot_simple_eq_pairingMult b htv e he _).1.mp hl)⟩

private lemma lieAlgebraBaseChange_table1_any (t : TauCeti.DynkinType) (ht : t.Valid)
    {P : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
      [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
      (x : Weight ℂ H L → L) (_ : TauCeti.IsSl2System x) (_ : H.root), Prop}
    (hP : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
      [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
      (b : (IsKilling.rootSystem H).Base) (_ : TauCeti.classifiedDynkinType b = t)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root), P H x hx α) :
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root), P H x hx α := by
  let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ)
  let _ : LieAlgebra.IsSimple ℂ L := lieAlgebraBaseChange_isSimple t ht
  obtain ⟨_, H, hH, b, hb⟩ := lieAlgebraBaseChange_classifiedDynkinType_eq t ht
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System ℂ H (L := L)
  obtain ⟨α, _⟩ := exists_long_root_witness b hb
  exact ⟨H, hH, x, hx, α, hP H b hb x hx α⟩

private lemma lieAlgebraBaseChange_table1_long (t : TauCeti.DynkinType) (ht : t.Valid)
    {P : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
      [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
      (x : Weight ℂ H L → L) (_ : TauCeti.IsSl2System x) (_ : H.root), Prop}
    (hP : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
      [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
      (b : (IsKilling.rootSystem H).Base) (_ : TauCeti.classifiedDynkinType b = t)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      IsLongRoot (H := H) α → P H x hx α) :
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      IsLongRoot (H := H) α ∧ P H x hx α := by
  let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ)
  let _ : LieAlgebra.IsSimple ℂ L := lieAlgebraBaseChange_isSimple t ht
  obtain ⟨_, H, hH, b, hb⟩ := lieAlgebraBaseChange_classifiedDynkinType_eq t ht
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System ℂ H (L := L)
  obtain ⟨α, hlong⟩ := exists_long_root_witness b hb
  exact ⟨H, hH, x, hx, α, hlong, hP H b hb x hx α hlong⟩

private lemma lieAlgebraBaseChange_table1_short (t : TauCeti.DynkinType) (ht : t.Valid)
    (hnsl : ¬ t.IsSimplyLaced)
    {P : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
      [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
      (x : Weight ℂ H L → L) (_ : TauCeti.IsSl2System x) (_ : H.root), Prop}
    (hP : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
      [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
      (b : (IsKilling.rootSystem H).Base) (_ : TauCeti.classifiedDynkinType b = t)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      ¬ IsLongRoot (H := H) α → P H x hx α) :
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      ¬ IsLongRoot (H := H) α ∧ P H x hx α := by
  let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ)
  let _ : LieAlgebra.IsSimple ℂ L := lieAlgebraBaseChange_isSimple t ht
  obtain ⟨_, H, hH, b, hb⟩ := lieAlgebraBaseChange_classifiedDynkinType_eq t ht
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System ℂ H (L := L)
  obtain ⟨α, hshort⟩ := exists_short_root_witness b hb hnsl
  exact ⟨H, hH, x, hx, α, hshort, hP H b hb x hx α hshort⟩

private lemma table1_ad_of_raw {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L]
    [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    {x : Weight ℂ H L → L} (hx : TauCeti.IsSl2System x) {α : H.root}
    {k₀ k₁ k₂ k₃ d : ℕ} {p : MvPolynomial (Option (Fin 3)) ℂ}
    (h : let φ := (hx.isSl2Triple α (LieSubalgebra.isNonZero_coe_root α)).toLieHom ℂ
         let k : ℕ → ℕ := fun i ↦ Module.finrank ℂ
           ((toEnd ℂ L L (IsKilling.coroot (α : Weight ℂ H L)).1).eigenspace (i : ℂ))
         (k 0 = k₀ ∧ k 1 = k₁ ∧ k 2 = k₂ ∧ k 3 = k₃) ∧ Module.finrank ℂ L = d ∧
         (let _ := LieRingModule.compLieHom L φ; let _ := LieModule.compLieHom L φ
          charPoly (SpecialLinear.sl (Fin 2) ℂ) L (SpecialLinear.sl2StandardBasis ℂ) = p)) :
    (adCorootMult H α 0 = k₀ ∧ adCorootMult H α 1 = k₁ ∧
      adCorootMult H α 2 = k₂ ∧ adCorootMult H α 3 = k₃) ∧
    Module.finrank ℂ L = d ∧ adSl2CharPoly x hx α = p := by
  simpa only [adCorootMult_apply, adSl2CharPoly_apply] using h

/-- **Concrete Table 1 witness for `Aₙ` (`1 ≤ n`)** on `lieAlgebraBaseChange`. -/
theorem table1_lieAlgebraBaseChange_A {n : ℕ} (hn : 1 ≤ n) :
    let t := TauCeti.DynkinType.A n; let ht : t.Valid := TauCeti.DynkinType.valid_A.mpr hn
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      (adCorootMult H α 0 = n ^ 2 + 2 - 2 * n ∧ adCorootMult H α 1 = 2 * n - 2 ∧
        adCorootMult H α 2 = 1 ∧ adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = n ^ 2 + 2 * n ∧
      adSl2CharPoly x hx α = MvPolynomial.X none ^ (n ^ 2 + 2 - 2 * n) *
        MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (2 * n - 2) * MvPolynomial.sl2QuadPoly (4 : ℂ) :=
  lieAlgebraBaseChange_table1_any _ _ fun _ _ b hb _ hx α ↦
    table1_ad_of_raw hx (table1_typeA b hb hx α)

/-- **Concrete Table 1 witness for `Bₙ` long root (`2 ≤ n`)**. -/
theorem table1_lieAlgebraBaseChange_B_long {n : ℕ} (hn : 2 ≤ n) :
    let t := TauCeti.DynkinType.B n; let ht : t.Valid := TauCeti.DynkinType.valid_B.mpr hn
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 2 * n ^ 2 + 10 - 7 * n ∧
        adCorootMult H α 1 = 4 * n - 6 ∧ adCorootMult H α 2 = 1 ∧ adCorootMult H α 3 = 0) ∧
      Module.finrank ℂ L = 2 * n ^ 2 + n ∧ adSl2CharPoly x hx α =
        MvPolynomial.X none ^ (2 * n ^ 2 + 10 - 7 * n) *
          MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (4 * n - 6) * MvPolynomial.sl2QuadPoly (4 : ℂ) :=
  lieAlgebraBaseChange_table1_long _ _ fun _ _ b hb _ hx _ hl ↦
    table1_ad_of_raw hx (table1_typeB_long b hb hx hl)

/-- **Concrete Table 1 witness for `Bₙ` short root (`2 ≤ n`)**. -/
theorem table1_lieAlgebraBaseChange_B_short {n : ℕ} (hn : 2 ≤ n) :
    let t := TauCeti.DynkinType.B n; let ht : t.Valid := TauCeti.DynkinType.valid_B.mpr hn
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      ¬ IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 2 * n ^ 2 + 2 - 3 * n ∧
        adCorootMult H α 1 = 0 ∧ adCorootMult H α 2 = 2 * n - 1 ∧ adCorootMult H α 3 = 0) ∧
      Module.finrank ℂ L = 2 * n ^ 2 + n ∧ adSl2CharPoly x hx α =
        MvPolynomial.X none ^ (2 * n ^ 2 + 2 - 3 * n) *
          MvPolynomial.sl2QuadPoly (4 : ℂ) ^ (2 * n - 1) :=
  lieAlgebraBaseChange_table1_short _ _ (TauCeti.DynkinType.not_isSimplyLaced_B n)
    fun _ _ b hb _ hx _ hs ↦ table1_ad_of_raw hx (table1_typeB_short b hb hx hs)

/-- **Concrete Table 1 witness for `Cₙ` long root (`3 ≤ n`)**. -/
theorem table1_lieAlgebraBaseChange_C_long {n : ℕ} (hn : 3 ≤ n) :
    let t := TauCeti.DynkinType.C n; let ht : t.Valid := TauCeti.DynkinType.valid_C.mpr hn
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 2 * n ^ 2 + 2 - 3 * n ∧
        adCorootMult H α 1 = 2 * n - 2 ∧ adCorootMult H α 2 = 1 ∧ adCorootMult H α 3 = 0) ∧
      Module.finrank ℂ L = 2 * n ^ 2 + n ∧ adSl2CharPoly x hx α =
        MvPolynomial.X none ^ (2 * n ^ 2 + 2 - 3 * n) *
          MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (2 * n - 2) * MvPolynomial.sl2QuadPoly (4 : ℂ) :=
  lieAlgebraBaseChange_table1_long _ _ fun _ _ b hb _ hx _ hl ↦
    table1_ad_of_raw hx (thm5_4_typeC_long b hb hx hl)

/-- **Concrete Table 1 witness for `Cₙ` short root (`3 ≤ n`)**. -/
theorem table1_lieAlgebraBaseChange_C_short {n : ℕ} (hn : 3 ≤ n) :
    let t := TauCeti.DynkinType.C n; let ht : t.Valid := TauCeti.DynkinType.valid_C.mpr hn
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      ¬ IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 2 * n ^ 2 + 10 - 7 * n ∧
        adCorootMult H α 1 = 4 * n - 8 ∧ adCorootMult H α 2 = 3 ∧ adCorootMult H α 3 = 0) ∧
      Module.finrank ℂ L = 2 * n ^ 2 + n ∧ adSl2CharPoly x hx α =
        MvPolynomial.X none ^ (2 * n ^ 2 + 10 - 7 * n) *
          MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (4 * n - 8) *
            MvPolynomial.sl2QuadPoly (4 : ℂ) ^ 3 :=
  lieAlgebraBaseChange_table1_short _ _ (TauCeti.DynkinType.not_isSimplyLaced_C n)
    fun _ _ b hb _ hx _ hs ↦ table1_ad_of_raw hx (thm5_4_typeC_short b hb hx hs)

/-- **Concrete Table 1 witness for rank-2 `C₂` long root (`C₂ ≅ B₂`)**. -/
theorem table1_lieAlgebraBaseChange_C_two_long :
    let t := TauCeti.DynkinType.B 2; let ht : t.Valid := TauCeti.DynkinType.valid_B.mpr le_rfl
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (b : (IsKilling.rootSystem H).Base)
      (_ : TauCeti.HasCartanType (IsKilling.rootSystem H) b (.C 2))
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 4 ∧ adCorootMult H α 1 = 2 ∧
        adCorootMult H α 2 = 1 ∧ adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = 10 ∧
      adSl2CharPoly x hx α =
        MvPolynomial.X none ^ 4 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 2 *
          MvPolynomial.sl2QuadPoly (4 : ℂ) := by
  let t := TauCeti.DynkinType.B 2; let ht : t.Valid := TauCeti.DynkinType.valid_B.mpr le_rfl
  let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
  obtain ⟨_, H, hH, b, hb⟩ := lieAlgebraBaseChange_classifiedDynkinType_eq t ht
  have hB2 : TauCeti.HasCartanType (IsKilling.rootSystem H) b (.B 2) := by
    have h := TauCeti.hasCartanType_classifiedDynkinType b
    rwa [hb] at h
  have hc : TauCeti.HasCartanType (IsKilling.rootSystem H) b (.C 2) :=
    TauCeti.hasCartanType_C_two_iff_B_two.mpr hB2
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System ℂ H (L := L)
  obtain ⟨α, hl⟩ := exists_long_root_witness b hb
  exact ⟨H, hH, b, hc, x, hx, α, hl, table1_ad_of_raw hx (thm5_4_typeC_two_long b hc hx hl)⟩

/-- **Concrete Table 1 witness for rank-2 `C₂` short root (`C₂ ≅ B₂`)**. -/
theorem table1_lieAlgebraBaseChange_C_two_short :
    let t := TauCeti.DynkinType.B 2; let ht : t.Valid := TauCeti.DynkinType.valid_B.mpr le_rfl
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (b : (IsKilling.rootSystem H).Base)
      (_ : TauCeti.HasCartanType (IsKilling.rootSystem H) b (.C 2))
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      ¬ IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 4 ∧ adCorootMult H α 1 = 0 ∧
        adCorootMult H α 2 = 3 ∧ adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = 10 ∧
      adSl2CharPoly x hx α =
        MvPolynomial.X none ^ 4 * MvPolynomial.sl2QuadPoly (4 : ℂ) ^ 3 := by
  let t := TauCeti.DynkinType.B 2; let ht : t.Valid := TauCeti.DynkinType.valid_B.mpr le_rfl
  let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
  obtain ⟨_, H, hH, b, hb⟩ := lieAlgebraBaseChange_classifiedDynkinType_eq t ht
  have hB2 : TauCeti.HasCartanType (IsKilling.rootSystem H) b (.B 2) := by
    have h := TauCeti.hasCartanType_classifiedDynkinType b
    rwa [hb] at h
  have hc : TauCeti.HasCartanType (IsKilling.rootSystem H) b (.C 2) :=
    TauCeti.hasCartanType_C_two_iff_B_two.mpr hB2
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System ℂ H (L := L)
  obtain ⟨α, hs⟩ := exists_short_root_witness b hb (TauCeti.DynkinType.not_isSimplyLaced_B 2)
  exact ⟨H, hH, b, hc, x, hx, α, hs, table1_ad_of_raw hx (thm5_4_typeC_two_short b hc hx hs)⟩

/-- **Concrete Table 1 witness for `Dₙ` (`4 ≤ n`)**. -/
theorem table1_lieAlgebraBaseChange_D {n : ℕ} (hn : 4 ≤ n) :
    let t := TauCeti.DynkinType.D n; let ht : t.Valid := TauCeti.DynkinType.valid_D.mpr hn
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      (adCorootMult H α 0 = 2 * n ^ 2 + 14 - 9 * n ∧ adCorootMult H α 1 = 4 * n - 8 ∧
        adCorootMult H α 2 = 1 ∧ adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = 2 * n ^ 2 - n ∧
      adSl2CharPoly x hx α = MvPolynomial.X none ^ (2 * n ^ 2 + 14 - 9 * n) *
        MvPolynomial.sl2QuadPoly (1 : ℂ) ^ (4 * n - 8) * MvPolynomial.sl2QuadPoly (4 : ℂ) :=
  lieAlgebraBaseChange_table1_any _ _ fun _ _ b hb _ hx α ↦
    table1_ad_of_raw hx (table1_typeD b hb hx α)

/-- **Concrete Table 1 witness for `G₂` long root**. -/
theorem table1_lieAlgebraBaseChange_G2_long :
    let t := TauCeti.DynkinType.G2; let ht : t.Valid := TauCeti.DynkinType.valid_G2
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 4 ∧ adCorootMult H α 1 = 4 ∧
        adCorootMult H α 2 = 1 ∧ adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = 14 ∧
      adSl2CharPoly x hx α = MvPolynomial.X none ^ 4 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 4 *
        MvPolynomial.sl2QuadPoly (4 : ℂ) :=
  lieAlgebraBaseChange_table1_long _ _ fun _ _ b hb _ hx _ hl ↦
    table1_ad_of_raw hx (table1_typeG2_long b hb hx hl)

/-- **Concrete Table 1 witness for `G₂` short root**. -/
theorem table1_lieAlgebraBaseChange_G2_short :
    let t := TauCeti.DynkinType.G2; let ht : t.Valid := TauCeti.DynkinType.valid_G2
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      ¬ IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 4 ∧ adCorootMult H α 1 = 2 ∧
        adCorootMult H α 2 = 1 ∧ adCorootMult H α 3 = 2) ∧ Module.finrank ℂ L = 14 ∧
      adSl2CharPoly x hx α = MvPolynomial.X none ^ 4 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 2 *
        MvPolynomial.sl2QuadPoly (4 : ℂ) * MvPolynomial.sl2QuadPoly (9 : ℂ) ^ 2 :=
  lieAlgebraBaseChange_table1_short _ _ TauCeti.DynkinType.not_isSimplyLaced_G2
    fun _ _ b hb _ hx _ hs ↦ table1_ad_of_raw hx (table1_typeG2_short b hb hx hs)

/-- **Concrete Table 1 witness for `F₄` long root**. -/
theorem table1_lieAlgebraBaseChange_F4_long :
    let t := TauCeti.DynkinType.F4; let ht : t.Valid := TauCeti.DynkinType.valid_F4
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 22 ∧ adCorootMult H α 1 = 14 ∧
        adCorootMult H α 2 = 1 ∧ adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = 52 ∧
      adSl2CharPoly x hx α = MvPolynomial.X none ^ 22 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 14 *
        MvPolynomial.sl2QuadPoly (4 : ℂ) :=
  lieAlgebraBaseChange_table1_long _ _ fun _ _ b hb _ hx _ hl ↦
    table1_ad_of_raw hx (table1_typeF4_long b hb hx hl)

/-- **Concrete Table 1 witness for `F₄` short root**. -/
theorem table1_lieAlgebraBaseChange_F4_short :
    let t := TauCeti.DynkinType.F4; let ht : t.Valid := TauCeti.DynkinType.valid_F4
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      ¬ IsLongRoot (H := H) α ∧ (adCorootMult H α 0 = 22 ∧ adCorootMult H α 1 = 8 ∧
        adCorootMult H α 2 = 7 ∧ adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = 52 ∧
      adSl2CharPoly x hx α = MvPolynomial.X none ^ 22 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 8 *
        MvPolynomial.sl2QuadPoly (4 : ℂ) ^ 7 :=
  lieAlgebraBaseChange_table1_short _ _ TauCeti.DynkinType.not_isSimplyLaced_F4
    fun _ _ b hb _ hx _ hs ↦ table1_ad_of_raw hx (table1_typeF4_short b hb hx hs)

/-- **Concrete Table 1 witness for `E₆`**. -/
theorem table1_lieAlgebraBaseChange_E6 :
    let t := TauCeti.DynkinType.E6; let ht : t.Valid := TauCeti.DynkinType.valid_E6
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      (adCorootMult H α 0 = 36 ∧ adCorootMult H α 1 = 20 ∧ adCorootMult H α 2 = 1 ∧
        adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = 78 ∧ adSl2CharPoly x hx α =
        MvPolynomial.X none ^ 36 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 20 *
          MvPolynomial.sl2QuadPoly (4 : ℂ) :=
  lieAlgebraBaseChange_table1_any _ _ fun _ _ b hb _ hx α ↦
    table1_ad_of_raw hx (table1_typeE6 b hb hx α)

/-- **Concrete Table 1 witness for `E₇`**. -/
theorem table1_lieAlgebraBaseChange_E7 :
    let t := TauCeti.DynkinType.E7; let ht : t.Valid := TauCeti.DynkinType.valid_E7
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      (adCorootMult H α 0 = 67 ∧ adCorootMult H α 1 = 32 ∧ adCorootMult H α 2 = 1 ∧
        adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = 133 ∧ adSl2CharPoly x hx α =
        MvPolynomial.X none ^ 67 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 32 *
          MvPolynomial.sl2QuadPoly (4 : ℂ) :=
  lieAlgebraBaseChange_table1_any _ _ fun _ _ b hb _ hx α ↦
    table1_ad_of_raw hx (table1_typeE7 b hb hx α)

/-- **Concrete Table 1 witness for `E₈`**. -/
theorem table1_lieAlgebraBaseChange_E8 :
    let t := TauCeti.DynkinType.E8; let ht : t.Valid := TauCeti.DynkinType.valid_E8
    let L : Type := ↥(t.lieAlgebraBaseChange ht ℂ); let _ := lieAlgebraBaseChange_isSimple t ht
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (x : Weight ℂ H L → L) (hx : TauCeti.IsSl2System x) (α : H.root),
      (adCorootMult H α 0 = 134 ∧ adCorootMult H α 1 = 56 ∧ adCorootMult H α 2 = 1 ∧
        adCorootMult H α 3 = 0) ∧ Module.finrank ℂ L = 248 ∧ adSl2CharPoly x hx α =
        MvPolynomial.X none ^ 134 * MvPolynomial.sl2QuadPoly (1 : ℂ) ^ 56 *
          MvPolynomial.sl2QuadPoly (4 : ℂ) :=
  lieAlgebraBaseChange_table1_any _ _ fun _ _ b hb _ hx α ↦
    table1_ad_of_raw hx (table1_typeE8 b hb hx α)

end ConcreteBaseChange

end Papers.arxiv_2211_00979
