module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Papers.arxiv_2203_11567.CyclicBSymbol
public import Papers.arxiv_2203_11567.Defs
public import Papers.arxiv_2203_11567.GaussianPeriods

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Shortened Griesmer Codes and Simplex Equivalence

Formalization of the strict monotonicity of the cyclic $b$-symbol weight hierarchy (`equa1`),
shortened Griesmer codes from irreducible cyclic codes with `N₁ = 1` (`short1`), and equivalence
with and counterexample to Remark 33 (`L1146-1149`) from `arXiv:2203.11567v1`.
Example 34 / Table 2 parameter instantiations live in
`Papers.arxiv_2203_11567.SimplexTableTwo`.

## Main declarations

* `Papers.arxiv_2203_11567.bSymbolMinDist_lt_succ_of_lt_finrank`,
  `Papers.arxiv_2203_11567.bSymbolMinDist_strictMonoOn`,
  `Papers.arxiv_2203_11567.bSymbolMinDist_hierarchy_cyclic`: strict monotonicity `d_1 < ... < d_K`
  and full cyclic hierarchy `d_1 < ... < d_K = ... = d_n = n`.
* `Papers.arxiv_2203_11567.card_mul_hammingNorm_irrCyclicWord`,
  `Papers.arxiv_2203_11567.n1Param_eq_one_dvd_card_sub_one`,
  `Papers.arxiv_2203_11567.hammingNorm_irrCyclicWord_of_n1Param_eq_one`,
  `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_of_n1Param_eq_one`,
  `Papers.arxiv_2203_11567.short1`: unified cyclotomic Hamming-weight formula, self-contained
  `N₁ = 1` constant Hamming and $b$-symbol weight lemmas, and Theorem 32 giving parameters
  `[(q^b - 1)Q/(q^b N), b, (q - 1)Q/(qN)]` and Griesmer equality when `N ∣ q - 1`.
* `Papers.arxiv_2203_11567.n1Param_eq_gcd_finrank_of_eq_card_sub_one`,
  `Papers.arxiv_2203_11567.irrCyclicCode_isMonomialEquivalent_simplexCode`,
  `Papers.arxiv_2203_11567.remark_simplex_counterexample`: exact characterization
  `N₁ = gcd(m, q - 1)` for `N = q - 1`, monomial equivalence with `TauCeti.simplexCode` when
  `gcd(m, q - 1) = 1`, and the `[40, 4, 24]_3 ≠ [40, 4, 27]_3` counterexample at `q = 3, m = 4`.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`):
  * Section 1, Eq (1) (, L180–182): `bSymbolMinDist_lt_succ_of_lt_finrank`,
    `bSymbolMinDist_strictMonoOn`, `bSymbolMinDist_hierarchy_cyclic`.
  * Section 5, Theorem 32 (, L1133–1145): `short1`.
  * Section 5, Remark 33 (L1146–1149): `n1Param_eq_gcd_finrank_of_eq_card_sub_one`,
    `irrCyclicCode_isMonomialEquivalent_simplexCode`, `remark_simplex_counterexample`.

## Formalization Notes

* Remark 33 (L1147) claims `C(Q, q - 1)` is the Simplex code `S(m, q)` unconditionally, omitting
  the condition `N₁ = gcd(m, q - 1) = 1`. At `q = 3, m = 4, N = 2` (`Q = 81`), `C(81, 2)` is a
  two-weight `[40, 4, 24]_3` code (weights `24` and `30`) rather than `S(4, 3)` (`[40, 4, 27]_3`)
  (`remark_simplex_counterexample`).
-/

public section

namespace Papers.arxiv_2203_11567

open Finset

/-! ### Strict monotonicity of the $b$-symbol weight hierarchy -/

section WeightHierarchy

private lemma cyclicShiftPerm_pow_apply_val' {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma cyclicShiftPerm_symm_pow_apply_val_of_le_n {n : ℕ} [NeZero n] {k : ℕ}
    (hk : k ≤ n) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n).symm ^ k) i : ℕ) = (i.1 + (n - k)) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_symm_apply_val,
      ih (Nat.le_of_succ_le hk), Nat.mod_add_mod]
    rw [show i.1 + (n - k) + (n - 1) = i.1 + (n - (k + 1)) + n by omega, Nat.add_mod_right]

private lemma exists_bSymbolWeight_eq_bSymbolMinDist' {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {n b : ℕ} {C : TauCeti.LinearCode Fq (Fin n)} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧
      TauCeti.bSymbolWeight b c = TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
    TauCeti.exists_bSymbolDist_eq_bSymbolMinDist (b := b) ⟨u, hu, 0, C.zero_mem, hu0⟩
  exact ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy,
    by rw [← TauCeti.bSymbolDist_eq_bSymbolWeight_sub, hdist]⟩

private lemma bSymbolWeight_lt_succ_of_lt {Fq : Type*} [Zero Fq] [DecidableEq Fq] {n b : ℕ}
    (hb : 1 ≤ b) {c : Fin n → Fq} (hc0 : c ≠ 0) (hwt : TauCeti.bSymbolWeight (b + 1) c < n) :
    TauCeti.bSymbolWeight b c < TauCeti.bSymbolWeight (b + 1) c := by
  rw [← card_bSymbolSupport_eq_bSymbolWeight, ← card_bSymbolSupport_eq_bSymbolWeight]
  have hsub : bSymbolSupport b c ⊆ bSymbolSupport (b + 1) c := fun i hi ↦ by
    rw [mem_bSymbolSupport] at hi ⊢; exact hi.elim fun j hj ↦ ⟨j.castSucc, hj⟩
  refine lt_of_le_of_ne (Finset.card_le_card hsub) fun heq ↦ ?_
  have hsupp_eq := Finset.eq_of_subset_of_card_le hsub heq.symm.le
  have hlt_card : (bSymbolSupport (b + 1) c).card < (Finset.univ : Finset (Fin n)).card := by
    simpa only [card_bSymbolSupport_eq_bSymbolWeight, Finset.card_univ, Fintype.card_fin] using hwt
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hnot_mem : ∀ k : ℕ, ((TauCeti.cyclicShiftPerm n).symm ^ k) i₀ ∉ bSymbolSupport b c := by
    intro k
    induction k with
    | zero => simpa using fun h ↦ hi₀ (hsub h)
    | succ k ih =>
      intro hmem
      apply (hsupp_eq ▸ ih : ((TauCeti.cyclicShiftPerm n).symm ^ k) i₀ ∉ bSymbolSupport (b + 1) c)
      rw [mem_bSymbolSupport] at hmem ⊢
      rcases hmem with ⟨j, hj⟩
      refine ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, ?_⟩
      change c (((TauCeti.cyclicShiftPerm n).symm ^ (j.1 + 1))
        (((TauCeti.cyclicShiftPerm n).symm ^ k) i₀)) ≠ 0
      rwa [← Equiv.Perm.mul_apply, ← pow_add, show j.1 + 1 + k = j.1 + (k + 1) by omega,
        pow_add, Equiv.Perm.mul_apply]
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hc0
  have hn : NeZero n := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) m.2)⟩
  let t : ℕ := (i₀.1 + (n - m.1)) % n
  have hpow : ((TauCeti.cyclicShiftPerm n) ^ t) m = i₀ := Fin.ext <| by
    rw [cyclicShiftPerm_pow_apply_val', Nat.add_mod_mod,
      show m.1 + (i₀.1 + (n - m.1)) = i₀.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
  have hid : ∀ s : ℕ, ∀ x : Fin n,
      ((TauCeti.cyclicShiftPerm n).symm ^ s) (((TauCeti.cyclicShiftPerm n) ^ s) x) = x := by
    intro s x; induction s with
    | zero => rfl
    | succ s ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
        Equiv.symm_apply_apply, ih]
  exact hnot_mem t (by rw [← hpow, hid]; exact mem_bSymbolSupport.mpr ⟨⟨0, hb⟩, by simpa using hm⟩)

/-- **Eq (1) (, `main.tex:180-182`, one-step form)**: for any linear code
`C ≤ (Fin n → Fq)` with `1 ≤ b` and `b + 1 ≤ Module.finrank Fq C`,
`d_b(C) < d_{b + 1}(C)`. -/
theorem bSymbolMinDist_lt_succ_of_lt_finrank {Fq : Type*} [Field Fq] [DecidableEq Fq] {n b : ℕ}
    {C : TauCeti.LinearCode Fq (Fin n)} (hb : 1 ≤ b) (hbK : b + 1 ≤ Module.finrank Fq C) :
    TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) <
      TauCeti.bSymbolMinDist (b + 1) (C : Set (Fin n → Fq)) := by
  have hC : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hbK; omega
  have hK_le_n : Module.finrank Fq C ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le (R := Fq) C
  have hbn : b < n := by omega
  have hn : NeZero n := ⟨by omega⟩
  obtain ⟨c, hc, hc0, hwc⟩ := exists_bSymbolWeight_eq_bSymbolMinDist' (b := b + 1) hC
  by_cases hlt : TauCeti.bSymbolWeight (b + 1) c < n
  · exact (TauCeti.bSymbolMinDist_le C.zero_mem hc hc0.symm).trans_lt <| by
      rw [TauCeti.bSymbolDist_zero_left]
      exact (bSymbolWeight_lt_succ_of_lt hb hc0 hlt).trans_eq hwc
  · have hfull : TauCeti.bSymbolMinDist (b + 1) (C : Set (Fin n → Fq)) = n := by
      have := TauCeti.bSymbolWeight_le (b + 1) c; omega
    let res : C →ₗ[Fq] (Fin b → Fq) :=
      { toFun := fun x j ↦ x.1 ⟨j.1, j.2.trans hbn⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hker_ne : LinearMap.ker res ≠ ⊥ := fun hbot ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
    obtain ⟨x, hx_ker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hx_van : ∀ j : Fin b, (x : Fin n → Fq) ⟨j.1, j.2.trans hbn⟩ = 0 :=
      fun j ↦ congrFun (LinearMap.mem_ker.mp hx_ker) j
    have hxC0 : (x : Fin n → Fq) ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
    let i₀ : Fin n := ⟨b - 1, by omega⟩
    have hi₀_not : i₀ ∉ bSymbolSupport b (x : Fin n → Fq) := by
      rw [mem_bSymbolSupport]; push Not; intro j
      have hidx : (((TauCeti.cyclicShiftPerm n).symm ^ j.1) i₀ : ℕ) = i₀.1 - j.1 := by
        rw [cyclicShiftPerm_symm_pow_apply_val_of_le_n (by omega)]
        rw [show i₀.1 + (n - j.1) = (b - 1 - j.1) + n by dsimp [i₀]; omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [show ((TauCeti.cyclicShiftPerm n).symm ^ j.1) i₀ =
        ⟨i₀.1 - j.1, by dsimp [i₀]; omega⟩ from Fin.ext hidx]
      exact hx_van ⟨i₀.1 - j.1, by dsimp [i₀]; omega⟩
    have hcard_lt : (bSymbolSupport b (x : Fin n → Fq)).card < n := by
      have hssub : bSymbolSupport b (x : Fin n → Fq) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun huniv ↦ hi₀_not (huniv ▸ Finset.mem_univ i₀)
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hssub
    calc
      TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq))
          ≤ TauCeti.bSymbolDist b 0 x.1 := TauCeti.bSymbolMinDist_le C.zero_mem x.2 hxC0.symm
      _ = (bSymbolSupport b x.1).card := by
        rw [TauCeti.bSymbolDist_zero_left, card_bSymbolSupport_eq_bSymbolWeight]
      _ < n := hcard_lt
      _ = TauCeti.bSymbolMinDist (b + 1) (C : Set (Fin n → Fq)) := hfull.symm

/-- **Eq (1) (, `main.tex:180-182`, strict monotonicity)**: for any linear code
`C ≤ (Fin n → Fq)`, `b ↦ d_b(C)` is strictly increasing on `1 ≤ b ≤ Module.finrank Fq C`. -/
theorem bSymbolMinDist_strictMonoOn {Fq : Type*} [Field Fq] [DecidableEq Fq] {n : ℕ}
    (C : TauCeti.LinearCode Fq (Fin n)) :
    StrictMonoOn (fun b ↦ TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)))
      {b : ℕ | 1 ≤ b ∧ b ≤ Module.finrank Fq C} := by
  intro a ha b hb hab
  refine Nat.le_induction (fun hk ↦ bSymbolMinDist_lt_succ_of_lt_finrank ha.1 hk)
    (fun k hk ih hk_le ↦
      (ih (by omega)).trans (bSymbolMinDist_lt_succ_of_lt_finrank (by omega) hk_le)) b hab hb.2

/-- **Full cyclic $b$-symbol weight hierarchy (, `main.tex:180-182`)**: for any
nonzero cyclic code `C ≤ (Fin n → Fq)`, `d_1(C) < d_2(C) < ... < d_K(C)` and `d_b(C) = n` for
all `K ≤ b`. -/
theorem bSymbolMinDist_hierarchy_cyclic {Fq : Type*} [Field Fq] [DecidableEq Fq] {n : ℕ}
    {C : TauCeti.LinearCode Fq (Fin n)} (hC : C ≠ ⊥) (hcyc : TauCeti.IsCyclicCode C) :
    StrictMonoOn (fun b ↦ TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)))
        {b : ℕ | 1 ≤ b ∧ b ≤ Module.finrank Fq C} ∧
      ∀ b : ℕ, Module.finrank Fq C ≤ b →
        TauCeti.bSymbolMinDist b (C : Set (Fin n → Fq)) = n :=
  ⟨bSymbolMinDist_strictMonoOn C, fun _ hb ↦ bSymbolMinDist_eq_card_of_finrank_le hC hcyc hb⟩

end WeightHierarchy

/-! ### Cyclotomic Hamming weights, `N₁ = 1` constant weights, and Theorem 32 (`short1`) -/

section Theorem20

private lemma isScalarTower_zmod_finiteField (p : ℕ) [Fact p.Prime] (Fq FQ : Type*)
    [Field Fq] [CharP Fq p] [Field FQ] [CharP FQ p] [Algebra Fq FQ] :
    @IsScalarTower (ZMod p) Fq FQ (ZMod.algebra Fq p).toSMul inferInstance
      (ZMod.algebra FQ p).toSMul := by
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  let _ : Algebra (ZMod p) FQ := ZMod.algebra FQ p
  exact IsScalarTower.of_algebraMap_eq fun x ↦ RingHom.congr_fun
    (Subsingleton.elim (algebraMap (ZMod p) FQ) ((algebraMap Fq FQ).comp (algebraMap (ZMod p) Fq)))
    x

private lemma units_map_algebraMap_range (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ]
    [Fintype FQ] [Algebra Fq FQ] {α : FQˣ} (hα : IsPrimitiveElem α) :
    (Units.map (algebraMap Fq FQ).toMonoidHom).range =
      Subgroup.zpowers (α ^ ((Fintype.card FQ - 1) / (Fintype.card Fq - 1))) := by
  classical
  set q := Fintype.card Fq; set Q := Fintype.card FQ
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hQ1_pos : 0 < Q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hdvd_q : q - 1 ∣ Q - 1 := by
    change q - 1 ∣ Fintype.card FQ - 1; rw [hcard]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 (Module.finrank Fq FQ)
  let ι : Fqˣ →* FQˣ := Units.map (algebraMap Fq FQ).toMonoidHom
  have hι_inj : Function.Injective ι :=
    fun _ _ hu ↦ Units.ext ((algebraMap Fq FQ).injective (congrArg Units.val hu))
  have hle : ι.range ≤ Subgroup.zpowers (α ^ ((Q - 1) / (q - 1))) := by
    rintro z ⟨u, rfl⟩
    obtain ⟨t, _, ht⟩ := hα.exists_pow_eq (ι u)
    have hpow_u : u ^ (q - 1) = 1 := by
      rw [show q - 1 = Fintype.card Fqˣ from (Fintype.card_units (α := Fq)).symm]
      exact pow_card_eq_one
    have hpow_z : (α ^ t) ^ (q - 1) = 1 := by rw [ht, ← map_pow, hpow_u, map_one]
    have hdvd_t : Q - 1 ∣ t * (q - 1) := by
      rw [← hα.orderOf_eq]; exact orderOf_dvd_of_pow_eq_one (by simpa [pow_mul] using hpow_z)
    obtain ⟨s, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hq1_pos
      ((Nat.div_mul_cancel hdvd_q).symm ▸ hdvd_t)
    rw [← ht, pow_mul]; exact ⟨(s : ℤ), by simp⟩
  have hcard_range : Nat.card ι.range = q - 1 := by
    let e : Fqˣ ≃ ι.range := Equiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hι_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_units]
  have hcard_zp : Nat.card (Subgroup.zpowers (α ^ ((Q - 1) / (q - 1)))) = q - 1 := by
    rw [Nat.card_zpowers, orderOf_pow, hα.orderOf_eq,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd_q), Nat.div_div_self hdvd_q hQ1_pos.ne']
  have _ : Finite (Subgroup.zpowers (α ^ ((Q - 1) / (q - 1)))) := Subtype.finite
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_range, hcard_zp])

private lemma subgroup_zpowers_n1Param_eq (Fq FQ : Type*) [Fintype Fq] [Field FQ] [Fintype FQ]
    {N : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} :
    Subgroup.zpowers (α ^ N) ⊔
        Subgroup.zpowers (α ^ ((Fintype.card FQ - 1) / (Fintype.card Fq - 1))) =
      Subgroup.zpowers (α ^ n1Param Fq FQ N) := by
  set d := (Fintype.card FQ - 1) / (Fintype.card Fq - 1); set N1 := n1Param Fq FQ N
  have h1 : N1 ∣ d := (n1Param_dvd_and_pos Fq FQ hN).2.1
  have h2 : N1 ∣ N := (n1Param_dvd_and_pos Fq FQ hN).1
  apply le_antisymm
  · refine sup_le ?_ ?_ <;> rw [Subgroup.zpowers_le]
    · obtain ⟨k, hk⟩ := h2; rw [hk, pow_mul]; exact ⟨(k : ℤ), by simp⟩
    · obtain ⟨k, hk⟩ := h1; rw [hk, pow_mul]; exact ⟨(k : ℤ), by simp⟩
  · rw [Subgroup.zpowers_le]
    have hbez : (N1 : ℤ) = d * Nat.gcdA d N + N * Nat.gcdB d N := by
      dsimp [N1]; rw [n1Param_def]; exact Nat.gcd_eq_gcd_ab d N
    have hpow : α ^ N1 = (α ^ d) ^ Nat.gcdA d N * (α ^ N) ^ Nat.gcdB d N := by
      rw [← zpow_natCast, hbez, zpow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    rw [hpow]
    exact mul_mem (Subgroup.mem_sup_right ⟨Nat.gcdA d N, rfl⟩)
      (Subgroup.mem_sup_left ⟨Nat.gcdB d N, rfl⟩)

/-- **Unified cyclotomic Hamming-weight identity**: for any primitive `α : FQˣ`, `N ∣ Q - 1`,
and `β ∈ C_i^{(N₁, Q)}` (`FQ` of prime characteristic `p`),
`q * N * hammingNorm (irrCyclicWord Fq FQ N α β) = (q - 1) * (Q - 1 - N₁ * η_i^{(N₁, Q)})`. -/
theorem card_mul_hammingNorm_irrCyclicWord (p : ℕ) [NeZero p] {Fq FQ : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [CharP FQ p] [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ}
    (hα : IsPrimitiveElem α) {i : ℕ} {β : FQ}
    (hβ : β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α i) :
    (Fintype.card Fq : ℂ) * (N : ℂ) *
        (hammingNorm (irrCyclicWord Fq FQ N α β) : ℂ) =
      ((Fintype.card Fq - 1 : ℕ) : ℂ) *
        (((Fintype.card FQ - 1 : ℕ) : ℂ) -
          (n1Param Fq FQ N : ℂ) * gaussianPeriod p FQ (n1Param Fq FQ N) α i) := by
  classical
  have hp : Fact p.Prime := ⟨CharP.char_is_prime FQ p⟩
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  let _ : Algebra (ZMod p) FQ := ZMod.algebra FQ p
  have _ : IsScalarTower (ZMod p) Fq FQ := isScalarTower_zmod_finiteField p Fq FQ
  have _ : FiniteDimensional (ZMod p) Fq := Module.Finite.of_finite
  have _ : FiniteDimensional Fq FQ := Module.Finite.of_finite
  set q := Fintype.card Fq; set Q := Fintype.card FQ
  set n := (Q - 1) / N; set N1 := n1Param Fq FQ N
  have hQ1 : N * n = Q - 1 := Nat.mul_div_cancel' hN
  have hN1_dvd_Q : N1 ∣ Q - 1 := (n1Param_dvd_and_pos Fq FQ hN).2.2.1
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hQ1_pos : 0 < Q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have htr_eq : ∀ x : FQ, FiniteField.traceAddChar p FQ x =
      FiniteField.traceAddChar p Fq (Algebra.trace Fq FQ x) := fun x ↦ by
    rw [FiniteField.traceAddChar_apply, FiniteField.traceAddChar_apply, Algebra.trace_trace]
  have hzero_count : (q : ℂ) * ((n - hammingNorm (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (n : ℂ) + ∑ t : Fin n, ∑ u : Fqˣ,
        FiniteField.traceAddChar p FQ (β * (algebraMap Fq FQ (u : Fq) * ((α : FQ) ^ N) ^ t.1)) := by
    have hcnt : n - hammingNorm (irrCyclicWord Fq FQ N α β) =
        (Finset.univ.filter fun t : Fin n ↦ irrCyclicWord Fq FQ N α β t = 0).card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun t ↦ irrCyclicWord Fq FQ N α β t = 0)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hnrm : hammingNorm (irrCyclicWord Fq FQ N α β) =
          (Finset.univ.filter fun t : Fin n ↦ ¬ irrCyclicWord Fq FQ N α β t = 0).card := rfl
      omega
    rw [hcnt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    have hterm : ∀ t : Fin n,
        (q : ℂ) * ((if irrCyclicWord Fq FQ N α β t = 0 then (1 : ℕ) else 0 : ℕ) : ℂ) =
          1 + ∑ u : Fqˣ, FiniteField.traceAddChar p FQ
            (β * (algebraMap Fq FQ (u : Fq) * ((α : FQ) ^ N) ^ t.1)) := fun t ↦ by
      have hsum_y : ∑ y : Fq, FiniteField.traceAddChar p Fq (y * irrCyclicWord Fq FQ N α β t) =
          if irrCyclicWord Fq FQ N α β t = 0 then (q : ℂ) else 0 := by
        simpa [mul_comm] using FiniteField.sum_traceAddChar_mul p (irrCyclicWord Fq FQ N α β t)
      have hsplit : ∑ y : Fq, FiniteField.traceAddChar p Fq (y * irrCyclicWord Fq FQ N α β t) =
          1 + ∑ u : Fqˣ,
            FiniteField.traceAddChar p Fq ((u : Fq) * irrCyclicWord Fq FQ N α β t) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fq)), zero_mul,
          AddChar.map_zero_eq_one]
        congr 1
        exact Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
          (fun u _ ↦ ⟨(u : Fq), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩,
            Units.ext rfl⟩) (fun _ _ ↦ rfl)
      have hlin : ∀ u : Fqˣ,
          FiniteField.traceAddChar p Fq ((u : Fq) * irrCyclicWord Fq FQ N α β t) =
            FiniteField.traceAddChar p FQ
              (β * (algebraMap Fq FQ (u : Fq) * ((α : FQ) ^ N) ^ t.1)) := fun u ↦ by
        rw [htr_eq, irrCyclicWord_apply, ← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def]
        congr 2; ring
      simp_rw [hlin] at hsplit; rw [← hsplit, hsum_y]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  let H1 : Subgroup FQˣ := Subgroup.zpowers (α ^ N)
  let ι : Fqˣ →* FQˣ := Units.map (algebraMap Fq FQ).toMonoidHom
  let ψ : H1 × Fqˣ →* FQˣ :=
    { toFun := fun z ↦ z.1.1 * ι z.2, map_one' := by simp
      map_mul' := fun x y ↦ by dsimp; rw [map_mul, mul_mul_mul_comm] }
  have hψ_range : ψ.range = Subgroup.zpowers (α ^ N1) := by
    have hsup : ψ.range = H1 ⊔ ι.range := by
      refine le_antisymm ?_ (sup_le (fun h hh ↦ ⟨⟨⟨h, hh⟩, 1⟩, by simp [ψ]⟩)
        fun _ ⟨u, hu⟩ ↦ ⟨⟨1, u⟩, by simp [ψ, hu]⟩)
      rintro _ ⟨⟨h, u⟩, rfl⟩
      exact mul_mem (Subgroup.mem_sup_left h.2) (Subgroup.mem_sup_right ⟨u, rfl⟩)
    rw [hsup, units_map_algebraMap_range Fq FQ hα, subgroup_zpowers_n1Param_eq Fq FQ hN]
  have hord_H1 : Nat.card H1 = n := by
    rw [Nat.card_zpowers, orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hN]
  have hord_range : Nat.card ψ.range = (Q - 1) / N1 := by
    rw [hψ_range, Nat.card_zpowers, orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hN1_dvd_Q]
  have hker_mul : N * Nat.card ψ.ker = (q - 1) * N1 := by
    have hcard := Subgroup.card_ker_mul_card_range ψ
    rw [Nat.card_prod, hord_H1, Nat.card_eq_fintype_card (α := Fqˣ), Fintype.card_units,
      hord_range] at hcard
    exact Nat.eq_of_mul_eq_mul_right hQ1_pos (by
      calc (N * Nat.card ψ.ker) * (Q - 1)
          = N * (Nat.card ψ.ker * (N1 * ((Q - 1) / N1))) := by
            rw [Nat.mul_div_cancel' hN1_dvd_Q]; ring
        _ = N * (N1 * (n * (q - 1))) := by rw [← hcard]; ring
        _ = ((q - 1) * N1) * (Q - 1) := by rw [← hQ1]; ring)
  let hFin_H1 : Fin n ≃ H1 := Equiv.ofBijective (fun t : Fin n ↦ ⟨(α ^ N) ^ t.1, ⟨t.1, rfl⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t₁ t₂ h ↦ by
      have hmod := pow_eq_pow_iff_modEq.mp (congrArg Subtype.val h)
      rw [orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hN] at hmod
      exact Fin.ext (hmod.eq_of_lt_of_lt t₁.2 t₂.2),
      by rw [Fintype.card_fin, Fintype.card_eq_nat_card, hord_H1]⟩)
  have hsum_double :
      ∑ t : Fin n, ∑ u : Fqˣ, FiniteField.traceAddChar p FQ
          (β * (algebraMap Fq FQ (u : Fq) * ((α : FQ) ^ N) ^ t.1)) =
        (Nat.card ψ.ker : ℂ) *
          ∑ x ∈ cyclotomicClass FQ N1 α 0, FiniteField.traceAddChar p FQ (β * x) := by
    have hreidx : (∑ t : Fin n, ∑ u : Fqˣ, FiniteField.traceAddChar p FQ
          (β * (algebraMap Fq FQ (u : Fq) * ((α : FQ) ^ N) ^ t.1))) =
        ∑ z : H1 × Fqˣ, FiniteField.traceAddChar p FQ (β * (ψ z : FQ)) := by
      rw [Fintype.sum_prod_type]
      refine Fintype.sum_equiv hFin_H1 _ _ fun t ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      congr 2; dsimp [ψ, hFin_H1, ι]; rw [mul_comm ((algebraMap Fq FQ) (u : Fq))]
    rw [hreidx]
    let g : H1 × Fqˣ → FQ := fun x ↦ (ψ x : FQ)
    have himg : Finset.univ.image g = cyclotomicClass FQ N1 α 0 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_cyclotomicClass_iff hα hN1_dvd_Q,
        zero_add, g]
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
          (show ψ z ∈ Subgroup.zpowers (α ^ N1) from hψ_range ▸ ⟨z, rfl⟩)
        have hord_pos : 0 < (orderOf (α ^ N1) : ℤ) := Int.natCast_pos.mpr (orderOf_pos _)
        refine ⟨(k % (orderOf (α ^ N1) : ℤ)).toNat, ?_⟩
        have hu : (α ^ N1) ^ (k % (orderOf (α ^ N1) : ℤ)).toNat = ψ z := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hord_pos.ne'),
            zpow_mod_orderOf, hk]
        simpa [pow_mul] using (congrArg Units.val hu).symm
      · rintro ⟨t, rfl⟩
        obtain ⟨z, hz⟩ := show (α ^ N1) ^ t ∈ ψ.range from hψ_range ▸ ⟨t, rfl⟩
        exact ⟨z, by simpa [pow_mul] using congrArg Units.val hz⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun z _ ↦
      himg ▸ Finset.mem_image_of_mem g (Finset.mem_univ z)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨z₀, -, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
    have hcard_fib : (Finset.univ.filter (fun z ↦ g z = g z₀)).card = Nat.card ψ.ker := by
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
      exact Nat.card_congr
        { toFun := fun ⟨z, hz⟩ ↦ ⟨z * z₀⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, (Units.ext hz : ψ z = ψ z₀), mul_inv_cancel]⟩
          invFun := fun ⟨k, hk⟩ ↦ ⟨k * z₀, by
            change (ψ (k * z₀) : FQ) = (ψ z₀ : FQ)
            rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (inv_mul_cancel_right _ _)
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (mul_inv_cancel_right _ _) }
    have hcon : ∀ z ∈ Finset.univ.filter (fun z ↦ g z = g z₀),
        FiniteField.traceAddChar p FQ (β * (ψ z : FQ)) =
          FiniteField.traceAddChar p FQ (β * g z₀) := fun z hz ↦ by
      change FiniteField.traceAddChar p FQ (β * g z) = _
      rw [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, hcard_fib, nsmul_eq_mul]
  have hgp_eq : ∑ x ∈ cyclotomicClass FQ N1 α 0, FiniteField.traceAddChar p FQ (β * x) =
      gaussianPeriod p FQ N1 α i := by
    obtain ⟨t₀, rfl⟩ := (mem_cyclotomicClass_iff hα hN1_dvd_Q).mp hβ
    have himg : (cyclotomicClass FQ N1 α 0).image ((α : FQ) ^ (i + N1 * t₀) * ·) =
        cyclotomicClass FQ N1 α i := by
      have hsub : (cyclotomicClass FQ N1 α 0).image ((α : FQ) ^ (i + N1 * t₀) * ·) ⊆
          cyclotomicClass FQ N1 α i := fun _ hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨t₁, rfl⟩ := (mem_cyclotomicClass_iff hα hN1_dvd_Q).mp hx
        exact (mem_cyclotomicClass_iff hα hN1_dvd_Q).mpr ⟨t₀ + t₁, by
          rw [zero_add, ← pow_add]; congr 1; ring⟩
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _
          (fun _ _ h ↦ mul_left_cancel₀ (pow_ne_zero _ α.ne_zero) h),
          card_cyclotomicClass hα hN1_dvd_Q 0, card_cyclotomicClass hα hN1_dvd_Q i])
    rw [gaussianPeriod_def, ← himg, Finset.sum_image]
    intro _ _ _ _ h; exact mul_left_cancel₀ (pow_ne_zero _ α.ne_zero) h
  rw [hsum_double, hgp_eq] at hzero_count
  have hmulN := congrArg ((N : ℂ) * ·) hzero_count
  have hwt_le : hammingNorm (irrCyclicWord Fq FQ N α β) ≤ n := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := irrCyclicWord Fq FQ N α β)
  have hker_c : (N : ℂ) * (Nat.card ψ.ker : ℂ) = ((q - 1 : ℕ) : ℂ) * (N1 : ℂ) := by
    exact_mod_cast hker_mul
  have hQ1_c : (N : ℂ) * (n : ℂ) = ((Q - 1 : ℕ) : ℂ) := by exact_mod_cast hQ1
  have hsub_c : ((n - hammingNorm (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (n : ℂ) - (hammingNorm (irrCyclicWord Fq FQ N α β) : ℂ) := Nat.cast_sub hwt_le
  have hq_c : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by simp [Nat.cast_sub hq1]
  rw [hsub_c] at hmulN
  change (q : ℂ) * (N : ℂ) * (hammingNorm (irrCyclicWord Fq FQ N α β) : ℂ) =
    ((q - 1 : ℕ) : ℂ) * (((Q - 1 : ℕ) : ℂ) - (N1 : ℂ) * gaussianPeriod p FQ N1 α i)
  linear_combination -hmulN + ((q : ℂ) - 1) * hQ1_c -
    gaussianPeriod p FQ N1 α i * hker_c - ((Q - 1 : ℕ) : ℂ) * hq_c

/-- If `n1Param Fq FQ N = 1` and `N ∣ Fintype.card FQ - 1`, then `N ∣ Fintype.card Fq - 1`. -/
theorem n1Param_eq_one_dvd_card_sub_one (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ]
    [Fintype FQ] [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hN1 : n1Param Fq FQ N = 1) : N ∣ Fintype.card Fq - 1 := by
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  have hdvd_q : Fintype.card Fq - 1 ∣ Fintype.card FQ - 1 := by
    rw [hcard]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Fintype.card Fq) 1 _
  rw [← Nat.div_mul_cancel hdvd_q] at hN
  have hcop : Nat.Coprime N ((Fintype.card FQ - 1) / (Fintype.card Fq - 1)) := by
    rw [Nat.Coprime, Nat.gcd_comm]; simpa [n1Param_def] using hN1
  exact hcop.dvd_of_dvd_mul_left hN

/-- When `N₁ = 1`, every nonzero trace codeword `c(β)` (`β ≠ 0`) has constant Hamming weight
`(q - 1) * Q / (q * N)`, and `(q * N) ∣ (q - 1) * Q`. -/
theorem hammingNorm_irrCyclicWord_of_n1Param_eq_one {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 1) {α : FQˣ}
    (hα : IsPrimitiveElem α) {β : FQ} (hβ : β ≠ 0) :
    Fintype.card Fq * N ∣ (Fintype.card Fq - 1) * Fintype.card FQ ∧
      hammingNorm (irrCyclicWord Fq FQ N α β) =
        (Fintype.card Fq - 1) * Fintype.card FQ / (Fintype.card Fq * N) := by
  classical
  obtain ⟨p, _⟩ := CharP.exists FQ
  have _ : Fact p.Prime := ⟨CharP.char_is_prime FQ p⟩
  have _ : CharP Fq p :=
    (RingHom.charP_iff (algebraMap Fq FQ) (algebraMap Fq FQ).injective p).mpr inferInstance
  have hβ_mem : β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α 0 := by
    have hbi := biUnion_cyclotomicClass_eq_erase_zero hα (one_dvd (Fintype.card FQ - 1))
    rw [Finset.range_one, Finset.singleton_biUnion] at hbi
    rw [hN1, hbi]; exact Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ _⟩
  have hid := card_mul_hammingNorm_irrCyclicWord p hN hα hβ_mem
  have h1dvd : n1Param Fq FQ N ∣ Fintype.card FQ - 1 := by rw [hN1]; exact one_dvd _
  have hgp : gaussianPeriod p FQ (n1Param Fq FQ N) α 0 = -1 := by
    have hsum := sum_gaussianPeriod p hα h1dvd
    rw [hN1, Finset.range_one, Finset.sum_singleton] at hsum; simpa [hN1] using hsum
  rw [hgp, hN1, Nat.cast_one, one_mul, sub_neg_eq_add] at hid
  have hQ_c : ((Fintype.card FQ - 1 : ℕ) : ℂ) + 1 = (Fintype.card FQ : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel (Fintype.card_pos (α := FQ))
  rw [hQ_c] at hid
  have hnat : Fintype.card Fq * N * hammingNorm (irrCyclicWord Fq FQ N α β) =
      (Fintype.card Fq - 1) * Fintype.card FQ := by exact_mod_cast hid
  have hpos : 0 < Fintype.card Fq * N :=
    Nat.mul_pos Fintype.card_pos (pos_of_dvd_card_sub_one hN).1
  exact ⟨⟨_, hnat.symm⟩, by rw [← hnat, Nat.mul_div_cancel_left _ hpos]⟩

/-- When `N₁ = 1` and `1 ≤ b ≤ m`, every nonzero trace codeword `c(β)` (`β ≠ 0`) has constant
$b$-symbol weight `(q^b - 1) * Q / (q^b * N)`, and `(q^b * N) ∣ (q^b - 1) * Q`. -/
theorem bSymbolWeight_irrCyclicWord_of_n1Param_eq_one {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 1) (hb1 : 1 ≤ b)
    (hbm : b ≤ Module.finrank Fq FQ) {α : FQˣ} (hα : IsPrimitiveElem α) {β : FQ}
    (hβ : β ≠ 0) :
    Fintype.card Fq ^ b * N ∣ (Fintype.card Fq ^ b - 1) * Fintype.card FQ ∧
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) =
        (Fintype.card Fq ^ b - 1) * Fintype.card FQ / (Fintype.card Fq ^ b * N) := by
  classical
  set q := Fintype.card Fq; set Q := Fintype.card FQ
  set n := (Q - 1) / N; set m := Module.finrank Fq FQ
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  have hdvd_N : N ∣ q - 1 := n1Param_eq_one_dvd_card_sub_one Fq FQ hN hN1
  have hdvd_qb : q ^ b * N ∣ (q ^ b - 1) * Q := by
    rw [mul_comm (q ^ b - 1) Q]
    exact Nat.mul_dvd_mul (by change q ^ b ∣ Fintype.card FQ; rw [hcard]; exact pow_dvd_pow q hbm)
      (dvd_trans hdvd_N (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 b))
  have hk0 : qOrderMod q n = m := qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hinj : Function.Injective (irrCyclicWord Fq FQ N α) :=
    irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0
  set θ : FQ := (α : FQ) ^ N; let η : FQ := θ ^ (n - 1)
  have hn_pos : 0 < n := (pos_of_dvd_card_sub_one hN).2
  have hηθ : η * θ = 1 := by
    dsimp [η]; rw [← pow_succ, Nat.sub_add_cancel hn_pos, (hα.isPrimitiveRoot_pow hN).pow_eq_one]
  have hshift_eq : ∀ j : ℕ, ∀ γ : FQ,
      (TauCeti.cyclicShift Fq n ^ j) (irrCyclicWord Fq FQ N α γ) =
        irrCyclicWord Fq FQ N α (γ * η ^ j) := fun j ↦ by
    induction j with
    | zero => intro γ; simp
    | succ j ih =>
      intro γ
      rw [pow_succ', mul_apply_eq_comp, ih, cyclicShift_irrCyclicWord hα hN]
      congr 1; rw [pow_succ]; change (γ * η ^ j) * η = γ * (η ^ j * η); ring
  have hadj_η : IntermediateField.adjoin Fq ({η} : Set FQ) =
      IntermediateField.adjoin Fq ({θ} : Set FQ) := by
    refine le_antisymm ?_ ?_ <;> rw [IntermediateField.adjoin_le_iff]
    · rintro x (rfl : x = η)
      dsimp [η]
      exact pow_mem (S := IntermediateField.adjoin Fq ({θ} : Set FQ))
        (IntermediateField.subset_adjoin Fq _ (Set.mem_singleton _)) _
    · rintro x (rfl : x = θ)
      rw [eq_inv_of_mul_eq_one_right hηθ]
      exact IntermediateField.inv_mem _ (IntermediateField.subset_adjoin Fq _ (Set.mem_singleton _))
  have _ : FiniteDimensional Fq FQ := Module.Finite.of_finite
  have hdeg_η : (minpoly Fq η).natDegree = m := by
    have hfin := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := Fq) η)
    rw [hadj_η, finrank_adjoin_pow_eq_qOrderMod hα hN, hk0] at hfin; exact hfin.symm
  have hli_η : LinearIndependent Fq (fun j : Fin b ↦ β * η ^ j.1) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    let P : Polynomial Fq := ∑ j : Fin b, Polynomial.C (a j) * Polynomial.X ^ j.1
    have hPa : Polynomial.aeval η P = 0 := by
      simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      refine (mul_eq_zero.mp ?_).resolve_left hβ
      calc β * (∑ j : Fin b, algebraMap Fq FQ (a j) * η ^ j.1)
          = ∑ j : Fin b, a j • (β * η ^ j.1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def]; ring
        _ = 0 := ha
    have hP0 : P = 0 := by
      by_contra hne
      have hdeg_le := Polynomial.natDegree_le_of_dvd (minpoly.dvd Fq η hPa) hne
      have hP_deg : P.natDegree < b := (Polynomial.natDegree_sum_le _ _).trans_lt <|
        (Finset.sup_lt_iff (by simp; omega : (⊥ : ℕ) < b)).mpr fun j _ ↦ by
          dsimp; by_cases haj : a j = 0
          · simp [haj]; omega
          · rw [Polynomial.natDegree_C_mul_X_pow _ _ haj]; exact j.2
      omega
    intro j
    have hcoeff := congrArg (Polynomial.lcoeff Fq j.1) hP0
    simp only [P, map_sum, map_zero, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simpa using hcoeff
    · intro k _ hkj; rw [ite_eq_right (Fin.val_inj.ne.mpr hkj.symm)]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hli : LinearIndependent Fq
      (fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) (irrCyclicWord Fq FQ N α β)) := by
    rw [show (fun j : Fin b ↦ (TauCeti.cyclicShift Fq n ^ j.1) (irrCyclicWord Fq FQ N α β)) =
      fun j : Fin b ↦ irrCyclicWord Fq FQ N α (β * η ^ j.1) from funext fun j ↦ hshift_eq j.1 β]
    exact hli_η.map' (irrCyclicWord Fq FQ N α) (LinearMap.ker_eq_bot.mpr hinj)
  have hcomb := card_mul_bSymbolWeight_eq_sum_span_cyclicShift hb1 hli
  obtain ⟨hdvd1, _⟩ := hammingNorm_irrCyclicWord_of_n1Param_eq_one hN hN1 hα hβ
  have hdvd1' : q * N ∣ (q - 1) * Q := hdvd1
  have hspan_sum : ∑ c' ∈ cyclicShiftSpanFinset Fq b (irrCyclicWord Fq FQ N α β), hammingNorm c' =
      (q ^ b - 1) * ((q - 1) * Q / (q * N)) := by
    have hcard_span : (cyclicShiftSpanFinset Fq b (irrCyclicWord Fq FQ N α β)).card = q ^ b := by
      rw [cyclicShiftSpanFinset_def, Finset.card_image_of_injective]
      · simp [q]
      · intro u₁ u₂ hu; dsimp only at hu
        have hsub : ∑ j : Fin b, (u₁ j - u₂ j) •
            (TauCeti.cyclicShift Fq n ^ j.1) (irrCyclicWord Fq FQ N α β) = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hu
        ext j; exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli) (u₁ - u₂) hsub j)
    have h0_mem : (0 : Fin n → Fq) ∈ cyclicShiftSpanFinset Fq b (irrCyclicWord Fq FQ N α β) :=
      mem_cyclicShiftSpanFinset.mpr (Submodule.zero_mem _)
    rw [← Finset.add_sum_erase _ _ h0_mem, hammingNorm_zero, zero_add]
    have heach : ∀ c' ∈ (cyclicShiftSpanFinset Fq b (irrCyclicWord Fq FQ N α β)).erase 0,
        hammingNorm c' = (q - 1) * Q / (q * N) := fun c' hc' ↦ by
      have hc'_C : c' ∈ irrCyclicCode Fq FQ N α := by
        refine Submodule.span_le.mpr ?_ (mem_cyclicShiftSpanFinset.mp (Finset.mem_erase.mp hc').2)
        rintro _ ⟨j, rfl⟩
        have h1 := hshift_eq j.1 β
        change (TauCeti.cyclicShift Fq n ^ j.1) (irrCyclicWord Fq FQ N α β) ∈
          irrCyclicCode Fq FQ N α
        rw [h1]; exact mem_irrCyclicCode_iff.mpr ⟨_, rfl⟩
      obtain ⟨γ, rfl⟩ := mem_irrCyclicCode_iff.mp hc'_C
      exact (hammingNorm_irrCyclicWord_of_n1Param_eq_one hN hN1 hα
        (fun h0 ↦ (Finset.mem_erase.mp hc').1 (by simp [h0]))).2
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem h0_mem,
      hcard_span, smul_eq_mul]
  rw [hspan_sum] at hcomb
  have hqb : q ^ b = q * q ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  have hmul_qN : (q ^ b * N * TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β)) * (q - 1) =
      ((q ^ b - 1) * Q) * (q - 1) := by
    calc (q ^ b * N * TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β)) * (q - 1)
        = (q * N) * (q ^ (b - 1) * (q - 1) *
            TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β)) := by rw [hqb]; ring
      _ = (q ^ b - 1) * ((q * N) * ((q - 1) * Q / (q * N))) := by rw [hcomb]; ring
      _ = ((q ^ b - 1) * Q) * (q - 1) := by rw [Nat.mul_div_cancel' hdvd1']; ring
  have hq : 1 < q := Fintype.one_lt_card
  have hmul_eq := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hmul_qN
  have hqbN_pos : 0 < q ^ b * N :=
    Nat.mul_pos (pow_pos Fintype.card_pos _) (pos_of_dvd_card_sub_one hN).1
  exact ⟨hdvd_qb, by rw [← hmul_eq, Nat.mul_div_cancel_left _ hqbN_pos]⟩

private lemma griesmerBound_irrCyclic_eq {q m b N : ℕ} (hq : 1 < q) (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (hN_pos : 0 < N) (hN_dvd : N ∣ q - 1) :
    TauCeti.griesmerBound q b ((q - 1) * q ^ m / (q * N)) =
      (q ^ b - 1) * q ^ m / (q ^ b * N) := by
  have hm1 : 1 ≤ m := hb1.trans hbm
  have hd_eq : (q - 1) * q ^ m / (q * N) = ((q - 1) / N) * q ^ (m - 1) := by
    have hmul : (q - 1) * q ^ m = (q * N) * (((q - 1) / N) * q ^ (m - 1)) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, ← Nat.div_mul_cancel hN_dvd]
      ring
    rw [hmul, Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) hN_pos)]
  rw [hd_eq, TauCeti.griesmerBound_def]
  have hterm : ∀ i ∈ Finset.range b,
      (((q - 1) / N) * q ^ (m - 1) + q ^ i - 1) / q ^ i = ((q - 1) / N) * q ^ (m - 1 - i) := by
    intro i hi; have hi_lt := Finset.mem_range.mp hi
    have hqi_pos : 0 < q ^ i := pow_pos (by omega) i
    have hpow : ((q - 1) / N) * q ^ (m - 1) = q ^ i * (((q - 1) / N) * q ^ (m - 1 - i)) := by
      rw [show q ^ (m - 1) = q ^ i * q ^ (m - 1 - i) by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]]; ring
    rw [hpow, Nat.add_sub_assoc hqi_pos, Nat.mul_add_div hqi_pos,
      Nat.div_eq_of_lt (by omega : q ^ i - 1 < q ^ i), add_zero]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_range_reflect (fun i ↦ ((q - 1) / N) * q ^ (m - 1 - i)) b]
  have hsum_eq : (∑ j ∈ Finset.range b, ((q - 1) / N) * q ^ (m - 1 - (b - 1 - j))) =
      ((q - 1) / N) * q ^ (m - b) * ∑ j ∈ Finset.range b, q ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj
    rw [show m - 1 - (b - 1 - j) = (m - b) + j by omega, pow_add]; ring
  have hgeom : (q - 1) * ∑ j ∈ Finset.range b, q ^ j = q ^ b - 1 := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow b q (by omega)]
    rw [mul_comm]; exact geom_sum_mul (q : ℤ) b
  have hmul : (q ^ b * N) * (((q - 1) / N) * q ^ (m - b) * ∑ j ∈ Finset.range b, q ^ j) =
      (q ^ b - 1) * q ^ m := by
    calc (q ^ b * N) * (((q - 1) / N) * q ^ (m - b) * ∑ j ∈ Finset.range b, q ^ j)
        = ((N * ((q - 1) / N)) * ∑ j ∈ Finset.range b, q ^ j) * (q ^ b * q ^ (m - b)) := by ring
      _ = ((q - 1) * ∑ j ∈ Finset.range b, q ^ j) * q ^ m := by
          rw [Nat.mul_div_cancel' hN_dvd, ← pow_add, Nat.add_sub_of_le hbm]
      _ = (q ^ b - 1) * q ^ m := by rw [hgeom]
  rw [hsum_eq, ← hmul, Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos (by omega) b) hN_pos)]

private lemma hammingNorm_eq_hammingNorm_of_shorten {Fq ι : Type*} [Field Fq] [DecidableEq Fq]
    [Fintype ι] {C : TauCeti.LinearCode Fq ι} {S : Set ι} [Fintype S] {y : ↥S → Fq}
    (hy : y ∈ TauCeti.shorten C S) (hy0 : y ≠ 0) :
    ∃ x ∈ C, x ≠ 0 ∧ hammingNorm y = hammingNorm x := by
  obtain ⟨x, hxC, hx0, hxy⟩ := TauCeti.mem_shorten.mp hy
  have hx_ne : x ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ by rw [← hxy j, h0]; rfl)
  have hsupp_eq : Function.support x = Subtype.val '' Function.support y := by
    ext i; simp only [Function.mem_support, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun hxi ↦ have hiS : i ∈ S := by by_contra hnot; exact hxi (hx0 i hnot)
      ⟨hiS, by simpa only [hxy ⟨i, hiS⟩] using hxi⟩,
      fun ⟨hiS, hyi⟩ ↦ by simpa only [hxy ⟨i, hiS⟩] using hyi⟩
  refine ⟨x, hxC, hx_ne, ?_⟩
  rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support, hsupp_eq,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- **Theorem 32 (, `main.tex:1133-1145`)**: when `N₁ = 1` and `1 ≤ b ≤ m`,
shortening `irrCyclicCode Fq FQ N α` to `bSymbolSupport b c` (`c ≠ 0`) produces a linear code of
parameters `[(q^b - 1)Q/(q^b N), b, (q - 1)Q/(qN)]`, with constant Hamming weight `(q - 1)Q/(qN)`,
achieving the Griesmer bound (and automatically `N ∣ q - 1`). -/
theorem short1 {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hN1 : n1Param Fq FQ N = 1) (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) {α : FQˣ}
    (hα : IsPrimitiveElem α) {c : Fin ((Fintype.card FQ - 1) / N) → Fq}
    (hc : c ∈ irrCyclicCode Fq FQ N α) (hc0 : c ≠ 0) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let S := (bSymbolSupport b c : Set (Fin ((Q - 1) / N)))
    let C' := TauCeti.shorten (irrCyclicCode Fq FQ N α) S
    (q ^ b * N ∣ (q ^ b - 1) * Q) ∧
      (q * N ∣ (q - 1) * Q) ∧
      (N ∣ q - 1) ∧
      Fintype.card ↥S = (q ^ b - 1) * Q / (q ^ b * N) ∧
      Module.finrank Fq C' = b ∧
      (∀ y ∈ C', y ≠ 0 → hammingNorm y = (q - 1) * Q / (q * N)) ∧
      (C' : Set (↥S → Fq)).hammingMinDist = (q - 1) * Q / (q * N) ∧
      TauCeti.griesmerBound q (Module.finrank Fq C')
        (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S := by
  intro q Q S C'
  classical
  set C := irrCyclicCode Fq FQ N α
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  have hcardQ : Q = q ^ Module.finrank Fq FQ := hcard
  have hq : 1 < q := Fintype.one_lt_card
  have hdvd_N : N ∣ q - 1 := n1Param_eq_one_dvd_card_sub_one Fq FQ hN hN1
  have hNpos : 0 < N := (pos_of_dvd_card_sub_one hN).1
  have hk0 : qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hdimC : Module.finrank Fq C = Module.finrank Fq FQ := by
    rw [show C = irrCyclicCode Fq FQ N α from rfl, finrank_irrCyclicCode hα hN, hk0]
  have hcyc : TauCeti.IsCyclicCode C := isCyclicCode_irrCyclicCode hα hN
  have hconst_w1 : ∀ x ∈ C, x ≠ 0 → (q * N ∣ (q - 1) * Q) ∧
      hammingNorm x = (q - 1) * Q / (q * N) := fun x hx hx0 ↦ by
    obtain ⟨γ, rfl⟩ := mem_irrCyclicCode_iff.mp hx
    exact hammingNorm_irrCyclicWord_of_n1Param_eq_one hN hN1 hα fun h0 ↦ hx0 (by simp [h0])
  have hconst_wb : ∀ x ∈ C, x ≠ 0 → (q ^ b * N ∣ (q ^ b - 1) * Q) ∧
      TauCeti.bSymbolWeight b x = (q ^ b - 1) * Q / (q ^ b * N) := fun x hx hx0 ↦ by
    obtain ⟨γ, rfl⟩ := mem_irrCyclicCode_iff.mp hx
    exact bSymbolWeight_irrCyclicWord_of_n1Param_eq_one hN hN1 hb1 hbm hα
      fun h0 ↦ hx0 (by simp [h0])
  obtain ⟨hdvd_qb, hwc⟩ := hconst_wb c hc hc0
  obtain ⟨hdvd_q1, _⟩ := hconst_w1 c hc hc0
  have hdvd_q1' : q * N ∣ (q - 1) * Q := hdvd_q1
  have hlen : Fintype.card ↥S = (q ^ b - 1) * Q / (q ^ b * N) := by
    dsimp [S]; rw [Fintype.card_coe, card_bSymbolSupport_eq_bSymbolWeight, hwc]
  have hmin_b : TauCeti.bSymbolMinDist b (C : Set (Fin ((Q - 1) / N) → Fq)) =
      (q ^ b - 1) * Q / (q ^ b * N) := by
    have hnt : (C : Set (Fin ((Q - 1) / N) → Fq)).Nontrivial := ⟨c, hc, 0, C.zero_mem, hc0⟩
    refine le_antisymm ?_ ((TauCeti.le_bSymbolMinDist_iff hnt).mpr fun x hx y hy hxy ↦ ?_)
    · exact (TauCeti.bSymbolMinDist_le C.zero_mem hc hc0.symm).trans_eq
        (by rw [TauCeti.bSymbolDist_zero_left, hwc])
    · rw [TauCeti.bSymbolDist_eq_bSymbolWeight_sub]
      exact (hconst_wb (x - y) (C.sub_mem hx hy) (sub_ne_zero.mpr hxy)).2.ge
  have hsharp : b = Module.finrank Fq C ∨
      TauCeti.bSymbolMinDist b (C : Set (Fin ((Q - 1) / N) → Fq)) <
        TauCeti.generalizedHammingWeight C (b + 1) := by
    rcases eq_or_lt_of_le hbm with hbm_eq | hlt
    · exact Or.inl (hbm_eq.trans hdimC.symm)
    · right
      have hb1_le : b + 1 ≤ Module.finrank Fq C := by omega
      have hdvd_qb1 : q ^ (b + 1) * N ∣ (q ^ (b + 1) - 1) * Q := by
        rw [mul_comm (q ^ (b + 1) - 1) Q]
        exact Nat.mul_dvd_mul (hcardQ ▸ pow_dvd_pow q hlt)
          (dvd_trans hdvd_N (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 (b + 1)))
      have hghw_ge : (q ^ (b + 1) - 1) * Q / (q ^ (b + 1) * N) ≤
          TauCeti.generalizedHammingWeight C (b + 1) := by
        rw [TauCeti.le_generalizedHammingWeight_iff hb1_le]
        intro D hDC hdimD
        let _ : Fintype D := Fintype.ofFinite D
        have hcardD : Fintype.card D = q ^ (b + 1) := by
          have hnc := Module.natCard_eq_pow_finrank (K := Fq) (V := D)
          rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hdimD] at hnc
        have hsum_words : ∑ x : D, hammingNorm (x : Fin ((Q - 1) / N) → Fq) =
            (q ^ (b + 1) - 1) * ((q - 1) * Q / (q * N)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : D)), ZeroMemClass.coe_zero,
            hammingNorm_zero, zero_add]
          have heach : ∀ x ∈ (Finset.univ : Finset D).erase 0,
              hammingNorm (x : Fin ((Q - 1) / N) → Fq) = (q - 1) * Q / (q * N) := fun x hx ↦
            (hconst_w1 x.1 (hDC x.2) fun h0 ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h0)).2
          rw [Finset.sum_congr rfl heach, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ (0 : D)), Finset.card_univ, hcardD,
            smul_eq_mul]
        let suppF : Finset (Fin ((Q - 1) / N)) := (TauCeti.subcodeSupport D).toFinset
        have hsum_coords : ∑ x : D, hammingNorm (x : Fin ((Q - 1) / N) → Fq) =
            suppF.card * (q ^ b * (q - 1)) := by
          have hnorm_eq : ∀ x : D, hammingNorm (x : Fin ((Q - 1) / N) → Fq) =
              ∑ i ∈ suppF, if (x : Fin ((Q - 1) / N) → Fq) i ≠ 0 then 1 else 0 := fun x ↦ by
            rw [hammingNorm, Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ suppF)]
            intro i _ hi
            have h0 : (x : Fin ((Q - 1) / N) → Fq) i = 0 := by
              by_contra hne
              exact hi (Set.mem_toFinset.mpr (TauCeti.mem_subcodeSupport.mpr ⟨x.1, x.2, hne⟩))
            simp [h0]
          simp_rw [hnorm_eq]; rw [Finset.sum_comm]
          have hfiber : ∀ i ∈ suppF,
              (∑ x : D, if (x : Fin ((Q - 1) / N) → Fq) i ≠ 0 then 1 else 0) =
                q ^ b * (q - 1) := fun i hi ↦ by
            obtain ⟨x₀, hx₀D, hx₀i⟩ := TauCeti.mem_subcodeSupport.mp (Set.mem_toFinset.mp hi)
            let ev : D →ₗ[Fq] Fq :=
              { toFun := fun x ↦ (x : Fin ((Q - 1) / N) → Fq) i
                map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
            have hrange : LinearMap.range ev = ⊤ := eq_top_iff.mpr fun a _ ↦
              ⟨(a * (x₀ i)⁻¹) • ⟨x₀, hx₀D⟩, by dsimp [ev]; simp [mul_assoc, inv_mul_cancel₀ hx₀i]⟩
            have hker_dim : Module.finrank Fq (LinearMap.ker ev) = b := by
              have hrn := ev.finrank_range_add_finrank_ker
              rw [hrange, finrank_top, Module.finrank_self, hdimD] at hrn; omega
            let _ : Fintype (LinearMap.ker ev) := Fintype.ofFinite _
            have hker_card : (Finset.univ.filter fun x : D ↦ ev x = 0).card = q ^ b := by
              have hbij : (Finset.univ.filter fun x : D ↦ ev x = 0).card =
                  Fintype.card (LinearMap.ker ev) := by
                rw [← Fintype.card_subtype]
                exact Fintype.card_congr
                  { toFun := fun ⟨x, hx⟩ ↦ ⟨x, LinearMap.mem_ker.mpr hx⟩
                    invFun := fun ⟨x, hx⟩ ↦ ⟨x, LinearMap.mem_ker.mp hx⟩
                    left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
              have hnc := Module.natCard_eq_pow_finrank (K := Fq) (V := LinearMap.ker ev)
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hker_dim] at hnc
              exact hbij.trans hnc
            have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
              (fun x ↦ ev x = 0)
            rw [Finset.card_univ, hcardD, hker_card, pow_succ] at hpart
            have hne_card : (∑ x : D, if (x : Fin ((Q - 1) / N) → Fq) i ≠ 0 then 1 else 0) =
                (Finset.univ.filter fun x : D ↦ ¬ ev x = 0).card := by
              simp [Finset.card_filter, ev]
            rw [← hne_card] at hpart; zify [show 1 ≤ q by omega] at hpart ⊢; linarith
          rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
        have hmul_eq : (suppF.card * (q ^ (b + 1) * N)) * (q - 1) =
            ((q ^ (b + 1) - 1) * Q) * (q - 1) := by
          have h1 : suppF.card * (q ^ b * (q - 1)) =
              (q ^ (b + 1) - 1) * ((q - 1) * Q / (q * N)) := by rw [← hsum_coords, hsum_words]
          calc (suppF.card * (q ^ (b + 1) * N)) * (q - 1)
              = (q * N) * (suppF.card * (q ^ b * (q - 1))) := by rw [pow_succ]; ring
            _ = (q ^ (b + 1) - 1) * ((q * N) * ((q - 1) * Q / (q * N))) := by rw [h1]; ring
            _ = ((q ^ (b + 1) - 1) * Q) * (q - 1) := by rw [Nat.mul_div_cancel' hdvd_q1']; ring
        have hmul_eq' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hmul_eq
        rw [Set.ncard_eq_toFinset_card' (TauCeti.subcodeSupport D), ← hmul_eq',
          Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos Fintype.card_pos _) hNpos)]
      rw [hmin_b]
      refine lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (a := q ^ (b + 1) * N) ?_) hghw_ge
      have hL : ((q ^ b - 1) * Q / (q ^ b * N)) * (q ^ (b + 1) * N) = q * ((q ^ b - 1) * Q) := by
        calc ((q ^ b - 1) * Q / (q ^ b * N)) * (q ^ (b + 1) * N)
            = q * ((q ^ b - 1) * Q / (q ^ b * N) * (q ^ b * N)) := by rw [pow_succ]; ring
          _ = q * ((q ^ b - 1) * Q) := by rw [Nat.div_mul_cancel hdvd_qb]
      rw [hL, Nat.div_mul_cancel hdvd_qb1]
      have hlt_q : q * (q ^ b - 1) < q ^ (b + 1) - 1 := by
        zify [Nat.one_le_pow b q (by omega), Nat.one_le_pow (b + 1) q (by omega)]
        rw [pow_succ']; linarith
      simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right hlt_q Fintype.card_pos
  have hdimC' : Module.finrank Fq C' = b :=
    finrank_shorten_bSymbolSupport_eq hcyc hb1 (by omega) hc hc0 (hwc.trans hmin_b.symm) hsharp
  have hwt_C' : ∀ y ∈ C', y ≠ 0 → hammingNorm y = (q - 1) * Q / (q * N) := fun y hy hy0 ↦ by
    obtain ⟨x, hxC, hx_ne, hnorm⟩ := hammingNorm_eq_hammingNorm_of_shorten hy hy0
    exact hnorm.trans (hconst_w1 x hxC hx_ne).2
  have hdistC' : (C' : Set (↥S → Fq)).hammingMinDist = (q - 1) * Q / (q * N) := by
    have hne : C'.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
      have hC'bot := Submodule.toAddSubgroup_injective (hbot.trans Submodule.bot_toAddSubgroup.symm)
      rw [hC'bot, finrank_bot] at hdimC'; omega
    obtain ⟨y, hy, hy0, hmin⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne
    rw [Submodule.coe_toAddSubgroup] at hmin; exact hmin.symm.trans (hwt_C' y hy hy0)
  have hgb : TauCeti.griesmerBound q (Module.finrank Fq C')
      (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S := by
    rw [hdimC', hdistC', hlen, hcardQ]; exact griesmerBound_irrCyclic_eq hq hb1 hbm hNpos hdvd_N
  exact ⟨hdvd_qb, hdvd_q1, hdvd_N, hlen, hdimC', hwt_C', hdistC', hgb⟩

end Theorem20

/-! ### Simplex-code Remark 33 (`L1146-1149`) and Counterexample -/

section SimplexRemark

/-- When `N = q - 1`, `n1Param Fq FQ (q - 1) = Nat.gcd (Module.finrank Fq FQ) (q - 1)`. -/
theorem n1Param_eq_gcd_finrank_of_eq_card_sub_one (Fq FQ : Type*) [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] :
    n1Param Fq FQ (Fintype.card Fq - 1) =
      Nat.gcd (Module.finrank Fq FQ) (Fintype.card Fq - 1) := by
  set q := Fintype.card Fq; set m := Module.finrank Fq FQ
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  have hq : 1 < q := Fintype.one_lt_card
  have hgeom : (Fintype.card FQ - 1) / (q - 1) = ∑ i ∈ Finset.range m, q ^ i := by
    have hmul : Fintype.card FQ - 1 = (q - 1) * ∑ i ∈ Finset.range m, q ^ i := by
      zify [show 1 ≤ Fintype.card FQ from Fintype.card_pos, show 1 ≤ q by omega]
      rw [hcard, mul_comm]; push_cast; exact (geom_sum_mul (q : ℤ) m).symm
    rw [hmul, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hq)]
  have hmod : (Fintype.card FQ - 1) / (q - 1) ≡ m [MOD q - 1] := by
    rw [hgeom, ← ZMod.natCast_eq_natCast_iff]
    have hqZ : (q : ZMod (q - 1)) = 1 := by
      rw [show q = (q - 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    push_cast; simp [hqZ]
  rw [n1Param_def]
  change Nat.gcd ((Fintype.card FQ - 1) / (q - 1)) (q - 1) = Nat.gcd m (q - 1)
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd ((hmod.dvd_iff (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd ((hmod.dvd_iff (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _))

/-- When `N = q - 1` and `gcd(m, q - 1) = 1` (equivalently `N₁ = 1`),
`irrCyclicCode Fq FQ (q - 1) α` is monomially equivalent to `TauCeti.simplexCode Fq FQ`. -/
theorem irrCyclicCode_isMonomialEquivalent_simplexCode (Fq FQ : Type*) [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {α : FQˣ} (hα : IsPrimitiveElem α)
    (hcop : Nat.gcd (Module.finrank Fq FQ) (Fintype.card Fq - 1) = 1) :
    TauCeti.IsMonomialEquivalent (irrCyclicCode Fq FQ (Fintype.card Fq - 1) α)
      (TauCeti.simplexCode Fq FQ) := by
  classical
  set q := Fintype.card Fq; set Q := Fintype.card FQ
  set N := q - 1; set n := (Q - 1) / N; set θ : FQ := (α : FQ) ^ N
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  have hN : N ∣ Q - 1 := by
    change q - 1 ∣ Fintype.card FQ - 1; rw [hcard]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 (Module.finrank Fq FQ)
  have hcop_nN : Nat.Coprime n N := by
    have h1 := n1Param_eq_gcd_finrank_of_eq_card_sub_one Fq FQ
    rw [n1Param_def] at h1; exact h1.trans hcop
  have hθ_ne : ∀ t : Fin n, θ ^ t.1 ≠ 0 := fun t ↦ pow_ne_zero _ (pow_ne_zero _ α.ne_zero)
  let _ : Fintype (Projectivization Fq FQ) := Fintype.ofFinite _
  have hcard_P : Fintype.card (Projectivization Fq FQ) = n := by
    have hP := Projectivization.card' Fq FQ
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hP
    change Q = Fintype.card (Projectivization Fq FQ) * N + 1 at hP
    have hQ_pos : 1 ≤ Q := Fintype.card_pos
    exact Nat.eq_of_mul_eq_mul_right (pos_of_dvd_card_sub_one hN).1
      (by rw [mul_comm n N, Nat.mul_div_cancel' hN]; omega)
  let f : Fin n → Projectivization Fq FQ := fun t ↦ Projectivization.mk Fq (θ ^ t.1) (hθ_ne t)
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' Fq _ _ (hθ_ne t₁) (hθ_ne t₂)).mp h
    have ha0 : a ≠ 0 := fun h0 ↦ hθ_ne t₁ (by rw [← ha, h0, zero_smul])
    have hpow_a : (algebraMap Fq FQ a) ^ N = 1 := by
      have haN : (Units.mk0 a ha0) ^ N = 1 := by
        change (Units.mk0 a ha0) ^ (Fintype.card Fq - 1) = 1
        rw [← Fintype.card_units (α := Fq)]; exact pow_card_eq_one
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, Units.val_one, map_one] using
        congrArg (fun u : Fqˣ ↦ algebraMap Fq FQ (u : Fq)) haN
    have hpow_eq : (θ ^ N) ^ t₁.1 = (θ ^ N) ^ t₂.1 := by
      calc (θ ^ N) ^ t₁.1 = (θ ^ t₁.1) ^ N := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((algebraMap Fq FQ a) * θ ^ t₂.1) ^ N := by rw [← Algebra.smul_def, ha]
        _ = (θ ^ t₂.1) ^ N := by rw [mul_pow, hpow_a, one_mul]
        _ = (θ ^ N) ^ t₂.1 := by rw [← pow_mul, mul_comm, pow_mul]
    have hmod := pow_eq_pow_iff_modEq.mp (Units.ext (by simpa [θ] using hpow_eq) :
      ((α ^ N) ^ N) ^ t₁.1 = ((α ^ N) ^ N) ^ t₂.1)
    have hord : orderOf ((α ^ N) ^ N) = n := by
      rw [orderOf_pow, orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hN, hcop_nN.gcd_eq_one,
        Nat.div_one]
    rw [hord] at hmod; exact Fin.ext (hmod.eq_of_lt_of_lt t₁.2 t₂.2)
  let e : Fin n ≃ Projectivization Fq FQ := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard_P]⟩)
  let rep : Projectivization Fq FQ → FQ := fun p ↦ θ ^ (e.symm p).1
  have hmono : TauCeti.IsMonomialEquivalent (TauCeti.simplexCode Fq FQ)
      (TauCeti.simplexCodeWith Fq FQ rep) :=
    TauCeti.isMonomialEquivalent_simplexCodeWith Fq FQ fun p ↦
      ⟨hθ_ne (e.symm p), e.apply_symm_apply p⟩
  have _ : FiniteDimensional Fq FQ := Module.Finite.of_finite
  let trMap : FQ →ₗ[Fq] Module.Dual Fq FQ :=
    { toFun := fun β ↦ (Algebra.trace Fq FQ).comp (LinearMap.mul Fq FQ β)
      map_add' := fun _ _ ↦ by ext x; simp [map_add]
      map_smul' := fun _ _ ↦ by ext x; simp [map_smul] }
  have htr_inj : Function.Injective trMap := (injective_iff_map_eq_zero trMap).mpr fun β hβ ↦ by
    by_contra hβ0
    obtain ⟨y, hy⟩ := Algebra.trace_surjective Fq FQ 1
    have h1 := LinearMap.congr_fun hβ (β⁻¹ * y)
    dsimp [trMap] at h1; rw [mul_inv_cancel_left₀ hβ0, hy] at h1; exact one_ne_zero h1
  have htr_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp htr_inj
  have hcode_eq : irrCyclicCode Fq FQ N α =
      TauCeti.reindex (TauCeti.simplexCodeWith Fq FQ rep) e := by
    ext w; rw [mem_irrCyclicCode_iff, TauCeti.mem_reindex]
    constructor
    · rintro ⟨β, rfl⟩
      exact ⟨TauCeti.projectiveEvalLinearMapWith Fq FQ rep (trMap β),
        (TauCeti.mem_simplexCodeWith Fq FQ).mpr ⟨trMap β, rfl⟩,
        fun t ↦ by simp [rep, trMap, irrCyclicWord_apply, θ]⟩
    · rintro ⟨_, hx, hxw⟩
      obtain ⟨φ, rfl⟩ := (TauCeti.mem_simplexCodeWith Fq FQ).mp hx
      obtain ⟨β, rfl⟩ := htr_surj φ
      exact ⟨β, funext fun t ↦ by rw [← hxw t]; simp [rep, trMap, irrCyclicWord_apply, θ]⟩
  exact (hcode_eq ▸ TauCeti.isPermutationEquivalent_reindex _ e).isMonomialEquivalent.trans
    hmono.symm

/-- **Literal counterexample to Remark 33 (`main.tex:1147`)**: at `q = 3, m = 4, N = q - 1 = 2`
(`Fq = ZMod 3`, `FQ = GaloisField 3 4`), `n1Param = 2 ≠ 1`, `irrCyclicCode` has weights `30` and
`24` and minimum Hamming distance `24 ≠ 27 = d_H(TauCeti.simplexCode (ZMod 3) (GaloisField 3 4))`,
hence is not monomially equivalent to `TauCeti.simplexCode (ZMod 3) (GaloisField 3 4)`. -/
theorem remark_simplex_counterexample :
    let _ := Fintype.ofFinite (GaloisField 3 4)
    (∃ α : (GaloisField 3 4)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 3 4)ˣ, IsPrimitiveElem α →
        n1Param (ZMod 3) (GaloisField 3 4) 2 = 2 ∧
        hammingNorm (irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α 1) = 30 ∧
        hammingNorm (irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α (α : GaloisField 3 4)) = 24 ∧
        (irrCyclicCode (ZMod 3) (GaloisField 3 4) 2 α :
          Set (Fin ((Fintype.card (GaloisField 3 4) - 1) / 2) → ZMod 3)).hammingMinDist = 24 ∧
        ¬ TauCeti.IsMonomialEquivalent (irrCyclicCode (ZMod 3) (GaloisField 3 4) 2 α)
          (TauCeti.simplexCode (ZMod 3) (GaloisField 3 4)) := by
  intro _; classical
  refine ⟨?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (GaloisField 3 4)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα)⟩
  · have hQ : Fintype.card (GaloisField 3 4) = 81 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 3 4 (by norm_num)]; norm_num
    have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
    have hn1 : n1Param (ZMod 3) (GaloisField 3 4) 2 = 2 := by rw [n1Param_def, hQ, hq]; decide
    have h2_dvd : 2 ∣ Fintype.card (GaloisField 3 4) - 1 := by rw [hQ]; norm_num
    have hgp := gaussianPeriod_two 3 (FQ := GaloisField 3 4) (e := 4) (by rw [hQ]; norm_num) hα
      h2_dvd
    have hgp0 : gaussianPeriod 3 (GaloisField 3 4) 2 α 0 = -5 := by
      have h := hgp.2.1 (by norm_num)
      have hsqrt : (Real.sqrt (Fintype.card (GaloisField 3 4)) : ℂ) = 9 := by
        rw [hQ, Nat.cast_ofNat, show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hsqrt] at h; norm_num [Complex.I_sq] at h; exact h
    have hgp1 : gaussianPeriod 3 (GaloisField 3 4) 2 α 1 = 4 := by rw [hgp.2.2, hgp0]; norm_num
    have hw_of_class : ∀ {i : ℕ} {β : GaloisField 3 4},
        β ∈ cyclotomicClass (GaloisField 3 4) 2 α i →
        (i = 0 → hammingNorm (irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α β) = 30) ∧
        (i = 1 → hammingNorm (irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α β) = 24) := by
      intro i β hβ
      have hid := card_mul_hammingNorm_irrCyclicWord 3 h2_dvd hα
        (show β ∈ cyclotomicClass (GaloisField 3 4) (n1Param (ZMod 3) (GaloisField 3 4) 2) α i by
          rwa [hn1])
      have hQ_sub : ((Fintype.card (GaloisField 3 4) - 1 : ℕ) : ℂ) = 80 := by
        rw [hQ]; norm_num
      rw [hn1, hq, hQ_sub] at hid
      refine ⟨fun hi0 ↦ ?_, fun hi1 ↦ ?_⟩
      · rw [hi0, hgp0] at hid; norm_num at hid
        have hnat : 6 * hammingNorm (irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α β) = 180 := by
          exact_mod_cast hid
        omega
      · rw [hi1, hgp1] at hid; norm_num at hid
        have hnat : 6 * hammingNorm (irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α β) = 144 := by
          exact_mod_cast hid
        omega
    have hw1 : hammingNorm (irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α 1) = 30 :=
      (hw_of_class ((mem_cyclotomicClass_iff hα h2_dvd).mpr ⟨0, by simp⟩)).1 rfl
    have hwα : hammingNorm (irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α (α : GaloisField 3 4)) =
        24 := (hw_of_class ((mem_cyclotomicClass_iff hα h2_dvd).mpr ⟨0, by simp⟩)).2 rfl
    have hmin : (irrCyclicCode (ZMod 3) (GaloisField 3 4) 2 α :
        Set (Fin ((Fintype.card (GaloisField 3 4) - 1) / 2) → ZMod 3)).hammingMinDist = 24 := by
      have hcα : irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α (α : GaloisField 3 4) ∈
          irrCyclicCode (ZMod 3) (GaloisField 3 4) 2 α := mem_irrCyclicCode_iff.mpr ⟨_, rfl⟩
      have hcα0 : irrCyclicWord (ZMod 3) (GaloisField 3 4) 2 α (α : GaloisField 3 4) ≠ 0 :=
        fun h0 ↦ by rw [h0, hammingNorm_zero] at hwα; omega
      have hnt : (irrCyclicCode (ZMod 3) (GaloisField 3 4) 2 α :
          Set (Fin ((Fintype.card (GaloisField 3 4) - 1) / 2) → ZMod 3)).Nontrivial :=
        ⟨_, hcα, 0, Submodule.zero_mem _, hcα0⟩
      refine le_antisymm
        ((Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hcα hcα0).trans hwα.le) ?_
      rw [Set.le_hammingMinDist_iff hnt]; intro x hx y hy hxy
      rw [TauCeti.hammingDist_eq_hammingNorm_sub]
      obtain ⟨β, hβ⟩ := mem_irrCyclicCode_iff.mp
        (Submodule.sub_mem (irrCyclicCode (ZMod 3) (GaloisField 3 4) 2 α) hx hy)
      have hβ0 : β ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hxy (by rw [← hβ, h0, map_zero])
      have hbi : β ∈ (Finset.range 2).biUnion (cyclotomicClass (GaloisField 3 4) 2 α) := by
        rw [biUnion_cyclotomicClass_eq_erase_zero hα h2_dvd]
        exact Finset.mem_erase.mpr ⟨hβ0, Finset.mem_univ _⟩
      rcases Finset.mem_biUnion.mp hbi with ⟨j, hj, hβj⟩
      have hj2 : j = 0 ∨ j = 1 := by have := Finset.mem_range.mp hj; omega
      rw [← hβ]
      rcases hj2 with rfl | rfl
      · exact ((hw_of_class hβj).1 rfl).ge.trans' (by omega)
      · exact ((hw_of_class hβj).2 rfl).ge
    have hnot : ¬ TauCeti.IsMonomialEquivalent (irrCyclicCode (ZMod 3) (GaloisField 3 4) 2 α)
        (TauCeti.simplexCode (ZMod 3) (GaloisField 3 4)) := fun heq ↦ by
      let _ : Fintype (Projectivization (ZMod 3) (GaloisField 3 4)) := Fintype.ofFinite _
      have hdist_eq := heq.hammingMinDist_eq
      have hdim_G : Module.finrank (ZMod 3) (GaloisField 3 4) = 4 :=
        GaloisField.finrank 3 (by norm_num)
      rw [hmin, TauCeti.hammingMinDist_simplexCode, hq, hdim_G] at hdist_eq
      norm_num at hdist_eq
    exact ⟨hn1, hw1, hwα, hmin, hnot⟩

end SimplexRemark

end Papers.arxiv_2203_11567
