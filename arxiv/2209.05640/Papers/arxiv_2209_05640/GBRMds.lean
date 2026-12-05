module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxu Hou, Mario Blaum, "On MDS Condition
   and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and Generalized Blaum-Roth
   Codes", arXiv:2209.05640 (v1), https://arxiv.org/abs/2209.05640. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Papers.arxiv_2209_05640.Recoverable

/-!
# MDS Condition for Generalized Blaum-Roth (GBR) Codes (Theorem 4 and Full-Length $g(x) = 1$)

Formalizes Section III (`\label{sec:mds}`, lines 696–737) of Hanxu Hou and Mario Blaum,
*"On MDS Condition and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and
Generalized Blaum-Roth Codes"* (`arXiv:2209.05640v1`).

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2209_05640`.

## Main Definitions and Results

- `HasUniqueGBRMdsSolution`, `IsMDSGBR`, `isMDSGBR_iff_hasUniqueGBRMdsSolution`: The GBR MDS
  polynomial equation condition modulo $h(x)$ and column-erasure property.
- `isMDSGBR_iff_gbrArrayCode_erase`, `isMDSGBR_iff_isMDSArrayCode`: Bridges between `IsMDSGBR`
  and the canonical `TauCeti.IsMDSArrayCode` predicate on `gbrArrayCode F k r h`.
- `gebrColumnCyclicCodeEquivPolyQuot`, `gebrColumnCyclicCodeEquivPolyQuot_cyclicShift`,
  `gebrColumnCyclicCodeEquivPolyQuot_mul`,
  `hasUniqueMdsEquationSolution_iff_hasUniqueGBRMdsSolution`,
  `isNKRecoverableGEBR_iff_isMDSGBR`: Ring-module isomorphism and GEBR–GBR MDS reduction when
  $\gcd(g(x), h(x)) = \gcd(1 + x^\tau, h(x)) = 1$ (lines 701–707, citing [2, Lemma 2]).
- `gbr_hasUniqueMds_of_le`, `gbr_mds_of_le`, `gbr_isMDSArrayCode_of_le`,
  `gbr_not_hasUniqueMds_of_gt`, `gbr_not_mds_of_gt`, `gbr_not_isMDSArrayCode_of_gt`,
  `thm_mds4_mdsEquation`, `thm_mds4`, `thm_mds4_isMDSArrayCode`: **Theorem 4**
  (`\label{thm:mds4}`, lines 708–726).
- `example1_isMDSArrayCode`, `thm_mds4_part2_nonvacuous`: Joint non-vacuity witnesses for both
  parts of Theorem 4, verifying that Example 1 ($\textsf{GBR}(3, 3, 7, 2, 2, 1)$) is a
  $42$-dimensional `TauCeti.IsMDSArrayCode`.
- `gbr_g_eq_one_mds_full_length_iff_mdsEquation`, `gbr_g_eq_one_mds_full_length_iff`,
  `gbr_g_eq_one_isMDSArrayCode_full_length_iff`,
  `gbr_g_eq_one_mds_full_length_iff_exists_prime_pow`,
  `gbr_g_eq_one_isMDSArrayCode_full_length_iff_exists_prime_pow`: Necessary and sufficient MDS
  condition $\tau = p^\nu$ for full-length ($k + r = p\tau$) GBR codes with $g(x) = 1$
  (lines 728–732).
-/

public section

namespace Papers.arxiv_2209_05640

open Polynomial BigOperators Matrix

variable {F : Type*}

private theorem natDegree_one_add_X_pow [CommRing F] [Nontrivial F] (m : ℕ) :
    (1 + (X : F[X]) ^ m).natDegree = m := by
  rw [add_comm]
  simp

/-! ## Section III: GBR MDS Criteria and `TauCeti.IsMDSArrayCode` Equivalence -/

/-- The MDS polynomial equation condition for $\textsf{GBR}(p, \tau, k, r, q, g(x))$ codes with
parity-check polynomial $h(x)$ (Section III, lines 700–707): for every $1 \le i \le k + r - 1$,
$(1 + x^i) s(x) \equiv 0 \pmod{h(x)}$ has the unique solution $s(x) = 0$ of degree strictly less
than $\deg(h(x))$. -/
def HasUniqueGBRMdsSolution [CommRing F] (k r : ℕ) (h : F[X]) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k + r - 1 →
    ∀ s : F[X], s.degree < ((h.natDegree : ℕ) : WithBot ℕ) → h ∣ (1 + X ^ i) * s → s = 0

theorem hasUniqueGBRMdsSolution_def [CommRing F] (k r : ℕ) (h : F[X]) :
    HasUniqueGBRMdsSolution k r h =
      (∀ i : ℕ, 1 ≤ i → i ≤ k + r - 1 →
        ∀ s : F[X], s.degree < ((h.natDegree : ℕ) : WithBot ℕ) → h ∣ (1 + X ^ i) * s → s = 0) := by
  rfl

@[simp]
theorem hasUniqueGBRMdsSolution_iff [CommRing F] {k r : ℕ} {h : F[X]} :
    HasUniqueGBRMdsSolution k r h ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ k + r - 1 →
        ∀ s : F[X], s.degree < ((h.natDegree : ℕ) : WithBot ℕ) → h ∣ (1 + X ^ i) * s → s = 0 := by
  rfl

/-- A $\textsf{GBR}(p, \tau, k, r, q, g(x))$ code with parity-check polynomial $h(x)$ is MDS
(can recover up to any $r$ erased columns out of $k + r$ columns) if any GBR codeword vanishing on
$k$ columns is identically zero. -/
def IsMDSGBR [CommRing F] (k r : ℕ) (h : F[X]) : Prop :=
  ∀ c : Fin (k + r) → F[X], IsGBRCodeword k r h c →
    ∀ S : Finset (Fin (k + r)), S.card = k → (∀ j ∈ S, c j = 0) → c = 0

theorem isMDSGBR_def [CommRing F] (k r : ℕ) (h : F[X]) :
    IsMDSGBR k r h =
      (∀ c : Fin (k + r) → F[X], IsGBRCodeword k r h c →
        ∀ S : Finset (Fin (k + r)), S.card = k → (∀ j ∈ S, c j = 0) → c = 0) := by
  rfl

@[simp]
theorem isMDSGBR_iff [CommRing F] {k r : ℕ} {h : F[X]} :
    IsMDSGBR k r h ↔
      ∀ c : Fin (k + r) → F[X], IsGBRCodeword k r h c →
        ∀ S : Finset (Fin (k + r)), S.card = k → (∀ j ∈ S, c j = 0) → c = 0 := by
  rfl

theorem IsGBRCodeword.degree_lt [CommRing F] {k r : ℕ} {h : F[X]}
    {c : Fin (k + r) → F[X]} (hc : IsGBRCodeword k r h c) (j : Fin (k + r)) :
    (c j).degree < ((h.natDegree : ℕ) : WithBot ℕ) :=
  (isGBRCodeword_iff.mp hc).1 j

theorem IsGBRCodeword.synd_dvd [CommRing F] {k r : ℕ} {h : F[X]}
    {c : Fin (k + r) → F[X]} (hc : IsGBRCodeword k r h c) (u : Fin r) :
    h ∣ ∑ j : Fin (k + r), (X : F[X]) ^ ((u : ℕ) * (j : ℕ)) * c j :=
  (isGBRCodeword_iff.mp hc).2 u

/-- Under `IsMDSGBR`, any two GBR codewords agreeing on $k$ surviving columns are equal. -/
theorem IsMDSGBR.eq_of_eq_on_finset [CommRing F] {k r : ℕ} {h : F[X]}
    (hmds : IsMDSGBR k r h) {c₁ c₂ : Fin (k + r) → F[X]}
    (hc₁ : IsGBRCodeword k r h c₁) (hc₂ : IsGBRCodeword k r h c₂)
    (S : Finset (Fin (k + r))) (hS : S.card = k) (heq : ∀ j ∈ S, c₁ j = c₂ j) :
    c₁ = c₂ := by
  have hsub := hmds (c₁ - c₂) (hc₁.sub hc₂) S hS fun j hj ↦ sub_eq_zero.mpr (heq j hj)
  exact sub_eq_zero.mp hsub

/-- Characterization of `IsMDSGBR` in terms of erasure of $r$ columns on the canonical
`TauCeti.LinearArrayCode` realization `gbrArrayCode F k r h`. -/
theorem isMDSGBR_iff_gbrArrayCode_erase [CommRing F] {k r : ℕ} {h : F[X]} :
    IsMDSGBR k r h ↔
      ∀ c ∈ gbrArrayCode F k r h,
        ∀ S : Finset (Fin (k + r)), S.card = k → (∀ j ∈ S, c j = 0) → c = 0 := by
  constructor
  · intro hmds c hc S hS hcS
    have hpoly : IsGBRCodeword k r h (fun j ↦ TauCeti.codewordToPoly (c j)) :=
      mem_gbrArrayCode_iff.mp hc
    have hc_zero : (fun j ↦ TauCeti.codewordToPoly (c j)) = 0 :=
      hmds _ hpoly S hS fun j hj ↦ by simp [hcS j hj]
    funext j
    exact TauCeti.codewordToPoly_injective (by simpa using congrFun hc_zero j)
  · intro herase c hc S hS hcS
    let v : Fin (k + r) → Fin h.natDegree → F := fun j ↦ TauCeti.polyToCodeword h.natDegree (c j)
    have hcv : (fun j ↦ TauCeti.codewordToPoly (v j)) = c :=
      funext fun j ↦ TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hc.degree_lt j)
    have hv_mem : v ∈ gbrArrayCode F k r h := by
      rw [mem_gbrArrayCode_iff, hcv]
      exact hc
    have hv_zero : v = 0 := herase v hv_mem S hS fun j hj ↦ by
      dsimp [v]
      simp [hcS j hj]
    rw [← hcv, hv_zero]
    funext j
    simp

/-- Over any field $F$ and any polynomial $h(x) \in F[x]$, the GBR MDS property
`IsMDSGBR k r h` coincides with `TauCeti.IsMDSArrayCode (gbrArrayCode F k r h) k`. -/
theorem isMDSGBR_iff_isMDSArrayCode [Field F] {k r : ℕ} {h : F[X]} :
    IsMDSGBR k r h ↔ TauCeti.IsMDSArrayCode (gbrArrayCode F k r h) k := by
  classical
  rw [TauCeti.isMDSArrayCode_iff_finrank_and_erase_zero, isMDSGBR_iff_gbrArrayCode_erase]
  by_cases hh : h = 0
  · subst hh
    have hsub : ∀ c : Fin (k + r) → Fin (0 : F[X]).natDegree → F, c = 0 := by
      intro c
      funext j a
      rw [natDegree_zero] at a
      exact Fin.elim0 a
    have hcard0 : Fintype.card (Fin (0 : F[X]).natDegree) = 0 := by
      rw [Fintype.card_fin, natDegree_zero]
    have hfin0 : Module.finrank F (gbrArrayCode F k r 0) = 0 := by
      have hle0 :
          Module.finrank F (gbrArrayCode F k r 0) ≤
            Module.finrank F (Fin (k + r) → Fin (0 : F[X]).natDegree → F) :=
        Submodule.finrank_le _
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        Module.finrank_fintype_fun_eq_card, hcard0, mul_zero] at hle0
      exact Nat.eq_zero_of_le_zero hle0
    constructor
    · intro _
      refine ⟨by simp, ?_, fun _ _ c _ _ ↦ hsub c⟩
      rw [hfin0, hcard0, mul_zero]
    · intro _ c _ _ _ _
      exact hsub c
  · constructor
    · intro herase
      have hk_le : k ≤ Fintype.card (Fin (k + r)) := by simp
      have hfor_erase :
          ∀ Fset : Set (Fin (k + r)), Fset.ncard = Fintype.card (Fin (k + r)) - k →
            ∀ c ∈ gbrArrayCode F k r h, (∀ i ∉ Fset, c i = 0) → c = 0 := by
        intro Fset hF c hc hc0
        let S : Finset (Fin (k + r)) := Fsetᶜ.toFinset
        have hk_sub : k + r - k = r := by omega
        rw [Fintype.card_fin, hk_sub] at hF
        have hS_card : S.card = k := by
          have hsum := Set.ncard_add_ncard_compl Fset
          rw [Nat.card_eq_fintype_card, Fintype.card_fin, hF, Set.ncard_eq_toFinset_card'] at hsum
          dsimp [S]
          omega
        refine herase c hc S hS_card fun j hj ↦ hc0 j ?_
        simpa [S] using hj
      let eCod : (Fin r → PolyQuot F h) ≃ₗ[F] (Fin r → Fin h.natDegree → F) :=
        { toFun := fun v u ↦ (polyQuotEquivFin hh).symm (v u)
          invFun := fun w u ↦ polyQuotEquivFin hh (w u)
          left_inv := fun v ↦ funext fun u ↦ (polyQuotEquivFin hh).apply_symm_apply (v u)
          right_inv := fun w ↦ funext fun u ↦ (polyQuotEquivFin hh).symm_apply_apply (w u)
          map_add' := fun v₁ v₂ ↦ funext fun u ↦ map_add _ (v₁ u) (v₂ u)
          map_smul' := fun a v ↦ funext fun u ↦ map_smul _ a (v u) }
      let syndFin : (Fin (k + r) → Fin h.natDegree → F) →ₗ[F] (Fin r → Fin h.natDegree → F) :=
        eCod.toLinearMap.comp (gbrSyndromeMap F k r h)
      have hker_eq : LinearMap.ker syndFin = gbrArrayCode F k r h := by
        rw [gbrArrayCode_eq_ker_syndrome F k r h, LinearMap.ker_comp, eCod.ker, Submodule.comap_bot]
      have hdim_cod : Module.finrank F (Fin r → Fin h.natDegree → F) = r * h.natDegree := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hdim_dom :
          Module.finrank F (Fin (k + r) → Fin h.natDegree → F) = (k + r) * h.natDegree := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hrn := LinearMap.finrank_range_add_finrank_ker syndFin
      rw [hdim_dom, hker_eq] at hrn
      have hrange_le : Module.finrank F (LinearMap.range syndFin) ≤ r * h.natDegree :=
        (Submodule.finrank_le (LinearMap.range syndFin)).trans hdim_cod.le
      have hle_dim : k * h.natDegree ≤ Module.finrank F (gbrArrayCode F k r h) := by
        have : (k + r) * h.natDegree = k * h.natDegree + r * h.natDegree := by ring
        omega
      have hle_univ : k ≤ (Finset.univ : Finset (Fin (k + r))).card := by simp
      rcases Finset.exists_subset_card_eq hle_univ with ⟨S₀, -, hS₀⟩
      let res : gbrArrayCode F k r h →ₗ[F] (S₀ → Fin h.natDegree → F) :=
        { toFun := fun c j ↦ c.1 j.1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hres_inj : Function.Injective res := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        exact Subtype.ext (herase c.1 c.2 S₀ hS₀ fun j hj ↦ congrFun hc ⟨j, hj⟩)
      have hdim_S₀ : Module.finrank F (S₀ → Fin h.natDegree → F) = k * h.natDegree := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hS₀,
          smul_eq_mul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hdim_le : Module.finrank F (gbrArrayCode F k r h) ≤ k * h.natDegree := by
        simpa only [hdim_S₀] using LinearMap.finrank_le_finrank_of_injective hres_inj
      refine ⟨hk_le, ?_, hfor_erase⟩
      rw [Fintype.card_fin]
      exact le_antisymm hdim_le hle_dim
    · rintro ⟨-, -, herase⟩ c hc S hS hcS
      let Fset : Set (Fin (k + r)) := (Sᶜ : Finset (Fin (k + r)))
      have hFset : Fset.ncard = Fintype.card (Fin (k + r)) - k := by
        dsimp [Fset]
        rw [Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin, hS]
      refine herase Fset hFset c hc fun i hi ↦ hcS i ?_
      simpa [Fset] using hi

/-- Any divisor of $1 + x^m$ with $m > 0$ over a commutative ring is coprime to $x$. -/
theorem isCoprime_X_of_dvd_one_add_X_pow [CommRing F] {m : ℕ} {h : F[X]}
    (hm : 0 < m) (hdvd : h ∣ 1 + X ^ m) : IsCoprime h X := by
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, -X ^ (m - 1), ?_⟩
  have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  calc q * h + (-X ^ (m - 1)) * X
      = (h * q) - X ^ ((m - 1) + 1) := by rw [pow_succ]; ring
    _ = (1 + X ^ m) - X ^ m := by rw [← hq, hm1]
    _ = 1 := by ring

/-- If `IsMDSGBR k r h` holds with $r \ge 2$, then `HasUniqueGBRMdsSolution k r h` holds. -/
theorem hasUniqueGBRMdsSolution_of_isMDSGBR [CommRing F] [CharP F 2]
    {k r : ℕ} {h : F[X]} (hr : 2 ≤ r) (hmds : IsMDSGBR k r h) :
    HasUniqueGBRMdsSolution k r h := by
  classical
  intro i hi1 hikr s hs hdvd
  have hkr_pos : 0 < k + r := by omega
  have hi_lt : i < k + r := by omega
  let j0 : Fin (k + r) := ⟨0, hkr_pos⟩
  let ji : Fin (k + r) := ⟨i, hi_lt⟩
  have hne : ji ≠ j0 := by
    intro h0
    have : i = 0 := congrArg Fin.val h0
    omega
  let c : Fin (k + r) → F[X] := fun j ↦ if j = j0 ∨ j = ji then s else 0
  have hc : IsGBRCodeword k r h c := by
    rw [isGBRCodeword_iff]
    refine ⟨fun j ↦ ?_, fun u ↦ ?_⟩
    · dsimp [c]
      split_ifs
      · exact hs
      · rw [degree_zero]
        exact WithBot.bot_lt_coe h.natDegree
    · have hsum :
          (∑ j : Fin (k + r), (X : F[X]) ^ ((u : ℕ) * (j : ℕ)) * c j) =
            (1 + X ^ ((u : ℕ) * i)) * s := by
        rw [← Finset.sum_subset (s₁ := {j0, ji}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne.symm]
          dsimp [c, j0, ji]
          simp only [or_true, ↓reduceIte, pow_zero]
          ring
        · intro j _ hj
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          dsimp [c]
          rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (h0.elim hj.1 hj.2), mul_zero]
      rw [hsum]
      have hfactor :
          (1 + (X : F[X]) ^ ((u : ℕ) * i)) * s =
            geomSumPoly F (u : ℕ) i * ((1 + X ^ i) * s) := by
        calc (1 + (X : F[X]) ^ ((u : ℕ) * i)) * s
            = ((1 + X ^ i) * geomSumPoly F (u : ℕ) i) * s := by
              rw [one_add_X_pow_mul_geomSumPoly]
          _ = geomSumPoly F (u : ℕ) i * ((1 + X ^ i) * s) := by ring
      rw [hfactor]
      exact dvd_mul_of_dvd_right hdvd _
  have hcard_compl : (Finset.univ \ ({j0, ji} : Finset (Fin (k + r)))).card = k + r - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne.symm]
  have hk_le : k ≤ (Finset.univ \ ({j0, ji} : Finset (Fin (k + r)))).card := by omega
  rcases Finset.exists_subset_card_eq hk_le with ⟨S, hS_sub, hS_card⟩
  have hc0 : c = 0 := by
    refine hmds c hc S hS_card fun j hj ↦ ?_
    have hj_compl := hS_sub hj
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj_compl
    dsimp [c]
    exact ite_eq_right_iff.mpr fun h0 ↦ False.elim (h0.elim hj_compl.2.1 hj_compl.2.2)
  have hs0 : c j0 = 0 := congrFun hc0 j0
  dsimp [c] at hs0
  simpa using hs0

private theorem isUnit_leadingCoeff_of_geomSumPoly_eq_mul [CommRing F] [IsDomain F]
    {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) {g h : F[X]} (hgh : geomSumPoly F p τ = g * h) :
    IsUnit h.leadingCoeff := by
  have hmon : (geomSumPoly F p τ).Monic := monic_geomSumPoly hp hτ
  have hm0 : geomSumPoly F p τ ≠ 0 := hmon.ne_zero
  have hg0 : g ≠ 0 := fun h0 ↦ hm0 (by rw [hgh, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 ↦ hm0 (by rw [hgh, h0, mul_zero])
  have hlead : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hgh, hmon.leadingCoeff]
  exact isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, mul_comm h.leadingCoeff g.leadingCoeff ▸ hlead⟩

private theorem exists_monic_associated_of_isUnit_leadingCoeff [CommRing F] [Nontrivial F]
    {h : F[X]} (hlead : IsUnit h.leadingCoeff) :
    ∃ h₀ : F[X], h₀.Monic ∧ h₀.natDegree = h.natDegree ∧ ∀ f : F[X], h₀ ∣ f ↔ h ∣ f := by
  let u : Fˣ := hlead.unit
  let uInv : F := ((u⁻¹ : Fˣ) : F)
  let h₀ : F[X] := C uInv * h
  have hu : uInv * h.leadingCoeff = 1 := by
    dsimp [uInv]
    rw [← hlead.unit_spec]
    exact u.inv_mul
  have hprod_ne : (C uInv).leadingCoeff * h.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_C, hu]
    exact one_ne_zero
  refine ⟨h₀, ?_, Polynomial.natDegree_C_mul_eq_of_mul_eq_one (mul_comm uInv h.leadingCoeff ▸ hu),
    fun f ↦ ?_⟩
  · rw [Polynomial.Monic, leadingCoeff_mul' hprod_ne, leadingCoeff_C, hu]
  · constructor
    · rintro ⟨q, hq⟩
      refine ⟨C uInv * q, ?_⟩
      rw [hq]
      dsimp [h₀]
      ring
    · rintro ⟨q, hq⟩
      refine ⟨C (u : F) * q, ?_⟩
      rw [hq]
      dsimp [h₀]
      calc h * q = 1 * (h * q) := (one_mul _).symm
        _ = C (uInv * (u : F)) * (h * q) := by dsimp [uInv]; rw [u.inv_mul, map_one]
        _ = C uInv * h * (C (u : F) * q) := by rw [C_mul]; ring

private theorem gbr_dvd_of_one_add_X_pow_mul_dvd [CommRing F] [Nontrivial F]
    {k r i : ℕ} {h f : F[X]} (hlead : IsUnit h.leadingCoeff)
    (hsol : HasUniqueGBRMdsSolution k r h) (hi1 : 1 ≤ i) (hikr : i ≤ k + r - 1)
    (hdvd : h ∣ (1 + X ^ i) * f) : h ∣ f := by
  rcases exists_monic_associated_of_isUnit_leadingCoeff hlead with ⟨h₀, hmonic, hdeg_eq, hdvd_eq⟩
  let rf : F[X] := f %ₘ h₀
  have hdecomp : rf + h₀ * (f /ₘ h₀) = f := Polynomial.modByMonic_add_div f h₀
  have hrf_sub : rf = f - h₀ * (f /ₘ h₀) := eq_sub_of_add_eq hdecomp
  have hrf_deg : rf.degree < ((h.natDegree : ℕ) : WithBot ℕ) := by
    rw [← hdeg_eq, ← Polynomial.degree_eq_natDegree hmonic.ne_zero]
    exact Polynomial.degree_modByMonic_lt f hmonic
  have hdvd_rf : h ∣ (1 + X ^ i) * rf := by
    have hdvd_rf₀ : h₀ ∣ (1 + X ^ i) * rf := by
      have heq : (1 + X ^ i) * rf = (1 + X ^ i) * f - h₀ * ((1 + X ^ i) * (f /ₘ h₀)) := by
        rw [hrf_sub]
        ring
      rw [heq]
      exact dvd_sub ((hdvd_eq _).mpr hdvd) ⟨(1 + X ^ i) * (f /ₘ h₀), rfl⟩
    exact (hdvd_eq _).mp hdvd_rf₀
  have hrf0 : rf = 0 := hsol i hi1 hikr rf hrf_deg hdvd_rf
  rw [hrf0, zero_add] at hdecomp
  exact (hdvd_eq f).mp ⟨f /ₘ h₀, hdecomp.symm⟩

private theorem gbr_dvd_of_prod_vandermonde_factors_dvd [CommRing F] [CharP F 2] [Nontrivial F]
    {ι : Type*} {k r : ℕ} {h : F[X]} (hlead : IsUnit h.leadingCoeff) (hcopX : IsCoprime h X)
    (hsol : HasUniqueGBRMdsSolution k r h) (T : Finset ι) (a b : ι → ℕ)
    (hab : ∀ x ∈ T, a x < b x ∧ b x < k + r) :
    ∀ {f : F[X]}, h ∣ (∏ x ∈ T, (X ^ (b x) - X ^ (a x))) * f → h ∣ f := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro f hdvd
    simpa using hdvd
  | @insert x T hx ih =>
    intro f hdvd
    have hdvd' :
        h ∣ (∏ y ∈ T, (X ^ (b y) - X ^ (a y))) * ((X ^ (b x) - X ^ (a x)) * f) := by
      rwa [Finset.prod_insert hx, mul_comm (X ^ (b x) - X ^ (a x)), mul_assoc] at hdvd
    have hx_ab := hab x (Finset.mem_insert_self x T)
    have hfactor :
        (X : F[X]) ^ (b x) - X ^ (a x) = X ^ (a x) * (1 + X ^ (b x - a x)) := by
      rw [CharTwo.sub_eq_add, mul_add, mul_one, ← pow_add,
        Nat.add_sub_of_le (le_of_lt hx_ab.1), add_comm]
    have hdvd_inner : h ∣ (X ^ (b x) - X ^ (a x)) * f :=
      ih (fun y hy ↦ hab y (Finset.mem_insert_of_mem hy)) hdvd'
    rw [hfactor, mul_assoc] at hdvd_inner
    have hdvd_step : h ∣ (1 + X ^ (b x - a x)) * f :=
      (hcopX.pow_right (n := a x)).dvd_of_dvd_mul_left hdvd_inner
    exact gbr_dvd_of_one_add_X_pow_mul_dvd hlead hsol (by omega) (by omega) hdvd_step

/-- If $h(x)$ has a unit leading coefficient and is coprime to $x$, then
`HasUniqueGBRMdsSolution k r h` implies `IsMDSGBR k r h`. -/
theorem isMDSGBR_of_hasUniqueGBRMdsSolution [CommRing F] [CharP F 2]
    {k r : ℕ} {h : F[X]} (hlead : IsUnit h.leadingCoeff) (hcopX : IsCoprime h X)
    (hsol : HasUniqueGBRMdsSolution k r h) :
    IsMDSGBR k r h := by
  classical
  rcases subsingleton_or_nontrivial F with _ | _
  · intro c _ _ _ _
    funext j
    exact Subsingleton.elim (c j) 0
  · intro c hc S hS hcS
    have hSc_card : Sᶜ.card = r := by
      rw [Finset.card_compl, Fintype.card_fin, hS]
      omega
    let e : Fin r ↪o Fin (k + r) := Sᶜ.orderEmbOfFin hSc_card
    let M : Matrix (Fin r) (Fin r) F[X] :=
      (Matrix.vandermonde fun a : Fin r ↦ (X : F[X]) ^ (e a : ℕ))ᵀ
    have hM_mulVec : ∀ u : Fin r, h ∣ M.mulVec (fun a ↦ c (e a)) u := by
      intro u
      have hsum_eq :
          M.mulVec (fun a ↦ c (e a)) u =
            ∑ j : Fin (k + r), X ^ ((u : ℕ) * (j : ℕ)) * c j := by
        have hsub :
            (∑ j : Fin (k + r), (X : F[X]) ^ ((u : ℕ) * (j : ℕ)) * c j) =
              ∑ j ∈ Sᶜ, X ^ ((u : ℕ) * (j : ℕ)) * c j := by
          refine (Finset.sum_subset (Finset.subset_univ Sᶜ) ?_).symm
          intro j _ hj
          rw [Finset.mem_compl, not_not] at hj
          rw [hcS j hj, mul_zero]
        rw [hsub]
        have hmap : Sᶜ = Finset.univ.map e.toEmbedding := by
          ext j
          simp [e]
        rw [hmap, Finset.sum_map]
        simp only [Matrix.mulVec, dotProduct, M, Matrix.transpose_apply, Matrix.vandermonde_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← pow_mul, mul_comm (e a : ℕ)]
        rfl
      rw [hsum_eq]
      exact hc.synd_dvd u
    have hdet_dvd : ∀ b : Fin r, h ∣ M.det * c (e b) := by
      intro b
      have hadj :
          M.det * c (e b) = (M.adjugate.mulVec (M.mulVec (fun a ↦ c (e a)))) b := by
        have h1 := congrFun (Matrix.mulVec_mulVec (fun a ↦ c (e a)) M.adjugate M) b
        rw [h1, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul]
      rw [hadj]
      unfold Matrix.mulVec dotProduct
      refine Finset.dvd_sum fun u _ ↦ dvd_mul_of_dvd_right (hM_mulVec u) _
    have hdet_eq :
        M.det =
          ∏ q ∈ Finset.univ.sigma (fun a : Fin r ↦ Finset.Ioi a),
            ((X : F[X]) ^ (e q.2 : ℕ) - X ^ (e q.1 : ℕ)) := by
      dsimp [M]
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      exact (Finset.prod_sigma Finset.univ (fun a : Fin r ↦ Finset.Ioi a)
        (fun q ↦ (X : F[X]) ^ (e q.2 : ℕ) - X ^ (e q.1 : ℕ))).symm
    have hce_zero : ∀ b : Fin r, c (e b) = 0 := by
      intro b
      have hdvd_b := hdet_dvd b
      rw [hdet_eq] at hdvd_b
      have hdvd_cb : h ∣ c (e b) :=
        gbr_dvd_of_prod_vandermonde_factors_dvd hlead hcopX hsol
          (Finset.univ.sigma (fun a : Fin r ↦ Finset.Ioi a))
          (fun q ↦ (e q.1 : ℕ)) (fun q ↦ (e q.2 : ℕ))
          (fun q hq ↦ ⟨e.strictMono (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2), (e q.2).isLt⟩)
          hdvd_b
      by_contra hcb0
      rcases hdvd_cb with ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h0 ↦ hcb0 (by rw [hq, h0, mul_zero])
      have hlead_prod : h.leadingCoeff * q.leadingCoeff ≠ 0 := by
        rcases isUnit_iff_exists_inv.mp hlead with ⟨u, hu⟩
        intro hzero
        have hq_lead0 : q.leadingCoeff = 0 := by
          calc q.leadingCoeff = (h.leadingCoeff * u) * q.leadingCoeff := by rw [hu, one_mul]
            _ = u * (h.leadingCoeff * q.leadingCoeff) := by ring
            _ = 0 := by rw [hzero, mul_zero]
        exact leadingCoeff_ne_zero.mpr hq0 hq_lead0
      have hdeg_le : ((h.natDegree : ℕ) : WithBot ℕ) ≤ (c (e b)).degree := by
        rw [degree_eq_natDegree hcb0, hq, natDegree_mul' hlead_prod, Nat.cast_le]
        exact Nat.le_add_right h.natDegree q.natDegree
      exact not_lt_of_ge hdeg_le (hc.degree_lt (e b))
    funext j
    rw [Pi.zero_apply]
    by_cases hj : j ∈ S
    · exact hcS j hj
    · have hj_compl : j ∈ Sᶜ := Finset.mem_compl.mpr hj
      have hj_range : j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hj_compl
      rcases hj_range with ⟨b, rfl⟩
      exact hce_zero b

/-- Equivalence of `IsMDSGBR k r h` and `HasUniqueGBRMdsSolution k r h` when $r \ge 2$ and
$h(x)$ has unit leading coefficient and is coprime to $x$. -/
theorem isMDSGBR_iff_hasUniqueGBRMdsSolution [CommRing F] [CharP F 2]
    {k r : ℕ} {h : F[X]} (hr : 2 ≤ r) (hlead : IsUnit h.leadingCoeff) (hcopX : IsCoprime h X) :
    IsMDSGBR k r h ↔ HasUniqueGBRMdsSolution k r h :=
  ⟨hasUniqueGBRMdsSolution_of_isMDSGBR hr,
    isMDSGBR_of_hasUniqueGBRMdsSolution hlead hcopX⟩

/-! ## Section III: Column-Code Isomorphism, Theorem 4,
and Full-Length $g(x) = 1$ -/

/-- Ring-module equivalence $\mathcal{C}_{p\tau}(g(x), \tau, q, d) \simeq \mathbb{F}_q[x]/(h(x))$
when $\Phi_{p, \tau}(x) = g(x) h(x)$ with $\gcd(g(x), h(x)) = \gcd(1 + x^\tau, h(x)) = 1$
(Section II.B, lines 331–334; Section III, lines 701–705, citing [2, Lemma 2]). -/
noncomputable def gebrColumnCyclicCodeEquivPolyQuot [CommRing F] [CharP F 2]
    {p τ : ℕ} [NeZero (p * τ)] {g h : F[X]}
    (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h) :
    gebrColumnCyclicCode F p τ g ≃ₗ[F] PolyQuot F h := by
  classical
  have hcop : IsCoprime ((1 + X ^ τ) * g) h := hcop_th.mul_left hcop_gh
  let u := hcop.choose
  let v := hcop.choose_spec.choose
  have hbez : u * ((1 + X ^ τ) * g) + v * h = 1 := hcop.choose_spec.choose_spec
  let eIdem : F[X] := u * ((1 + X ^ τ) * g)
  have hprod : (1 + X ^ τ) * g * h = 1 + X ^ (p * τ) := by
    rw [mul_assoc, ← hgh, one_add_X_pow_mul_geomSumPoly]
  have hg_dvd : g ∣ geomSumPoly F p τ := ⟨h, hgh⟩
  let toQuot : gebrColumnCyclicCode F p τ g →ₗ[F] PolyQuot F h :=
    { toFun := fun c ↦ toPolyQuot h (TauCeti.codewordToPoly c.1)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun a c ↦ by simp [toPolyQuot_smul] }
  let liftPoly : PolyQuot F h → F[X] :=
    Quotient.lift (fun f ↦ cyclicRepr (p * τ) (eIdem * f)) (fun f₁ f₂ hrel ↦ by
      have hh : h ∣ f₁ - f₂ :=
        Ideal.mem_span_singleton.mp
          ((Submodule.quotientRel_def (Ideal.span ({h} : Set F[X]))).mp hrel)
      rcases hh with ⟨q, hq⟩
      have hdvd_diff : 1 + X ^ (p * τ) ∣ eIdem * f₁ - eIdem * f₂ := by
        refine ⟨u * q, ?_⟩
        calc eIdem * f₁ - eIdem * f₂ = u * ((1 + X ^ τ) * g) * (f₁ - f₂) := by
                dsimp [eIdem]; ring
          _ = u * ((1 + X ^ τ) * g) * (h * q) := by rw [hq]
          _ = ((1 + X ^ τ) * g * h) * (u * q) := by ring
          _ = (1 + X ^ (p * τ)) * (u * q) := by rw [hprod]
      have hcyc : ∀ ℓ : ZMod (p * τ),
          cyclicCoeff (p * τ) (eIdem * f₁) ℓ = cyclicCoeff (p * τ) (eIdem * f₂) ℓ := by
        intro ℓ
        have hz := cyclicCoeff_eq_zero_of_one_add_X_pow_dvd hdvd_diff ℓ
        rw [CharTwo.sub_eq_add, cyclicCoeff_add] at hz
        exact CharTwo.add_eq_zero.mp hz
      simp only [cyclicRepr_def]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hcyc ℓ])
  have hlift_mem : ∀ q : PolyQuot F h, MemColumnPolyCode p τ g (liftPoly q) := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change MemColumnPolyCode p τ g (cyclicRepr (p * τ) (eIdem * f))
    exact memColumnPolyCode_cyclicRepr hg_dvd ⟨u * f, by dsimp [eIdem]; ring⟩
  let invFun : PolyQuot F h → gebrColumnCyclicCode F p τ g := fun q ↦
    ⟨TauCeti.polyToCodeword (p * τ) (liftPoly q),
      (mem_gebrColumnCyclicCode_iff_memColumnPolyCode _).mpr (by
        rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hlift_mem q).degree_lt]
        exact hlift_mem q)⟩
  have he1 : 1 - eIdem = v * h := by
    rw [sub_eq_iff_eq_add]
    calc (1 : F[X]) = eIdem + v * h := hbez.symm
      _ = v * h + eIdem := add_comm _ _
  have he2 : eIdem - 1 = -(v * h) := by
    rw [sub_eq_iff_eq_add]
    calc eIdem = (eIdem + v * h) - v * h := by ring
      _ = 1 - v * h := by rw [hbez]
      _ = -(v * h) + 1 := by ring
  have hleft : Function.LeftInverse invFun toQuot := by
    intro c
    ext i
    dsimp [invFun, toQuot]
    let s : F[X] := TauCeti.codewordToPoly c.1
    have hs_mem : MemColumnPolyCode p τ g s :=
      (mem_gebrColumnCyclicCode_iff_memColumnPolyCode c.1).mp c.2
    have hlift_eq :
        liftPoly (toPolyQuot h s) = cyclicRepr (p * τ) (eIdem * s) := by
      simp only [liftPoly, toPolyQuot_def]
      rfl
    have hdiff_s : 1 + X ^ (p * τ) ∣ s - cyclicRepr (p * τ) (eIdem * s) := by
      have hdvd1 : 1 + X ^ (p * τ) ∣ s - eIdem * s := by
        rcases hs_mem.dvd with ⟨q, hsq⟩
        refine ⟨v * q, ?_⟩
        calc s - eIdem * s = (1 - eIdem) * s := by ring
          _ = (v * h) * (((1 + X ^ τ) * g) * q) := by rw [he1, hsq]
          _ = ((1 + X ^ τ) * g * h) * (v * q) := by ring
          _ = (1 + X ^ (p * τ)) * (v * q) := by rw [hprod]
      have hdvd2 := one_add_X_pow_dvd_add_cyclicRepr' (p * τ) (eIdem * s)
      have hsum : s - cyclicRepr (p * τ) (eIdem * s) =
          (s - eIdem * s) + (eIdem * s + cyclicRepr (p * τ) (eIdem * s)) := by
        rw [CharTwo.sub_eq_add s _, CharTwo.sub_eq_add s _, ← add_assoc,
          add_assoc s (eIdem * s) (eIdem * s), CharTwo.add_self_eq_zero, add_zero]
      rw [hsum]
      exact dvd_add hdvd1 hdvd2
    have hdeg_diff :
        (s - cyclicRepr (p * τ) (eIdem * s)).degree < ((p * τ : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt (degree_sub_le _ _)
        (max_lt hs_mem.degree_lt (degree_cyclicRepr_lt (p * τ) (eIdem * s)))
    have hzero : s - cyclicRepr (p * τ) (eIdem * s) = 0 :=
      eq_zero_of_degree_lt_of_one_add_X_pow_dvd hdeg_diff hdiff_s
    have hpoly_eq : cyclicRepr (p * τ) (eIdem * s) = s := (sub_eq_zero.mp hzero).symm
    change (TauCeti.polyToCodeword (p * τ) (liftPoly (toPolyQuot h s))) i = c.1 i
    rw [hlift_eq, hpoly_eq]
    exact congrFun (TauCeti.polyToCodeword_codewordToPoly c.1) i
  have hright : Function.RightInverse invFun toQuot := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change toPolyQuot h (TauCeti.codewordToPoly (TauCeti.polyToCodeword (p * τ)
      (liftPoly (Ideal.Quotient.mk (Ideal.span ({h} : Set F[X])) f)))) =
      Ideal.Quotient.mk (Ideal.span ({h} : Set F[X])) f
    have hlift_eq :
        liftPoly (Ideal.Quotient.mk (Ideal.span ({h} : Set F[X])) f) =
          cyclicRepr (p * τ) (eIdem * f) := rfl
    have hdeg : (cyclicRepr (p * τ) (eIdem * f)).degree < ((p * τ : ℕ) : WithBot ℕ) :=
      degree_cyclicRepr_lt (p * τ) (eIdem * f)
    rw [hlift_eq, TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg, ← toPolyQuot_def]
    refine toPolyQuot_eq_iff.mpr ?_
    have hh1 : h ∣ eIdem * f + cyclicRepr (p * τ) (eIdem * f) :=
      dvd_trans ⟨(1 + X ^ τ) * g, by rw [mul_comm h, hprod]⟩
        (one_add_X_pow_dvd_add_cyclicRepr' (p * τ) (eIdem * f))
    have hh2 : h ∣ eIdem * f - f := ⟨-v * f, by calc
      eIdem * f - f = (eIdem - 1) * f := by ring
      _ = -(v * h) * f := by rw [he2]
      _ = h * (-v * f) := by ring⟩
    have heq : cyclicRepr (p * τ) (eIdem * f) - f =
        (eIdem * f + cyclicRepr (p * τ) (eIdem * f)) + (eIdem * f - f) := by
      rw [CharTwo.sub_eq_add (cyclicRepr _ _) f, CharTwo.sub_eq_add (eIdem * f) f]
      calc cyclicRepr (p * τ) (eIdem * f) + f
          = (cyclicRepr (p * τ) (eIdem * f) + (eIdem * f + eIdem * f)) + f := by
            rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (eIdem * f + cyclicRepr (p * τ) (eIdem * f)) + (eIdem * f + f) := by abel
    rw [heq]
    exact dvd_add hh1 hh2
  exact LinearEquiv.ofBijective toQuot
    ⟨hleft.injective, fun q ↦ ⟨invFun q, hright q⟩⟩

/-- Defining action of `gebrColumnCyclicCodeEquivPolyQuot` as projection to
$\mathbb{F}_q[x]/(h(x))$. -/
theorem gebrColumnCyclicCodeEquivPolyQuot_apply [CommRing F] [CharP F 2]
    {p τ : ℕ} [NeZero (p * τ)] {g h : F[X]}
    (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (c : gebrColumnCyclicCode F p τ g) :
    gebrColumnCyclicCodeEquivPolyQuot hgh hcop_gh hcop_th c =
      toPolyQuot h (TauCeti.codewordToPoly c.1) := by
  rfl

/-- `gebrColumnCyclicCodeEquivPolyQuot` intertwines cyclic shift in
$\mathcal{C}_{p\tau}(g(x), \tau, q, d)$ with multiplication by $x$ in $\mathbb{F}_q[x]/(h(x))$. -/
theorem gebrColumnCyclicCodeEquivPolyQuot_cyclicShift [CommRing F] [CharP F 2]
    {p τ : ℕ} [NeZero (p * τ)] {g h : F[X]}
    (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (c : gebrColumnCyclicCode F p τ g) :
    let v' := TauCeti.cyclicShift F (p * τ) c.1
    have hv' : v' ∈ gebrColumnCyclicCode F p τ g := by
      have hdvd : (1 + (X : F[X]) ^ τ) * g ∣ X ^ (p * τ) - 1 := by
        rw [CharTwo.sub_eq_add, add_comm ((X : F[X]) ^ (p * τ)) 1,
          ← one_add_X_pow_mul_geomSumPoly p τ, hgh]
        exact ⟨h, by ring⟩
      rw [gebrColumnCyclicCode_def]
      exact (TauCeti.isCyclicCode_iff.mp (TauCeti.isCyclicCode_cyclicCodeOfGenPoly hdvd)) c.1
        (by simpa only [gebrColumnCyclicCode_def] using c.2)
    gebrColumnCyclicCodeEquivPolyQuot hgh hcop_gh hcop_th ⟨v', hv'⟩ =
      toPolyQuot h X * gebrColumnCyclicCodeEquivPolyQuot hgh hcop_gh hcop_th c := by
  intro v' hv'
  rw [gebrColumnCyclicCodeEquivPolyQuot_apply, gebrColumnCyclicCodeEquivPolyQuot_apply]
  dsimp [v']
  rw [TauCeti.codewordToPoly_cyclicShift]
  have hdvd_h : h ∣ (X : F[X]) ^ (p * τ) - 1 := by
    rw [CharTwo.sub_eq_add, add_comm ((X : F[X]) ^ (p * τ)) 1,
      ← one_add_X_pow_mul_geomSumPoly p τ, hgh]
    exact ⟨(1 + X ^ τ) * g, by ring⟩
  rw [map_sub, map_mul, map_mul, toPolyQuot_eq_zero_iff.mpr hdvd_h, mul_zero, sub_zero]

/-- `gebrColumnCyclicCodeEquivPolyQuot` preserves cyclic multiplication modulo $1 + x^{p\tau}$
(Section II.B, lines 331–334; Section III, lines 701–705, citing [2, Lemma 2]). -/
theorem gebrColumnCyclicCodeEquivPolyQuot_mul [CommRing F] [CharP F 2]
    {p τ : ℕ} [NeZero (p * τ)] {g h : F[X]}
    (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (c₁ c₂ : gebrColumnCyclicCode F p τ g) :
    let prodPoly : F[X] :=
      cyclicRepr (p * τ) (TauCeti.codewordToPoly c₁.1 * TauCeti.codewordToPoly c₂.1)
    have hprod_mem : TauCeti.polyToCodeword (p * τ) prodPoly ∈ gebrColumnCyclicCode F p τ g := by
      have hc₁ : MemColumnPolyCode p τ g (TauCeti.codewordToPoly c₁.1) :=
        (mem_gebrColumnCyclicCode_iff_memColumnPolyCode c₁.1).mp c₁.2
      have hmem : MemColumnPolyCode p τ g prodPoly :=
        memColumnPolyCode_cyclicRepr ⟨h, hgh⟩
          (dvd_mul_of_dvd_left (memColumnPolyCode_iff.mp hc₁).2 _)
      rw [mem_gebrColumnCyclicCode_iff_memColumnPolyCode,
        TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (memColumnPolyCode_iff.mp hmem).1]
      exact hmem
    gebrColumnCyclicCodeEquivPolyQuot hgh hcop_gh hcop_th
        ⟨TauCeti.polyToCodeword (p * τ) prodPoly, hprod_mem⟩ =
      gebrColumnCyclicCodeEquivPolyQuot hgh hcop_gh hcop_th c₁ *
        gebrColumnCyclicCodeEquivPolyQuot hgh hcop_gh hcop_th c₂ := by
  intro prodPoly hprod_mem
  have hc₁ : MemColumnPolyCode p τ g (TauCeti.codewordToPoly c₁.1) :=
    (mem_gebrColumnCyclicCode_iff_memColumnPolyCode c₁.1).mp c₁.2
  have hmem : MemColumnPolyCode p τ g prodPoly :=
    memColumnPolyCode_cyclicRepr ⟨h, hgh⟩
      (dvd_mul_of_dvd_left (memColumnPolyCode_iff.mp hc₁).2 _)
  rw [gebrColumnCyclicCodeEquivPolyQuot_apply, gebrColumnCyclicCodeEquivPolyQuot_apply,
    gebrColumnCyclicCodeEquivPolyQuot_apply,
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (memColumnPolyCode_iff.mp hmem).1, ← map_mul]
  refine toPolyQuot_eq_iff.mpr ?_
  have hdvd_m : h ∣ 1 + (X : F[X]) ^ (p * τ) := by
    refine ⟨(1 + X ^ τ) * g, ?_⟩
    rw [← one_add_X_pow_mul_geomSumPoly p τ, hgh]
    ring
  rw [CharTwo.sub_eq_add, add_comm prodPoly]
  exact dvd_trans hdvd_m
    (one_add_X_pow_dvd_add_cyclicRepr' (p * τ)
      (TauCeti.codewordToPoly c₁.1 * TauCeti.codewordToPoly c₂.1))

/-- Equivalence between the GEBR MDS equation and the GBR MDS equation when $h(x)$ has unit
leading coefficient (`HasUniqueMdsEquationSolution p τ k r g ↔ HasUniqueGBRMdsSolution k r h`). -/
theorem hasUniqueMdsEquationSolution_iff_hasUniqueGBRMdsSolution_of_isUnit [CommRing F] [CharP F 2]
    {p τ k r : ℕ} [NeZero (p * τ)] {g h : F[X]}
    (hgh : geomSumPoly F p τ = g * h) (hlead : IsUnit h.leadingCoeff)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h) :
    HasUniqueMdsEquationSolution p τ k r g ↔ HasUniqueGBRMdsSolution k r h := by
  have hcop : IsCoprime ((1 + X ^ τ) * g) h := hcop_th.mul_left hcop_gh
  have hprod : (1 + X ^ τ) * g * h = 1 + X ^ (p * τ) := by
    rw [mul_assoc, ← hgh, one_add_X_pow_mul_geomSumPoly]
  have hg_dvd : g ∣ geomSumPoly F p τ := ⟨h, hgh⟩
  have hm_pos : 0 < p * τ := Nat.pos_of_ne_zero (NeZero.ne (p * τ))
  have hmonic_m : (1 + (X : F[X]) ^ (p * τ)).Monic := monic_one_add_X_pow hm_pos
  constructor
  · intro hmds i hi1 hikr q hq_deg hdvd
    let raw : F[X] := (1 + X ^ τ) * g * q
    let s : F[X] := cyclicRepr (p * τ) raw
    have hs_mem : MemColumnPolyCode p τ g s :=
      memColumnPolyCode_cyclicRepr hg_dvd ⟨q, rfl⟩
    have hdvd_raw : 1 + X ^ (p * τ) ∣ (1 + X ^ i) * raw := by
      rcases hdvd with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      calc (1 + (X : F[X]) ^ i) * ((1 + X ^ τ) * g * q)
          = (1 + X ^ τ) * g * ((1 + X ^ i) * q) := by ring
        _ = (1 + X ^ τ) * g * (h * u) := by rw [hu]
        _ = (1 + X ^ (p * τ)) * u := by rw [← mul_assoc, hprod]
    have hdvd_s : 1 + X ^ (p * τ) ∣ (1 + X ^ i) * s := by
      have hsum : 1 + X ^ (p * τ) ∣ raw + s := one_add_X_pow_dvd_add_cyclicRepr' (p * τ) raw
      have h1 : 1 + X ^ (p * τ) ∣ (1 + X ^ i) * (raw + s) := dvd_mul_of_dvd_right hsum _
      have heq : (1 + X ^ i) * s = (1 + X ^ i) * (raw + s) - (1 + X ^ i) * raw := by ring
      rw [heq]
      exact dvd_sub h1 hdvd_raw
    have hs0 : s = 0 := by
      rw [hasUniqueMdsEquationSolution_iff] at hmds
      exact hmds i hi1 hikr s hs_mem hdvd_s
    have hraw_dvd : 1 + X ^ (p * τ) ∣ raw := by
      have hsum : 1 + X ^ (p * τ) ∣ raw + s := one_add_X_pow_dvd_add_cyclicRepr' (p * τ) raw
      rwa [hs0, add_zero] at hsum
    have hh_raw : h ∣ (1 + X ^ τ) * g * q := by
      refine dvd_trans ⟨(1 + X ^ τ) * g, by rw [← hprod, mul_comm]⟩ hraw_dvd
    have hh_q : h ∣ q := hcop.symm.dvd_of_dvd_mul_left hh_raw
    by_contra hq0
    rcases hh_q with ⟨v, rfl⟩
    have hv0 : v ≠ 0 := fun hv ↦ hq0 (by rw [hv, mul_zero])
    have : Nontrivial F := ⟨⟨(h * v).leadingCoeff, 0, leadingCoeff_ne_zero.mpr hq0⟩⟩
    have hlead_prod : h.leadingCoeff * v.leadingCoeff ≠ 0 := by
      rcases isUnit_iff_exists_inv.mp hlead with ⟨u, hu⟩
      intro hzero
      have hv_lead0 : v.leadingCoeff = 0 := by
        calc v.leadingCoeff = (h.leadingCoeff * u) * v.leadingCoeff := by rw [hu, one_mul]
          _ = u * (h.leadingCoeff * v.leadingCoeff) := by ring
          _ = 0 := by rw [hzero, mul_zero]
      exact leadingCoeff_ne_zero.mpr hv0 hv_lead0
    have hhv0 : h * v ≠ 0 :=
      leadingCoeff_ne_zero.mp (by rw [leadingCoeff_mul' hlead_prod]; exact hlead_prod)
    have hdeg_le : ((h.natDegree : ℕ) : WithBot ℕ) ≤ (h * v).degree := by
      rw [degree_eq_natDegree hhv0, natDegree_mul' hlead_prod, Nat.cast_le]
      exact Nat.le_add_right h.natDegree v.natDegree
    exact not_lt_of_ge hdeg_le hq_deg
  · intro hgbr
    rw [hasUniqueMdsEquationSolution_iff]
    intro i hi1 hikr s hs hdvd
    by_cases hs0 : s = 0
    · exact hs0
    · have : Nontrivial F := ⟨⟨s.leadingCoeff, 0, leadingCoeff_ne_zero.mpr hs0⟩⟩
      have hs_deg : s.degree < ((p * τ : ℕ) : WithBot ℕ) := hs.degree_lt
      have hs_nat : s.natDegree < p * τ := by
        rw [degree_eq_natDegree hs0, Nat.cast_lt] at hs_deg
        exact hs_deg
      rcases hs.dvd with ⟨q, hsq⟩
      have hq0 : q ≠ 0 := fun h0 ↦ hs0 (by rw [hsq, h0, mul_zero])
      have hmq_eq : (1 + (X : F[X]) ^ (p * τ)) * q = s * h := by
        rw [← hprod, hsq]
        ring
      have hlead_m : (1 + (X : F[X]) ^ (p * τ)).leadingCoeff * q.leadingCoeff ≠ 0 := by
        rw [hmonic_m.leadingCoeff, one_mul]
        exact leadingCoeff_ne_zero.mpr hq0
      have hmq_nat : ((1 + (X : F[X]) ^ (p * τ)) * q).natDegree = p * τ + q.natDegree := by
        rw [natDegree_mul' hlead_m, natDegree_one_add_X_pow (p * τ)]
      have hsh_le : (s * h).natDegree ≤ s.natDegree + h.natDegree := natDegree_mul_le
      rw [← hmq_eq, hmq_nat] at hsh_le
      have hq_deg : q.degree < ((h.natDegree : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr (by omega))
      have hh_dvd_iq : h ∣ (1 + X ^ i) * q := by
        rcases hdvd with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        refine eq_of_monic_mul_eq_left hmonic_m ?_
        calc (1 + (X : F[X]) ^ (p * τ)) * ((1 + X ^ i) * q)
            = ((1 + X ^ i) * s) * h := by
              rw [hsq, ← hprod]
              ring
          _ = (1 + X ^ (p * τ)) * (h * u) := by
              rw [hu]
              ring
      rw [hasUniqueGBRMdsSolution_iff] at hgbr
      exact False.elim (hq0 (hgbr i hi1 hikr q hq_deg hh_dvd_iq))

/-- Over an integral domain $F$ of characteristic $2$, equivalence between the GEBR MDS condition
(`HasUniqueMdsEquationSolution p τ k r g`) and the GBR MDS condition
(`HasUniqueGBRMdsSolution k r h`) when $\Phi_{p, \tau}(x) = g(x) h(x)$ with
$\gcd(g(x), h(x)) = \gcd(1 + x^\tau, h(x)) = 1$ (Section III, lines 696–707, citing
[2, Lemma 2]). -/
theorem hasUniqueMdsEquationSolution_iff_hasUniqueGBRMdsSolution [CommRing F] [IsDomain F]
    [CharP F 2] {p τ k r : ℕ} (hp : 0 < p) (hτ : 0 < τ) {g h : F[X]}
    (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h) :
    HasUniqueMdsEquationSolution p τ k r g ↔ HasUniqueGBRMdsSolution k r h := by
  have : NeZero (p * τ) := ⟨(Nat.mul_pos hp hτ).ne'⟩
  exact hasUniqueMdsEquationSolution_iff_hasUniqueGBRMdsSolution_of_isUnit hgh
    (isUnit_leadingCoeff_of_geomSumPoly_eq_mul hp hτ hgh) hcop_gh hcop_th

/-- Direct equivalence between GEBR $(n, k)$ recoverability (`IsNKRecoverableGEBR p τ k r g`) and
GBR MDS (`IsMDSGBR k r h`) for all $k, r$ when $\Phi_{p,\tau}(x) = g(x) h(x)$ with
$\gcd(g(x), h(x)) = \gcd(1 + x^\tau, h(x)) = 1$ (Section II.B, lines 331–334; Section III,
lines 701–705, citing [2, Lemma 2]). -/
theorem isNKRecoverableGEBR_iff_isMDSGBR [CommRing F] [IsDomain F] [CharP F 2]
    {p τ k r : ℕ} (hp : 0 < p) (hτ : 0 < τ) {g h : F[X]}
    (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h) :
    IsNKRecoverableGEBR p τ k r g ↔ IsMDSGBR k r h := by
  have : NeZero (p * τ) := ⟨(Nat.mul_pos hp hτ).ne'⟩
  have hlead := isUnit_leadingCoeff_of_geomSumPoly_eq_mul hp hτ hgh
  rcases exists_monic_associated_of_isUnit_leadingCoeff hlead with ⟨h₀, hmonic, hdeg_eq, hdvd_eq⟩
  have hcop : IsCoprime ((1 + X ^ τ) * g) h := hcop_th.mul_left hcop_gh
  rcases hcop_th.mul_left hcop_gh with ⟨u, v, hbez⟩
  let eIdem : F[X] := u * ((1 + X ^ τ) * g)
  have hprod : (1 + X ^ τ) * g * h = 1 + X ^ (p * τ) := by
    rw [mul_assoc, ← hgh, one_add_X_pow_mul_geomSumPoly]
  have hg_dvd : g ∣ geomSumPoly F p τ := ⟨h, hgh⟩
  have hdvd_m : h ∣ 1 + (X : F[X]) ^ (p * τ) := ⟨(1 + X ^ τ) * g, by rw [← hprod, mul_comm]⟩
  have he2 : eIdem - 1 = -(v * h) := by
    rw [sub_eq_iff_eq_add]
    calc eIdem = (eIdem + v * h) - v * h := by ring
      _ = 1 - v * h := by rw [hbez]
      _ = -(v * h) + 1 := by ring
  constructor
  · intro hgebr c hc S hS hcS
    rw [isNKRecoverableGEBR_iff] at hgebr
    let c' : Fin (k + r) → F[X] := fun j ↦ cyclicRepr (p * τ) (eIdem * c j)
    have hc' : IsGEBRCodeword p τ k r g c' := by
      rw [isGEBRCodeword_iff]
      refine ⟨fun j ↦ memColumnPolyCode_cyclicRepr hg_dvd ⟨u * c j, by dsimp [eIdem]; ring⟩,
        fun row ↦ ?_⟩
      have hdvd_sum :
          1 + X ^ (p * τ) ∣
            ∑ j : Fin (k + r), (X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * (eIdem * c j) +
            ∑ j : Fin (k + r), X ^ ((row : ℕ) * (j : ℕ)) * c' j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.dvd_sum fun j _ ↦ ?_
        rw [← mul_add]
        exact dvd_mul_of_dvd_right (one_add_X_pow_dvd_add_cyclicRepr' (p * τ) (eIdem * c j)) _
      have hdvd_raw :
          1 + X ^ (p * τ) ∣
            ∑ j : Fin (k + r), (X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * (eIdem * c j) := by
        rw [← hprod]
        refine hcop.mul_dvd ?_ ?_
        · refine Finset.dvd_sum fun j _ ↦ ?_
          dsimp [eIdem]
          exact ⟨(X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * u * c j, by ring⟩
        · have hdvd_c := hc.synd_dvd row
          have hsub :
              (∑ j : Fin (k + r), (X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * (eIdem * c j)) -
                (∑ j : Fin (k + r), X ^ ((row : ℕ) * (j : ℕ)) * c j) =
                (eIdem - 1) * ∑ j : Fin (k + r), X ^ ((row : ℕ) * (j : ℕ)) * c j := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have hdvd_e : h ∣ eIdem - 1 := ⟨-v, by rw [he2]; ring⟩
          have hdvd_diff := dvd_mul_of_dvd_left hdvd_e
            (∑ j : Fin (k + r), (X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * c j)
          rw [← hsub] at hdvd_diff
          exact (dvd_sub_left hdvd_c).mp hdvd_diff
      have hadd := dvd_add hdvd_sum hdvd_raw
      have htwice :
          (∑ j : Fin (k + r), (X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * (eIdem * c j) +
              ∑ j : Fin (k + r), X ^ ((row : ℕ) * (j : ℕ)) * c' j) +
            ∑ j : Fin (k + r), X ^ ((row : ℕ) * (j : ℕ)) * (eIdem * c j) =
            ∑ j : Fin (k + r), X ^ ((row : ℕ) * (j : ℕ)) * c' j := by
        rw [add_comm _ (∑ j : Fin (k + r), (X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * (eIdem * c j)),
          ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rwa [htwice] at hadd
    have hc'_zero : c' = 0 := hgebr c' hc' S hS fun j hj ↦ by
      dsimp [c']
      rw [hcS j hj, mul_zero]
      simp [cyclicRepr_def]
    funext j
    rw [Pi.zero_apply]
    have hcj' : cyclicRepr (p * τ) (eIdem * c j) = 0 := congrFun hc'_zero j
    have hdvd_ec : 1 + X ^ (p * τ) ∣ eIdem * c j := by
      have h1 := one_add_X_pow_dvd_add_cyclicRepr' (p * τ) (eIdem * c j)
      rwa [hcj', add_zero] at h1
    have hh_c : h ∣ c j := by
      have hh_ec : h ∣ eIdem * c j := dvd_trans hdvd_m hdvd_ec
      have hh_e1 : h ∣ (eIdem - 1) * c j := ⟨-v * c j, by rw [he2]; ring⟩
      have heq : c j = eIdem * c j - (eIdem - 1) * c j := by ring
      rw [heq]
      exact dvd_sub hh_ec hh_e1
    rcases hh_c with ⟨q, hq⟩
    by_contra hcj0
    have hq0 : q ≠ 0 := fun h0 ↦ hcj0 (by rw [hq, h0, mul_zero])
    have hh0 : h ≠ 0 := fun h0 ↦ hcj0 (by rw [hq, h0, zero_mul])
    have hdeg_le : ((h.natDegree : ℕ) : WithBot ℕ) ≤ (c j).degree := by
      rw [degree_eq_natDegree hcj0, hq, natDegree_mul hh0 hq0, Nat.cast_le]
      exact Nat.le_add_right h.natDegree q.natDegree
    exact not_lt_of_ge hdeg_le (hc.degree_lt j)
  · rw [isNKRecoverableGEBR_iff]
    intro hgbr c hc S hS hcS
    let c' : Fin (k + r) → F[X] := fun j ↦ (c j) %ₘ h₀
    have hc'_mod : ∀ j, h ∣ c j - c' j := fun j ↦ by
      refine (hdvd_eq _).mp ⟨(c j) /ₘ h₀, ?_⟩
      have hdec := Polynomial.modByMonic_add_div (c j) h₀
      calc c j - c' j = (c' j + h₀ * (c j /ₘ h₀)) - c' j := by dsimp [c']; rw [hdec]
        _ = h₀ * (c j /ₘ h₀) := by ring
    have hc' : IsGBRCodeword k r h c' := by
      rw [isGBRCodeword_iff]
      refine ⟨fun j ↦ ?_, fun row ↦ ?_⟩
      · dsimp [c']
        rw [← hdeg_eq, ← Polynomial.degree_eq_natDegree hmonic.ne_zero]
        exact Polynomial.degree_modByMonic_lt (c j) hmonic
      · have hdvd_c : h ∣ ∑ j : Fin (k + r), (X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * c j :=
          dvd_trans hdvd_m (hc.synd_dvd row)
        have hsub :
            (∑ j : Fin (k + r), (X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * c j) -
              (∑ j : Fin (k + r), X ^ ((row : ℕ) * (j : ℕ)) * c' j) =
              ∑ j : Fin (k + r), X ^ ((row : ℕ) * (j : ℕ)) * (c j - c' j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hdvd_diff :
            h ∣ ∑ j : Fin (k + r), (X : F[X]) ^ ((row : ℕ) * (j : ℕ)) * (c j - c' j) :=
          Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hc'_mod j) _
        rw [← hsub] at hdvd_diff
        exact (dvd_sub_right hdvd_c).mp hdvd_diff
    have hc'_zero : c' = 0 := hgbr c' hc' S hS fun j hj ↦ by
      dsimp [c']
      rw [hcS j hj, Polynomial.zero_modByMonic]
    funext j
    rw [Pi.zero_apply]
    have hcj' : (c j) %ₘ h₀ = 0 := congrFun hc'_zero j
    have hh_c : h ∣ c j := by
      have hdiff := hc'_mod j
      dsimp [c'] at hdiff
      rwa [hcj', sub_zero] at hdiff
    have hdvd_m_c : 1 + X ^ (p * τ) ∣ c j := by
      rw [← hprod]
      exact hcop.mul_dvd (hc.mem_col j).dvd hh_c
    exact eq_zero_of_degree_lt_of_one_add_X_pow_dvd (hc.mem_col j).degree_lt hdvd_m_c

private theorem gbr_hasUniqueMds_of_le_of_isUnit [CommRing F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hgh : geomSumPoly F p τ = g * h) (hlead : IsUnit h.leadingCoeff)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (hkr : k + r ≤ p ^ (ν + 1)) :
    HasUniqueGBRMdsSolution k r h := by
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp.pos ν)
  have : NeZero (p * τ) := ⟨ne_of_gt (Nat.mul_pos hp.pos hτ_pos)⟩
  rw [← hasUniqueMdsEquationSolution_iff_hasUniqueGBRMdsSolution_of_isUnit
    hgh hlead hcop_gh hcop_th]
  exact gebr_hasUniqueMdsEquationSolution_of_le hp hp_odd hτ hγ hcop hkr

/-- **Theorem 4(i)** (Eq. (3) form, Section III, lines 708–718):
Let $p$ be an odd prime, $\tau = \gamma p^\nu$ with $\gamma > 0$ and $\gcd(\gamma, p) = 1$, and
$\Phi_{p, \tau}(x) = g(x) h(x)$ with $\gcd(g(x), h(x)) = \gcd(1 + x^\tau, h(x)) = 1$. If
$k + r \le p^{\nu+1}$, then `HasUniqueGBRMdsSolution k r h` holds. -/
theorem gbr_hasUniqueMds_of_le [CommRing F] [IsDomain F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (hkr : k + r ≤ p ^ (ν + 1)) :
    HasUniqueGBRMdsSolution k r h := by
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp.pos ν)
  exact gbr_hasUniqueMds_of_le_of_isUnit hp hp_odd hτ hγ hcop hgh
    (isUnit_leadingCoeff_of_geomSumPoly_eq_mul hp.pos hτ_pos hgh) hcop_gh hcop_th hkr

/-- **Theorem 4(i)** (`\label{thm:mds4}`, Section III, lines 708–718):
Under the hypotheses of Theorem 4, if $k + r \le p^{\nu+1}$, then
$\textsf{GBR}(p, \tau, k, r, q, g(x))$ is MDS (`IsMDSGBR k r h`). -/
theorem gbr_mds_of_le [CommRing F] [IsDomain F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (hkr : k + r ≤ p ^ (ν + 1)) :
    IsMDSGBR k r h := by
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp.pos ν)
  have hdvd_m : h ∣ 1 + (X : F[X]) ^ (p * τ) := by
    refine ⟨(1 + X ^ τ) * g, ?_⟩
    rw [← one_add_X_pow_mul_geomSumPoly p τ, hgh]
    ring
  have hcopX : IsCoprime h X := isCoprime_X_of_dvd_one_add_X_pow (Nat.mul_pos hp.pos hτ_pos) hdvd_m
  exact isMDSGBR_of_hasUniqueGBRMdsSolution
    (isUnit_leadingCoeff_of_geomSumPoly_eq_mul hp.pos hτ_pos hgh) hcopX
    (gbr_hasUniqueMds_of_le hp hp_odd hτ hγ hcop hgh hcop_gh hcop_th hkr)

/-- **Theorem 4(i)** (`TauCeti.IsMDSArrayCode` form, Section III,
lines 708–718): Over any characteristic-$2$ field $F$, `gbrArrayCode F k r h` is a
`(k + r, k)` MDS array code (`TauCeti.IsMDSArrayCode (gbrArrayCode F k r h) k`) when
$k + r \le p^{\nu+1}$ and $\gcd(g(x), h(x)) = \gcd(1 + x^\tau, h(x)) = 1$. -/
theorem gbr_isMDSArrayCode_of_le [Field F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (hkr : k + r ≤ p ^ (ν + 1)) :
    TauCeti.IsMDSArrayCode (gbrArrayCode F k r h) k :=
  isMDSGBR_iff_isMDSArrayCode.mp
    (gbr_mds_of_le hp hp_odd hτ hγ hcop hgh hcop_gh hcop_th hkr)

private theorem gbr_not_hasUniqueMds_of_gt_of_isUnit [CommRing F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : 0 < p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ) (hcop : Nat.Coprime γ p)
    (hgh : geomSumPoly F p τ = g * h) (hlead : IsUnit h.leadingCoeff)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (hkr : p ^ (ν + 1) < k + r) (hng : ¬ (geomSumPoly F p (p ^ ν) ∣ g)) :
    ¬ HasUniqueGBRMdsSolution k r h := by
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp ν)
  have : NeZero (p * τ) := ⟨ne_of_gt (Nat.mul_pos hp hτ_pos)⟩
  rw [← hasUniqueMdsEquationSolution_iff_hasUniqueGBRMdsSolution_of_isUnit
    hgh hlead hcop_gh hcop_th]
  exact gebr_not_hasUniqueMdsEquationSolution_of_gt hp hτ hγ hcop ⟨h, hgh⟩ hkr hng

/-- **Theorem 4(ii)** (Eq. (3) form, Section III, lines 719–726):
Let $\tau = \gamma p^\nu$ with $\gamma > 0$ and $\gcd(\gamma, p) = 1$, and
$\Phi_{p, \tau}(x) = g(x) h(x)$ with $\gcd(g(x), h(x)) = \gcd(1 + x^\tau, h(x)) = 1$. If
$k + r > p^{\nu+1}$ and $\Phi_{p, p^\nu}(x) \nmid g(x)$, then
`¬ HasUniqueGBRMdsSolution k r h`. -/
theorem gbr_not_hasUniqueMds_of_gt [CommRing F] [IsDomain F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : 0 < p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ) (hcop : Nat.Coprime γ p)
    (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (hkr : p ^ (ν + 1) < k + r) (hng : ¬ (geomSumPoly F p (p ^ ν) ∣ g)) :
    ¬ HasUniqueGBRMdsSolution k r h := by
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp ν)
  exact gbr_not_hasUniqueMds_of_gt_of_isUnit hp hτ hγ hcop hgh
    (isUnit_leadingCoeff_of_geomSumPoly_eq_mul hp hτ_pos hgh) hcop_gh hcop_th hkr hng

/-- **Theorem 4(ii)** (`\label{thm:mds4}`, Section III, lines 719–726):
When $r \ge 2$, $k + r > p^{\nu+1}$, $\Phi_{p, p^\nu}(x) \nmid g(x)$, and
$\gcd(g(x), h(x)) = \gcd(1 + x^\tau, h(x)) = 1$, $\textsf{GBR}(p, \tau, k, r, q, g(x))$ is not
MDS (`¬ IsMDSGBR k r h`). -/
theorem gbr_not_mds_of_gt [CommRing F] [IsDomain F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : 0 < p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ) (hcop : Nat.Coprime γ p)
    (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (hr : 2 ≤ r) (hkr : p ^ (ν + 1) < k + r) (hng : ¬ (geomSumPoly F p (p ^ ν) ∣ g)) :
    ¬ IsMDSGBR k r h := fun hmds ↦
  gbr_not_hasUniqueMds_of_gt hp hτ hγ hcop hgh hcop_gh hcop_th hkr hng
    (hasUniqueGBRMdsSolution_of_isMDSGBR hr hmds)

/-- **Theorem 4(ii)** (`TauCeti.IsMDSArrayCode` form, Section III,
lines 719–726): Under the hypotheses of Theorem 4(ii) with $r \ge 2$ over a characteristic-$2$
field $F$, `¬ TauCeti.IsMDSArrayCode (gbrArrayCode F k r h) k`. -/
theorem gbr_not_isMDSArrayCode_of_gt [Field F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : 0 < p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ) (hcop : Nat.Coprime γ p)
    (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h)
    (hr : 2 ≤ r) (hkr : p ^ (ν + 1) < k + r) (hng : ¬ (geomSumPoly F p (p ^ ν) ∣ g)) :
    ¬ TauCeti.IsMDSArrayCode (gbrArrayCode F k r h) k := fun hmds ↦
  gbr_not_mds_of_gt hp hτ hγ hcop hgh hcop_gh hcop_th hr hkr hng
    (isMDSGBR_iff_isMDSArrayCode.mpr hmds)

/-- **Theorem 4** (Eq. (3) form, Section III, lines 708–726): Combined GBR MDS
condition in terms of `HasUniqueGBRMdsSolution k r h`. -/
theorem thm_mds4_mdsEquation [CommRing F] [IsDomain F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h) :
    (k + r ≤ p ^ (ν + 1) → HasUniqueGBRMdsSolution k r h) ∧
      (p ^ (ν + 1) < k + r → ¬ (geomSumPoly F p (p ^ ν) ∣ g) →
        ¬ HasUniqueGBRMdsSolution k r h) :=
  ⟨gbr_hasUniqueMds_of_le hp hp_odd hτ hγ hcop hgh hcop_gh hcop_th,
    gbr_not_hasUniqueMds_of_gt hp.pos hτ hγ hcop hgh hcop_gh hcop_th⟩

/-- **Theorem 4** (`\label{thm:mds4}`, Section III, lines 708–726): Combined MDS condition for
$\textsf{GBR}(p, \tau, k, r, q, g(x))$ codes (`IsMDSGBR k r h`) when
$\gcd(g(x), h(x)) = \gcd(1 + x^\tau, h(x)) = 1$. -/
theorem thm_mds4 [CommRing F] [IsDomain F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h) :
    (k + r ≤ p ^ (ν + 1) → IsMDSGBR k r h) ∧
      (2 ≤ r → p ^ (ν + 1) < k + r → ¬ (geomSumPoly F p (p ^ ν) ∣ g) →
        ¬ IsMDSGBR k r h) :=
  ⟨gbr_mds_of_le hp hp_odd hτ hγ hcop hgh hcop_gh hcop_th,
    gbr_not_mds_of_gt hp.pos hτ hγ hcop hgh hcop_gh hcop_th⟩

/-- **Theorem 4** (`TauCeti.IsMDSArrayCode` form, Section III, lines 708–726):
Combined MDS array-code characterization for `gbrArrayCode F k r h`. -/
theorem thm_mds4_isMDSArrayCode [Field F] [CharP F 2]
    {p τ γ ν k r : ℕ} {g h : F[X]}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hgh : geomSumPoly F p τ = g * h)
    (hcop_gh : IsCoprime g h) (hcop_th : IsCoprime (1 + X ^ τ) h) :
    (k + r ≤ p ^ (ν + 1) → TauCeti.IsMDSArrayCode (gbrArrayCode F k r h) k) ∧
      (2 ≤ r → p ^ (ν + 1) < k + r → ¬ (geomSumPoly F p (p ^ ν) ∣ g) →
        ¬ TauCeti.IsMDSArrayCode (gbrArrayCode F k r h) k) :=
  ⟨gbr_isMDSArrayCode_of_le hp hp_odd hτ hγ hcop hgh hcop_gh hcop_th,
    gbr_not_isMDSArrayCode_of_gt hp.pos hτ hγ hcop hgh hcop_gh hcop_th⟩

private theorem isCoprime_one_add_X_pow_geomSumPoly [CommRing F] [CharP F 2]
    {p : ℕ} (hp_odd : Odd p) (τ : ℕ) :
    IsCoprime (1 + (X : F[X]) ^ τ) (geomSumPoly F p τ) := by
  refine ⟨∑ ℓ ∈ Finset.range p, geomSumPoly F ℓ τ, 1, ?_⟩
  have hsum :
      (∑ ℓ ∈ Finset.range p, geomSumPoly F ℓ τ) * (1 + (X : F[X]) ^ τ) +
        1 * geomSumPoly F p τ = (p : F[X]) := by
    rw [Finset.sum_mul, one_mul]
    have hterm :
        ∀ ℓ ∈ Finset.range p,
          geomSumPoly F ℓ τ * (1 + (X : F[X]) ^ τ) = 1 + X ^ (ℓ * τ) := by
      intro ℓ _
      rw [mul_comm, one_add_X_pow_mul_geomSumPoly]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, geomSumPoly_def, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hsum, odd_natCast_eq_one hp_odd]

/-- **Joint non-vacuity of Theorem 4(i) via Example 1**: $\textsf{GBR}(3, 3, 7, 2, 2, 1)$
satisfies all hypotheses of Theorem 4(i) ($p = 3, \tau = 1 \cdot 3^1, k + r = 9 \le 3^2$), is
a $42$-dimensional `TauCeti.IsMDSArrayCode`, and contains the non-zero codeword `example1Codeword`.
-/
theorem example1_isMDSArrayCode :
    let C := gbrArrayCode (ZMod 2) 7 2 example1ParityCheckPoly
    IsMDSGBR 7 2 example1ParityCheckPoly ∧
      TauCeti.IsMDSArrayCode C 7 ∧
      Module.finrank (ZMod 2) C = 42 ∧
      ∃ c ∈ C, c ≠ 0 := by
  dsimp only
  have hcop_th : IsCoprime (1 + (X : (ZMod 2)[X]) ^ 3) example1ParityCheckPoly := by
    rw [example1ParityCheckPoly_def]
    exact isCoprime_one_add_X_pow_geomSumPoly ⟨1, rfl⟩ 3
  have hgh : geomSumPoly (ZMod 2) 3 3 = 1 * example1ParityCheckPoly := by
    rw [example1ParityCheckPoly_def, one_mul]
  have hmds : IsMDSGBR 7 2 example1ParityCheckPoly :=
    gbr_mds_of_le (p := 3) (τ := 3) (γ := 1) (ν := 1) (g := 1)
      Nat.prime_three ⟨1, rfl⟩ rfl Nat.one_pos (Nat.coprime_one_left 3) hgh
      isCoprime_one_left hcop_th (by decide)
  have harray : TauCeti.IsMDSArrayCode (gbrArrayCode (ZMod 2) 7 2 example1ParityCheckPoly) 7 :=
    isMDSGBR_iff_isMDSArrayCode.mp hmds
  have hfin : Module.finrank (ZMod 2) (gbrArrayCode (ZMod 2) 7 2 example1ParityCheckPoly) = 42 := by
    rw [harray.finrank_eq, Fintype.card_fin, example1ParityCheckPoly_natDegree]
  let c : Fin 9 → Fin example1ParityCheckPoly.natDegree → ZMod 2 :=
    fun j ↦ TauCeti.polyToCodeword example1ParityCheckPoly.natDegree (example1Codeword j)
  have hex1 := example1_isGBRCodeword_and_even_parity.1
  have hc_poly : (fun j ↦ TauCeti.codewordToPoly (c j)) = example1Codeword :=
    funext fun j ↦ TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hex1.degree_lt j)
  have hc_mem : c ∈ gbrArrayCode (ZMod 2) 7 2 example1ParityCheckPoly := by
    rw [mem_gbrArrayCode_iff, hc_poly]
    exact hex1
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 := congrFun hc_poly 0
    rw [hc0] at h0
    rw [example1Codeword_def] at h0
    simp at h0
  exact ⟨hmds, harray, hfin, c, hc_mem, hc_ne⟩

/-- **Joint non-vacuity of Theorem 4(ii)**: for $p = 3, \tau = 2, \gamma = 2, \nu = 0, k = 3,
r = 2, g(x) = 1, h(x) = 1 + x^2 + x^4$ over $\mathbb{F}_2$, all hypotheses of Theorem 4(ii) hold
jointly ($k + r = 5 > 3$, $k + r \le p\tau = 6$, $\Phi_{3, 1}(x) \nmid 1$,
$\gcd(1, h) = \gcd(1 + x^2, h) = 1$), and `gbrArrayCode (ZMod 2) 3 2 h` is not MDS. -/
theorem thm_mds4_part2_nonvacuous :
    let h : (ZMod 2)[X] := geomSumPoly (ZMod 2) 3 2
    Nat.Prime 3 ∧ Odd 3 ∧ (2 = 2 * 3 ^ 0) ∧ 0 < 2 ∧ Nat.Coprime 2 3 ∧
      geomSumPoly (ZMod 2) 3 2 = 1 * h ∧
      IsCoprime (1 : (ZMod 2)[X]) h ∧ IsCoprime (1 + X ^ 2) h ∧
      2 ≤ 2 ∧ (3 ^ (0 + 1) < 3 + 2 ∧ 3 + 2 ≤ 3 * 2) ∧
      ¬ (geomSumPoly (ZMod 2) 3 (3 ^ 0) ∣ (1 : (ZMod 2)[X])) ∧
      ¬ TauCeti.IsMDSArrayCode (gbrArrayCode (ZMod 2) 3 2 h) 3 := by
  dsimp only
  let h : (ZMod 2)[X] := geomSumPoly (ZMod 2) 3 2
  have hcop_th : IsCoprime (1 + (X : (ZMod 2)[X]) ^ 2) h :=
    isCoprime_one_add_X_pow_geomSumPoly ⟨1, rfl⟩ 2
  have hng : ¬ (geomSumPoly (ZMod 2) 3 (3 ^ 0) ∣ (1 : (ZMod 2)[X])) := by
    intro hdvd
    have hle : (geomSumPoly (ZMod 2) 3 (3 ^ 0)).natDegree ≤ (1 : (ZMod 2)[X]).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    rw [natDegree_geomSumPoly (by decide) (by decide), natDegree_one] at hle
    omega
  exact ⟨Nat.prime_three, ⟨1, rfl⟩, rfl, by decide, by decide, (one_mul _).symm,
    isCoprime_one_left, hcop_th, le_rfl, ⟨by decide, by decide⟩, hng,
    gbr_not_isMDSArrayCode_of_gt (p := 3) (τ := 2) (γ := 2) (ν := 0) (k := 3) (r := 2)
      (by decide) rfl (by decide) (by decide) (one_mul _).symm
      isCoprime_one_left hcop_th le_rfl (by decide) hng⟩

/-- **Full-length $g(x) = 1$ GBR MDS criterion** (Eq. (3) form, Section III, lines 728–732):
When $g(x) = 1$, $h(x) = \Phi_{p, \tau}(x)$, $k + r = p\tau$, and $\tau = \gamma p^\nu$
($\gamma > 0$, $\gcd(\gamma, p) = 1$), `HasUniqueGBRMdsSolution k r (geomSumPoly F p τ)` holds if
and only if $\gamma = 1$ (i.e., $\tau = p^\nu$). -/
theorem gbr_g_eq_one_mds_full_length_iff_mdsEquation [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ γ ν k r : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hkr : k + r = p * τ) :
    HasUniqueGBRMdsSolution k r (geomSumPoly F p τ) ↔ γ = 1 := by
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp.pos ν)
  have hmonic : (geomSumPoly F p τ).Monic := monic_geomSumPoly hp.pos hτ_pos
  have hgh : geomSumPoly F p τ = 1 * geomSumPoly F p τ := (one_mul _).symm
  have hcop_gh : IsCoprime (1 : F[X]) (geomSumPoly F p τ) := isCoprime_one_left
  have hcop_th : IsCoprime (1 + X ^ τ) (geomSumPoly F p τ) :=
    isCoprime_one_add_X_pow_geomSumPoly hp_odd τ
  constructor
  · intro hmds
    by_contra hne
    have hγ2 : 2 ≤ γ := by omega
    have hkr_gt : p ^ (ν + 1) < k + r := by
      rw [hkr, hτ]
      calc p ^ (ν + 1) = 1 * p ^ (ν + 1) := (one_mul _).symm
        _ < γ * p ^ (ν + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos (ν + 1))
        _ = p * (γ * p ^ ν) := by ring
    have hng : ¬ (geomSumPoly F p (p ^ ν) ∣ (1 : F[X])) := by
      rintro ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h0 ↦ one_ne_zero (by rw [hq, h0, mul_zero])
      have hmonic_pnu : (geomSumPoly F p (p ^ ν)).Monic :=
        monic_geomSumPoly hp.pos (pow_pos hp.pos ν)
      have hlead : (geomSumPoly F p (p ^ ν)).leadingCoeff * q.leadingCoeff ≠ 0 := by
        rw [hmonic_pnu.leadingCoeff, one_mul]
        exact leadingCoeff_ne_zero.mpr hq0
      have hnat_one : (1 : F[X]).natDegree = 0 := natDegree_one
      rw [hq, natDegree_mul' hlead, natDegree_geomSumPoly hp.pos (pow_pos hp.pos ν)] at hnat_one
      have hpos : 0 < (p - 1) * p ^ ν :=
        Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos ν)
      omega
    exact gbr_not_hasUniqueMds_of_gt_of_isUnit hp.pos hτ hγ hcop hgh
      (by rw [hmonic]; exact isUnit_one) hcop_gh hcop_th hkr_gt hng hmds
  · rintro rfl
    refine gbr_hasUniqueMds_of_le_of_isUnit hp hp_odd hτ hγ hcop hgh
      (by rw [hmonic]; exact isUnit_one) hcop_gh hcop_th ?_
    rw [hkr, hτ, one_mul, pow_succ']

/-- **Full-length $g(x) = 1$ GBR MDS criterion** (`IsMDSGBR` form, Section III, lines 728–732):
For $r \ge 2$ and $k + r = p\tau$ with $\tau = \gamma p^\nu$ ($\gamma > 0$, $\gcd(\gamma, p) = 1$),
`IsMDSGBR k r (geomSumPoly F p τ)` holds if and only if $\gamma = 1$ (i.e., $\tau = p^\nu$). -/
theorem gbr_g_eq_one_mds_full_length_iff [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ γ ν k r : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hr : 2 ≤ r) (hkr : k + r = p * τ) :
    IsMDSGBR k r (geomSumPoly F p τ) ↔ γ = 1 := by
  have hτ_pos : 0 < τ := by
    rw [hτ]
    exact Nat.mul_pos hγ (pow_pos hp.pos ν)
  have hmonic : (geomSumPoly F p τ).Monic := monic_geomSumPoly hp.pos hτ_pos
  have hdvd_m : geomSumPoly F p τ ∣ 1 + (X : F[X]) ^ (p * τ) :=
    ⟨1 + X ^ τ, by rw [← one_add_X_pow_mul_geomSumPoly p τ, mul_comm]⟩
  have hcopX : IsCoprime (geomSumPoly F p τ) X :=
    isCoprime_X_of_dvd_one_add_X_pow (Nat.mul_pos hp.pos hτ_pos) hdvd_m
  rw [isMDSGBR_iff_hasUniqueGBRMdsSolution hr (by rw [hmonic]; exact isUnit_one) hcopX]
  exact gbr_g_eq_one_mds_full_length_iff_mdsEquation hp hp_odd hτ hγ hcop hkr

/-- **Full-length $g(x) = 1$ GBR MDS criterion** (`TauCeti.IsMDSArrayCode` form, Section III,
lines 728–732): Over any characteristic-$2$ field $F$, for $r \ge 2$ and $k + r = p\tau$ with
$\tau = \gamma p^\nu$ ($\gamma > 0$, $\gcd(\gamma, p) = 1$),
`gbrArrayCode F k r (geomSumPoly F p τ)` is a `(p * τ, k)` MDS array code iff $\gamma = 1$. -/
theorem gbr_g_eq_one_isMDSArrayCode_full_length_iff [Field F] [CharP F 2]
    {p τ γ ν k r : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hτ : τ = γ * p ^ ν) (hγ : 0 < γ)
    (hcop : Nat.Coprime γ p) (hr : 2 ≤ r) (hkr : k + r = p * τ) :
    TauCeti.IsMDSArrayCode (gbrArrayCode F k r (geomSumPoly F p τ)) k ↔ γ = 1 := by
  rw [← isMDSGBR_iff_isMDSArrayCode]
  exact gbr_g_eq_one_mds_full_length_iff hp hp_odd hτ hγ hcop hr hkr

private theorem exists_coprime_mul_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ τ : ℕ, 0 < τ → ∃ γ ν : ℕ, τ = γ * p ^ ν ∧ 0 < γ ∧ Nat.Coprime γ p := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases hdvd : p ∣ t
    · rcases hdvd with ⟨t', rfl⟩
      have ht'_pos : 0 < t' := Nat.pos_of_mul_pos_left ht
      have ht'_lt : t' < p * t' := lt_mul_of_one_lt_left ht'_pos hp.one_lt
      rcases ih t' ht'_lt ht'_pos with ⟨γ, ν, ht', hγ, hcop⟩
      refine ⟨γ, ν + 1, ?_, hγ, hcop⟩
      rw [ht', pow_succ]
      ring
    · exact ⟨t, 0, by simp, ht, (hp.coprime_iff_not_dvd.mpr hdvd).symm⟩

/-- **Full-length $g(x) = 1$ GBR MDS criterion** (Section III, lines 728–732):
For any odd prime $p$, $\tau > 0$, $r \ge 2$, and $k + r = p\tau$,
`IsMDSGBR k r (geomSumPoly F p τ)` holds if and only if $\tau = p^\nu$ for some $\nu \ge 0$. -/
theorem gbr_g_eq_one_mds_full_length_iff_exists_prime_pow
    [CommRing F] [CharP F 2] [Nontrivial F]
    {p τ k r : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hτ : 0 < τ) (hr : 2 ≤ r)
    (hkr : k + r = p * τ) :
    IsMDSGBR k r (geomSumPoly F p τ) ↔ ∃ ν : ℕ, τ = p ^ ν := by
  rcases exists_coprime_mul_prime_pow hp τ hτ with ⟨γ, ν, hτ_eq, hγ, hcop⟩
  constructor
  · intro hmds
    have hγ1 := (gbr_g_eq_one_mds_full_length_iff hp hp_odd hτ_eq hγ hcop hr hkr).mp hmds
    exact ⟨ν, by rw [hτ_eq, hγ1, one_mul]⟩
  · rintro ⟨ν', rfl⟩
    exact (gbr_g_eq_one_mds_full_length_iff hp hp_odd (one_mul _).symm Nat.one_pos
      (Nat.coprime_one_left p) hr hkr).mpr rfl

/-- **Full-length $g(x) = 1$ GBR MDS criterion** (`TauCeti.IsMDSArrayCode` form, Section III,
lines 728–732): Over any characteristic-$2$ field $F$, for any odd prime $p$, $\tau > 0$,
$r \ge 2$, and $k + r = p\tau$, `gbrArrayCode F k r (geomSumPoly F p τ)` is a `(p * τ, k)` MDS
array code if and only if $\tau = p^\nu$ for some $\nu \ge 0$. -/
theorem gbr_g_eq_one_isMDSArrayCode_full_length_iff_exists_prime_pow [Field F] [CharP F 2]
    {p τ k r : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hτ : 0 < τ) (hr : 2 ≤ r)
    (hkr : k + r = p * τ) :
    TauCeti.IsMDSArrayCode (gbrArrayCode F k r (geomSumPoly F p τ)) k ↔ ∃ ν : ℕ, τ = p ^ ν := by
  rw [← isMDSGBR_iff_isMDSArrayCode]
  exact gbr_g_eq_one_mds_full_length_iff_exists_prime_pow hp hp_odd hτ hr hkr

end Papers.arxiv_2209_05640

end
