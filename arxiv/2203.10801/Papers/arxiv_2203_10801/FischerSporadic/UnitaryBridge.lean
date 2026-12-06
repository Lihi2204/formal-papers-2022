module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.FischerSporadic.Centralizer
public import Papers.arxiv_2203_10801.Unitary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_10801.OrthogonalCharThree.Bounds
import TauCeti.FieldTheory.Finite.Four

/-!
# Projective Special Unitary $PSU_n(2)$ Bridges for Fischer Sporadic Groups

This module proves that the center of $SU_n(2)$ ($n \ge 3$) consists of scalar matrices, that
$\varphi(PSU_n(2)) = \varphi(U_n(2))$, and transfers the $U_6(2)$ chain-extension properties to
`Group.ProjSpecialUnitaryGroupF4 6`.

## Main declarations

- `Papers.arxiv_2203_10801.center_specialUnitaryGroupF4_scalar`
- `Papers.arxiv_2203_10801.symEmbedBound_projSpecialUnitaryGroupF4_eq`
- `Papers.arxiv_2203_10801.psu6_no_eightChain`
- `Papers.arxiv_2203_10801.psu6_sixChain_unique_prepend`
- `Papers.arxiv_2203_10801.psu6_fiveChain_neighbor_card_of_indep`
-/

public section

namespace Papers.arxiv_2203_10801

section ClassicalBridges


private lemma f4_card : Nat.card F4 = 4 := GaloisField.card 2 2 two_ne_zero

private lemma f4_two_zero : (2 : F4) = 0 :=
  TauCeti.two_eq_zero_of_natCard_eq_four f4_card

private lemma f4_one_add_one_zero : (1 + 1 : F4) = 0 := by
  simpa [one_add_one_eq_two] using f4_two_zero

private lemma f4_add_self (x : F4) : x + x = 0 := by
  rw [← two_mul, f4_two_zero, zero_mul]

private lemma f4_frob_sq (x : F4) : σF4 x = x ^ 2 := f4_frob_apply x

private lemma f4_cube_eq_one {c : F4} (hc : c ≠ 0) : c ^ 3 = 1 := by
  obtain ⟨α, hα⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four f4_card
  have hα3 : α ^ 3 = 1 := by linear_combination (α - 1) * hα
  let instFin : Fintype F4 := Fintype.ofFinite F4
  let instDec : DecidableEq F4 := Classical.decEq F4
  have hmem : c ∈ @Finset.univ F4 instFin := @Finset.mem_univ F4 instFin c
  rw [@TauCeti.univ_eq_zero_one_root_sq F4 _ instFin instDec f4_card α hα] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, hc, false_or] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact one_pow 3
  · exact hα3
  · calc (α ^ 2) ^ 3 = (α ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hα3, one_pow]

private noncomputable def pairIsoVecF4 {n : ℕ} (i j : Fin n) (u : F4) : Fin n → F4 :=
  Pi.single i 1 + u • Pi.single j 1

private lemma pairIsoVecF4_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) (u : F4) :
    pairIsoVecF4 i j u ≠ 0 := fun h ↦ by
  have hi := congrFun h i
  simp [pairIsoVecF4, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi

private lemma pairIsoVecF4_iso {n : ℕ} {i j : Fin n} (hij : i ≠ j) {u : F4}
    (hu : σF4 u * u = 1) : HF4 n (pairIsoVecF4 i j u) (pairIsoVecF4 i j u) = 0 := by
  rw [LinearMap.stdHermitianFormF4_apply]
  change (∑ k : Fin n, σF4 (pairIsoVecF4 i j u k) * pairIsoVecF4 i j u k) = 0
  have hsum : (∑ k : Fin n, σF4 (pairIsoVecF4 i j u k) * pairIsoVecF4 i j u k) =
      σF4 (pairIsoVecF4 i j u i) * pairIsoVecF4 i j u i +
        σF4 (pairIsoVecF4 i j u j) * pairIsoVecF4 i j u j := by
    rw [Finset.sum_eq_add i j hij]
    · intro k _ hk
      simp [pairIsoVecF4, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
    all_goals intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp only [pairIsoVecF4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, mul_zero, add_zero, zero_add, mul_one,
    map_one, hu]
  exact f4_one_add_one_zero

/-- Every central element of `Group.SpecialUnitaryGroupF4 n` (`3 ≤ n`) acts on `Fin n → 𝔽₄` as a
nonzero scalar `c • x` (`c ^ 3 = 1`). -/
theorem center_specialUnitaryGroupF4_scalar {n : ℕ} (hn : 3 ≤ n)
    {z : Group.SpecialUnitaryGroupF4 n}
    (hz : z ∈ Subgroup.center (Group.SpecialUnitaryGroupF4 n)) :
    ∃ c : GaloisField 2 2, c ≠ 0 ∧ c ^ 3 = 1 ∧
      ∀ x : Fin n → GaloisField 2 2,
        (z : (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) x =
          c • x := by
  have hiso_smul : ∀ (v : Fin n → F4) (hv : HF4 n v v = 0), v ≠ 0 →
      ∃ c : F4, c ≠ 0 ∧ (z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) v = c • v := by
    intro v hv hv0
    let t : Group.SpecialUnitaryGroupF4 n := specialUnitaryTransvectionElem v hv
    have hcomm : z * t = t * z := (Subgroup.mem_center_iff.mp hz t).symm
    have hconj_su : z * t * z⁻¹ = t := by rw [hcomm, mul_inv_cancel_right]
    let zU : U4 n := ⟨z.1, z.2.1⟩
    have hzv_iso : HF4 n (z.1 v) (z.1 v) = 0 :=
      (LinearMap.isSesqIsometry_iff.mp
        (LinearMap.mem_sesqIsometryGroup_iff.mp z.2.1) v v).trans hv
    have hzv_ne : z.1 v ≠ 0 := fun h0 ↦ hv0 (z.1.map_eq_zero_iff.mp h0)
    have hconj_lin :
        LinearMap.unitaryTransvection (HF4 n) (z.1 v) 1 hzv_iso =
          LinearMap.unitaryTransvection (HF4 n) v 1 hv := by
      have h1 := unitaryTransvection_conj zU hv
      have h2 : (zU : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) *
          LinearMap.unitaryTransvection (HF4 n) v 1 hv * (zU⁻¹ : U4 n) =
          LinearMap.unitaryTransvection (HF4 n) v 1 hv :=
        congrArg (fun g : Group.SpecialUnitaryGroupF4 n ↦
          (g : (Fin n → F4) ≃ₗ[F4] (Fin n → F4))) hconj_su
      exact h1.symm.trans h2
    have hspan := (LinearMap.unitaryTransvection_stdHermitianFormF4_eq_iff
      hzv_ne hv0 hzv_iso hv).mp hconj_lin
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan.symm ▸ Submodule.mem_span_singleton_self (z.1 v))
    refine ⟨c, fun hc0 ↦ hzv_ne ?_, hc.symm⟩
    rw [← hc, hc0, zero_smul]
  obtain ⟨α, hα⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four f4_card
  have hα3 : α ^ 3 = 1 := by linear_combination (α - 1) * hα
  have h1α_ne : (1 : F4) + α ≠ 0 := fun h0 ↦ by
    have hα1 : α = 1 := by linear_combination h0 - f4_one_add_one_zero
    rw [hα1] at hα
    exact one_ne_zero (by linear_combination hα - f4_one_add_one_zero)
  have hu1 : σF4 (1 : F4) * 1 = 1 := by simp [map_one]
  have huα : σF4 α * α = 1 := by rw [f4_frob_sq, ← pow_succ, hα3]
  have hoff : ∀ j q : Fin n, q ≠ j →
      (z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single j 1) q = 0 := by
    intro j q hqj
    have hi_ex : ∃ i : Fin n, i ≠ j ∧ i ≠ q := by
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      by_cases h0 : i0 ≠ j ∧ i0 ≠ q
      · exact ⟨i0, h0⟩
      · by_cases h1 : i1 ≠ j ∧ i1 ≠ q
        · exact ⟨i1, h1⟩
        · refine ⟨i2, ?_, ?_⟩ <;> intro h <;>
            simp only [not_and_or, not_ne_iff, i0, i1, i2, Fin.ext_iff] at h0 h1 h <;> omega
    obtain ⟨i, hij, hiq⟩ := hi_ex
    obtain ⟨c₁, -, hc₁⟩ := hiso_smul _ (pairIsoVecF4_iso hij hu1) (pairIsoVecF4_ne_zero hij 1)
    obtain ⟨c₂, -, hc₂⟩ := hiso_smul _ (pairIsoVecF4_iso hij huα) (pairIsoVecF4_ne_zero hij α)
    have hq1 := congrFun hc₁ q
    have hq2 := congrFun hc₂ q
    simp only [pairIsoVecF4, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hiq.symm, Pi.single_eq_of_ne hqj, mul_zero, add_zero, one_mul] at hq1 hq2
    have hcomb : (1 + α) * (z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single j 1) q = 0 := by
      calc (1 + α) * (z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single j 1) q
          = ((z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single i 1) q +
              (z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single i 1) q) +
            ((z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single i 1) q +
              (z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single j 1) q) +
            ((z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single i 1) q +
              α * (z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single j 1) q) := by
              linear_combination -2 *
                ((z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single i 1) q) * f4_two_zero
        _ = 0 := by rw [f4_add_self, hq1, hq2, add_zero, add_zero]
    exact (mul_eq_zero.mp hcomb).resolve_left h1α_ne
  let d : Fin n → F4 := fun j ↦ (z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single j 1) j
  have hbasis : ∀ j : Fin n,
      (z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) (Pi.single j 1) = d j • Pi.single j 1 := by
    intro j; ext q
    by_cases hqj : q = j
    · subst hqj; simp [d]
    · simp [hoff j q hqj, Pi.single_eq_of_ne hqj]
  let i0 : Fin n := ⟨0, by omega⟩
  have hd_const : ∀ j : Fin n, d j = d i0 := by
    intro j
    by_cases hj0 : j = i0
    · rw [hj0]
    · obtain ⟨c₁, -, hc₁⟩ := hiso_smul _ (pairIsoVecF4_iso hj0 hu1) (pairIsoVecF4_ne_zero hj0 1)
      have h_at_j := congrFun hc₁ j
      have h_at_0 := congrFun hc₁ i0
      simp only [pairIsoVecF4, one_smul, map_add, hbasis j, hbasis i0, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne (Ne.symm hj0),
        mul_one, mul_zero, add_zero, zero_add] at h_at_j h_at_0
      exact h_at_j.trans h_at_0.symm
  have hd0_ne : d i0 ≠ 0 := fun h0 ↦ by
    have hzero := hbasis i0
    rw [h0, zero_smul] at hzero
    have h1_ne : (Pi.single i0 (1 : F4) : Fin n → F4) ≠ 0 :=
      fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) (by simpa using congrFun h i0)
    exact h1_ne ((z : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)).map_eq_zero_iff.mp hzero)
  refine ⟨d i0, hd0_ne, f4_cube_eq_one hd0_ne, fun x ↦ ?_⟩
  have hx : x = ∑ j : Fin n, x j • Pi.single j 1 := by ext q; simp [Pi.single_apply]
  rw [hx, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, hbasis j, hd_const j, smul_comm]

private lemma su_no_prod_two_in_center {n : ℕ} (hn : 3 ≤ n)
    {d₁ d₂ : Group.SpecialUnitaryGroupF4 n}
    (hd₁ : d₁ ∈ Group.specialUnitaryTransvectionSetF4 n)
    (hd₂ : d₂ ∈ Group.specialUnitaryTransvectionSetF4 n)
    (hmem : d₁⁻¹ * d₂ ∈ Subgroup.center (Group.SpecialUnitaryGroupF4 n)) :
    d₁ = d₂ := by
  obtain ⟨v₁, hv₁, _, heq₁⟩ := (Group.mem_specialUnitaryTransvectionSetF4_iff n d₁).mp hd₁
  obtain ⟨v₂, hv₂, _, heq₂⟩ := (Group.mem_specialUnitaryTransvectionSetF4_iff n d₂).mp hd₂
  obtain ⟨c, -, -, hscal⟩ := center_specialUnitaryGroupF4_scalar hn hmem
  have hker_dim : ∀ v : Fin n → F4,
      n ≤ Module.finrank F4 ↥(LinearMap.ker (HF4 n v) : Submodule F4 (Fin n → F4)) + 1 :=
    fun v ↦ by
      have h1 : Module.finrank F4 ↥(LinearMap.range (HF4 n v) : Submodule F4 F4) +
          Module.finrank F4 ↥(LinearMap.ker (HF4 n v) : Submodule F4 (Fin n → F4)) =
          Module.finrank F4 (Fin n → F4) :=
        LinearMap.finrank_range_add_finrank_ker (HF4 n v)
      have h2 : Module.finrank F4 ↥(LinearMap.range (HF4 n v) : Submodule F4 F4) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range (HF4 n v) : Submodule F4 F4)
      have h3 : Module.finrank F4 (Fin n → F4) = n := by simp
      omega
  let K₁ : Submodule F4 (Fin n → F4) := LinearMap.ker (HF4 n v₁)
  let K₂ : Submodule F4 (Fin n → F4) := LinearMap.ker (HF4 n v₂)
  have hsup : Module.finrank F4 ↥(K₁ ⊔ K₂) + Module.finrank F4 ↥(K₁ ⊓ K₂) =
      Module.finrank F4 ↥K₁ + Module.finrank F4 ↥K₂ :=
    Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
  have hle_top : Module.finrank F4 ↥(K₁ ⊔ K₂) ≤ n :=
    le_trans (Submodule.finrank_le (K₁ ⊔ K₂)) (by simp)
  have hk1 : n ≤ Module.finrank F4 ↥K₁ + 1 := hker_dim v₁
  have hk2 : n ≤ Module.finrank F4 ↥K₂ + 1 := hker_dim v₂
  have hne_bot : K₁ ⊓ K₂ ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hsup; omega
  obtain ⟨y, hym, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hy₁ : HF4 n v₁ y = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hym).1
  have hy₂ : HF4 n v₂ y = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hym).2
  have hd₂_fix : (d₂ : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) y = y := by
    rw [heq₂, LinearMap.unitaryTransvection_apply, hy₂, mul_zero, zero_smul, add_zero]
  have hd₁_fix : (d₁ : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) y = y := by
    rw [heq₁, LinearMap.unitaryTransvection_apply, hy₁, mul_zero, zero_smul, add_zero]
  have hd₁_inv_fix : (d₁⁻¹ : Group.SpecialUnitaryGroupF4 n).1 y = y := by
    apply (d₁ : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)).injective
    change ((d₁ * d₁⁻¹ : Group.SpecialUnitaryGroupF4 n) :
      (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) y = _
    rw [mul_inv_cancel, hd₁_fix]; rfl
  have hprod_fix : ((d₁⁻¹ * d₂ : Group.SpecialUnitaryGroupF4 n) :
      (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) y = y := by
    change (d₁⁻¹ : Group.SpecialUnitaryGroupF4 n).1
      ((d₂ : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) y) = y
    rw [hd₂_fix, hd₁_inv_fix]
  have hcy : c • y = y := (hscal y).symm.trans hprod_fix
  obtain ⟨q, hq⟩ : ∃ q : Fin n, y q ≠ 0 := Function.ne_iff.mp hy0
  have hcq : c * y q = 1 * y q := by simpa using congrFun hcy q
  have hc1 : c = 1 := mul_right_cancel₀ hq hcq
  apply inv_mul_eq_one.mp
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  simpa [hc1, one_smul] using hscal x

private lemma injOn_mk_specialUnitaryTransvectionSetF4 {n : ℕ} (hn : 3 ≤ n) :
    Set.InjOn
      (QuotientGroup.mk : Group.SpecialUnitaryGroupF4 n → Group.ProjSpecialUnitaryGroupF4 n)
      (Group.specialUnitaryTransvectionSetF4 n) ∧
    (1 : Group.ProjSpecialUnitaryGroupF4 n) ∉ Group.projSpecialUnitaryTransvectionSetF4 n := by
  refine ⟨fun d₁ hd₁ d₂ hd₂ hmk ↦
      su_no_prod_two_in_center hn hd₁ hd₂ (QuotientGroup.eq.mp hmk), ?_⟩
  rw [Group.projSpecialUnitaryTransvectionSetF4_def]
  rintro ⟨d, hd, h1⟩
  obtain ⟨v, hv, hv0, hdeq⟩ := (Group.mem_specialUnitaryTransvectionSetF4_iff n d).mp hd
  obtain ⟨c, -, -, hscal⟩ :=
    center_specialUnitaryGroupF4_scalar hn ((QuotientGroup.eq_one_iff d).mp h1)
  have hdv : (d : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) v = v := by
    rw [hdeq, LinearMap.unitaryTransvection_apply, hv, mul_zero, zero_smul, add_zero]
  have hcv : c • v = v := (hscal v).symm.trans hdv
  obtain ⟨q, hq⟩ : ∃ q : Fin n, v q ≠ 0 := Function.ne_iff.mp hv0
  have hc1 : c = 1 := mul_right_cancel₀ hq (by simpa using congrFun hcv q)
  have hd1 : (d : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) = 1 :=
    LinearEquiv.ext fun x ↦ by simpa [hc1, one_smul] using hscal x
  have hord := LinearMap.orderOf_unitaryTransvection_stdHermitianFormF4 hv0 hv
  rw [← hdeq, hd1, orderOf_one] at hord
  omega

private lemma conj_mem_specialUnitaryTransvectionSetF4 (n : ℕ)
    (g : Group.SpecialUnitaryGroupF4 n) {d : Group.SpecialUnitaryGroupF4 n}
    (hd : d ∈ Group.specialUnitaryTransvectionSetF4 n) :
    g * d * g⁻¹ ∈ Group.specialUnitaryTransvectionSetF4 n := by
  obtain ⟨v, hv, hv0, hdeq⟩ := (Group.mem_specialUnitaryTransvectionSetF4_iff n d).mp hd
  let gU : U4 n := ⟨g.1, g.2.1⟩
  have hgv_iso : HF4 n (g.1 v) (g.1 v) = 0 :=
    (LinearMap.isSesqIsometry_iff.mp
      (LinearMap.mem_sesqIsometryGroup_iff.mp g.2.1) v v).trans hv
  rw [Group.mem_specialUnitaryTransvectionSetF4_iff]
  refine ⟨g.1 v, hgv_iso, fun h0 ↦ hv0 (g.1.map_eq_zero_iff.mp h0), ?_⟩
  have hconj := unitaryTransvection_conj gU hv
  change g.1 * (d : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) * (gU⁻¹ : U4 n).1 = _
  rw [hdeq]; exact hconj

private noncomputable def suToUHom (n : ℕ) : Group.SpecialUnitaryGroupF4 n →* U4 n :=
  { toFun := fun g ↦ ⟨g.1, g.2.1⟩
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }

private lemma suToUHom_injective (n : ℕ) : Function.Injective (suToUHom n) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : U4 n ↦ x.1) h)

private lemma symEmbedBound_closure_eq {G : Type*} [Group G] (D : Set G) :
    symEmbedBound (Subgroup.closure D) {x : Subgroup.closure D | (x : G) ∈ D} =
      symEmbedBound G D := by
  change PaperLib.Group.symEmbedBound _ _ = PaperLib.Group.symEmbedBound _ _
  rw [PaperLib.Group.symEmbedBound_def, PaperLib.Group.symEmbedBound_def]
  congr 1; ext k
  refine ⟨fun ⟨ψ, hψ_inj, hψ_swap⟩ ↦
      ⟨(Subgroup.closure D).subtype.comp ψ,
        (Subgroup.closure D).subtype_injective.comp hψ_inj, fun τ hτ ↦ hψ_swap τ hτ⟩,
    fun ⟨ψ, hψ_inj, hψ_swap⟩ ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | _
  · exact ⟨1, fun a b _ ↦ Subsingleton.elim a b, fun _ ⟨i, _, _, _⟩ ↦ i.elim0⟩
  · have hmem : ∀ σ : Equiv.Perm (Fin k), ψ σ ∈ Subgroup.closure D := fun σ ↦ by
      have htop : σ ∈ Subgroup.closure {τ : Equiv.Perm (Fin k) | τ.IsSwap} := by
        rw [(PaperLib.Group.Equiv.Perm.isThreeTranspositionGroup_isSwap k).closure_eq_top]
        exact Subgroup.mem_top _
      exact Subgroup.closure_induction
        (p := fun x _ ↦ ψ x ∈ Subgroup.closure D)
        (fun τ hτ ↦ Subgroup.subset_closure (hψ_swap τ hτ))
        (by rw [map_one]; exact one_mem _)
        (fun x y _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
        (fun x _ hx ↦ by rw [map_inv]; exact inv_mem hx) htop
    exact ⟨ψ.codRestrict (Subgroup.closure D) hmem,
      fun a b hab ↦ hψ_inj (congrArg Subtype.val hab),
      fun τ hτ ↦ hψ_swap τ hτ⟩

/-- **Equality $\varphi(PSU_n(2)) = \varphi(U_n(2))$ for all $n \ge 3$**: quotienting $SU_n(2)$ by
its scalar center preserves injective symmetric-group transposition embeddings. -/
theorem symEmbedBound_projSpecialUnitaryGroupF4_eq {n : ℕ} (hn : 3 ≤ n) :
    symEmbedBound (Group.ProjSpecialUnitaryGroupF4 n)
      (Group.projSpecialUnitaryTransvectionSetF4 n) =
    symEmbedBound (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup
      (unitaryTransvectionSet n) := by
  let _ : Finite (Group.SpecialUnitaryGroupF4 n) :=
    Finite.of_injective
      (fun g : Group.SpecialUnitaryGroupF4 n ↦ (g.1 : (Fin n → F4) → (Fin n → F4)))
      (fun _ _ h ↦ Subtype.ext (LinearEquiv.ext (congrFun h)))
  let D_SU := Group.specialUnitaryTransvectionSetF4 n
  let H := Subgroup.closure D_SU
  let DH : Set H := {x : H | (x : Group.SpecialUnitaryGroupF4 n) ∈ D_SU}
  have hH3t : PaperLib.Group.IsThreeTranspositionGroup H DH := by
    rw [PaperLib.Group.isThreeTranspositionGroup_iff, PaperLib.Group.isNTranspositionGroup_iff]
    refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨v, hv, hv0, hdeq⟩ := (Group.mem_specialUnitaryTransvectionSetF4_iff n d.1).mp hd
      rw [← Subgroup.orderOf_coe, ← orderOf_injective (suToUHom n) (suToUHom_injective n),
        ← Subgroup.orderOf_coe]
      change orderOf (d.1 : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) = 2
      rw [hdeq]; exact LinearMap.orderOf_unitaryTransvection_stdHermitianFormF4 hv0 hv
    · intro g d hd
      exact conj_mem_specialUnitaryTransvectionSetF4 n g.1 hd
    · rw [eq_top_iff]
      intro x _
      exact Subgroup.closure_induction
        (p := fun y hy ↦ (⟨y, hy⟩ : H) ∈ Subgroup.closure DH)
        (fun _ hy ↦ Subgroup.subset_closure hy)
        (one_mem _)
        (fun _ _ _ _ ha hb ↦ mul_mem ha hb)
        (fun _ _ ha ↦ inv_mem ha) x.2
    · intro d₁ hd₁ d₂ hd₂
      obtain ⟨v₁, hv₁, _, heq₁⟩ := (Group.mem_specialUnitaryTransvectionSetF4_iff n d₁.1).mp hd₁
      obtain ⟨v₂, hv₂, _, heq₂⟩ := (Group.mem_specialUnitaryTransvectionSetF4_iff n d₂.1).mp hd₂
      rw [← Subgroup.orderOf_coe, ← orderOf_injective (suToUHom n) (suToUHom_injective n),
        ← Subgroup.orderOf_coe]
      change 0 < orderOf ((d₁.1 : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) * d₂.1) ∧
        orderOf ((d₁.1 : (Fin n → F4) ≃ₗ[F4] (Fin n → F4)) * d₂.1) ≤ 3
      rw [heq₁, heq₂]
      exact LinearMap.orderOf_unitaryTransvection_stdHermitianFormF4_mul_pos_and_le_three hv₁ hv₂
  let Z := Subgroup.center (Group.SpecialUnitaryGroupF4 n)
  let N : Subgroup H := Z.comap H.subtype
  let _ : N.Normal := ⟨fun x hx g ↦ by
    have hxZ : x.1 ∈ Z := hx
    change g.1 * x.1 * g.1⁻¹ ∈ Z
    have hgx : g.1 * x.1 * g.1⁻¹ = x.1 := by
      rw [Subgroup.mem_center_iff.mp hxZ g.1, mul_inv_cancel_right]
    exact hgx.symm ▸ hxZ⟩
  obtain ⟨hinj_su, hone_su⟩ := injOn_mk_specialUnitaryTransvectionSetF4 hn
  have hinj_H : Set.InjOn (QuotientGroup.mk : H → H ⧸ N) DH := by
    intro a ha b hb hmk
    have hmemN : a⁻¹ * b ∈ N := QuotientGroup.eq.mp hmk
    exact Subtype.ext (hinj_su ha hb (QuotientGroup.eq.mpr hmemN))
  have hone_H : (1 : H ⧸ N) ∉ (QuotientGroup.mk : H → H ⧸ N) '' DH := by
    rintro ⟨a, ha, h1⟩
    have haZ : a.1 ∈ Z := (QuotientGroup.eq_one_iff a).mp h1
    apply hone_su
    rw [Group.projSpecialUnitaryTransvectionSetF4_def]
    exact ⟨a.1, ha, (QuotientGroup.eq_one_iff a.1).mpr haZ⟩
  let Q_PSU := Subgroup.closure (Group.projSpecialUnitaryTransvectionSetF4 n)
  have hQ_eq : Q_PSU = Subgroup.map (QuotientGroup.mk' Z) H := by
    dsimp only [Q_PSU, H]
    rw [Group.projSpecialUnitaryTransvectionSetF4_def]
    change Subgroup.closure (⇑(QuotientGroup.mk' Z) '' D_SU) = _
    exact (MonoidHom.map_closure (QuotientGroup.mk' Z) D_SU).symm
  let φ : H →* Q_PSU :=
    ((QuotientGroup.mk' Z).comp H.subtype).codRestrict Q_PSU fun x ↦
      hQ_eq ▸ Subgroup.mem_map_of_mem (QuotientGroup.mk' Z) x.2
  have hφ_ker : ∀ x : H, x ∈ N → φ x = 1 := fun x hx ↦
    Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr hx)
  let eIso : (H ⧸ N) ≃* Q_PSU :=
    MulEquiv.ofBijective (QuotientGroup.lift N φ hφ_ker)
      ⟨fun q₁ q₂ h ↦ by
          obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
          obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
          have hmk : (QuotientGroup.mk x₁.1 : Group.ProjSpecialUnitaryGroupF4 n) =
              QuotientGroup.mk x₂.1 := congrArg Subtype.val h
          have hmemZ : x₁.1⁻¹ * x₂.1 ∈ Z := QuotientGroup.eq.mp hmk
          exact QuotientGroup.eq.mpr (hmemZ : x₁⁻¹ * x₂ ∈ N),
       fun y ↦ by
          have hy_map : (y : Group.ProjSpecialUnitaryGroupF4 n) ∈
              Subgroup.map (QuotientGroup.mk' Z) H := by
            rw [← hQ_eq]; exact y.2
          obtain ⟨x, hxH, hxy⟩ := Subgroup.mem_map.mp hy_map
          exact ⟨QuotientGroup.mk ⟨x, hxH⟩, Subtype.ext hxy⟩⟩
  have heIso_transp : Nonempty (TranspositionMulEquiv (H ⧸ N) (QuotientGroup.mk '' DH)
      Q_PSU {y : Q_PSU | (y : Group.ProjSpecialUnitaryGroupF4 n) ∈
        Group.projSpecialUnitaryTransvectionSetF4 n}) := by
    have hiff : ∀ q : H ⧸ N, q ∈ (QuotientGroup.mk '' DH) ↔
        (eIso q : Group.ProjSpecialUnitaryGroupF4 n) ∈
          Group.projSpecialUnitaryTransvectionSetF4 n := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have he_val : ((eIso (QuotientGroup.mk x) : Q_PSU) : Group.ProjSpecialUnitaryGroupF4 n) =
          QuotientGroup.mk x.1 := rfl
      rw [he_val, Group.projSpecialUnitaryTransvectionSetF4_def]
      refine ⟨fun ⟨x', hx', hmk⟩ ↦ ⟨x'.1, hx', ?_⟩, fun ⟨s, hs, hmk⟩ ↦ ?_⟩
      · have hmemN : x'⁻¹ * x ∈ N := QuotientGroup.eq.mp hmk
        exact QuotientGroup.eq.mpr hmemN
      · have hsH : s ∈ H := Subgroup.subset_closure hs
        have hmemZ : s⁻¹ * x.1 ∈ Z := QuotientGroup.eq.mp hmk
        exact ⟨⟨s, hsH⟩, hs, QuotientGroup.eq.mpr (hmemZ : (⟨s, hsH⟩ : H)⁻¹ * x ∈ N)⟩
    exact ⟨⟨eIso, Set.ext fun y ↦
      ⟨fun ⟨q, hq, hqy⟩ ↦ hqy ▸ (hiff q).mp hq,
       fun hy ↦ ⟨eIso.symm y,
         (hiff (eIso.symm y)).mpr (by rwa [eIso.apply_symm_apply]),
         eIso.apply_symm_apply y⟩⟩⟩⟩
  have hD_eq : D_SU = specialUnitaryTransvectionSet n := by
    ext g
    exact (Group.mem_specialUnitaryTransvectionSetF4_iff n g).trans
      (mem_specialUnitaryTransvectionSet_iff g).symm
  calc symEmbedBound (Group.ProjSpecialUnitaryGroupF4 n)
        (Group.projSpecialUnitaryTransvectionSetF4 n)
      = symEmbedBound Q_PSU
          {y : Q_PSU | (y : Group.ProjSpecialUnitaryGroupF4 n) ∈
            Group.projSpecialUnitaryTransvectionSetF4 n} :=
        (symEmbedBound_closure_eq (Group.projSpecialUnitaryTransvectionSetF4 n)).symm
    _ = symEmbedBound (H ⧸ N) (QuotientGroup.mk '' DH) :=
        heIso_transp.some.symEmbedBound_eq.symm
    _ = symEmbedBound H DH :=
        (symEmbedBound_quotient_eq_of_injOn hH3t N hinj_H hone_H).symm
    _ = symEmbedBound (Group.SpecialUnitaryGroupF4 n) D_SU :=
        symEmbedBound_closure_eq D_SU
    _ = symEmbedBound (Group.SpecialUnitaryGroupF4 n) (specialUnitaryTransvectionSet n) := by
        rw [hD_eq]
    _ = symEmbedBound (LinearMap.stdHermitianFormF4 n).sesqIsometryGroup
          (unitaryTransvectionSet n) :=
        symEmbedBound_specialUnitary_eq n

/-! ### $PSU_6(2)$ chain-extension transfers from `Unitary.lean` -/

private noncomputable def uToPsu6Elem {g : U4 6} (hg : g ∈ unitaryTransvectionSet 6) :
    Group.ProjSpecialUnitaryGroupF4 6 :=
  have hdet : g.1 ∈ (HF4 6).specialSesqIsometryGroup := by
    obtain ⟨v, hv, _, hge⟩ := (mem_unitaryTransvectionSet_iff g).mp hg
    rw [hge]
    exact LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv
  QuotientGroup.mk (⟨g.1, hdet⟩ : Group.SpecialUnitaryGroupF4 6)

private lemma uToPsu6Elem_mem {g : U4 6} (hg : g ∈ unitaryTransvectionSet 6) :
    uToPsu6Elem hg ∈ Group.projSpecialUnitaryTransvectionSetF4 6 := by
  obtain ⟨v, hv, hv0, hge⟩ := (mem_unitaryTransvectionSet_iff g).mp hg
  rw [Group.projSpecialUnitaryTransvectionSetF4_def]
  refine ⟨⟨g.1, ?_⟩, (Group.mem_specialUnitaryTransvectionSetF4_iff 6 _).mpr ⟨v, hv, hv0, hge⟩, rfl⟩
  rw [hge]
  exact LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv

private lemma isTranspositionChain_psu6_iff_u {m : ℕ}
    {c : Fin m → Group.SpecialUnitaryGroupF4 6}
    (hc : ∀ i, c i ∈ Group.specialUnitaryTransvectionSetF4 6) :
    IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6) (QuotientGroup.mk ∘ c) ↔
      IsTranspositionChain (unitaryTransvectionSet 6) (suToUHom 6 ∘ c) := by
  rw [Group.projSpecialUnitaryTransvectionSetF4_def]
  refine (isTranspositionChain_quotient_iff_of_injOn
      (conj_mem_specialUnitaryTransvectionSetF4 6)
      (Subgroup.center (Group.SpecialUnitaryGroupF4 6))
      (injOn_mk_specialUnitaryTransvectionSetF4 (by decide)).1 hc).trans ?_
  have hmem : ∀ x : Group.SpecialUnitaryGroupF4 6,
      x ∈ Group.specialUnitaryTransvectionSetF4 6 ↔ suToUHom 6 x ∈ unitaryTransvectionSet 6 :=
    fun x ↦ (Group.mem_specialUnitaryTransvectionSetF4_iff 6 x).trans
      (mem_unitaryTransvectionSet_iff (suToUHom 6 x)).symm
  exact ⟨fun h ↦ ⟨fun i ↦ (hmem (c i)).mp (h.1 i),
      fun i j hij ↦ h.2.1 (suToUHom_injective 6 hij),
      fun i j hij ↦ ⟨fun hcomm ↦ (h.2.2 i j hij).mp (suToUHom_injective 6 hcomm),
        fun hidx ↦ ((h.2.2 i j hij).mpr hidx).map (suToUHom 6)⟩⟩,
    fun h ↦ ⟨fun i ↦ (hmem (c i)).mpr (h.1 i),
      fun i j hij ↦ h.2.1 (congrArg (suToUHom 6) hij),
      fun i j hij ↦ ⟨fun hcomm ↦ (h.2.2 i j hij).mp (hcomm.map (suToUHom 6)),
        fun hidx ↦ suToUHom_injective 6 ((h.2.2 i j hij).mpr hidx)⟩⟩⟩

private lemma exists_lift_psu6_chain {m : ℕ}
    {c' : Fin m → Group.ProjSpecialUnitaryGroupF4 6}
    (hc' : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6) c') :
    ∃ c : Fin m → Group.SpecialUnitaryGroupF4 6,
      (∀ i, c i ∈ Group.specialUnitaryTransvectionSetF4 6) ∧
      (∀ i, QuotientGroup.mk (c i) = c' i) ∧
      IsTranspositionChain (unitaryTransvectionSet 6) (suToUHom 6 ∘ c) := by
  have hc'' := hc'
  rw [Group.projSpecialUnitaryTransvectionSetF4_def] at hc''
  obtain ⟨c, hmk, hc_su⟩ := exists_lift_transpositionChain_of_injOn
    (conj_mem_specialUnitaryTransvectionSetF4 6)
    (Subgroup.center (Group.SpecialUnitaryGroupF4 6))
    (injOn_mk_specialUnitaryTransvectionSetF4 (by decide)).1 hc''
  refine ⟨c, hc_su.1, hmk, ?_⟩
  exact (isTranspositionChain_psu6_iff_u hc_su.1).mp (by rwa [show QuotientGroup.mk ∘ c = c' from
    funext hmk])

theorem psu6_no_eightChain (c : Fin 8 → Group.ProjSpecialUnitaryGroupF4 6) :
    ¬ IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6) c := by
  intro hc
  obtain ⟨c_su, _, _, hc_u⟩ := exists_lift_psu6_chain hc
  obtain ⟨v, hv_iso, _, _, hv_pair⟩ :
      ∃ (v : Fin 8 → (Fin 6 → F4)) (hv_iso : ∀ i, HF4 6 (v i) (v i) = 0),
        (∀ i, v i ≠ 0) ∧
        (∀ i, ((suToUHom 6 (c_su i)) : (Fin 6 → F4) ≃ₗ[F4] (Fin 6 → F4)) =
          LinearMap.unitaryTransvection (HF4 6) (v i) 1 (hv_iso i)) ∧
        (∀ i j : Fin 8, i ≠ j → (HF4 6 (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) := by
    choose v hv_iso hv_ne hv_eq using fun i : Fin 8 ↦
      (mem_unitaryTransvectionSet_iff _).mp (hc_u.1 i)
    refine ⟨v, hv_iso, hv_ne, hv_eq, fun i j hij ↦ ?_⟩
    rw [← commute_unitaryTransvection_iff (hv_iso i) (hv_iso j), ← hv_eq i, ← hv_eq j]
    exact ⟨fun hcomm ↦ (hc_u.2.2 i j hij).mp (Subtype.ext hcomm.eq),
      fun hidx ↦ congrArg Subtype.val ((hc_u.2.2 i j hij).mpr hidx).eq⟩
  have hli := linearIndependent_of_isoSesqChain (HF4 6) v
    (fun i j hij ↦ (hv_pair i j (Fin.ne_of_val_ne (by omega))).mpr (by omega))
    (fun i j hadj h0 ↦ by
      have := (hv_pair i j (Fin.ne_of_val_ne (by omega))).mp h0; omega)
  have hcard := hli.fintype_card_le_finrank
  simp at hcard

theorem psu6_sixChain_unique_prepend
    (c' : Fin 6 → Group.ProjSpecialUnitaryGroupF4 6)
    (hc' : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6) c') :
    ∃! g' : Group.ProjSpecialUnitaryGroupF4 6,
      IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
        (Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) g' c') := by
  obtain ⟨c_su, hc_mem, hmk, hc_u⟩ := exists_lift_psu6_chain hc'
  obtain ⟨g₀, ⟨hg₀_mem, hg₀_ch⟩, hg₀_uniq⟩ := unitaryF4_six_sixChain_unique_prepend _ hc_u
  have hg₀_det : g₀.1 ∈ (HF4 6).specialSesqIsometryGroup := by
    obtain ⟨v, hv, _, hge⟩ := (mem_unitaryTransvectionSet_iff g₀).mp hg₀_mem
    rw [hge]
    exact LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv
  let d₀ : Group.SpecialUnitaryGroupF4 6 := ⟨g₀.1, hg₀_det⟩
  have hd₀_mem : d₀ ∈ Group.specialUnitaryTransvectionSetF4 6 := by
    obtain ⟨v, hv, hv0, hge⟩ := (mem_unitaryTransvectionSet_iff g₀).mp hg₀_mem
    exact (Group.mem_specialUnitaryTransvectionSetF4_iff 6 d₀).mpr ⟨v, hv, hv0, hge⟩
  let f_su : Fin 7 → Group.SpecialUnitaryGroupF4 6 :=
    Fin.cons (α := fun _ ↦ Group.SpecialUnitaryGroupF4 6) d₀ c_su
  have hf_mem : ∀ i, f_su i ∈ Group.specialUnitaryTransvectionSetF4 6 :=
    Fin.cases hd₀_mem hc_mem
  have hf_u_eq : suToUHom 6 ∘ f_su = Fin.cons (α := fun _ ↦ U4 6) g₀ (suToUHom 6 ∘ c_su) :=
    funext <| Fin.cases (Subtype.ext rfl) fun _ ↦ rfl
  have hf_mk_eq : QuotientGroup.mk ∘ f_su =
      Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) (QuotientGroup.mk d₀) c' :=
    funext <| Fin.cases rfl fun i ↦ hmk i
  have hd₀_ch : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      (Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) (QuotientGroup.mk d₀) c') := by
    rw [← hf_mk_eq]
    exact (isTranspositionChain_psu6_iff_u hf_mem).mpr (hf_u_eq ▸ hg₀_ch)
  refine ⟨QuotientGroup.mk d₀, hd₀_ch, fun g' hg' ↦ ?_⟩
  obtain ⟨f', hf'_mem, hf'_mk, hf'_u⟩ := exists_lift_psu6_chain hg'
  have htail_eq : ∀ i : Fin 6, f' i.succ = c_su i := fun i ↦
    (injOn_mk_specialUnitaryTransvectionSetF4 (by decide)).1 (hf'_mem i.succ) (hc_mem i)
      ((hf'_mk i.succ).trans (hmk i).symm)
  have hf'_u_cons : suToUHom 6 ∘ f' =
      Fin.cons (α := fun _ ↦ U4 6) (suToUHom 6 (f' 0)) (suToUHom 6 ∘ c_su) :=
    funext <| Fin.cases rfl fun i ↦ congrArg (suToUHom 6) (htail_eq i)
  have hf'0_eq : suToUHom 6 (f' 0) = g₀ :=
    hg₀_uniq (suToUHom 6 (f' 0)) ⟨hf'_u.1 0, hf'_u_cons ▸ hf'_u⟩
  have hf'0_d0 : f' 0 = d₀ := suToUHom_injective 6 hf'0_eq
  calc g' = QuotientGroup.mk (f' 0) := (hf'_mk 0).symm
    _ = QuotientGroup.mk d₀ := congrArg QuotientGroup.mk hf'0_d0

theorem psu6_fiveChain_neighbor_card_of_indep
    (c' : Fin 5 → Group.ProjSpecialUnitaryGroupF4 6)
    (hc' : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6) c')
    (hli : Group.IsLinearlyIndependentPSUChain 6 c') :
    Nat.card {g' : Group.ProjSpecialUnitaryGroupF4 6 //
      IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
        (Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) g' c')} = 2 := by
  obtain ⟨c_su, hc_mem, hmk, hc_u⟩ := exists_lift_psu6_chain hc'
  have hli_u : IsLinearlyIndependentUnitaryChain 6 (suToUHom 6 ∘ c_su) := by
    obtain ⟨v, hv, hv_li, hv_ne, hv_eq⟩ := (Group.isLinearlyIndependentPSUChain_iff 6 c').mp hli
    refine ⟨v, hv, hv_li, hv_ne, fun i ↦ ?_⟩
    let sv : Group.SpecialUnitaryGroupF4 6 :=
      ⟨LinearMap.unitaryTransvection (HF4 6) (v i) 1 (hv i),
        LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup (hv i)⟩
    have hsv_mem : sv ∈ Group.specialUnitaryTransvectionSetF4 6 :=
      (Group.mem_specialUnitaryTransvectionSetF4_iff 6 sv).mpr ⟨v i, hv i, hv_ne i, rfl⟩
    have hci_eq : c_su i = sv :=
      (injOn_mk_specialUnitaryTransvectionSetF4 (by decide)).1 (hc_mem i) hsv_mem
        ((hmk i).trans (hv_eq i))
    exact congrArg (fun x : Group.SpecialUnitaryGroupF4 6 ↦ x.1) hci_eq
  have hcard_u := unitaryF4_six_fiveChain_neighbor_card _ hc_u hli_u
  let S_u := {g : U4 6 // g ∈ unitaryTransvectionSet 6 ∧
    IsTranspositionChain (unitaryTransvectionSet 6)
      (Fin.cons (α := fun _ ↦ U4 6) g (suToUHom 6 ∘ c_su))}
  let S_psu := {g' : Group.ProjSpecialUnitaryGroupF4 6 //
    IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      (Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) g' c')}
  let toPsu : S_u → S_psu := fun ⟨g, hg_mem, hg_ch⟩ ↦
    ⟨uToPsu6Elem hg_mem, by
      have hg_det : g.1 ∈ (HF4 6).specialSesqIsometryGroup := by
        obtain ⟨v, hv, _, hge⟩ := (mem_unitaryTransvectionSet_iff g).mp hg_mem
        rw [hge]
        exact LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv
      let d₀ : Group.SpecialUnitaryGroupF4 6 := ⟨g.1, hg_det⟩
      have hd₀_mem : d₀ ∈ Group.specialUnitaryTransvectionSetF4 6 := by
        obtain ⟨v, hv, hv0, hge⟩ := (mem_unitaryTransvectionSet_iff g).mp hg_mem
        exact (Group.mem_specialUnitaryTransvectionSetF4_iff 6 d₀).mpr ⟨v, hv, hv0, hge⟩
      let f_su := Fin.cons (α := fun _ ↦ Group.SpecialUnitaryGroupF4 6) d₀ c_su
      have hf_mem : ∀ i, f_su i ∈ Group.specialUnitaryTransvectionSetF4 6 :=
        Fin.cases hd₀_mem hc_mem
      have hf_u_eq : suToUHom 6 ∘ f_su = Fin.cons (α := fun _ ↦ U4 6) g (suToUHom 6 ∘ c_su) :=
        funext <| Fin.cases (Subtype.ext rfl) fun _ ↦ rfl
      have hf_mk_eq : QuotientGroup.mk ∘ f_su =
          Fin.cons (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) (uToPsu6Elem hg_mem) c' :=
        funext <| Fin.cases rfl fun i ↦ hmk i
      rw [← hf_mk_eq]
      exact (isTranspositionChain_psu6_iff_u hf_mem).mpr (hf_u_eq ▸ hg_ch)⟩
  have hbij : Function.Bijective toPsu := by
    refine ⟨fun ⟨g₁, hm₁, hc₁⟩ ⟨g₂, hm₂, hc₂⟩ heq ↦ ?_, fun ⟨g', hg'⟩ ↦ ?_⟩
    · obtain ⟨v₁, hv₁, hv₁0, hge₁⟩ := (mem_unitaryTransvectionSet_iff g₁).mp hm₁
      obtain ⟨v₂, hv₂, hv₂0, hge₂⟩ := (mem_unitaryTransvectionSet_iff g₂).mp hm₂
      let d₁ : Group.SpecialUnitaryGroupF4 6 := ⟨g₁.1, by
        rw [hge₁]
        exact LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv₁⟩
      let d₂ : Group.SpecialUnitaryGroupF4 6 := ⟨g₂.1, by
        rw [hge₂]
        exact LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup hv₂⟩
      have hd₁ : d₁ ∈ Group.specialUnitaryTransvectionSetF4 6 :=
        (Group.mem_specialUnitaryTransvectionSetF4_iff 6 d₁).mpr ⟨v₁, hv₁, hv₁0, hge₁⟩
      have hd₂ : d₂ ∈ Group.specialUnitaryTransvectionSetF4 6 :=
        (Group.mem_specialUnitaryTransvectionSetF4_iff 6 d₂).mpr ⟨v₂, hv₂, hv₂0, hge₂⟩
      have hd_eq : d₁ = d₂ :=
        (injOn_mk_specialUnitaryTransvectionSetF4 (by decide)).1 hd₁ hd₂ (congrArg Subtype.val heq)
      exact Subtype.ext (Subtype.ext (congrArg (fun x : Group.SpecialUnitaryGroupF4 6 ↦ x.1) hd_eq))
    · obtain ⟨f', hf'_mem, hf'_mk, hf'_u⟩ := exists_lift_psu6_chain hg'
      have htail_eq : ∀ i : Fin 5, f' i.succ = c_su i := fun i ↦
        (injOn_mk_specialUnitaryTransvectionSetF4 (by decide)).1 (hf'_mem i.succ) (hc_mem i)
          ((hf'_mk i.succ).trans (hmk i).symm)
      have hf'_u_cons : suToUHom 6 ∘ f' =
          Fin.cons (α := fun _ ↦ U4 6) (suToUHom 6 (f' 0)) (suToUHom 6 ∘ c_su) :=
        funext <| Fin.cases rfl fun i ↦ congrArg (suToUHom 6) (htail_eq i)
      refine ⟨⟨suToUHom 6 (f' 0), hf'_u.1 0, hf'_u_cons ▸ hf'_u⟩, Subtype.ext ?_⟩
      change QuotientGroup.mk (f' 0) = g'
      exact hf'_mk 0
  exact (Nat.card_eq_of_bijective toPsu hbij).symm.trans hcard_u

/-- Any chain in $PSU_6(2)$ admitting a right extension (`Fin.snoc c' g'`) lifts to
$\mathbb{F}_4$-linearly independent isotropic transvection centers (Lemma 3 / `small`). -/
theorem isLinearlyIndependentPSUChain_of_snoc {m : ℕ}
    {c' : Fin m → Group.ProjSpecialUnitaryGroupF4 6}
    {g' : Group.ProjSpecialUnitaryGroupF4 6}
    (hc : IsTranspositionChain (Group.projSpecialUnitaryTransvectionSetF4 6)
      (Fin.snoc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) c' g')) :
    Group.IsLinearlyIndependentPSUChain 6 c' := by
  obtain ⟨c_su, _, hmk, hc_u⟩ := exists_lift_psu6_chain hc
  obtain ⟨v, hv, hv_li, hv_ne, hv_eq⟩ := isLinearlyIndependentUnitaryChain_castSucc hc_u
  refine (Group.isLinearlyIndependentPSUChain_iff 6 c').mpr ⟨v, hv, hv_li, hv_ne, fun i ↦ ?_⟩
  have hci : c' i = Fin.snoc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) c' g' i.castSucc :=
    (Fin.snoc_castSucc (α := fun _ ↦ Group.ProjSpecialUnitaryGroupF4 6) g' c' i).symm
  rw [hci, ← hmk i.castSucc]
  congr 1
  exact Subtype.ext (hv_eq i)

end ClassicalBridges

end Papers.arxiv_2203_10801
