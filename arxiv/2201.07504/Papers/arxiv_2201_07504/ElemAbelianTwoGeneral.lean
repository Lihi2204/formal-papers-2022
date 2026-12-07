module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki,
   "Subgroup congruences for groups of prime power order", arXiv:2201.07504,
   https://arxiv.org/abs/2201.07504, DOI: https://doi.org/10.1016/j.jalgebra.2022.08.002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.SetTheory.Cardinal.NatCard
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ElemAbelian
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.PGroup.NormalAbelianExponent
import PaperLib.GroupTheory.PGroup.SubgroupCongruence
import Papers.arxiv_2201_07504.ElemAbelianTwoEquality
import Papers.arxiv_2201_07504.ElemAbelianTwoGeneralAux

/-!
# General Odd-Parity Congruence for Elementary Abelian `2`-Subgroups

This module proves `elemAbelian_two_card_modEq_one_of_bound`: for every finite `2`-group `G` of
order `2 ^ n` and exponent `2 ^ e` and every `1 ≤ k` satisfying Laffey's inequality
`k * (3 * k - 1) + 2 * e * k ≤ 2 * n`, the number of elementary abelian subgroups of order `2 ^ k`
in `G` is odd (`≡ 1 [MOD 2]`).

This closes the general `p = 2` congruence-modulo-`2` clause of Corollary III for all `k ≥ 1` and
all `e ≥ 0` independently of the refuted `Revised.tex:791` step.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-! ### Centralizer Involution Divisibility -/

private lemma dvd_natCard_involutions_of_central_elemAbelian {M : Type u} [Group M] [Finite M]
    (hM : IsPGroup 2 M) {k e m : ℕ} (he2 : 2 ≤ e)
    (hMcard : Nat.card M = 2 ^ m) (hexp : Monoid.exponent M ∣ 2 ^ e)
    {E : Subgroup M} (hEC : E ≤ Subgroup.center M) (hEea : E.IsElemAbelian 2)
    (hEcard : Nat.card ↥E = 2 ^ k) (hm : k ^ 2 + 3 * k + 1 + e * k + e ≤ m) :
    2 ^ (k + 1) ∣ Nat.card {x : M | x ^ 2 = 1} := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hNotDvd
  let P_ea : Subgroup M → Prop := fun H ↦ H.Normal ∧ H.IsElemAbelian 2 ∧ E ≤ H
  have hEnorm : E.Normal := ⟨fun x hx g ↦ by
    have hcm := (Subgroup.mem_center_iff.mp (hEC hx) g).symm
    have heq : g * x * g⁻¹ = x := by
      calc g * x * g⁻¹ = x * g * g⁻¹ := by rw [hcm]
        _ = x := by group
    rwa [heq]⟩
  have hEP : P_ea E := ⟨hEnorm, hEea, le_rfl⟩
  rcases Set.Finite.exists_le_maximal (Set.toFinite {H : Subgroup M | P_ea H}) hEP with
    ⟨A, -, hAmaxP⟩
  have hAnorm : A.Normal := hAmaxP.prop.1
  have hAea : A.IsElemAbelian 2 := hAmaxP.prop.2.1
  have hEA : E ≤ A := hAmaxP.prop.2.2
  have hAmax : Maximal (fun H : Subgroup M ↦ H.Normal ∧ H.IsElemAbelian 2) A :=
    ⟨⟨hAnorm, hAea⟩, fun H hH hAH ↦ hAmaxP.le_of_ge ⟨hH.1, hH.2, hEA.trans hAH⟩ hAH⟩
  have hAcomm : ∀ {a₁ a₂ : M}, a₁ ∈ A → a₂ ∈ A → a₁ * a₂ = a₂ * a₁ := fun {a₁ a₂} ha₁ ha₂ ↦
    congrArg Subtype.val (hAea.1.is_comm.comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
  have hEcomm : ∀ {e₁ e₂ : M}, e₁ ∈ E → e₂ ∈ E → e₁ * e₂ = e₂ * e₁ := fun {e₁ e₂} he₁ he₂ ↦
    hAcomm (hEA he₁) (hEA he₂)
  rcases IsPGroup.iff_card.mp (hM.to_subgroup A) with ⟨rM, hAcard⟩
  have hk_le_rM : k ≤ rM := by
    have hle := Nat.card_le_card_of_injective (Subgroup.inclusion hEA)
      (Subgroup.inclusion_injective hEA)
    rw [hEcard, hAcard] at hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  let P_B : Subgroup M → Prop := fun B0 ↦
    B0.Normal ∧ IsMulCommutative ↥B0 ∧ Monoid.exponent ↥B0 ∣ 2 ^ 2 ∧ A ≤ B0
  have hAP_B : P_B A := by
    refine ⟨hAnorm, hAea.1, ?_, le_rfl⟩
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro x
    have hx2 : x ^ 2 = 1 := Subtype.ext (hAea.2 x.1 x.2)
    calc x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; rfl
      _ = 1 := by rw [hx2, one_pow]
  rcases Set.Finite.exists_le_maximal (Set.toFinite {B0 : Subgroup M | P_B B0}) hAP_B with
    ⟨B, hAB, hBmaxP⟩
  have hBnorm : B.Normal := hBmaxP.prop.1
  have hBcomm : IsMulCommutative ↥B := hBmaxP.prop.2.1
  have hBexp : Monoid.exponent ↥B ∣ 2 ^ 2 := hBmaxP.prop.2.2.1
  have hBmax : Maximal
      (fun B0 : Subgroup M ↦ B0.Normal ∧ IsMulCommutative ↥B0 ∧ Monoid.exponent ↥B0 ∣ 2 ^ 2)
      B :=
    ⟨⟨hBnorm, hBcomm, hBexp⟩, fun B0 hB0 hBB0 ↦
      hBmaxP.le_of_ge ⟨hB0.1, hB0.2.1, hB0.2.2, hAB.trans hBB0⟩ hBB0⟩
  have hBcomm_val : ∀ {x y : M}, x ∈ B → y ∈ B → x * y = y * x := fun {x y} hx hy ↦
    congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hBpow4 : ∀ {x : M}, x ∈ B → x ^ 4 = 1 := fun {x} hx ↦ by
    have := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hBexp) ⟨x, hx⟩
    simpa using congrArg Subtype.val this
  have hBohm1 : B.ohm 2 1 = A := by
    have hAle : A ≤ B.ohm 2 1 := fun a ha ↦
      Subgroup.mem_ohm_of_pow_eq_one (hAB ha) (by simpa using hAea.2 a ha)
    have hElem : (B.ohm 2 1).IsElemAbelian 2 := by
      refine ⟨⟨⟨fun a b ↦ Subtype.ext (hBcomm_val (Subgroup.ohm_le_self a.2)
        (Subgroup.ohm_le_self b.2))⟩⟩, fun x hx ↦ ?_⟩
      rw [Subgroup.ohm_def] at hx
      refine Subgroup.closure_induction (p := fun y _ ↦ y ^ 2 = 1)
        (fun y hy ↦ by simpa using hy.2) (one_pow 2)
        (fun a b ha hb ha2 hb2 ↦ ?_)
        (fun a _ ha2 ↦ by rw [inv_pow, ha2, inv_one]) hx
      have haB : a ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact ha)
      have hbB : b ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact hb)
      rw [Commute.mul_pow (hBcomm_val haB hbB) 2, ha2, hb2, one_mul]
    exact le_antisymm (hAmax.le_of_ge ⟨Subgroup.ohm_normal, hElem⟩ hAle) hAle
  have hsq_mem_A : ∀ {x : M}, x ∈ B → x ^ 2 ∈ A := fun {x} hx ↦ by
    rw [← hBohm1]
    refine Subgroup.mem_ohm_of_pow_eq_one (B.pow_mem hx 2) ?_
    rw [pow_one, ← pow_mul]
    exact hBpow4 hx
  by_cases hrM_eq : rM = k
  · have hAE_eq : A = E :=
      (Subgroup.eq_of_le_of_card_ge hEA (by rw [hAcard, hrM_eq, hEcard])).symm
    have hsq_mem_E : ∀ {x : M}, x ∈ B → x ^ 2 ∈ E := fun hx ↦ hAE_eq ▸ hsq_mem_A hx
    set C_M : Subgroup M := Subgroup.centralizer (A : Set M)
    have hCA_top : C_M = ⊤ := eq_top_iff.mpr fun g _ a ha ↦
      (Subgroup.mem_center_iff.mp (hEC (hAE_eq ▸ ha)) g).symm
    have hcomm_CB_E : ∀ {g b : M}, g ∈ C_M → b ∈ B → g * b * g⁻¹ * b⁻¹ ∈ E := fun {g b} _ hb ↦ by
      have hconjB : g * b * g⁻¹ ∈ B := hBnorm.conj_mem b hb g
      have hmemB : g * b * g⁻¹ * b⁻¹ ∈ B := B.mul_mem hconjB (B.inv_mem hb)
      have hmemA : g * b * g⁻¹ * b⁻¹ ∈ A := by
        rw [← hBohm1]
        refine Subgroup.mem_ohm_of_pow_eq_one hmemB ?_
        rw [pow_one]
        have hc : Commute (g * b * g⁻¹) b⁻¹ := hBcomm_val hconjB (B.inv_mem hb)
        rw [hc.mul_pow, conj_pow, inv_pow]
        have hsq_cen : b ^ 2 ∈ Subgroup.center M := hEC (hsq_mem_E hb)
        have hg_b2 : g * b ^ 2 * g⁻¹ = b ^ 2 := by
          calc g * b ^ 2 * g⁻¹ = b ^ 2 * g * g⁻¹ := by
                rw [(Subgroup.mem_center_iff.mp hsq_cen g).symm]
            _ = b ^ 2 := by group
        rw [hg_b2, mul_inv_cancel]
      exact hAE_eq ▸ hmemA
    rcases maximal_normal_abelian_exp4_bound hM he2 hexp hEA hAB hEea hEcard hAmax hAcard hBmax
      hsq_mem_E hcomm_CB_E with ⟨tM, c', nD', _, hc', hnD', htM_le, hc'_le, hnD'_le⟩
    set D_M : Subgroup M := Subgroup.centralizer (B : Set M)
    have hDC : D_M ≤ C_M := Subgroup.centralizer_le hAB
    have hm_eq : m = c' + nD' := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (D_M.subgroupOf C_M)
      rw [hc', gen_natCard_subgroupOf_eq hDC, hnD', hCA_top,
        Nat.card_congr (Subgroup.topEquiv.toEquiv), hMcard, ← pow_add] at hmul
      exact Nat.pow_right_injective (by decide : 1 < 2) hmul
    have ht_mul_le : tM * (e - 2) ≤ k * (e - 2) := Nat.mul_le_mul_right _ htM_le
    have hkt_le : k * tM ≤ k * k := Nat.mul_le_mul_left k htM_le
    have he_eq : k + k + k * (e - 2) = e * k := by
      calc k + k + k * (e - 2) = k * (2 + (e - 2)) := by ring
        _ = k * e := by rw [Nat.add_sub_cancel' he2]
        _ = e * k := mul_comm k e
    have hm_le : m ≤ k ^ 2 + e * k := by
      calc m = c' + nD' := hm_eq
        _ ≤ k * tM + (rM + tM + tM * (e - 2)) := Nat.add_le_add hc'_le hnD'_le
        _ ≤ k * k + (k + k + k * (e - 2)) := by
              rw [hrM_eq]
              exact Nat.add_le_add hkt_le (Nat.add_le_add (Nat.add_le_add_left htM_le k) ht_mul_le)
        _ = k ^ 2 + e * k := by rw [he_eq, pow_two]
    omega
  · have hrM_ge : k + 1 ≤ rM := by omega
    set sM : ℕ := rM - k
    have hsM_pos : 1 ≤ sM := by omega
    have hrM_eq_ks : rM = k + sM := by omega
    have _ : A.Normal := hAnorm
    let πA := QuotientGroup.mk' A
    let Inv := {x : M | x ^ 2 = 1}
    let F (q : M ⧸ A) := {x : M | x ^ 2 = 1 ∧ πA x = q}
    have hF_one : Nat.card (F 1) = 2 ^ rM := by
      have eF1 : F 1 ≃ ↥A :=
        { toFun := fun ⟨x, _, hqx⟩ ↦ ⟨x, (QuotientGroup.eq_one_iff x).mp hqx⟩
          invFun := fun a ↦ ⟨a.1, hAea.2 a.1 a.2, (QuotientGroup.eq_one_iff a.1).mpr a.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eF1, hAcard]
    have hF_card_of_mem : ∀ {q : M ⧸ A} {x : M}, x ^ 2 = 1 → πA x = q →
        Nat.card (F q) = Nat.card ↥(A ⊓ Subgroup.centralizer ({x} : Set M)) := by
      intro q x hx2 hqx
      let CAx := A ⊓ Subgroup.centralizer ({x} : Set M)
      have eFq : F q ≃ ↥CAx :=
        { toFun := fun ⟨y, hy2, hqy⟩ ↦
            have hyxA : x⁻¹ * y ∈ A := (QuotientGroup.eq_one_iff _).mp (by
              change πA (x⁻¹ * y) = 1
              rw [map_mul, map_inv, hqx, hqy, inv_mul_cancel])
            have ha2 : (x⁻¹ * y) ^ 2 = 1 := hAea.2 _ hyxA
            have hainv : (x⁻¹ * y)⁻¹ = x⁻¹ * y :=
              inv_eq_of_mul_eq_one_left (by simpa [sq] using ha2)
            have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by simpa [sq] using hy2)
            have hcomm : x * (x⁻¹ * y) = (x⁻¹ * y) * x := by
              have hxy_yx : x⁻¹ * y = y * x := by
                calc x⁻¹ * y = (x⁻¹ * y)⁻¹ := hainv.symm
                  _ = y⁻¹ * (x⁻¹)⁻¹ := mul_inv_rev x⁻¹ y
                  _ = y * x := by rw [hyinv, inv_inv]
              calc x * (x⁻¹ * y) = y := by group
                _ = (y * x) * x := by rw [mul_assoc, ← sq, hx2, mul_one]
                _ = (x⁻¹ * y) * x := by rw [← hxy_yx]
            ⟨x⁻¹ * y, hyxA, fun z hz ↦ by
              rw [Set.mem_singleton_iff.mp hz]
              exact hcomm⟩
          invFun := fun ⟨a, haA, haC⟩ ↦
            have hax : a * x = x * a := (haC x rfl).symm
            have hxa2 : (x * a) ^ 2 = 1 := by
              rw [Commute.mul_pow hax.symm, hx2, hAea.2 a haA, mul_one]
            have hqxa : πA (x * a) = q := by
              have ha1 : πA a = 1 := (QuotientGroup.eq_one_iff a).mpr haA
              change πA (x * a) = q
              rw [map_mul, ha1, mul_one, hqx]
            ⟨x * a, hxa2, hqxa⟩
          left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by group)
          right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by group) }
      exact Nat.card_congr eFq
    have hF_dvd : ∀ q : M ⧸ A, 2 ^ k ∣ Nat.card (F q) := fun q ↦ by
      by_cases hne : Nonempty (F q)
      · obtain ⟨x, hx2, hqx⟩ := hne
        rw [hF_card_of_mem hx2 hqx]
        let CAx := A ⊓ Subgroup.centralizer ({x} : Set M)
        have hECAx : E ≤ CAx := le_inf hEA fun e he z hz ↦ by
          rw [Set.mem_singleton_iff.mp hz]
          exact Subgroup.mem_center_iff.mp (hEC he) x
        have hdvd := Subgroup.card_dvd_of_le hECAx
        rwa [hEcard] at hdvd
      · rw [not_nonempty_iff] at hne
        rw [Nat.card_of_isEmpty]
        exact dvd_zero _
    let S : Set (M ⧸ A) := {q : M ⧸ A |
      q ∈ Subgroup.center (M ⧸ A) ∧ q ≠ 1 ∧ Nat.card (F q) = 2 ^ k}
    have hS_odd : Nat.card S % 2 = 1 := by
      let _ : Fintype (M ⧸ A) := Fintype.ofFinite _
      let _ : Fintype Inv := Fintype.ofFinite Inv
      let _ : ∀ q : M ⧸ A, Fintype (F q) := fun _ ↦ Fintype.ofFinite _
      have hInv_sum : Nat.card Inv = ∑ q : M ⧸ A, Nat.card (F q) := by
        have eInv : Inv ≃ Σ q : M ⧸ A, F q :=
          { toFun := fun ⟨x, hx2⟩ ↦ ⟨πA x, x, hx2, rfl⟩
            invFun := fun ⟨_, x, hx2, _⟩ ↦ ⟨x, hx2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, x, hx2, hqx⟩ ↦ by subst hqx; rfl }
        rw [Nat.card_congr eInv, Nat.card_eq_fintype_card, Fintype.card_sigma]
        simp_rw [← Nat.card_eq_fintype_card]
      let Q_ne : Set (M ⧸ A) := {q : M ⧸ A | q ≠ 1}
      let _ : Fintype Q_ne := Fintype.ofFinite Q_ne
      let _ : MulAction M Q_ne :=
        { smul := fun m q ↦ ⟨πA m * q.1 * (πA m)⁻¹, fun h1 ↦ q.2 (by
            have h2 : (πA m)⁻¹ * (πA m * q.1 * (πA m)⁻¹) * πA m = 1 := by rw [h1]; group
            simpa [mul_assoc] using h2)⟩
          one_smul := fun q ↦ Subtype.ext <| by
            change πA (1 : M) * q.1 * (πA (1 : M))⁻¹ = q.1
            rw [map_one, inv_one, one_mul, mul_one]
          mul_smul := fun m₁ m₂ q ↦ Subtype.ext (by
            change πA (m₁ * m₂) * q.1 * (πA (m₁ * m₂))⁻¹ =
              πA m₁ * (πA m₂ * q.1 * (πA m₂)⁻¹) * (πA m₁)⁻¹
            rw [map_mul, mul_inv_rev]
            group) }
      let _ : Fintype (MulAction.orbitRel.Quotient M Q_ne) := Fintype.ofFinite _
      have hconj_F : ∀ (m : M) (q : M ⧸ A),
          Nat.card (F (πA m * q * (πA m)⁻¹)) = Nat.card (F q) := fun m q ↦ by
        refine Nat.card_congr
          { toFun := fun ⟨y, hy2, hqy⟩ ↦ ⟨m⁻¹ * y * m, by
              have hmy : m⁻¹ * y * m = m⁻¹ * y * (m⁻¹)⁻¹ := by group
              rw [hmy, conj_pow, hy2]; group, by
              rw [map_mul, map_mul, map_inv, hqy]
              group⟩
            invFun := fun ⟨x, hx2, hqx⟩ ↦ ⟨m * x * m⁻¹, by
              rw [conj_pow, hx2]; group, by
              rw [map_mul, map_mul, map_inv, hqx]⟩
            left_inv := fun _ ↦ Subtype.ext (by group)
            right_inv := fun _ ↦ Subtype.ext (by group) }
      let φQ : MulAction.orbitRel.Quotient M Q_ne → ℕ := fun orb ↦
        ∑ q ∈ Finset.univ.filter (fun q : Q_ne ↦ Quotient.mk (MulAction.orbitRel M Q_ne) q = orb),
          Nat.card (F q.1)
      have hsum_Qne : (∑ q : M ⧸ A, Nat.card (F q)) =
          Nat.card (F 1) + ∑ q : Q_ne, Nat.card (F q.1) := by
        rw [← Finset.add_sum_erase Finset.univ (fun q : M ⧸ A ↦ Nat.card (F q))
          (Finset.mem_univ (1 : M ⧸ A))]
        congr 1
        refine Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_erase.mp hq).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg (Subtype.val : Q_ne → _) h)
          (fun q _ ↦ ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have horb_dvd : ∀ orb : MulAction.orbitRel.Quotient M Q_ne,
          φQ orb ≡ ∑ q ∈ (Finset.univ.filter (fun q : Q_ne ↦
            Quotient.mk (MulAction.orbitRel M Q_ne) q = orb)).filter
            (fun q : Q_ne ↦ q.1 ∈ S), Nat.card (F q.1) [MOD 2 ^ (k + 1)] := by
        intro orb
        induction orb using Quotient.inductionOn with
        | h q₀ =>
          let O : Finset Q_ne := Finset.univ.filter
            (fun q : Q_ne ↦ Quotient.mk (MulAction.orbitRel M Q_ne) q =
              Quotient.mk (MulAction.orbitRel M Q_ne) q₀)
          have hconst : ∀ q ∈ O, Nat.card (F q.1) = Nat.card (F q₀.1) := fun q hq ↦ by
            simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            rcases Quotient.exact hq with ⟨m, rfl⟩
            exact hconj_F m q₀.1
          have hO_eq : φQ (Quotient.mk (MulAction.orbitRel M Q_ne) q₀) =
              O.card * Nat.card (F q₀.1) := by
            dsimp only [φQ]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
          have hdvd_card : O.card ∣ Nat.card M := by
            have eO : O ≃ MulAction.orbit M q₀ :=
              { toFun := fun ⟨q, hq⟩ ↦ ⟨q, by
                  rcases Quotient.exact (Finset.mem_filter.mp hq).2 with ⟨m, hm⟩
                  exact MulAction.mem_orbit_iff.mpr ⟨m, hm⟩⟩
                invFun := fun ⟨q, hq⟩ ↦ ⟨q, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by
                    rcases MulAction.mem_orbit_iff.mp hq with ⟨m, hm⟩
                    exact Quotient.sound ⟨m, hm⟩⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            have hO_orb : O.card = Nat.card (MulAction.orbit M q₀) := by
              rw [← Fintype.card_coe O, Nat.card_eq_fintype_card]
              exact Fintype.card_congr eO
            rw [hO_orb]
            rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer M q₀)]
            exact Subgroup.card_quotient_dvd_card (MulAction.stabilizer M q₀)
          rw [hMcard] at hdvd_card
          rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_card with ⟨u, _, hu⟩
          by_cases hu0 : u = 0
          · have hcard1 : O.card = 1 := by rw [hu, hu0, pow_zero]
            obtain ⟨y, hyO⟩ := Finset.card_eq_one.mp hcard1
            have hq₀O : q₀ ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            have hyq₀ : y = q₀ := by
              rw [hyO, Finset.mem_singleton] at hq₀O
              exact hq₀O.symm
            have hq₀_cen : q₀.1 ∈ Subgroup.center (M ⧸ A) := by
              rw [Subgroup.mem_center_iff]
              intro z
              rcases QuotientGroup.mk_surjective z with ⟨m, rfl⟩
              have hmqO : m • q₀ ∈ O := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Quotient.sound ⟨m, rfl⟩⟩
              rw [hyO, hyq₀, Finset.mem_singleton] at hmqO
              have h1 := congrArg Subtype.val hmqO
              change πA m * q₀.1 * (πA m)⁻¹ = q₀.1 at h1
              calc πA m * q₀.1 = (πA m * q₀.1 * (πA m)⁻¹) * πA m := by group
                _ = q₀.1 * πA m := by rw [h1]
            by_cases hFq : Nat.card (F q₀.1) = 2 ^ k
            · have hq₀S : q₀.1 ∈ S := ⟨hq₀_cen, q₀.2, hFq⟩
              have hfilt : O.filter (fun q : Q_ne ↦ q.1 ∈ S) = O := by
                rw [Finset.filter_eq_self]
                intro q hq
                rw [hyO, hyq₀, Finset.mem_singleton] at hq
                rwa [hq]
              rw [hfilt]
            · have h2k1_dvd : 2 ^ (k + 1) ∣ Nat.card (F q₀.1) := by
                by_cases hne : Nonempty (F q₀.1)
                · obtain ⟨x, hx2, hqx⟩ := hne
                  rw [hF_card_of_mem hx2 hqx]
                  have hdvdA := Subgroup.card_dvd_of_le
                    (inf_le_left : A ⊓ Subgroup.centralizer ({x} : Set M) ≤ A)
                  rw [hAcard] at hdvdA
                  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvdA with ⟨c, _, hc⟩
                  have hk_dvd : 2 ^ k ∣ 2 ^ c := by
                    rw [← hc, ← hF_card_of_mem hx2 hqx]
                    exact hF_dvd q₀.1
                  have hkc : k ≤ c := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hk_dvd
                  have hkc' : k < c := lt_of_le_of_ne hkc fun hkeq ↦ hFq <| by
                    rw [hF_card_of_mem hx2 hqx, hc, ← hkeq]
                  rw [hc]
                  exact Nat.pow_dvd_pow 2 hkc'
                · rw [not_nonempty_iff] at hne
                  rw [Nat.card_of_isEmpty]
                  exact dvd_zero _
              have hfilt_empty : O.filter (fun q : Q_ne ↦ q.1 ∈ S) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro q hq hqS
                rw [hyO, hyq₀, Finset.mem_singleton] at hq
                subst hq
                exact hFq hqS.2.2
              rw [hfilt_empty, Finset.sum_empty, hO_eq, hcard1, one_mul]
              exact Nat.modEq_zero_iff_dvd.mpr h2k1_dvd
          · have h2O : 2 ∣ O.card := by
              rw [hu]
              exact dvd_pow_self 2 hu0
            have hdvd_orb : 2 ^ (k + 1) ∣ O.card * Nat.card (F q₀.1) := by
              rcases h2O with ⟨t, ht⟩
              rcases hF_dvd q₀.1 with ⟨s, hs⟩
              refine ⟨t * s, ?_⟩
              rw [ht, hs, pow_succ']
              ring
            have hno_S : O.filter (fun q : Q_ne ↦ q.1 ∈ S) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro q hq hqS
              have hmem : Quotient.mk (MulAction.orbitRel M Q_ne) q =
                  Quotient.mk (MulAction.orbitRel M Q_ne) q₀ := (Finset.mem_filter.mp hq).2
              rcases Quotient.exact hmem with ⟨m, hmq₀⟩
              have hqm : m • q₀ = q₀ := Subtype.ext <| by
                have hc := (Subgroup.mem_center_iff.mp hqS.1 (πA m)).symm
                have hmq : m • q₀ = q := hmq₀
                change πA m * q₀.1 * (πA m)⁻¹ = q₀.1
                rw [show q₀.1 = q.1 from congrArg Subtype.val (by
                  calc q₀ = m⁻¹ • (m • q₀) := (inv_smul_smul m q₀).symm
                    _ = m⁻¹ • q := by rw [hmq]
                    _ = q := Subtype.ext <| by
                      change πA m⁻¹ * q.1 * (πA m⁻¹)⁻¹ = q.1
                      have hc' := (Subgroup.mem_center_iff.mp hqS.1 (πA m⁻¹)).symm
                      calc πA m⁻¹ * q.1 * (πA m⁻¹)⁻¹ = q.1 * πA m⁻¹ * (πA m⁻¹)⁻¹ := by rw [hc']
                        _ = q.1 := by group)]
                calc πA m * q.1 * (πA m)⁻¹ = q.1 * πA m * (πA m)⁻¹ := by rw [hc]
                  _ = q.1 := by group
              have hq₀_eq : q₀ = q := Subtype.ext <| by
                calc q₀.1 = (m • q₀).1 := by rw [hqm]
                  _ = q.1 := congrArg Subtype.val hmq₀
              have hO1 : O.card = 1 := Finset.card_eq_one.mpr ⟨q₀, by
                ext z
                simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · intro hz
                  rcases Quotient.exact hz with ⟨m', hm'⟩
                  have hq₀S : q₀.1 ∈ S := hq₀_eq ▸ hqS
                  have hc' := (Subgroup.mem_center_iff.mp hq₀S.1 (πA m')).symm
                  rw [← hm']
                  exact Subtype.ext <| by
                    change πA m' * q₀.1 * (πA m')⁻¹ = q₀.1
                    calc πA m' * q₀.1 * (πA m')⁻¹ = q₀.1 * πA m' * (πA m')⁻¹ := by rw [hc']
                      _ = q₀.1 := by group
                · rintro rfl; rfl⟩
              omega
            rw [hno_S, Finset.sum_empty, hO_eq]
            exact Nat.modEq_zero_iff_dvd.mpr hdvd_orb
      have hsum_Qne_part : (∑ q : Q_ne, Nat.card (F q.1)) =
          ∑ orb : MulAction.orbitRel.Quotient M Q_ne, φQ orb := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun q : Q_ne ↦ Quotient.mk (MulAction.orbitRel M Q_ne) q)
          (fun _ _ ↦ Finset.mem_univ _) (fun q : Q_ne ↦ Nat.card (F q.1))
      have hsum_mod : (∑ orb : MulAction.orbitRel.Quotient M Q_ne, φQ orb) ≡
          ∑ orb : MulAction.orbitRel.Quotient M Q_ne,
            ∑ q ∈ (Finset.univ.filter (fun q : Q_ne ↦
              Quotient.mk (MulAction.orbitRel M Q_ne) q = orb)).filter
              (fun q : Q_ne ↦ q.1 ∈ S), Nat.card (F q.1) [MOD 2 ^ (k + 1)] := by
        rw [Nat.ModEq]
        have hmod_s : ∀ s : Finset (MulAction.orbitRel.Quotient M Q_ne),
            (∑ orb ∈ s, φQ orb) % 2 ^ (k + 1) =
              (∑ orb ∈ s, ∑ q ∈ (Finset.univ.filter (fun q : Q_ne ↦
                Quotient.mk (MulAction.orbitRel M Q_ne) q = orb)).filter
                (fun q : Q_ne ↦ q.1 ∈ S), Nat.card (F q.1)) % 2 ^ (k + 1) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | @insert orb s horb ih =>
            have hq' := horb_dvd orb
            change φQ orb % 2 ^ (k + 1) = _ at hq'
            rw [Finset.sum_insert horb, Finset.sum_insert horb, Nat.add_mod, hq', ih, ← Nat.add_mod]
        exact hmod_s Finset.univ
      have hrhs_S : (∑ orb : MulAction.orbitRel.Quotient M Q_ne,
          ∑ q ∈ (Finset.univ.filter (fun q : Q_ne ↦
            Quotient.mk (MulAction.orbitRel M Q_ne) q = orb)).filter
            (fun q : Q_ne ↦ q.1 ∈ S), Nat.card (F q.1)) =
          Nat.card S * 2 ^ k := by
        have hcomm : ∀ orb : MulAction.orbitRel.Quotient M Q_ne,
            (Finset.univ.filter (fun q : Q_ne ↦
              Quotient.mk (MulAction.orbitRel M Q_ne) q = orb)).filter
              (fun q : Q_ne ↦ q.1 ∈ S) =
            (Finset.univ.filter (fun q : Q_ne ↦ q.1 ∈ S)).filter
              (fun q : Q_ne ↦ Quotient.mk (MulAction.orbitRel M Q_ne) q = orb) := fun orb ↦ by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
        simp_rw [hcomm]
        rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun q : Q_ne ↦ q.1 ∈ S))
          (t := Finset.univ)
          (g := fun q : Q_ne ↦ Quotient.mk (MulAction.orbitRel M Q_ne) q)
          (fun _ _ ↦ Finset.mem_univ _) (fun q : Q_ne ↦ Nat.card (F q.1))]
        have hval : ∀ q ∈ Finset.univ.filter (fun q : Q_ne ↦ q.1 ∈ S),
            Nat.card (F q.1) = 2 ^ k := fun q hq ↦ (Finset.mem_filter.mp hq).2.2.2
        rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul]
        congr 1
        let _ : Fintype S := Fintype.ofFinite S
        rw [Nat.card_eq_fintype_card]
        refine Finset.card_bij (fun q hq ↦ (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : S))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → _) h))
          (fun q _ ↦ ⟨⟨q.1, q.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
      have hF1_dvd : 2 ^ (k + 1) ∣ Nat.card (F 1) := by
        rw [hF_one]
        exact Nat.pow_dvd_pow 2 hrM_ge
      have hInv_mod : Nat.card Inv ≡ Nat.card S * 2 ^ k [MOD 2 ^ (k + 1)] := by
        rw [hInv_sum, hsum_Qne, hsum_Qne_part]
        calc Nat.card (F 1) + ∑ orb : MulAction.orbitRel.Quotient M Q_ne, φQ orb
            ≡ 0 + Nat.card S * 2 ^ k [MOD 2 ^ (k + 1)] :=
              (Nat.modEq_zero_iff_dvd.mpr hF1_dvd).add (hsum_mod.trans (by rw [hrhs_S]))
          _ = Nat.card S * 2 ^ k := zero_add _
      by_contra hEvenS
      have h2S : 2 ∣ Nat.card S := Nat.dvd_of_mod_eq_zero (by omega)
      rcases h2S with ⟨t, ht⟩
      have hdvd_rhs : 2 ^ (k + 1) ∣ Nat.card S * 2 ^ k := by
        refine ⟨t, ?_⟩
        rw [ht, pow_succ']
        ring
      have hmod0 : Nat.card Inv % 2 ^ (k + 1) = 0 := by
        change Nat.card Inv % 2 ^ (k + 1) = (Nat.card S * 2 ^ k) % 2 ^ (k + 1) at hInv_mod
        rw [Nat.dvd_iff_mod_eq_zero.mp hdvd_rhs] at hInv_mod
        exact hInv_mod
      exact hNotDvd (Nat.dvd_of_mod_eq_zero hmod0)
    have hSne : Nonempty S := by
      by_contra hEmp
      rw [not_nonempty_iff] at hEmp
      rw [Nat.card_of_isEmpty] at hS_odd
      omega
    obtain ⟨q₀, hq₀S⟩ := hSne
    have hF₀_pos : 0 < Nat.card (F q₀) := by
      rw [hq₀S.2.2]
      exact pow_pos (by decide) k
    obtain ⟨x₀, hx₀2, hqx₀⟩ := (Nat.card_pos_iff.mp hF₀_pos).1
    have hx₀F : x₀ ∈ F q₀ := ⟨hx₀2, hqx₀⟩
    have hCAx₀_eq : A ⊓ Subgroup.centralizer ({x₀} : Set M) = E := by
      refine (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
      · exact le_inf hEA fun e he z hz ↦ by
          rw [Set.mem_singleton_iff.mp hz]
          exact Subgroup.mem_center_iff.mp (hEC he) x₀
      · rw [← hF_card_of_mem hx₀2 hqx₀, hq₀S.2.2, hEcard]
    have hcomm_xA_E : ∀ a ∈ A, x₀ * a * x₀⁻¹ * a⁻¹ ∈ E := fun a ha ↦ by
      have hmemA : x₀ * a * x₀⁻¹ * a⁻¹ ∈ A :=
        A.mul_mem (hAnorm.conj_mem a ha x₀) (A.inv_mem ha)
      have hsq1 : (x₀ * a * x₀⁻¹ * a⁻¹) ^ 2 = 1 := hAea.2 _ hmemA
      have hinv1 : (x₀ * a * x₀⁻¹ * a⁻¹)⁻¹ = x₀ * a * x₀⁻¹ * a⁻¹ :=
        inv_eq_of_mul_eq_one_left (by simpa [sq] using hsq1)
      have hxinv : x₀⁻¹ = x₀ := inv_eq_of_mul_eq_one_left (by simpa [sq] using hx₀2)
      have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by simpa [sq] using hAea.2 a ha)
      have hcomm : x₀ * (x₀ * a * x₀⁻¹ * a⁻¹) = (x₀ * a * x₀⁻¹ * a⁻¹) * x₀ := by
        calc x₀ * (x₀ * a * x₀⁻¹ * a⁻¹) = (x₀ * x₀) * a * x₀⁻¹ * a⁻¹ := by group
          _ = a * x₀⁻¹ * a⁻¹ := by rw [← sq, hx₀2, one_mul]
          _ = a * x₀ * a * (x₀ * x₀) := by rw [hxinv, hainv, ← sq, hx₀2, mul_one]
          _ = (a * x₀ * a⁻¹ * x₀⁻¹) * x₀ := by rw [hxinv, hainv]; group
          _ = (x₀ * a * x₀⁻¹ * a⁻¹)⁻¹ * x₀ := by group
          _ = (x₀ * a * x₀⁻¹ * a⁻¹) * x₀ := by rw [hinv1]
      have hmem_int : x₀ * a * x₀⁻¹ * a⁻¹ ∈ A ⊓ Subgroup.centralizer ({x₀} : Set M) :=
        ⟨hmemA, fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hcomm⟩
      rwa [hCAx₀_eq] at hmem_int
    have hsM_le : sM ≤ k := by
      let φx : ↥A →* ↥E :=
        { toFun := fun a ↦ ⟨x₀ * a.1 * x₀⁻¹ * a.1⁻¹, hcomm_xA_E a.1 a.2⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a₁ a₂ ↦ Subtype.ext <| by
            have h2 := hcomm_xA_E a₂.1 a₂.2
            set u : M := x₀ * a₂.1 * x₀⁻¹ * a₂.1⁻¹
            have hx_a₂ : x₀ * a₂.1 * x₀⁻¹ = u * a₂.1 := by simp [u]
            have ha₁_comm : u * a₁.1⁻¹ = a₁.1⁻¹ * u :=
              (Subgroup.mem_center_iff.mp (hEC h2) a₁.1⁻¹).symm
            change x₀ * (a₁.1 * a₂.1) * x₀⁻¹ * (a₁.1 * a₂.1)⁻¹ =
              (x₀ * a₁.1 * x₀⁻¹ * a₁.1⁻¹) * u
            calc x₀ * (a₁.1 * a₂.1) * x₀⁻¹ * (a₁.1 * a₂.1)⁻¹
                = (x₀ * a₁.1 * x₀⁻¹) * (x₀ * a₂.1 * x₀⁻¹) * a₂.1⁻¹ * a₁.1⁻¹ := by group
              _ = (x₀ * a₁.1 * x₀⁻¹) * (u * a₂.1) * a₂.1⁻¹ * a₁.1⁻¹ := by rw [hx_a₂]
              _ = (x₀ * a₁.1 * x₀⁻¹) * (u * a₁.1⁻¹) := by group
              _ = (x₀ * a₁.1 * x₀⁻¹) * (a₁.1⁻¹ * u) := by rw [ha₁_comm]
              _ = (x₀ * a₁.1 * x₀⁻¹ * a₁.1⁻¹) * u := by group }
      have hker_eq : φx.ker = E.subgroupOf A := by
        ext ⟨a, haA⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, φx,
          MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_one]
        constructor
        · intro h1
          have hcomm : x₀ * a = a * x₀ := by
            calc x₀ * a = (x₀ * a * x₀⁻¹ * a⁻¹) * (a * x₀) := by group
              _ = a * x₀ := by rw [h1, one_mul]
          have hmem : a ∈ A ⊓ Subgroup.centralizer ({x₀} : Set M) :=
            ⟨haA, fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hcomm⟩
          rwa [hCAx₀_eq] at hmem
        · intro haE
          have hcm := (Subgroup.mem_center_iff.mp (hEC haE) x₀).symm
          calc x₀ * a * x₀⁻¹ * a⁻¹ = a * x₀ * x₀⁻¹ * a⁻¹ := by rw [hcm]
            _ = 1 := by group
      have _ : (E.subgroupOf A).Normal := Subgroup.normal_subgroupOf
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φx).toEquiv
      have hle_E : Nat.card ↥φx.range ≤ Nat.card ↥E :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      rw [hker_eq] at heq
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (E.subgroupOf A)
      rw [gen_natCard_subgroupOf_eq hEA, hEcard, hAcard, hrM_eq_ks, pow_add] at hmul
      have hquot : Nat.card (↥A ⧸ E.subgroupOf A) = 2 ^ sM :=
        mul_right_cancel₀ (pow_ne_zero k (by decide))
          (hmul.symm.trans (by rw [mul_comm]))
      rw [hquot] at heq
      rw [← heq, hEcard] at hle_E
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_E
    have hcomm_S_E : ∀ {q : M ⧸ A} {y : M}, q ∈ S → y ∈ F q →
        ∀ m : M, m * y * m⁻¹ * y⁻¹ ∈ E := by
      intro q y hqS hyF m
      have hy2 : y ^ 2 = 1 := hyF.1
      have hqy : πA y = q := hyF.2
      have hCAy_eq : A ⊓ Subgroup.centralizer ({y} : Set M) = E := by
        refine (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
        · exact le_inf hEA fun e he z hz ↦ by
            rw [Set.mem_singleton_iff.mp hz]
            exact Subgroup.mem_center_iff.mp (hEC he) y
        · rw [← hF_card_of_mem hy2 hqy, hqS.2.2, hEcard]
      have hconj_q : πA (m * y * m⁻¹ * y⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hqy]
        have hc := (Subgroup.mem_center_iff.mp hqS.1 (πA m)).symm
        calc πA m * q * (πA m)⁻¹ * q⁻¹ = q * πA m * (πA m)⁻¹ * q⁻¹ := by rw [hc]
          _ = 1 := by group
      have haA : m * y * m⁻¹ * y⁻¹ ∈ A := (QuotientGroup.eq_one_iff _).mp hconj_q
      set a : M := m * y * m⁻¹ * y⁻¹
      have hmay : m * y * m⁻¹ = a * y := by simp [a]
      have hay2 : (a * y) ^ 2 = 1 := by
        rw [← hmay, conj_pow, hy2]; group
      have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by simpa [sq] using hy2)
      have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by simpa [sq] using hAea.2 a haA)
      have hcomm : y * a = a * y := by
        have h1 : a * (y * a * y) = 1 := by simpa [sq, mul_assoc] using hay2
        calc y * a = a⁻¹ * (a * (y * a * y)) * y⁻¹ := by group
          _ = a⁻¹ * 1 * y⁻¹ := by rw [h1]
          _ = a * y := by rw [mul_one, hainv, hyinv]
      have hmem : a ∈ A ⊓ Subgroup.centralizer ({y} : Set M) :=
        ⟨haA, fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hcomm⟩
      rwa [hCAy_eq] at hmem
    have hcomm_MA_E : ∀ m : M, ∀ a ∈ A, m * a * m⁻¹ * a⁻¹ ∈ E := fun m a haA ↦ by
      have hmA : m * a * m⁻¹ * a⁻¹ ∈ A :=
        A.mul_mem (hAnorm.conj_mem a haA m) (A.inv_mem haA)
      set u : M := m * a * m⁻¹ * a⁻¹
      have hex₀_m : x₀ * m * x₀⁻¹ * m⁻¹ ∈ E := by
        have h1 : m⁻¹ * x₀ * m * x₀⁻¹ ∈ E := by
          simpa only [inv_inv] using hcomm_S_E hq₀S hx₀F m⁻¹
        have heq : x₀ * m * x₀⁻¹ * m⁻¹ = m * (m⁻¹ * x₀ * m * x₀⁻¹) * m⁻¹ := by group
        rw [heq]
        exact hEnorm.conj_mem _ h1 m
      have hx_m_eq : x₀ * m * x₀⁻¹ = (x₀ * m * x₀⁻¹ * m⁻¹) * m := by group
      set ua : M := x₀ * a * x₀⁻¹ * a⁻¹
      have hx_a_eq : x₀ * a * x₀⁻¹ = ua * a := by simp [ua]
      have hea : ua ∈ E := hcomm_xA_E a haA
      have hea2 : ua ^ 2 = 1 := hEea.2 _ hea
      have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by simpa [sq] using hAea.2 a haA)
      have hx_ainv : x₀ * a⁻¹ * x₀⁻¹ = ua * a⁻¹ := by
        conv_lhs => rw [hainv]
        rw [hx_a_eq]
        conv_rhs => rw [hainv]
      have hem_comm : ∀ z : M,
          (x₀ * m * x₀⁻¹) * z * (x₀ * m * x₀⁻¹)⁻¹ = m * z * m⁻¹ := fun z ↦ by
        rw [hx_m_eq]
        have hcm := (Subgroup.mem_center_iff.mp (hEC hex₀_m) (m * z * m⁻¹)).symm
        calc ((x₀ * m * x₀⁻¹ * m⁻¹) * m) * z * ((x₀ * m * x₀⁻¹ * m⁻¹) * m)⁻¹
            = (x₀ * m * x₀⁻¹ * m⁻¹) * (m * z * m⁻¹) * (x₀ * m * x₀⁻¹ * m⁻¹)⁻¹ := by group
          _ = (m * z * m⁻¹) * (x₀ * m * x₀⁻¹ * m⁻¹) * (x₀ * m * x₀⁻¹ * m⁻¹)⁻¹ := by rw [hcm]
          _ = m * z * m⁻¹ := by group
      have hcm_m : m * ua = ua * m := Subgroup.mem_center_iff.mp (hEC hea) m
      have hcm_mam : (m * a * m⁻¹) * ua = ua * (m * a * m⁻¹) :=
        Subgroup.mem_center_iff.mp (hEC hea) (m * a * m⁻¹)
      have hx_u : x₀ * u * x₀⁻¹ = u := by
        calc x₀ * (m * a * m⁻¹ * a⁻¹) * x₀⁻¹
            = ((x₀ * m * x₀⁻¹) * (x₀ * a * x₀⁻¹) * (x₀ * m * x₀⁻¹)⁻¹) *
                (x₀ * a⁻¹ * x₀⁻¹) := by group
          _ = (m * (x₀ * a * x₀⁻¹) * m⁻¹) * (x₀ * a⁻¹ * x₀⁻¹) := by rw [hem_comm]
          _ = (m * (ua * a) * m⁻¹) * (ua * a⁻¹) := by rw [hx_a_eq, hx_ainv]
          _ = ((m * ua) * (a * m⁻¹)) * (ua * a⁻¹) := by group
          _ = ((ua * m) * (a * m⁻¹)) * (ua * a⁻¹) := by rw [hcm_m]
          _ = ua * ((m * a * m⁻¹) * ua) * a⁻¹ := by group
          _ = ua * (ua * (m * a * m⁻¹)) * a⁻¹ := by rw [hcm_mam]
          _ = ua ^ 2 * (m * a * m⁻¹ * a⁻¹) := by rw [sq]; group
          _ = m * a * m⁻¹ * a⁻¹ := by rw [hea2, one_mul]
      have hmem : u ∈ A ⊓ Subgroup.centralizer ({x₀} : Set M) :=
        ⟨hmA, fun z hz ↦ by
          rw [Set.mem_singleton_iff.mp hz]
          calc x₀ * u = (x₀ * u * x₀⁻¹) * x₀ := by group
            _ = u * x₀ := by rw [hx_u]⟩
      rwa [hCAx₀_eq] at hmem
    set C_M : Subgroup M := Subgroup.centralizer (A : Set M)
    have hCM_norm : C_M.Normal := normal_centralizer_of_normal A
    rcases IsPGroup.iff_card.mp (hM.to_quotient C_M) with ⟨m₁', hm₁'⟩
    have hm₁'_le : m₁' ≤ k * sM := by
      let QA := ↥A ⧸ E.subgroupOf A
      have hQA_card : Nat.card QA = 2 ^ sM := by
        have _ : (E.subgroupOf A).Normal := Subgroup.normal_subgroupOf
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (E.subgroupOf A)
        rw [gen_natCard_subgroupOf_eq hEA, hEcard, hAcard, hrM_eq_ks, pow_add] at hmul
        exact mul_right_cancel₀ (pow_ne_zero k (by decide))
          (hmul.symm.trans (by rw [mul_comm]))
      have hQA_sq : ∀ q : QA, q ^ 2 = 1 := fun q ↦ by
        rcases QuotientGroup.mk_surjective q with ⟨a, rfl⟩
        change QuotientGroup.mk (a ^ 2) = 1
        rw [show a ^ 2 = 1 from Subtype.ext (by simpa using hAea.2 a.1 a.2), QuotientGroup.mk_one]
      let _ : CommGroup ↥E :=
        { (inferInstance : Group ↥E) with mul_comm := fun a b ↦ Subtype.ext (hEcomm a.2 b.2) }
      let ψM : M →* (QA →* ↥E) :=
        { toFun := fun m ↦
            QuotientGroup.lift (E.subgroupOf A)
              { toFun := fun a ↦ ⟨m * a.1 * m⁻¹ * a.1⁻¹, hcomm_MA_E m a.1 a.2⟩
                map_one' := Subtype.ext (by simp)
                map_mul' := fun a₁ a₂ ↦ Subtype.ext <| by
                  have hc₂ := hcomm_MA_E m a₂.1 a₂.2
                  have ha₁c := (Subgroup.mem_center_iff.mp (hEC hc₂) a₁.1⁻¹).symm
                  change m * (a₁.1 * a₂.1) * m⁻¹ * (a₁.1 * a₂.1)⁻¹ =
                    (m * a₁.1 * m⁻¹ * a₁.1⁻¹) * (m * a₂.1 * m⁻¹ * a₂.1⁻¹)
                  calc m * (a₁.1 * a₂.1) * m⁻¹ * (a₁.1 * a₂.1)⁻¹
                      = (m * a₁.1 * m⁻¹) * ((m * a₂.1 * m⁻¹ * a₂.1⁻¹) * a₁.1⁻¹) := by group
                    _ = (m * a₁.1 * m⁻¹) * (a₁.1⁻¹ * (m * a₂.1 * m⁻¹ * a₂.1⁻¹)) := by rw [ha₁c]
                    _ = (m * a₁.1 * m⁻¹ * a₁.1⁻¹) * (m * a₂.1 * m⁻¹ * a₂.1⁻¹) := by group }
              fun a ha ↦ Subtype.ext <| by
                change m * a.1 * m⁻¹ * a.1⁻¹ = 1
                have hcm : m * a.1 = a.1 * m :=
                  Subgroup.mem_center_iff.mp (hEC ha) m
                calc m * a.1 * m⁻¹ * a.1⁻¹ = a.1 * m * m⁻¹ * a.1⁻¹ := by rw [hcm]
                  _ = 1 := by group
          map_one' := by ext a; change (1 : M) * a.1 * (1 : M)⁻¹ * a.1⁻¹ = 1; simp
          map_mul' := fun m₁ m₂ ↦ by
            ext a
            have hc₂ := hcomm_MA_E m₂ a.1 a.2
            have hm₁c := Subgroup.mem_center_iff.mp (hEC hc₂) m₁
            change (m₁ * m₂) * a.1 * (m₁ * m₂)⁻¹ * a.1⁻¹ =
              (m₁ * a.1 * m₁⁻¹ * a.1⁻¹) * (m₂ * a.1 * m₂⁻¹ * a.1⁻¹)
            calc (m₁ * m₂) * a.1 * (m₁ * m₂)⁻¹ * a.1⁻¹
                = (m₁ * (m₂ * a.1 * m₂⁻¹ * a.1⁻¹) * m₁⁻¹) * (m₁ * a.1 * m₁⁻¹ * a.1⁻¹) := by group
              _ = (m₂ * a.1 * m₂⁻¹ * a.1⁻¹) * (m₁ * a.1 * m₁⁻¹ * a.1⁻¹) := by
                    rw [hm₁c]; group
              _ = (m₁ * a.1 * m₁⁻¹ * a.1⁻¹) * (m₂ * a.1 * m₂⁻¹ * a.1⁻¹) :=
                    hEcomm (hcomm_MA_E m₂ a.1 a.2) (hcomm_MA_E m₁ a.1 a.2) }
      have hψM_ker : ψM.ker = C_M := by
        ext m
        simp only [MonoidHom.mem_ker]
        constructor
        · intro hker a ha
          have h1 : m * a * m⁻¹ * a⁻¹ = 1 :=
            congrArg (fun f : QA →* ↥E ↦ (f (QuotientGroup.mk ⟨a, ha⟩)).1) hker
          calc a * m = (m * a * m⁻¹ * a⁻¹)⁻¹ * (m * a) := by group
            _ = m * a := by rw [h1, inv_one, one_mul]
        · intro hmC
          ext a
          change m * a.1 * m⁻¹ * a.1⁻¹ = 1
          rw [(hmC a.1 a.2).symm]
          group
      have _ : Finite (QA →* ↥E) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      let _ : IsMulCommutative QA := ⟨⟨fun x y ↦ by
        rcases QuotientGroup.mk_surjective x with ⟨a, rfl⟩
        rcases QuotientGroup.mk_surjective y with ⟨b, rfl⟩
        exact congrArg QuotientGroup.mk (hAea.1.is_comm.comm a b)⟩⟩
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange ψM).toEquiv
      have hle1 : Nat.card ↥ψM.range ≤ Nat.card (QA →* ↥E) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hle2 : Nat.card (QA →* ↥E) ≤ Nat.card ↥E ^ sM :=
        natCard_monoidHom_elemAbelian_two_le
          ((hM.to_subgroup A).to_quotient (E.subgroupOf A)) hQA_sq hQA_card
      rw [hψM_ker, hm₁'] at heq
      rw [← heq] at hle1
      rw [hEcard, ← pow_mul] at hle2
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hle1.trans hle2)
    have hsq_mem_E : ∀ {x : M}, x ∈ B → x ^ 2 ∈ E := fun {x} hx ↦ by
      have hsqA : x ^ 2 ∈ A := hsq_mem_A hx
      have hxb_E : x₀ * x * x₀⁻¹ * x⁻¹ ∈ E := by
        have h1 : x⁻¹ * x₀ * x * x₀⁻¹ ∈ E := by
          simpa only [inv_inv] using hcomm_S_E hq₀S hx₀F x⁻¹
        have heq : x₀ * x * x₀⁻¹ * x⁻¹ = x * (x⁻¹ * x₀ * x * x₀⁻¹) * x⁻¹ := by group
        rw [heq]
        exact hEnorm.conj_mem _ h1 x
      set ux : M := x₀ * x * x₀⁻¹ * x⁻¹
      have hxb_eq : x₀ * x * x₀⁻¹ = ux * x := by simp [ux]
      have he2' : ux ^ 2 = 1 := hEea.2 _ hxb_E
      have hcm_ex : Commute ux x := (Subgroup.mem_center_iff.mp (hEC hxb_E) x).symm
      have hcomm : x₀ * x ^ 2 = x ^ 2 * x₀ := by
        calc x₀ * x ^ 2 = (x₀ * x ^ 2 * x₀⁻¹) * x₀ := by group
          _ = (x₀ * x * x₀⁻¹) ^ 2 * x₀ := by rw [conj_pow]
          _ = (ux * x) ^ 2 * x₀ := by rw [hxb_eq]
          _ = (ux ^ 2 * x ^ 2) * x₀ := by rw [hcm_ex.mul_pow]
          _ = x ^ 2 * x₀ := by rw [he2', one_mul]
      have hmem : x ^ 2 ∈ A ⊓ Subgroup.centralizer ({x₀} : Set M) :=
        ⟨hsqA, fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hcomm⟩
      rwa [hCAx₀_eq] at hmem
    have hcomm_MB_A : ∀ {m b : M}, b ∈ B → m * b * m⁻¹ * b⁻¹ ∈ A := fun {m b} hb ↦ by
      have hconjB : m * b * m⁻¹ ∈ B := hBnorm.conj_mem b hb m
      have hmemB : m * b * m⁻¹ * b⁻¹ ∈ B := B.mul_mem hconjB (B.inv_mem hb)
      rw [← hBohm1]
      refine Subgroup.mem_ohm_of_pow_eq_one hmemB ?_
      rw [pow_one]
      have hc : Commute (m * b * m⁻¹) b⁻¹ := hBcomm_val hconjB (B.inv_mem hb)
      rw [hc.mul_pow, conj_pow, inv_pow]
      have hm_b2 : m * b ^ 2 * m⁻¹ = b ^ 2 := by
        calc m * b ^ 2 * m⁻¹ = b ^ 2 * m * m⁻¹ := by
              rw [(Subgroup.mem_center_iff.mp (hEC (hsq_mem_E hb)) m).symm]
          _ = b ^ 2 := by group
      rw [hm_b2, mul_inv_cancel]
    have hcomm_CB_E : ∀ {g b : M}, g ∈ C_M → b ∈ B → g * b * g⁻¹ * b⁻¹ ∈ E := fun {g b} _ hb ↦ by
      have hmemA : g * b * g⁻¹ * b⁻¹ ∈ A := hcomm_MB_A hb
      have hx_g : x₀ * g * x₀⁻¹ * g⁻¹ ∈ E := by
        have h1 : g⁻¹ * x₀ * g * x₀⁻¹ ∈ E := by
          simpa only [inv_inv] using hcomm_S_E hq₀S hx₀F g⁻¹
        have heq : x₀ * g * x₀⁻¹ * g⁻¹ = g * (g⁻¹ * x₀ * g * x₀⁻¹) * g⁻¹ := by group
        rw [heq]
        exact hEnorm.conj_mem _ h1 g
      have hx_b : x₀ * b * x₀⁻¹ * b⁻¹ ∈ E := by
        have h1 : b⁻¹ * x₀ * b * x₀⁻¹ ∈ E := by
          simpa only [inv_inv] using hcomm_S_E hq₀S hx₀F b⁻¹
        have heq : x₀ * b * x₀⁻¹ * b⁻¹ = b * (b⁻¹ * x₀ * b * x₀⁻¹) * b⁻¹ := by group
        rw [heq]
        exact hEnorm.conj_mem _ h1 b
      set ub : M := x₀ * b * x₀⁻¹ * b⁻¹
      have hxg_eq : x₀ * g * x₀⁻¹ = (x₀ * g * x₀⁻¹ * g⁻¹) * g := by group
      have hxb_eq : x₀ * b * x₀⁻¹ = ub * b := by simp [ub]
      have hx_gb : x₀ * (g * b * g⁻¹ * b⁻¹) * x₀⁻¹ = g * b * g⁻¹ * b⁻¹ := by
        have hxg_cen := hEC hx_g
        have hxb_cen := hEC hx_b
        have h1 : ∀ z : M, (x₀ * g * x₀⁻¹) * z * (x₀ * g * x₀⁻¹)⁻¹ = g * z * g⁻¹ := fun z ↦ by
          rw [hxg_eq]
          have hcm := (Subgroup.mem_center_iff.mp hxg_cen (g * z * g⁻¹)).symm
          calc ((x₀ * g * x₀⁻¹ * g⁻¹) * g) * z * ((x₀ * g * x₀⁻¹ * g⁻¹) * g)⁻¹
              = (x₀ * g * x₀⁻¹ * g⁻¹) * (g * z * g⁻¹) * (x₀ * g * x₀⁻¹ * g⁻¹)⁻¹ := by group
            _ = (g * z * g⁻¹) * (x₀ * g * x₀⁻¹ * g⁻¹) * (x₀ * g * x₀⁻¹ * g⁻¹)⁻¹ := by rw [hcm]
            _ = g * z * g⁻¹ := by group
        have h2 : x₀ * b⁻¹ * x₀⁻¹ = ub⁻¹ * b⁻¹ := by
          have hcm_inv := Subgroup.mem_center_iff.mp (hEC (E.inv_mem hx_b)) b⁻¹
          calc x₀ * b⁻¹ * x₀⁻¹ = (x₀ * b * x₀⁻¹)⁻¹ := by group
            _ = (ub * b)⁻¹ := by rw [hxb_eq]
            _ = b⁻¹ * ub⁻¹ := mul_inv_rev ub b
            _ = ub⁻¹ * b⁻¹ := hcm_inv
        have hcm_g : g * ub = ub * g := Subgroup.mem_center_iff.mp hxb_cen g
        have hcm_gbg : ub * (g * b * g⁻¹) = (g * b * g⁻¹) * ub :=
          (Subgroup.mem_center_iff.mp hxb_cen (g * b * g⁻¹)).symm
        calc x₀ * (g * b * g⁻¹ * b⁻¹) * x₀⁻¹
            = ((x₀ * g * x₀⁻¹) * (x₀ * b * x₀⁻¹) * (x₀ * g * x₀⁻¹)⁻¹) *
                (x₀ * b⁻¹ * x₀⁻¹) := by group
          _ = (g * (x₀ * b * x₀⁻¹) * g⁻¹) * (x₀ * b⁻¹ * x₀⁻¹) := by rw [h1]
          _ = (g * (ub * b) * g⁻¹) * (ub⁻¹ * b⁻¹) := by rw [hxb_eq, h2]
          _ = ((g * ub) * (b * g⁻¹)) * (ub⁻¹ * b⁻¹) := by group
          _ = ((ub * g) * (b * g⁻¹)) * (ub⁻¹ * b⁻¹) := by rw [hcm_g]
          _ = (ub * (g * b * g⁻¹)) * (ub⁻¹ * b⁻¹) := by group
          _ = ((g * b * g⁻¹) * ub) * (ub⁻¹ * b⁻¹) := by rw [hcm_gbg]
          _ = g * b * g⁻¹ * b⁻¹ := by group
      have hmem : g * b * g⁻¹ * b⁻¹ ∈ A ⊓ Subgroup.centralizer ({x₀} : Set M) :=
        ⟨hmemA, fun z hz ↦ by
          rw [Set.mem_singleton_iff.mp hz]
          calc x₀ * (g * b * g⁻¹ * b⁻¹) = (x₀ * (g * b * g⁻¹ * b⁻¹) * x₀⁻¹) * x₀ := by group
            _ = (g * b * g⁻¹ * b⁻¹) * x₀ := by rw [hx_gb]⟩
      rwa [hCAx₀_eq] at hmem
    rcases maximal_normal_abelian_exp4_bound hM he2 hexp hEA hAB hEea hEcard hAmax hAcard hBmax
      hsq_mem_E hcomm_CB_E with ⟨tM, c', nD', htM, hc', hnD', -, hc'_le, hnD'_le⟩
    set D_M : Subgroup M := Subgroup.centralizer (B : Set M)
    have hDC : D_M ≤ C_M := Subgroup.centralizer_le hAB
    have hm_eq : m = m₁' + c' + nD' := by
      have hmul₁ := Subgroup.card_eq_card_quotient_mul_card_subgroup C_M
      have hmul₂ := Subgroup.card_eq_card_quotient_mul_card_subgroup (D_M.subgroupOf C_M)
      rw [gen_natCard_subgroupOf_eq hDC, hc', hnD', ← pow_add] at hmul₂
      rw [hMcard, hm₁', hmul₂, ← pow_add, ← add_assoc] at hmul₁
      exact Nat.pow_right_injective (by decide : 1 < 2) hmul₁
    have htM_bound : tM ≤ k - sM := by
      by_contra hgt
      have hks_lt : k - sM < tM := by omega
      let πB := QuotientGroup.mk' B
      let πAB : (M ⧸ A) →* (M ⧸ B) :=
        QuotientGroup.lift A πB fun a ha ↦ (QuotientGroup.eq_one_iff a).mpr (hAB ha)
      have hS_dvd : 2 ∣ Nat.card S := by
        refine gen_dvd_of_fiber_dvd (fun q : S ↦ πAB q.1) fun bbar ↦ ?_
        let FS := {q : S // πAB q.1 = bbar}
        by_cases hne : Nonempty FS
        · obtain ⟨⟨q₁, hq₁S⟩, hq₁b⟩ := hne
          have hF₁_pos : 0 < Nat.card (F q₁) := by
            rw [hq₁S.2.2]
            exact pow_pos (by decide) k
          obtain ⟨y₁, hy₁2, hqy₁⟩ := (Nat.card_pos_iff.mp hF₁_pos).1
          have hy₁F : y₁ ∈ F q₁ := ⟨hy₁2, hqy₁⟩
          have hCAy₁_eq : A ⊓ Subgroup.centralizer ({y₁} : Set M) = E := by
            refine (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
            · exact le_inf hEA fun e he z hz ↦ by
                rw [Set.mem_singleton_iff.mp hz]
                exact Subgroup.mem_center_iff.mp (hEC he) y₁
            · rw [← hF_card_of_mem hy₁2 hqy₁, hq₁S.2.2, hEcard]
          have hcomm_yA_E : ∀ a ∈ A, y₁ * a * y₁⁻¹ * a⁻¹ ∈ E := fun a haA ↦ by
            have hmemA : y₁ * a * y₁⁻¹ * a⁻¹ ∈ A :=
              A.mul_mem (hAnorm.conj_mem a haA y₁) (A.inv_mem haA)
            have hinv1 : (y₁ * a * y₁⁻¹ * a⁻¹)⁻¹ = y₁ * a * y₁⁻¹ * a⁻¹ :=
              inv_eq_of_mul_eq_one_left (by simpa [sq] using hAea.2 _ hmemA)
            have hyinv : y₁⁻¹ = y₁ := inv_eq_of_mul_eq_one_left (by simpa [sq] using hy₁2)
            have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by simpa [sq] using hAea.2 a haA)
            have hcomm : y₁ * (y₁ * a * y₁⁻¹ * a⁻¹) = (y₁ * a * y₁⁻¹ * a⁻¹) * y₁ := by
              calc y₁ * (y₁ * a * y₁⁻¹ * a⁻¹) = (y₁ * y₁) * a * y₁⁻¹ * a⁻¹ := by group
                _ = a * y₁⁻¹ * a⁻¹ := by rw [← sq, hy₁2, one_mul]
                _ = a * y₁ * a * (y₁ * y₁) := by rw [hyinv, hainv, ← sq, hy₁2, mul_one]
                _ = (a * y₁ * a⁻¹ * y₁⁻¹) * y₁ := by rw [hyinv, hainv]; group
                _ = (y₁ * a * y₁⁻¹ * a⁻¹)⁻¹ * y₁ := by group
                _ = (y₁ * a * y₁⁻¹ * a⁻¹) * y₁ := by rw [hinv1]
            have hmem : y₁ * a * y₁⁻¹ * a⁻¹ ∈ A ⊓ Subgroup.centralizer ({y₁} : Set M) :=
              ⟨hmemA, fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hcomm⟩
            rwa [hCAy₁_eq] at hmem
          have hcomm_yB_E : ∀ b ∈ B, y₁ * b * y₁⁻¹ * b⁻¹ ∈ E := fun b hbB ↦ by
            have h1 : b⁻¹ * y₁ * b * y₁⁻¹ ∈ E := by
              simpa only [inv_inv] using hcomm_S_E hq₁S hy₁F b⁻¹
            have heq : y₁ * b * y₁⁻¹ * b⁻¹ = b * (b⁻¹ * y₁ * b * y₁⁻¹) * b⁻¹ := by group
            rw [heq]
            exact hEnorm.conj_mem _ h1 b
          let φy₁ : ↥A →* ↥E :=
            { toFun := fun a ↦ ⟨y₁ * a.1 * y₁⁻¹ * a.1⁻¹, hcomm_yA_E a.1 a.2⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun a₁ a₂ ↦ Subtype.ext <| by
                have hc₂ := hcomm_yA_E a₂.1 a₂.2
                set u : M := y₁ * a₂.1 * y₁⁻¹ * a₂.1⁻¹
                have hu_cinv : u * a₁.1⁻¹ = a₁.1⁻¹ * u :=
                  (Subgroup.mem_center_iff.mp (hEC hc₂) a₁.1⁻¹).symm
                have hx_a₂ : y₁ * a₂.1 * y₁⁻¹ = u * a₂.1 := by simp [u]
                change y₁ * (a₁.1 * a₂.1) * y₁⁻¹ * (a₁.1 * a₂.1)⁻¹ =
                  (y₁ * a₁.1 * y₁⁻¹ * a₁.1⁻¹) * u
                calc y₁ * (a₁.1 * a₂.1) * y₁⁻¹ * (a₁.1 * a₂.1)⁻¹
                    = (y₁ * a₁.1 * y₁⁻¹) * (y₁ * a₂.1 * y₁⁻¹) * a₂.1⁻¹ * a₁.1⁻¹ := by group
                  _ = (y₁ * a₁.1 * y₁⁻¹) * (u * a₂.1) * a₂.1⁻¹ * a₁.1⁻¹ := by rw [hx_a₂]
                  _ = (y₁ * a₁.1 * y₁⁻¹) * (u * a₁.1⁻¹) := by group
                  _ = (y₁ * a₁.1 * y₁⁻¹) * (a₁.1⁻¹ * u) := by rw [hu_cinv]
                  _ = (y₁ * a₁.1 * y₁⁻¹ * a₁.1⁻¹) * u := by group }
          let U₁ : Subgroup ↥E := φy₁.range
          have hU₁_card : Nat.card ↥U₁ = 2 ^ sM := by
            have hker : φy₁.ker = E.subgroupOf A := by
              ext ⟨a, haA⟩
              simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, φy₁,
                MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_one]
              constructor
              · intro h1
                have hcomm : y₁ * a = a * y₁ := by
                  calc y₁ * a = (y₁ * a * y₁⁻¹ * a⁻¹) * (a * y₁) := by group
                    _ = a * y₁ := by rw [h1, one_mul]
                have hmem : a ∈ A ⊓ Subgroup.centralizer ({y₁} : Set M) :=
                  ⟨haA, fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact hcomm⟩
                rwa [hCAy₁_eq] at hmem
              · intro haE
                have hcm := (Subgroup.mem_center_iff.mp (hEC haE) y₁).symm
                calc y₁ * a * y₁⁻¹ * a⁻¹ = a * y₁ * y₁⁻¹ * a⁻¹ := by rw [hcm]
                  _ = 1 := by group
            have _ : (E.subgroupOf A).Normal := Subgroup.normal_subgroupOf
            have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φy₁).toEquiv
            rw [hker] at heq
            have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (E.subgroupOf A)
            rw [gen_natCard_subgroupOf_eq hEA, hEcard, hAcard, hrM_eq_ks, pow_add] at hmul
            have hquot : Nat.card (↥A ⧸ E.subgroupOf A) = 2 ^ sM :=
              mul_right_cancel₀ (pow_ne_zero k (by decide))
                (hmul.symm.trans (by rw [mul_comm]))
            rw [← heq, hquot]
          let fy₁ : ↥B →* ↥E :=
            { toFun := fun b ↦ ⟨(y₁ * b.1 * y₁⁻¹ * b.1⁻¹) * b.1 ^ 2,
                E.mul_mem (hcomm_yB_E b.1 b.2) (hsq_mem_E b.2)⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun b₁ b₂ ↦ Subtype.ext <| by
                have hc₂ := hcomm_yB_E b₂.1 b₂.2
                have hcb_mul : (b₁.1 * b₂.1) ^ 2 = b₁.1 ^ 2 * b₂.1 ^ 2 :=
                  Commute.mul_pow (hBcomm_val b₁.2 b₂.2) 2
                set ub₂ : M := y₁ * b₂.1 * y₁⁻¹ * b₂.1⁻¹
                have hb₁c_inv : ub₂ * b₁.1⁻¹ = b₁.1⁻¹ * ub₂ :=
                  (Subgroup.mem_center_iff.mp (hEC hc₂) b₁.1⁻¹).symm
                have hc2_comm : ub₂ * b₁.1 ^ 2 = b₁.1 ^ 2 * ub₂ :=
                  Subgroup.mem_center_iff.mp (hEC (hsq_mem_E b₁.2)) ub₂
                have hyb₂ : y₁ * b₂.1 * y₁⁻¹ = ub₂ * b₂.1 := by simp [ub₂]
                have hybb : y₁ * (b₁.1 * b₂.1) * y₁⁻¹ * (b₁.1 * b₂.1)⁻¹ =
                    (y₁ * b₁.1 * y₁⁻¹ * b₁.1⁻¹) * ub₂ := by
                  calc y₁ * (b₁.1 * b₂.1) * y₁⁻¹ * (b₁.1 * b₂.1)⁻¹
                      = (y₁ * b₁.1 * y₁⁻¹) * (y₁ * b₂.1 * y₁⁻¹) * b₂.1⁻¹ * b₁.1⁻¹ := by group
                    _ = (y₁ * b₁.1 * y₁⁻¹) * (ub₂ * b₂.1) * b₂.1⁻¹ * b₁.1⁻¹ := by rw [hyb₂]
                    _ = (y₁ * b₁.1 * y₁⁻¹) * (ub₂ * b₁.1⁻¹) := by group
                    _ = (y₁ * b₁.1 * y₁⁻¹) * (b₁.1⁻¹ * ub₂) := by rw [hb₁c_inv]
                    _ = (y₁ * b₁.1 * y₁⁻¹ * b₁.1⁻¹) * ub₂ := by group
                change (y₁ * (b₁.1 * b₂.1) * y₁⁻¹ * (b₁.1 * b₂.1)⁻¹) * (b₁.1 * b₂.1) ^ 2 =
                  ((y₁ * b₁.1 * y₁⁻¹ * b₁.1⁻¹) * b₁.1 ^ 2) * (ub₂ * b₂.1 ^ 2)
                rw [hybb, hcb_mul]
                calc ((y₁ * b₁.1 * y₁⁻¹ * b₁.1⁻¹) * ub₂) * (b₁.1 ^ 2 * b₂.1 ^ 2)
                    = (y₁ * b₁.1 * y₁⁻¹ * b₁.1⁻¹) * (ub₂ * b₁.1 ^ 2) * b₂.1 ^ 2 := by group
                  _ = (y₁ * b₁.1 * y₁⁻¹ * b₁.1⁻¹) * (b₁.1 ^ 2 * ub₂) * b₂.1 ^ 2 := by rw [hc2_comm]
                  _ = ((y₁ * b₁.1 * y₁⁻¹ * b₁.1⁻¹) * b₁.1 ^ 2) * (ub₂ * b₂.1 ^ 2) := by group }
          have _ : IsMulCommutative ↥E := hEea.1
          have _ : U₁.Normal := Subgroup.normal_of_isMulCommutative U₁
          let g₁ : ↥B →* ↥E ⧸ U₁ := (QuotientGroup.mk' U₁).comp fy₁
          let φB : (↥B ⧸ A.subgroupOf B) →* (↥E ⧸ U₁) :=
            QuotientGroup.lift (A.subgroupOf B) g₁ fun ⟨a, haB⟩ haA ↦ by
              rw [MonoidHom.mem_ker]
              change QuotientGroup.mk' U₁ (fy₁ ⟨a, haB⟩) = 1
              rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
              refine ⟨⟨a, haA⟩, Subtype.ext ?_⟩
              have ha2 : a ^ 2 = 1 := hAea.2 a haA
              simp [φy₁, fy₁, ha2]
          let Bbar := B.map πA
          let ψB : ↥B →* ↥Bbar :=
            { toFun := fun b ↦ ⟨πA b.1, ⟨b.1, b.2, rfl⟩⟩
              map_one' := Subtype.ext (map_one πA)
              map_mul' := fun b₁ b₂ ↦ Subtype.ext (map_mul πA b₁.1 b₂.1) }
          have hψB_ker : ψB.ker = A.subgroupOf B := by
            ext ⟨b, hbB⟩
            simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, ψB,
              MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_one]
            exact QuotientGroup.eq_one_iff b
          have hψB_surj : Function.Surjective ψB := by
            rintro ⟨y, ⟨b, hb, rfl⟩⟩
            exact ⟨⟨b, hb⟩, rfl⟩
          let eQB : (↥B ⧸ A.subgroupOf B) ≃* ↥Bbar :=
            (QuotientGroup.quotientMulEquivOfEq hψB_ker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective ψB hψB_surj)
          have heQB_apply : ∀ b : ↥B,
              (eQB (QuotientGroup.mk b)).1 = πA b.1 := fun _ ↦ rfl
          have hsq_key : ∀ {b : M} (hb : b ∈ B) {a : M} (ha : a ∈ A),
              (y₁ * b * a) ^ 2 = (fy₁ ⟨b, hb⟩).1 * (φy₁ ⟨a, ha⟩).1 := fun {b} hb {a} ha ↦ by
            have hyinv : y₁⁻¹ = y₁ := inv_eq_of_mul_eq_one_left (by simpa [sq] using hy₁2)
            have hba : b * a = a * b := hBcomm_val hb (hAB ha)
            set ua : M := y₁ * a * y₁⁻¹ * a⁻¹
            set ub : M := y₁ * b * y₁⁻¹ * b⁻¹
            have hya : y₁ * a * y₁⁻¹ = ua * a := by simp [ua]
            have hyb : y₁ * b * y₁⁻¹ = ub * b := by simp [ub]
            have ha2 : a ^ 2 = 1 := hAea.2 a ha
            have hba2 : (b * a) ^ 2 = b ^ 2 := by
              rw [Commute.mul_pow hba, ha2, mul_one]
            have hca_cent : ∀ z : M, z * ua = ua * z :=
              fun z ↦ Subgroup.mem_center_iff.mp (hEC (hcomm_yA_E a ha)) z
            have hy11 : y₁ * y₁ = 1 := by simpa [sq] using hy₁2
            change (y₁ * b * a) ^ 2 = (ub * b ^ 2) * ua
            calc (y₁ * b * a) ^ 2 = y₁ * b * a * (y₁ * b * a) := sq _
              _ = y₁ * b * (y₁ * y₁) * a * y₁ * (y₁ * y₁) * (b * a) := by
                    rw [hy11]; group
              _ = (y₁ * b * y₁⁻¹) * (y₁ * a * y₁⁻¹) * (y₁ * y₁) * (b * a) := by
                    rw [hyinv]; group
              _ = (ub * b) * (ua * a) * (b * a) := by
                    rw [hyb, hya, ← sq, hy₁2, mul_one]
              _ = ub * (b * ua) * a * (b * a) := by group
              _ = ub * (ua * b) * a * (b * a) := by rw [hca_cent b]
              _ = ub * (ua * (b * a)) * (b * a) := by group
              _ = ub * ((b * a) * ua) * (b * a) := by rw [hca_cent (b * a)]
              _ = ub * (b * a) * (ua * (b * a)) := by group
              _ = ub * (b * a) * ((b * a) * ua) := by rw [hca_cent (b * a)]
              _ = ub * (b * a) ^ 2 * ua := by rw [sq]; group
              _ = ub * b ^ 2 * ua := by rw [hba2]
          have hmem_S_iff : ∀ b : ↥B, (q₁ * πA b.1 ∈ S) ↔ QuotientGroup.mk b ∈ φB.ker := by
            intro ⟨b, hbB⟩
            constructor
            · intro hqbS
              have hF_pos : 0 < Nat.card (F (q₁ * πA b)) := by
                rw [hqbS.2.2]
                exact pow_pos (by decide) k
              obtain ⟨y, hy2, hqy⟩ := (Nat.card_pos_iff.mp hF_pos).1
              have haA : (y₁ * b)⁻¹ * y ∈ A := (QuotientGroup.eq_one_iff _).mp (by
                change πA ((y₁ * b)⁻¹ * y) = 1
                rw [map_mul, map_inv, map_mul, hqy₁, hqy]
                group)
              set a := (y₁ * b)⁻¹ * y
              have hy_eq : y = y₁ * b * a := by
                calc y = (y₁ * b) * ((y₁ * b)⁻¹ * y) := by group
                  _ = y₁ * b * a := by simp only [a, mul_assoc]
              have h1 : (fy₁ ⟨b, hbB⟩).1 * (φy₁ ⟨a, haA⟩).1 = 1 := by
                rw [← hsq_key hbB haA, ← hy_eq, hy2]
              have hinv_fy : (fy₁ ⟨b, hbB⟩).1 = (φy₁ ⟨a, haA⟩).1 := by
                have hsq_φ : (φy₁ ⟨a, haA⟩).1 ^ 2 = 1 := hEea.2 _ (φy₁ ⟨a, haA⟩).2
                have hinv_φ := inv_eq_of_mul_eq_one_left (by simpa [sq] using hsq_φ)
                have h2 : fy₁ ⟨b, hbB⟩ = (φy₁ ⟨a, haA⟩)⁻¹ :=
                  Subtype.ext (eq_inv_of_mul_eq_one_left h1)
                rw [congrArg Subtype.val h2, Subgroup.coe_inv, hinv_φ]
              rw [MonoidHom.mem_ker]
              change QuotientGroup.mk' U₁ (fy₁ ⟨b, hbB⟩) = 1
              rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
              exact ⟨⟨a, haA⟩, Subtype.ext hinv_fy.symm⟩
            · intro hker
              rw [MonoidHom.mem_ker] at hker
              have hmemU : fy₁ ⟨b, hbB⟩ ∈ U₁ := by
                have h1 : QuotientGroup.mk' U₁ (fy₁ ⟨b, hbB⟩) = 1 := hker
                rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
              obtain ⟨⟨a, haA⟩, ha_eq⟩ := hmemU
              have hy_sq : (y₁ * b * a) ^ 2 = 1 := by
                rw [hsq_key hbB haA, ha_eq, ← sq]
                exact hEea.2 _ (fy₁ ⟨b, hbB⟩).2
              have hqy : πA (y₁ * b * a) = q₁ * πA b := by
                have ha1 : πA a = 1 := (QuotientGroup.eq_one_iff a).mpr haA
                change πA (y₁ * b * a) = q₁ * πA b
                rw [map_mul, map_mul, hqy₁, ha1, mul_one]
              have hcen : q₁ * πA b ∈ Subgroup.center (M ⧸ A) := by
                have hb_cen : πA b ∈ Subgroup.center (M ⧸ A) := by
                  rw [Subgroup.mem_center_iff]
                  intro z
                  rcases QuotientGroup.mk_surjective z with ⟨m, rfl⟩
                  have hcom : πA m * πA b * (πA m)⁻¹ * (πA b)⁻¹ = 1 := by
                    simp only [← map_inv, ← map_mul]
                    exact (QuotientGroup.eq_one_iff _).mpr (hcomm_MB_A hbB)
                  calc πA m * πA b = (πA m * πA b * (πA m)⁻¹ * (πA b)⁻¹) * (πA b * πA m) := by
                        group
                    _ = πA b * πA m := by rw [hcom, one_mul]
                exact Subgroup.mul_mem _ hq₁S.1 hb_cen
              have hne1 : q₁ * πA b ≠ 1 := fun h1 ↦ by
                have hy₁_mem : y₁ ∈ B := by
                  have h1' : πA (y₁ * b) = 1 := by rw [map_mul, hqy₁, h1]
                  have ha_mem := (QuotientGroup.eq_one_iff _).mp h1'
                  have heq : y₁ = (y₁ * b) * b⁻¹ := by group
                  rw [heq]
                  exact B.mul_mem (hAB ha_mem) (B.inv_mem hbB)
                have hA_sub : A ≤ Subgroup.centralizer ({y₁} : Set M) := fun a ha z hz ↦ by
                  rw [Set.mem_singleton_iff.mp hz]
                  exact hBcomm_val hy₁_mem (hAB ha)
                have hCA_eq : A ⊓ Subgroup.centralizer ({y₁} : Set M) = A :=
                  inf_of_le_left hA_sub
                rw [hCA_eq] at hCAy₁_eq
                have hcard_eq : Nat.card ↥A = Nat.card ↥E := by rw [hCAy₁_eq]
                rw [hAcard, hEcard] at hcard_eq
                have hr_eq := Nat.pow_right_injective (by decide : 1 < 2) hcard_eq
                omega
              have hF_card : Nat.card (F (q₁ * πA b)) = 2 ^ k := by
                rw [hF_card_of_mem hy_sq hqy]
                have hcent_eq : A ⊓ Subgroup.centralizer ({y₁ * b * a} : Set M) =
                    A ⊓ Subgroup.centralizer ({y₁} : Set M) := by
                  ext z
                  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
                  refine and_congr_right fun hzA ↦ ?_
                  have hba_comm : z * (b * a) = (b * a) * z :=
                    hBcomm_val (hAB hzA) (B.mul_mem hbB (hAB haA))
                  constructor
                  · intro h w hw
                    rw [hw]
                    have h1' : y₁ * b * a * z = z * (y₁ * b * a) := h (y₁ * b * a) rfl
                    calc y₁ * z = y₁ * (z * (b * a)) * (b * a)⁻¹ := by group
                      _ = y₁ * ((b * a) * z) * (b * a)⁻¹ := by rw [hba_comm]
                      _ = (y₁ * b * a * z) * (b * a)⁻¹ := by group
                      _ = (z * (y₁ * b * a)) * (b * a)⁻¹ := by rw [h1']
                      _ = z * y₁ := by group
                  · intro h w hw
                    rw [hw]
                    have h1 := h y₁ rfl
                    calc (y₁ * b * a) * z = y₁ * ((b * a) * z) := by group
                      _ = y₁ * (z * (b * a)) := by rw [← hba_comm]
                      _ = (y₁ * z) * (b * a) := by group
                      _ = (z * y₁) * (b * a) := by rw [h1]
                      _ = z * (y₁ * b * a) := by group
                rw [hcent_eq, hCAy₁_eq, hEcard]
              exact ⟨hcen, hne1, hF_card⟩
          have eFS : FS ≃ ↥φB.ker :=
            { toFun := fun ⟨⟨q, hqS⟩, hqb⟩ ↦
                have hdiffB : q₁⁻¹ * q ∈ Bbar := by
                  have h1 : πAB (q₁⁻¹ * q) = 1 := by
                    rw [map_mul, map_inv, hq₁b, hqb, inv_mul_cancel]
                  rcases QuotientGroup.mk_surjective (q₁⁻¹ * q) with ⟨m, hm⟩
                  have hmB : m ∈ B := (QuotientGroup.eq_one_iff m).mp (by
                    change πAB (πA m) = 1
                    rw [show πA m = q₁⁻¹ * q from hm, h1])
                  rw [← hm]
                  exact ⟨m, hmB, rfl⟩
                ⟨eQB.symm ⟨q₁⁻¹ * q, hdiffB⟩, by
                  rcases QuotientGroup.mk_surjective (eQB.symm ⟨q₁⁻¹ * q, hdiffB⟩) with ⟨b, hb⟩
                  rw [← hb]
                  refine (hmem_S_iff b).mp ?_
                  have h1 : (eQB (QuotientGroup.mk b)).1 = q₁⁻¹ * q := by
                    rw [hb]
                    exact congrArg Subtype.val (eQB.apply_symm_apply ⟨q₁⁻¹ * q, hdiffB⟩)
                  rw [heQB_apply] at h1
                  have hq_eq : q₁ * πA b.1 = q := by rw [h1]; group
                  rwa [hq_eq]⟩
              invFun := fun ⟨u, hu⟩ ↦
                have h1 : q₁ * (eQB u).1 ∈ S := by
                  rcases QuotientGroup.mk_surjective u with ⟨b, rfl⟩
                  rw [heQB_apply]
                  exact (hmem_S_iff b).mpr hu
                ⟨⟨q₁ * (eQB u).1, h1⟩, by
                  rcases (eQB u).2 with ⟨b, hbB, hbe⟩
                  change πAB (q₁ * (eQB u).1) = bbar
                  rw [map_mul, ← hbe, hq₁b]
                  have hb1 : πAB (πA b) = 1 := (QuotientGroup.eq_one_iff b).mpr hbB
                  rw [show πAB (πA b) = 1 from hb1, mul_one]⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by
                ext1; ext1
                change q₁ * (eQB (eQB.symm _)).1 = _
                rw [eQB.apply_symm_apply]
                group
              right_inv := fun ⟨u, _⟩ ↦ Subtype.ext <| by
                change eQB.symm ⟨q₁⁻¹ * (q₁ * (eQB u).1), _⟩ = u
                trans eQB.symm (eQB u)
                · congr 1
                  exact Subtype.ext (by group)
                · exact eQB.symm_apply_apply u }
          rw [Nat.card_congr eFS]
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φB.ker
          have hquot : Nat.card ((↥B ⧸ A.subgroupOf B) ⧸ φB.ker) = Nat.card ↥φB.range :=
            Nat.card_congr (QuotientGroup.quotientKerEquivRange φB).toEquiv
          have hrng_le : Nat.card ↥φB.range ≤ Nat.card (↥E ⧸ U₁) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          have hEU_card : Nat.card (↥E ⧸ U₁) = 2 ^ (k - sM) := by
            have hmulU := Subgroup.card_eq_card_quotient_mul_card_subgroup U₁
            rw [hEcard, hU₁_card] at hmulU
            have hpow : 2 ^ k = 2 ^ (k - sM) * 2 ^ sM := by
              rw [← pow_add, Nat.sub_add_cancel hsM_le]
            exact mul_right_cancel₀ (pow_ne_zero sM (by decide)) (hmulU.symm.trans hpow)
          rw [htM, hquot] at hmul
          rw [hEU_card] at hrng_le
          have h2_le_ker : 2 ≤ Nat.card ↥φB.ker := by
            have hpow_lt : 2 ^ (k - sM) < 2 ^ tM :=
              Nat.pow_lt_pow_right (by decide : 1 < 2) hks_lt
            by_contra hk1
            have hker1 : Nat.card ↥φB.ker ≤ 1 := by omega
            have hprod : Nat.card ↥φB.range * Nat.card ↥φB.ker ≤ 2 ^ (k - sM) :=
              (Nat.mul_le_mul_left _ hker1).trans (by simpa using hrng_le)
            omega
          have hdvd_ker : Nat.card ↥φB.ker ∣ 2 ^ tM := by
            rw [← htM]
            exact Subgroup.card_subgroup_dvd_card φB.ker
          rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_ker with ⟨v, _, hv⟩
          have hv0 : v ≠ 0 := fun h ↦ by rw [h, pow_zero] at hv; omega
          rw [hv]
          exact dvd_pow_self 2 hv0
        · rw [not_nonempty_iff] at hne
          rw [Nat.card_of_isEmpty]
          exact dvd_zero _
      omega
    have hm₁'_mul : m₁' + c' ≤ k * k := by
      have hc'_mul : c' ≤ k * (k - sM) := hc'_le.trans (Nat.mul_le_mul_left k htM_bound)
      have hsum : k * sM + k * (k - sM) = k * k := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hsM_le]
      omega
    have ht_e_le : tM + tM * (e - 2) ≤ (k - sM) * (e - 1) := by
      calc tM + tM * (e - 2) = tM * (1 + (e - 2)) := by ring
        _ = tM * (e - 1) := by rw [show 1 + (e - 2) = e - 1 by omega]
        _ ≤ (k - sM) * (e - 1) := Nat.mul_le_mul_right _ htM_bound
    have hs_e_le : sM + (k - sM) * (e - 1) ≤ k * (e - 1) := by
      have h1 : 1 ≤ e - 1 := by omega
      have h2 : sM ≤ sM * (e - 1) := Nat.le_mul_of_pos_right sM h1
      calc sM + (k - sM) * (e - 1) ≤ sM * (e - 1) + (k - sM) * (e - 1) :=
            Nat.add_le_add_right h2 _
        _ = (sM + (k - sM)) * (e - 1) := by ring
        _ = k * (e - 1) := by rw [Nat.add_sub_cancel' hsM_le]
    have hke_eq : k + k * (e - 1) = e * k := by
      calc k + k * (e - 1) = k * (1 + (e - 1)) := by ring
        _ = k * e := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ e)]
        _ = e * k := mul_comm k e
    have hm_le : m ≤ k ^ 2 + e * k := by
      calc m = (m₁' + c') + nD' := hm_eq
        _ ≤ k * k + (rM + (tM + tM * (e - 2))) := by
              have hnd : nD' ≤ rM + (tM + tM * (e - 2)) := by omega
              exact Nat.add_le_add hm₁'_mul hnd
        _ ≤ k * k + ((k + sM) + (k - sM) * (e - 1)) := by
              rw [← hrM_eq_ks]
              exact Nat.add_le_add_left (Nat.add_le_add_left ht_e_le rM) _
        _ = k * k + (k + (sM + (k - sM) * (e - 1))) := by ring
        _ ≤ k * k + (k + k * (e - 1)) :=
              Nat.add_le_add_left (Nat.add_le_add_left hs_e_le k) _
        _ = k ^ 2 + e * k := by rw [hke_eq, pow_two]
    omega

/-! ### Main General Theorem -/

/-- For every finite `2`-group `G` of order `2 ^ n` and exponent `2 ^ e` and every `1 ≤ k`
satisfying Laffey's inequality `k * (3 * k - 1) + 2 * e * k ≤ 2 * n`, the number of elementary
abelian subgroups of order `2 ^ k` in `G` is odd (`≡ 1 [MOD 2]`). -/
theorem elemAbelian_two_card_modEq_one_of_bound {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {n e k : ℕ} (hcard : Nat.card G = 2 ^ n)
    (hexp : Monoid.exponent G = 2 ^ e) (hk1 : 1 ≤ k)
    (hle : k * (3 * k - 1) + 2 * e * k ≤ 2 * n) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases he : e ≤ 1
  · have hexp_dvd : Monoid.exponent G ∣ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl <;> simp [hexp]
    have hsq : ∀ x : G, x ^ 2 = 1 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp_dvd
    have hinv : ∀ x : G, x⁻¹ = x := fun x ↦ inv_eq_of_mul_eq_one_left (by simpa [sq] using hsq x)
    have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦ by
      calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        _ = y * x := by rw [hinv y, hinv x]
    have htopEA : (⊤ : Subgroup G).IsElemAbelian 2 :=
      ⟨{ is_comm := ⟨fun a b ↦ Subtype.ext (hcomm a.1 b.1)⟩ }, fun x _ ↦ hsq x⟩
    have hset :
        {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} =
        {K : Subgroup G | Nat.card ↥K = 2 ^ k} := by
      ext K
      simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      exact htopEA.mono le_top
    have hkn : k ≤ n := by
      have hk2 : 2 ≤ 3 * k - 1 := by omega
      have h2k : 2 * k ≤ k * (3 * k - 1) := by nlinarith
      omega
    have hle_card : 2 ^ k ≤ Nat.card G := by
      rw [hcard]
      exact Nat.pow_le_pow_right (by decide) hkn
    rw [hset]
    exact IsPGroup.card_subgroups_card_eq_pow_modEq_one hG hle_card
  · have he2 : 2 ≤ e := by omega
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hn1 : 1 ≤ n := by nlinarith
        have h2le : 2 ^ 1 ≤ Nat.card G := by
          rw [hcard]
          exact Nat.pow_le_pow_right (by decide) hn1
        have hmod := IsPGroup.card_subgroups_card_eq_pow_modEq_one hG h2le
        have hset :
            {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 1} =
            {K : Subgroup G | Nat.card ↥K = 2 ^ 1} := by
          ext K
          simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
          intro hKcard
          have hKcard2 : Nat.card ↥K = 2 := by simpa using hKcard
          have hcyc : IsCyclic ↥K := isCyclic_of_prime_card hKcard2
          have hcomm : IsMulCommutative ↥K := ⟨⟨fun a b ↦ by
            obtain ⟨g, hg⟩ := hcyc
            obtain ⟨i, rfl⟩ := hg a
            obtain ⟨j, rfl⟩ := hg b
            rw [← zpow_add, add_comm, zpow_add]⟩⟩
          refine ⟨hcomm, fun x hx ↦ ?_⟩
          have : Fintype ↥K := Fintype.ofFinite ↥K
          have hpow : (⟨x, hx⟩ : ↥K) ^ Fintype.card ↥K = 1 := pow_card_eq_one
          rw [← Nat.card_eq_fintype_card, hKcard2] at hpow
          simpa using congrArg Subtype.val hpow
        rwa [hset]
      · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hle_prev : k * (3 * k - 1) + 2 * e * k ≤ 2 * n := by
          have h1 : k * (3 * k - 1) ≤ (k + 1) * (3 * (k + 1) - 1) := by
            have hsub1 : 3 * k - 1 ≤ 3 * (k + 1) - 1 := by omega
            exact Nat.mul_le_mul (Nat.le_succ k) hsub1
          have h2 : 2 * e * k ≤ 2 * e * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ k)
          omega
        have hIH : Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡
            1 [MOD 2] := ih hk_pos hle_prev
        let Ek := {E : Subgroup G | E.IsElemAbelian 2 ∧ Nat.card ↥E = 2 ^ k}
        let Ek1 := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ (k + 1)}
        let P := {p : Ek × Ek1 | p.1.1 ≤ p.2.1}
        let _ : Fintype Ek := Fintype.ofFinite Ek
        let _ : Fintype Ek1 := Fintype.ofFinite Ek1
        let _ : Fintype P := Fintype.ofFinite P
        have hP_right : Nat.card P ≡ Nat.card Ek1 [MOD 2] := by
          let fR : P → Ek1 := fun p ↦ p.1.2
          have eR : P ≃ Σ K : Ek1, {p : P // fR p = K} := (Equiv.sigmaFiberEquiv fR).symm
          have hfib : ∀ K : Ek1, Nat.card {p : P // fR p = K} ≡ 1 [MOD 2] := fun K ↦ by
            let SubK := {H : Subgroup ↥K.1 | Nat.card ↥H = 2 ^ k}
            have eSub : {p : P // fR p = K} ≃ SubK :=
              { toFun := fun ⟨⟨⟨E, K'⟩, hEK⟩, hKK'⟩ ↦
                  have hEK' : E.1 ≤ K.1 := (congrArg Subtype.val hKK') ▸ hEK
                  ⟨E.1.subgroupOf K.1, (gen_natCard_subgroupOf_eq hEK').trans E.2.2⟩
                invFun := fun ⟨H, hHcard⟩ ↦
                  have hHle : H.map K.1.subtype ≤ K.1 := by
                    rintro _ ⟨x, _, rfl⟩
                    exact x.2
                  have hHea : (H.map K.1.subtype).IsElemAbelian 2 :=
                    K.2.1.mono hHle
                  have hHcard' : Nat.card ↥(H.map K.1.subtype) = 2 ^ k := by
                    rw [gen_natCard_map_subtype, hHcard]
                  ⟨⟨⟨⟨H.map K.1.subtype, hHea, hHcard'⟩, K⟩, hHle⟩, rfl⟩
                left_inv := fun ⟨⟨⟨⟨E, hEea, hEcard⟩, K'⟩, hEK⟩, hKK'⟩ ↦ by
                  subst hKK'
                  exact Subtype.ext (Subtype.ext (Prod.ext
                    (Subtype.ext (gen_map_subgroupOf_eq_self hEK)) rfl))
                right_inv := fun ⟨H, _⟩ ↦ by
                  ext1; ext x
                  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
                    Subtype.exists, exists_and_right, exists_eq_right]
                  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.2, hx⟩⟩ }
            rw [Nat.card_congr eSub]
            have hle_k : 2 ^ k ≤ Nat.card ↥K.1 := by
              rw [K.2.2]
              exact Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
            exact IsPGroup.card_subgroups_card_eq_pow_modEq_one (hG.to_subgroup K.1) hle_k
          rw [Nat.card_congr eR, Nat.card_eq_fintype_card, Fintype.card_sigma]
          simp_rw [← Nat.card_eq_fintype_card]
          rw [Nat.ModEq]
          have hsum_mod : ∀ s : Finset Ek1,
              (∑ K ∈ s, Nat.card {p : P // fR p = K}) % 2 = s.card % 2 := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | @insert K s hK ihs =>
              have hKm := hfib K
              change Nat.card {p : P // fR p = K} % 2 = 1 % 2 at hKm
              rw [Finset.sum_insert hK, Finset.card_insert_of_notMem hK, Nat.add_mod, ihs,
                hKm, ← Nat.add_mod, add_comm]
          rw [hsum_mod Finset.univ, Finset.card_univ, ← Nat.card_eq_fintype_card]
        let a (E : Subgroup G) : ℕ :=
          Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ (k + 1) ∧ E ≤ K}
        have hP_left : Nat.card P = ∑ E : Ek, a E.1 := by
          let fL : P → Ek := fun p ↦ p.1.1
          have eL : P ≃ Σ E : Ek, {p : P // fL p = E} := (Equiv.sigmaFiberEquiv fL).symm
          have hfib : ∀ E : Ek, Nat.card {p : P // fL p = E} = a E.1 := fun E ↦
            Nat.card_congr
              { toFun := fun ⟨⟨⟨E', K⟩, hEK⟩, hEE'⟩ ↦ ⟨K.1, K.2.1, K.2.2, hEE'.symm ▸ hEK⟩
                invFun := fun ⟨K, hKea, hKcard, hEK⟩ ↦ ⟨⟨⟨E, ⟨K, hKea, hKcard⟩⟩, hEK⟩, rfl⟩
                left_inv := fun ⟨⟨⟨E', K⟩, hEK⟩, hEE'⟩ ↦ by subst hEE'; rfl
                right_inv := fun _ ↦ rfl }
          rw [Nat.card_congr eL, Nat.card_eq_fintype_card, Fintype.card_sigma]
          simp_rw [← Nat.card_eq_fintype_card, hfib]
        have hEk_inv : ∀ (g : G) (E : Subgroup G), E ∈ Ek →
            E.map (MulAut.conj g).toMonoidHom ∈ Ek := fun g E ⟨hEea, hEcard⟩ ↦
          ⟨hEea.map _, by
            rw [(Nat.card_congr
              (Subgroup.equivMapOfInjective E _ (MulAut.conj g).injective).toEquiv).symm]
            exact hEcard⟩
        have ha_inv : ∀ (g : G) (E : Subgroup G), E ∈ Ek →
            a (E.map (MulAut.conj g).toMonoidHom) = a E := fun g E _ ↦ by
          refine Nat.card_congr
            { toFun := fun ⟨K, hKea, hKcard, hEK⟩ ↦
                ⟨K.map (MulAut.conj g⁻¹).toMonoidHom, hKea.map _, by
                  rw [(Nat.card_congr
                    (Subgroup.equivMapOfInjective K _ (MulAut.conj g⁻¹).injective).toEquiv).symm]
                  exact hKcard, by
                  rintro x hx
                  have hx' : g * x * g⁻¹ ∈ E.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
                  refine ⟨g * x * g⁻¹, hEK hx', ?_⟩
                  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
                  group⟩
              invFun := fun ⟨K, hKea, hKcard, hEK⟩ ↦
                ⟨K.map (MulAut.conj g).toMonoidHom, hKea.map _, by
                  rw [(Nat.card_congr
                    (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).toEquiv).symm]
                  exact hKcard, by
                  rintro _ ⟨x, hx, rfl⟩
                  exact ⟨x, hEK hx, rfl⟩⟩
              left_inv := by
                rintro ⟨K, _⟩
                apply Subtype.ext
                ext x
                simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
                constructor
                · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                  have heq : g * (g⁻¹ * y * g⁻¹⁻¹) * g⁻¹ = y := by group
                  rwa [heq]
                · intro hx
                  refine ⟨g⁻¹ * x * g, ⟨x, hx, by group⟩, by group⟩
              right_inv := by
                rintro ⟨K, _⟩
                apply Subtype.ext
                ext x
                simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
                constructor
                · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                  have heq : g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y := by group
                  rwa [heq]
                · intro hx
                  refine ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by group⟩ }
        have ha_norm_odd : ∀ E : {E : Subgroup G | E ∈ Ek ∧ E.Normal},
            a E.1 ≡ 1 [MOD 2] := fun ⟨E, ⟨hEea, hEcard⟩, hEnorm⟩ ↦ by
          let _ : E.Normal := hEnorm
          set M : Subgroup G := Subgroup.centralizer (E : Set G)
          rcases IsPGroup.iff_card.mp (hG.to_quotient M) with ⟨m₁, hm₁⟩
          rcases IsPGroup.iff_card.mp (hG.to_subgroup M) with ⟨m, hm⟩
          have hm₁_le : 2 * m₁ ≤ k * (k - 1) :=
            two_mul_natCard_quotient_centralizer_le hG hEea hEcard hm₁
          have hnm_eq : n = m₁ + m := by
            have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup M
            rw [hcard, hm₁, hm, ← pow_add] at hmul
            exact Nat.pow_right_injective (by decide : 1 < 2) hmul
          have hm_ge : k ^ 2 + 3 * k + 1 + e * k + e ≤ m := by
            have h1 : 2 * (k ^ 2 + 3 * k + 1 + e * k + e) ≤ 2 * m := by
              have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
              have hk_sq : k * (k - 1) + k = k ^ 2 := by
                calc k * (k - 1) + k = k * ((k - 1) + 1) := by ring
                  _ = k * k := by rw [Nat.sub_add_cancel hk_pos]
                  _ = k ^ 2 := (pow_two k).symm
              nlinarith
            omega
          have hEM_cen : E.subgroupOf M ≤ Subgroup.center ↥M := fun x hx ↦
            Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (y.2 x.1 hx).symm
          have hEM_ea : (E.subgroupOf M).IsElemAbelian 2 :=
            hEea.comap_of_injective M.subtype_injective
          have hEM_le : E ≤ M := fun e he z hz ↦
            congrArg Subtype.val (hEea.1.is_comm.comm ⟨z, hz⟩ ⟨e, he⟩)
          have hEM_card : Nat.card ↥(E.subgroupOf M) = 2 ^ k := by
            rw [gen_natCard_subgroupOf_eq hEM_le, hEcard]
          have hdvd_I2 := dvd_natCard_involutions_of_central_elemAbelian (hG.to_subgroup M)
            he2 hm (dvd_trans (gen_exponent_subgroup_dvd M) (by rw [hexp]))
            hEM_cen hEM_ea hEM_card hm_ge
          have heq_I2 := natCard_involutions_centralizer_eq hEea hEcard
          change Nat.card {x : ↥M | x ^ 2 = 1} = 2 ^ k * (1 + a E) at heq_I2
          rw [heq_I2] at hdvd_I2
          rcases hdvd_I2 with ⟨t, ht⟩
          have h1a : 1 + a E = 2 * t := by
            have hpow : 2 ^ (k + 1) * t = 2 ^ k * (2 * t) := by rw [pow_succ']; ring
            rw [hpow] at ht
            exact mul_left_cancel₀ (pow_ne_zero k (by decide)) ht
          change a E % 2 = 1 % 2
          omega
        have hsum_mod := sum_over_subgroups_modEq_normal hG Ek hEk_inv a ha_inv
        let _ : Fintype {E : Subgroup G | E ∈ Ek ∧ E.Normal} := Fintype.ofFinite _
        have hnorm_sum_mod :
            (∑ E : {E : Subgroup G | E ∈ Ek ∧ E.Normal}, a E.1) ≡
              Nat.card {E : Subgroup G | E ∈ Ek ∧ E.Normal} [MOD 2] := by
          rw [Nat.ModEq]
          have hmod_s : ∀ s : Finset {E : Subgroup G | E ∈ Ek ∧ E.Normal},
              (∑ E ∈ s, a E.1) % 2 = s.card % 2 := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | @insert E s hE ihs =>
              have hEm := ha_norm_odd E
              change a E.1 % 2 = 1 % 2 at hEm
              rw [Finset.sum_insert hE, Finset.card_insert_of_notMem hE, Nat.add_mod, ihs,
                hEm, ← Nat.add_mod, add_comm]
          rw [hmod_s Finset.univ, Finset.card_univ, ← Nat.card_eq_fintype_card]
        have hnorm_card_mod := hG.card_eq_card_normal_modEq Ek hEk_inv
        have hEk1_eq : Ek1 = {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ (k + 1)} :=
          rfl
        have hEk_eq : Ek = {E : Subgroup G | E.IsElemAbelian 2 ∧ Nat.card ↥E = 2 ^ k} := rfl
        rw [← hEk1_eq]
        exact hP_right.symm.trans (by
          rw [hP_left]
          exact hsum_mod.trans (hnorm_sum_mod.trans (hnorm_card_mod.symm.trans
            (by rw [hEk_eq]; exact hIH))))

end Papers.arxiv_2201_07504
