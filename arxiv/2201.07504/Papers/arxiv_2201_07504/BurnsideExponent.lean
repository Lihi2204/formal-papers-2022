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

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Order.Minimal
public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import PaperLib.GroupTheory.PGroup.CentralOmega
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelianExponent
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Burnside-Type Bounds for Maximal Normal Abelian Subgroups of Given Exponent

This module formalizes Laffey's index bound for finite `p`-groups with central `Ω_s` and the
Burnside-type order bound for maximal normal abelian subgroups of exponent `p ^ s` (`s ≥ 2`),
together with a tight non-vacuity witness on the dihedral group of order `8`. All proofs use
standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-- If `C` is a finite `p`-group of exponent dividing `p ^ e`, `2 < p ^ s`, and
`Ω_s(C) ≤ Z(C)`, then `|C| / |Ω_s(C)| ≤ |Ω_1(C)| ^ (e - s)`.
Note: In the source proof (`Revised.tex:623-629`), `s ≤ e` is implicitly assumed; on `e < s`,
`Nat.sub` evaluates `e - s = 0` and `|C| ≤ |Ω_s(C)|` gives `|C| / |Ω_s(C)| ≤ 1 = |Ω_1(C)| ^ 0`. -/
theorem lemma_I_laffey {p : ℕ} [Fact p.Prime] {C : Type u} [Group C] [Finite C]
    (hC : IsPGroup p C) {e s : ℕ} (hexp : Monoid.exponent C ∣ p ^ e)
    (hs : 2 < p ^ s) (hΩ : (⊤ : Subgroup C).ohm p s ≤ Subgroup.center C) :
    Nat.card C / Nat.card ↥((⊤ : Subgroup C).ohm p s) ≤
      Nat.card ↥((⊤ : Subgroup C).ohm p 1) ^ (e - s) :=
  hC.natCard_div_natCard_ohm_le hexp hs hΩ

/-- In a finite `p`-group `G`, the exponent of any subgroup divides the exponent of `G`. -/
private lemma exponent_subgroup_dvd {G : Type u} [Group G] (H : Subgroup G) :
    Monoid.exponent ↥H ∣ Monoid.exponent G :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦
    Subtype.ext (Monoid.pow_exponent_eq_one x.1)

/-- For a subgroup `K ≤ H` viewed inside `↥H`, mapping along `H.subtype` preserves `Nat.card`. -/
private lemma natCard_map_subtype {G : Type u} [Group G] {H : Subgroup G} (K : Subgroup ↥H) :
    Nat.card ↥(K.map H.subtype) = Nat.card ↥K :=
  (Nat.card_congr (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).toEquiv).symm

/-- For a finite abelian `p`-group `A`, `|Ω_1(A)| = p ^ d(A)`. -/
private lemma natCard_top_ohm_one_eq_pow_rank {p : ℕ} [Fact p.Prime] {A : Type u} [Group A]
    [Finite A] [IsMulCommutative A] (hA : IsPGroup p A) :
    Nat.card ↥((⊤ : Subgroup A).ohm p 1) = p ^ Group.rank A := by
  have hmul : Nat.card ↥((⊤ : Subgroup A).ohm p 1) * Nat.card ↥((⊤ : Subgroup A).agemo p 1) =
      Nat.card A :=
    Subgroup.natCard_top_ohm_mul_natCard_top_agemo (G := A) p 1
  have hfratt : frattini A = (⊤ : Subgroup A).agemo p 1 := hA.frattini_eq_top_agemo_one
  have hidx : (frattini A).index = p ^ Group.rank A := hA.index_frattini_eq_pow_rank
  have hind : p ^ Group.rank A * Nat.card ↥((⊤ : Subgroup A).agemo p 1) = Nat.card A := by
    rw [← hidx, ← hfratt]
    exact Subgroup.index_mul_card (frattini A)
  exact Nat.mul_right_cancel Nat.card_pos (hmul.trans hind.symm)

/-- Natural-number form of the Burnside-type bound: if `G` has order `p ^ n` and exponent `p ^ e`,
and `A` is maximal among normal abelian subgroups of `G` of exponent `p ^ s` (`2 ≤ s`) with
`|A| = p ^ r`, then `2 * n ≤ (r - s + 1) * (r - s + 2 * e - 2) + 2 * r`. -/
theorem theorem_III_nat {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    {n e r s : ℕ} (hcard : Nat.card G = p ^ n) (hexp : Monoid.exponent G = p ^ e)
    (hs : 2 ≤ s) {A : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G ↦
      H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H = p ^ s) A)
    (hAcard : Nat.card ↥A = p ^ r) :
    2 * n ≤ (r - s + 1) * (r - s + 2 * e - 2) + 2 * r := by
  have hp : p.Prime := Fact.out
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hAnorm : A.Normal := hmax.prop.1
  have hAcomm : IsMulCommutative ↥A := hmax.prop.2.1
  have hAexp : Monoid.exponent ↥A = p ^ s := hmax.prop.2.2
  have hA_p : IsPGroup p ↥A := hG.to_subgroup A
  obtain ⟨hsr, hrank⟩ := hA_p.rank_le_sub_add_one_of_exponent_eq_pow hAcard hAexp
  set d : ℕ := Group.rank ↥A
  have hd_le_r : d ≤ r := by omega
  have hse : s ≤ e := by
    have hdvd : p ^ s ∣ p ^ e := by
      rw [← hAexp, ← hexp]
      exact exponent_subgroup_dvd A
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hps : 2 < p ^ s :=
    calc 2 < 2 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hAC : A ≤ C := by
    intro a ha
    exact Subgroup.mem_centralizer_iff.mpr fun b hb ↦
      congrArg Subtype.val (hAcomm.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
  have hker : (MulAut.conjNormal (H := A)).ker = C := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff, C]
    constructor
    · intro hg a ha
      have h1 : (MulAut.conjNormal g ⟨a, ha⟩ : ↥A).1 = a := by
        simpa using congrArg (fun f : MulAut ↥A ↦ (f ⟨a, ha⟩).1) hg
      simp only [MulAut.conjNormal_apply] at h1
      calc a * g = (g * a * g⁻¹) * g := by rw [h1]
        _ = g * a := by group
    · intro hg
      ext ⟨a, ha⟩
      simp only [MulAut.conjNormal_apply, MulAut.one_apply]
      calc g * a * g⁻¹ = a * g * g⁻¹ := by rw [hg a ha]
        _ = a := by group
  have hCnorm : C.Normal := hker ▸ (MulAut.conjNormal (H := A)).normal_ker
  have hdvd_aut : Nat.card (G ⧸ C) ∣ Nat.card (MulAut ↥A) := by
    let φ : G ⧸ C →* MulAut ↥A :=
      QuotientGroup.lift C (MulAut.conjNormal (H := A)) (fun g hg ↦ hker.symm ▸ hg)
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, ← hker]
      exact hq
    have heq : Nat.card (G ⧸ C) = Nat.card ↥φ.range :=
      Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
        ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h),
          fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
    rw [heq]
    exact Subgroup.card_subgroup_dvd_card φ.range
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hG.to_quotient C)
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp (hG.to_subgroup C)
  have hnmc : n = m + c := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup C
    rw [hcard, hm, hc, ← pow_add] at hmul
    exact Nat.pow_right_injective hp.two_le hmul
  have hrc : r ≤ c := by
    have hdvd : p ^ r ∣ p ^ c := by
      rw [← hAcard, ← hc]
      exact Subgroup.card_dvd_of_le hAC
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  -- Bound `|G : C| = p ^ m` via `N/C` and the `p`-part of `|Aut(A)|`.
  have hm_bound : 2 * m ≤ (r - s + 1) * (r + s - 2) := by
    have hm_le : m ≤ (Nat.card (MulAut ↥A)).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.card_pos (α := MulAut ↥A)).ne').mp (hm ▸ hdvd_aut)
    have haut : 2 * (Nat.card (MulAut ↥A)).factorization p ≤ d * (2 * r - d - 1) :=
      hA_p.two_mul_factorization_mulAut_le hAcard
    have hquad : d * (2 * r - d - 1) ≤ (r - s + 1) * (r + s - 2) := by
      have h1a : d ≤ 2 * r := by omega
      have h1b : 1 ≤ 2 * r - d := by omega
      have h2 : 2 ≤ r + s := by omega
      zify [hsr, h1a, h1b, h2]
      have hfact :
          ((r : ℤ) - s + 1) * (r + s - 2) - d * (2 * r - d - 1) =
            ((r : ℤ) + s - d - 2) * ((r : ℤ) - s + 1 - d) := by ring
      have hleft : (0 : ℤ) ≤ (r : ℤ) + s - d - 2 := by omega
      have hright : (0 : ℤ) ≤ (r : ℤ) - s + 1 - d := by omega
      nlinarith
    omega
  -- Bound `|C : A| = p ^ (c - r)` via `Ω_s(C) = A` and `lemma_I_laffey`.
  have hCohm : C.ohm p s = A :=
    hG.ohm_centralizer_eq_of_maximal_normal_abelian_exponent_eq hps hmax
  have hCohm_map : ((⊤ : Subgroup ↥C).ohm p s).map C.subtype = A := by
    rw [Subgroup.map_ohm_of_injective C.subtype_injective, Subgroup.map_top,
      Subgroup.range_subtype, hCohm]
  have hCohm_cent : (⊤ : Subgroup ↥C).ohm p s ≤ Subgroup.center ↥C := by
    intro x hx
    have hxA : x.1 ∈ A := by
      rw [← hCohm_map]
      exact ⟨x, hx, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (y.2 x.1 hxA).symm
  have hCohm_card : Nat.card ↥((⊤ : Subgroup ↥C).ohm p s) = p ^ r := by
    rw [← natCard_map_subtype, hCohm_map, hAcard]
  have hCohm1_eq : C.ohm p 1 = A.ohm p 1 := by
    refine le_antisymm ?_ (Subgroup.ohm_mono hAC)
    rw [Subgroup.ohm_le_iff]
    intro x hxC hxp
    have hxA : x ∈ A := by
      rw [← hCohm]
      exact Subgroup.ohm_le_ohm_of_le (by omega) (Subgroup.mem_ohm_of_pow_eq_one hxC hxp)
    exact Subgroup.mem_ohm_of_pow_eq_one hxA hxp
  have hCohm1_card : Nat.card ↥((⊤ : Subgroup ↥C).ohm p 1) = p ^ d := by
    have hmapC : ((⊤ : Subgroup ↥C).ohm p 1).map C.subtype = C.ohm p 1 := by
      rw [Subgroup.map_ohm_of_injective C.subtype_injective, Subgroup.map_top,
        Subgroup.range_subtype]
    have hmapA : ((⊤ : Subgroup ↥A).ohm p 1).map A.subtype = A.ohm p 1 := by
      rw [Subgroup.map_ohm_of_injective A.subtype_injective, Subgroup.map_top,
        Subgroup.range_subtype]
    rw [← natCard_map_subtype, hmapC, hCohm1_eq, ← hmapA, natCard_map_subtype]
    exact natCard_top_ohm_one_eq_pow_rank hA_p
  have hCexp : Monoid.exponent ↥C ∣ p ^ e := by
    rw [← hexp]
    exact exponent_subgroup_dvd C
  have hC_bound : c - r ≤ (r - s + 1) * (e - s) := by
    have hlaffey := lemma_I_laffey (hG.to_subgroup C) hCexp hps hCohm_cent
    rw [hc, hCohm_card, hCohm1_card, ← pow_mul] at hlaffey
    have hdiv : p ^ c / p ^ r = p ^ (c - r) := by
      have hpow : p ^ c = p ^ (c - r) * p ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrc]
      rw [hpow, Nat.mul_div_cancel _ (pow_pos hp.pos r)]
    rw [hdiv] at hlaffey
    have hcr_le : c - r ≤ d * (e - s) := (Nat.pow_le_pow_iff_right hp.one_lt).mp hlaffey
    exact le_trans hcr_le (Nat.mul_le_mul_right (e - s) hrank)
  -- Combine the bounds on `|G : C|`, `|C : A|`, and `|A|`.
  have hcombine :
      (r - s + 1) * (r + s - 2) + 2 * ((r - s + 1) * (e - s)) + 2 * r =
        (r - s + 1) * (r - s + 2 * e - 2) + 2 * r := by
    have h2rs : 2 ≤ r + s := by omega
    have h2re : 2 ≤ r - s + 2 * e := by omega
    zify [hsr, hse, h2rs, h2re]
    ring
  omega

/-- Burnside-type order bound: if `G` has order `p ^ n` and exponent `p ^ e`, and `A` is maximal
among normal abelian subgroups of `G` of exponent `p ^ s` (`2 ≤ s`) with `|A| = p ^ r`, then
`n ≤ (r - s + 1) * (r - s + 2 * e - 2) / 2 + r` and
`-(e - s + 1 / 2) + √((e - s + 1 / 2) ^ 2 + 2 * n) ≤ r`. -/
theorem theorem_III {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    {n e r s : ℕ} (hcard : Nat.card G = p ^ n) (hexp : Monoid.exponent G = p ^ e)
    (hs : 2 ≤ s) {A : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G ↦
      H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H = p ^ s) A)
    (hAcard : Nat.card ↥A = p ^ r) :
    (n : ℝ) ≤ ((r : ℝ) - s + 1) * ((r : ℝ) - s + 2 * e - 2) / 2 + r ∧
      -((e : ℝ) - s + 1 / 2) + Real.sqrt (((e : ℝ) - s + 1 / 2) ^ 2 + 2 * n) ≤ r := by
  have hp : p.Prime := Fact.out
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hAcomm : IsMulCommutative ↥A := hmax.prop.2.1
  have hAexp : Monoid.exponent ↥A = p ^ s := hmax.prop.2.2
  have hsr : s ≤ r :=
    ((hG.to_subgroup A).rank_le_sub_add_one_of_exponent_eq_pow hAcard hAexp).1
  have hse : s ≤ e := by
    have hdvd : p ^ s ∣ p ^ e := by
      rw [← hAexp, ← hexp]
      exact exponent_subgroup_dvd A
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hnat : 2 * n ≤ (r - s + 1) * (r - s + 2 * e - 2) + 2 * r :=
    theorem_III_nat hcard hexp hs hmax hAcard
  have h2re : 2 ≤ r - s + 2 * e := by omega
  have hreal :
      (2 : ℝ) * n ≤ ((r : ℝ) - s + 1) * ((r : ℝ) - s + 2 * e - 2) + 2 * r := by
    have hcast : ((2 * n : ℕ) : ℝ) ≤ (((r - s + 1) * (r - s + 2 * e - 2) + 2 * r : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub hsr, Nat.cast_sub h2re] at hcast
    linarith
  refine ⟨by linarith, ?_⟩
  have hid :
      ((r : ℝ) - s + 1) * ((r : ℝ) - s + 2 * e - 2) + 2 * r =
        (r : ℝ) ^ 2 + r * (2 * e - 2 * s + 1) + ((s : ℝ) - 1) * ((s : ℝ) - 2 * e + 2) := by
    ring
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hse_real : (s : ℝ) ≤ (e : ℝ) := by exact_mod_cast hse
  have hnonpos : ((s : ℝ) - 1) * ((s : ℝ) - 2 * e + 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hquad : (2 : ℝ) * n ≤ (r : ℝ) ^ 2 + r * (2 * e - 2 * s + 1) := by linarith
  have hsq :
      ((e : ℝ) - s + 1 / 2) ^ 2 + 2 * n ≤ ((r : ℝ) + ((e : ℝ) - s + 1 / 2)) ^ 2 := by
    nlinarith
  have hsqrt :
      Real.sqrt (((e : ℝ) - s + 1 / 2) ^ 2 + 2 * n) ≤ (r : ℝ) + ((e : ℝ) - s + 1 / 2) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  linarith

/-! ### Non-Vacuity and Tightness Witness -/

/-- Non-vacuity and sharpness witness for `theorem_III` on `DihedralGroup 4`: the rotation
subgroup `TauCeti.dihedralRotations 4` is maximal among normal abelian subgroups of exponent
`2 ^ 2` in `DihedralGroup 4` (order `2 ^ 3`, exponent `2 ^ 2`), achieving exact equality in
`theorem_III_nat`. -/
theorem dihedralGroup_four_witness :
    Nat.card (DihedralGroup 4) = 2 ^ 3 ∧
      Monoid.exponent (DihedralGroup 4) = 2 ^ 2 ∧
      Maximal (fun H : Subgroup (DihedralGroup 4) ↦
        H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H = 2 ^ 2)
        (TauCeti.dihedralRotations 4) ∧
      Nat.card ↥(TauCeti.dihedralRotations 4) = 2 ^ 2 ∧
      2 * 3 = (2 - 2 + 1) * (2 - 2 + 2 * 2 - 2) + 2 * 2 := by
  have hcardD : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    decide
  have hexpD : Monoid.exponent (DihedralGroup 4) = 2 ^ 2 := by
    simp [TauCeti.exponent_dihedralGroup_four]
  have hcardR : Nat.card ↥(TauCeti.dihedralRotations 4) = 2 ^ 2 := by
    simp [TauCeti.card_dihedralRotations]
  have hRcomm : IsMulCommutative ↥(TauCeti.dihedralRotations 4) := inferInstance
  have hRexp : Monoid.exponent ↥(TauCeti.dihedralRotations 4) = 2 ^ 2 := by
    have hle : Monoid.exponent ↥(TauCeti.dihedralRotations 4) ∣ 4 := by
      simpa [hexpD] using exponent_subgroup_dvd (TauCeti.dihedralRotations 4)
    have hge : 4 ∣ Monoid.exponent ↥(TauCeti.dihedralRotations 4) := by
      let r1 : ↥(TauCeti.dihedralRotations 4) :=
        ⟨DihedralGroup.r 1, TauCeti.r_mem_dihedralRotations 1⟩
      have hord : orderOf r1 = 4 := by
        rw [orderOf_eq_iff (by decide)]
        refine ⟨Subtype.ext (by decide), fun m hm hpos h ↦ ?_⟩
        have hval : (DihedralGroup.r (1 : ZMod 4)) ^ m = 1 := congrArg Subtype.val h
        match m, hm, hpos, hval with
        | 1, _, _, hv => exact absurd hv (by decide)
        | 2, _, _, hv => exact absurd hv (by decide)
        | 3, _, _, hv => exact absurd hv (by decide)
      have hdvd := orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one r1)
      rwa [hord] at hdvd
    exact Nat.dvd_antisymm hle hge
  refine ⟨hcardD, hexpD, ⟨⟨inferInstance, hRcomm, hRexp⟩, ?_⟩, hcardR, by decide⟩
  intro H hH hRH x hx
  cases x with
  | r i => exact TauCeti.r_mem_dihedralRotations i
  | sr i =>
    exfalso
    have hr1 : DihedralGroup.r (1 : ZMod 4) ∈ H := hRH (TauCeti.r_mem_dihedralRotations 1)
    have hcomm :
        DihedralGroup.sr i * DihedralGroup.r (1 : ZMod 4) =
          DihedralGroup.r 1 * DihedralGroup.sr i :=
      congrArg Subtype.val (hH.2.1.is_comm.comm ⟨DihedralGroup.sr i, hx⟩ ⟨DihedralGroup.r 1, hr1⟩)
    have hi : i + 1 = i - 1 := by
      simpa [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] using hcomm
    have h2 : (2 : ZMod 4) = 0 := by
      calc (2 : ZMod 4) = (i + 1) - (i - 1) := by ring
        _ = 0 := sub_eq_zero.mpr hi
    exact absurd h2 (by decide)

end Papers.arxiv_2201_07504
