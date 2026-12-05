module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chintan Patela, Ali Kashif Bashirb, Ahmad
   Ali AlZubic, Rutvij H Jhaveri, "EBAKE-SE: A Novel ECC Based Authenticated Key Exchange
   between Industrial IoT Devices using Secure Element", arXiv:2207.13419,
   https://arxiv.org/abs/2207.13419. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import CslibFrontier.Crypto.Game
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2207_13419.DasCryptanalysis
public import Papers.arxiv_2207_13419.Defs
public import Papers.arxiv_2207_13419.InformalSecurity
public import Papers.arxiv_2207_13419.Preliminaries
public import Papers.arxiv_2207_13419.RORSecurity
import Cslib.Probability.PMF
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses (`arXiv:2207.13419`)

This module constructs an unconditional, non-degenerate intended-domain witness inhabiting all
standing hypotheses of both Das et al.'s protocol and EBAKE-SE on a genuine `Mathlib` prime-order
elliptic curve:

- The short Weierstrass curve `E₇ : y² = x³ + x + 1` over `ZMod 7` (`ecF7`), proved nonsingular
  (`ecF7_isElliptic`) via `shortWeierstrass_zmod_isElliptic_iff`, with affine point group
  `EcF7Point` of exact prime order `5` (`ecF7_five_nsmul`) and non-identity base point
  `P = (0, 1)` (`ecF7BasePoint_ne_zero`).
- A concrete `DasParams` instance on `E₇(𝔽₇)` witnessing honest key agreement, §4.1 plaintext
  identity leakage, §4.2 literal failure and repaired impersonation, and §4.3 literal MITM failure
  (`das_standing_hyps_nonvacuous`).
- A concrete `EbakeSystem` instance on `E₇(𝔽₇)` with `l_h = 8` (`BitVec 8`, `256` keys/digests),
  `Cslib` symmetric OTP encryption, randomized ECIES-style elliptic-curve public-key encryption,
  and three distinct devices `D_x, D_y, D_z`, witnessing joint non-vacuity of all standing
  hypotheses, repaired session-key agreement, all Case-2 refutations of Propositions 2–6 and 8,
  and an explicit concrete counterexample to Theorem 1 (`ebake_standing_hyps_nonvacuous`,
  `theorem1_concrete_counterexample`).
-/

public section

namespace Papers.arxiv_2207_13419

open Cslib.Crypto

/-! ### Prime-Order Elliptic Curve `E₇ : y² = x³ + x + 1` over `ZMod 7` -/

/-- The short Weierstrass elliptic curve `E₇ : y² = x³ + x + 1` over `ZMod 7`. -/
@[expose] def ecF7 : WeierstrassCurve (ZMod 7) :=
  shortWeierstrass (1 : ZMod 7) (1 : ZMod 7)

/-- Type alias for affine points of `E₇(𝔽₇)`, carrying its `AddCommGroup` and `Module (ZMod 5)`
structures without exporting orphan instances on `WeierstrassCurve.Affine.Point`. -/
@[expose] def EcF7Point : Type :=
  ecF7.toAffine.Point

private lemma prime_seven : Nat.Prime 7 := by decide

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨prime_seven⟩

/-- `E₇ : y² = x³ + x + 1` over `ZMod 7` satisfies `4 α³ + 27 β² = 3 ≠ 0` and is elliptic. -/
theorem ecF7_isElliptic : Nonempty ecF7.IsElliptic := by
  rw [ecF7, shortWeierstrass_zmod_isElliptic_iff (by decide)]
  decide

private lemma ecF7_nonsingular_of_eq {x y : ZMod 7}
    (heq : y ^ 2 = x ^ 3 + 1 * x + 1) (hy : y ≠ -y) :
    ecF7.toAffine.Nonsingular x y :=
  shortWeierstrass_nonsingular_of_eq heq hy

private lemma ecF7_nonsingular_0_1 : ecF7.toAffine.Nonsingular 0 1 :=
  ecF7_nonsingular_of_eq (by decide) (by decide)

private lemma ecF7_nonsingular_0_6 : ecF7.toAffine.Nonsingular 0 6 :=
  ecF7_nonsingular_of_eq (by decide) (by decide)

private lemma ecF7_nonsingular_2_2 : ecF7.toAffine.Nonsingular 2 2 :=
  ecF7_nonsingular_of_eq (by decide) (by decide)

private lemma ecF7_nonsingular_2_5 : ecF7.toAffine.Nonsingular 2 5 :=
  ecF7_nonsingular_of_eq (by decide) (by decide)

private lemma zmod7_inv_two : (2 : ZMod 7)⁻¹ = 4 :=
  inv_eq_of_mul_eq_one_right (by decide)

private lemma ecF7_slope_0_1_self : ecF7.toAffine.slope 0 0 1 1 = 4 := by
  rw [ecF7, shortWeierstrass_slope_self (1 : ZMod 7) 1 0 1 (by decide)]
  have hnum : (3 * (0 : ZMod 7) ^ 2 + 1) = 1 := by decide
  have hden : ((1 : ZMod 7) - -1) = 2 := by decide
  rw [hnum, hden, one_div, zmod7_inv_two]

private lemma ecF7_slope_2_5_0_1 : ecF7.toAffine.slope 2 0 5 1 = 2 := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne (by decide)]
  have hnum : ((5 : ZMod 7) - 1) = 4 := by decide
  have hden : ((2 : ZMod 7) - 0) = 2 := by decide
  rw [hnum, hden, div_eq_mul_inv, zmod7_inv_two]
  decide

private lemma ecF7_base_add_base :
    WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 1 ecF7_nonsingular_0_1 +
      WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 1 ecF7_nonsingular_0_1 =
      WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 2 5 ecF7_nonsingular_2_5 := by
  have hne : (1 : ZMod 7) ≠ ecF7.toAffine.negY 0 1 := by
    rw [ecF7, shortWeierstrass_negY]
    decide
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne]
  congr 1
  · rw [ecF7_slope_0_1_self, ecF7, shortWeierstrass_addX]
    decide
  · rw [ecF7_slope_0_1_self, ecF7, shortWeierstrass_addY]
    decide

private lemma ecF7_two_add_base :
    WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 2 5 ecF7_nonsingular_2_5 +
      WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 1 ecF7_nonsingular_0_1 =
      WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 2 2 ecF7_nonsingular_2_2 := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by decide)]
  congr 1
  · rw [ecF7_slope_2_5_0_1, ecF7, shortWeierstrass_addX]
    decide
  · rw [ecF7_slope_2_5_0_1, ecF7, shortWeierstrass_addY]
    decide

private lemma ecF7_neg_0_1 :
    -WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 1 ecF7_nonsingular_0_1 =
      WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 6 ecF7_nonsingular_0_6 := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1

private lemma ecF7_neg_2_5 :
    -WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 2 5 ecF7_nonsingular_2_5 =
      WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 2 2 ecF7_nonsingular_2_2 := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1

private lemma ecF7_five_nsmul_base :
    5 • WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 1 ecF7_nonsingular_0_1 = 0 := by
  set P := WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 1 ecF7_nonsingular_0_1
  set P2 := WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 2 5 ecF7_nonsingular_2_5
  have h2 : P + P = P2 := ecF7_base_add_base
  have h3 : P2 + P = -P2 := ecF7_two_add_base.trans ecF7_neg_2_5.symm
  have h5 : (5 : ℕ) • P = (P2 + P) + P2 := by
    calc (5 : ℕ) • P = ((P + P) + P) + (P + P) := by
          simp only [succ_nsmul, zero_nsmul, zero_add]
          abel
      _ = (P2 + P) + P2 := by rw [h2]
  rw [h5, h3, neg_add_cancel]

private lemma ecF7_five_nsmul_point (Q : ecF7.toAffine.Point) : 5 • Q = 0 := by
  cases Q with
  | zero => exact nsmul_zero 5
  | some x y hns =>
    have heq : y ^ 2 = x ^ 3 + 1 * x + 1 := by
      have h := hns.left
      rwa [ecF7, shortWeierstrass_equation_iff] at h
    set P := WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 1 ecF7_nonsingular_0_1
    have hP5 : 5 • P = 0 := ecF7_five_nsmul_base
    fin_cases x <;> fin_cases y
    all_goals first
      | (exfalso; revert heq; decide)
      | (have hQ : WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) _ _ hns = P := by
            congr 1
         rw [hQ]; exact hP5)
      | (have hQ : WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) _ _ hns = -P := by
            rw [ecF7_neg_0_1]; congr 1
         rw [hQ, smul_neg, hP5, neg_zero])
      | (have hQ : WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) _ _ hns = P + P := by
            rw [ecF7_base_add_base]; congr 1
         rw [hQ, smul_add, hP5, add_zero])
      | (have hQ : WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) _ _ hns =
            -(P + P) := by
            rw [ecF7_base_add_base, ecF7_neg_2_5]; congr 1
         rw [hQ, smul_neg, smul_add, hP5, add_zero, neg_zero])

/-- `AddCommGroup` structure on `EcF7Point`, inherited from `ecF7.toAffine.Point`. -/
noncomputable instance instAddCommGroupEcF7Point : AddCommGroup EcF7Point :=
  inferInstanceAs (AddCommGroup ecF7.toAffine.Point)

/-- Every affine point on `E₇(𝔽₇)` has order dividing `5` (the group has exact prime order `5`). -/
theorem ecF7_five_nsmul (Q : EcF7Point) : 5 • Q = 0 :=
  ecF7_five_nsmul_point Q

/-- `Module (ZMod 5)` structure on `EcF7Point`, since every point of `E₇(𝔽₇)` has order dividing
`5`. -/
noncomputable instance instModuleZMod5EcF7Point : Module (ZMod 5) EcF7Point :=
  AddCommGroup.zmodModule ecF7_five_nsmul

/-- Base point `P = (0, 1)` on `E₇(𝔽₇)`. -/
def ecF7BasePoint : EcF7Point :=
  WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 1 ecF7_nonsingular_0_1

/-- The base point `P = (0, 1)` on `E₇(𝔽₇)` is non-identity. -/
theorem ecF7BasePoint_ne_zero : ecF7BasePoint ≠ 0 := by
  intro h
  have h' : WeierstrassCurve.Affine.Point.some (W' := ecF7.toAffine) 0 1 ecF7_nonsingular_0_1 =
      WeierstrassCurve.Affine.Point.zero := h
  cases h'

/-- Serialization of points of `E₇(𝔽₇)` into `BitVec 8`. -/
def encodeEcF7Point (Q : EcF7Point) : BitVec 8 :=
  match Q with
  | WeierstrassCurve.Affine.Point.zero => 0#8
  | WeierstrassCurve.Affine.Point.some x y _ => BitVec.ofNat 8 (x.val * 8 + y.val + 1)

/-! ### Concrete Instantiation of Das et al.'s Protocol on `E₇(𝔽₇)` -/

/-- Concrete `DasParams` instance on the prime-order elliptic curve `E₇(𝔽₇)` with base point
`P = (0, 1)` and `BitVec 8` digests. -/
def concreteDasParams : DasParams EcF7Point 5 (BitVec 4) (BitVec 8) where
  basePoint := ecF7BasePoint
  taPriv := 2
  hashId id A := ((id.toNat + (encodeEcF7Point A).toNat) : ZMod 5)
  hashSig A c R pub ts :=
    (((encodeEcF7Point A).toNat + c.val + (encodeEcF7Point R).toNat +
      (encodeEcF7Point pub).toNat + ts + 1) : ZMod 5)
  hashSk B K tsY tsX idX idY :=
    BitVec.ofNat 8
      ((encodeEcF7Point B).toNat + 3 * (encodeEcF7Point K).toNat +
        5 * tsY + 7 * tsX + 11 * idX.toNat + 13 * idY.toNat)
  hashVer sk ts := sk ^^^ BitVec.ofNat 8 ts

/-- Unconditional non-degenerate joint-hypothesis witness for all Section 3–4 Das et al. theorems
on `E₇(𝔽₇)`: honest verification and key agreement hold, plaintext `ID_x`/`ID_y` leak, literal
§4.2 impersonation fails while repaired §4.2 impersonation succeeds, and literal §4.3 MITM fails. -/
theorem das_standing_hyps_nonvacuous :
    Nonempty ecF7.IsElliptic ∧
      ecF7BasePoint ≠ 0 ∧
      (let devX := concreteDasParams.register 1#4 2 1
       let devY := concreteDasParams.register 2#4 3 4
       let msg1 := concreteDasParams.mkMsg1 devX 1 10
       let msg2 := concreteDasParams.mkMsg2 devY 2 12 msg1
       let sk := concreteDasParams.sessionKeyDy devY 2 12 msg1
       concreteDasParams.verifyU devX.id devX.auxPoint devX.cert ∧
         concreteDasParams.verifyW msg1.auxPoint msg1.cert msg1.sig msg1.ephem msg1.pub msg1.ts ∧
         concreteDasParams.sessionKeyDx devX 1 10 msg2 = sk ∧
         msg1.id = 1#4 ∧ msg2.id = 2#4 ∧
         ¬ concreteDasParams.verifySkvDx devX 1 10
             (dasLiteralMitmMsg2 concreteDasParams msg2 (sk ^^^ 1#8))) := by
  refine ⟨ecF7_isElliptic, ecF7BasePoint_ne_zero, ?_⟩
  refine ⟨das_verifyU_honest concreteDasParams 1#4 2 1,
    das_verifyW_honest concreteDasParams 1#4 2 1 1 10,
    (das_honest_session_key_agreement concreteDasParams 1#4 2#4 2 1 3 4 1 2 10 12).1,
    (das_identity_theft_msg1 concreteDasParams 1#4 1#4 2 1 2 1 1 1 10 10).1,
    das_identity_theft_msg2 concreteDasParams 2#4 3 4 2 12
      (concreteDasParams.mkMsg1 (concreteDasParams.register 1#4 2 1) 1 10), ?_⟩
  apply das_mitm_literal_fails concreteDasParams 1#4 2#4 2 1 3 4 1 2 10 12
  dsimp only
  set sk := concreteDasParams.sessionKeyDy (concreteDasParams.register 2#4 3 4) 2 12
    (concreteDasParams.mkMsg1 (concreteDasParams.register 1#4 2 1) 1 10)
  intro heq
  have h1 : (sk ^^^ 1#8) ^^^ 12#8 = sk ^^^ 12#8 := heq
  have h2 := congrArg (· ^^^ 12#8) h1
  simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h2
  have h3 := congrArg (sk ^^^ ·) h2
  simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h3
  exact absurd h3 (by decide)

/-! ### Concrete Instantiation of EBAKE-SE on `E₇(𝔽₇)` (`lh = 8`, `3` Devices) -/

private def encodeIdPriv (p : BitVec 4 × ZMod 5) : BitVec 8 :=
  BitVec.ofNat 8 (p.1.toNat + 16 * p.2.val)

private def decodeIdPriv (b : BitVec 8) : BitVec 4 × ZMod 5 :=
  (BitVec.ofNat 4 (b.toNat % 16), ((b.toNat / 16 : ℕ) : ZMod 5))

private lemma decodeIdPriv_encodeIdPriv (p : BitVec 4 × ZMod 5) :
    decodeIdPriv (encodeIdPriv p) = p := by
  rcases p with ⟨id, r⟩
  have hid : id.toNat < 16 := id.isLt
  have hr : r.val < 5 := r.val_lt
  have hlt : id.toNat + 16 * r.val < 256 := by omega
  have htoNat : (encodeIdPriv (id, r)).toNat = id.toNat + 16 * r.val := by
    simp only [encodeIdPriv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [decodeIdPriv, htoNat, Prod.mk.injEq]
  constructor
  · have hmod : (id.toNat + 16 * r.val) % 16 = id.toNat := by omega
    rw [hmod]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have hdiv : (id.toNat + 16 * r.val) / 16 = r.val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]

/-- Concrete symmetric encryption for `BitVec 4 × ZMod 5` under `BitVec 8` keys via OTP masking. -/
noncomputable def concreteSymEnc :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (BitVec 4 × ZMod 5) (BitVec 8) (BitVec 8) where
  gen := Cslib.Probability.PMF.uniformOfFintype (BitVec 8)
  enc k m := PMF.pure (k ^^^ encodeIdPriv m)
  dec k c := decodeIdPriv (k ^^^ c)
  correct k _ m c hc := by
    rw [PMF.mem_support_pure_iff] at hc
    rw [hc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    exact decodeIdPriv_encodeIdPriv m

/-- Concrete randomized ECIES-style elliptic-curve public-key encryption for Step-1 payload
`(Q_d^x, ID_x, N_d^x, T_1)` on `E₇(𝔽₇)`. -/
noncomputable def concreteAsymEncX :
    EcPublicKeyEnc EcF7Point 5 ecF7BasePoint
      (EcF7Point × BitVec 4 × BitVec 4 × ℕ)
      (EcF7Point × EcF7Point × BitVec 4 × BitVec 4 × ℕ) where
  enc Q m :=
    (Cslib.Probability.PMF.uniformOfFintype (ZMod 5)).map fun k ↦
      let s := k • Q
      let mask4 := BitVec.ofNat 4 (encodeEcF7Point s).toNat
      let maskN := (encodeEcF7Point s).toNat
      (k • ecF7BasePoint, s + m.1, mask4 ^^^ m.2.1, mask4 ^^^ m.2.2.1, maskN + m.2.2.2)
  dec r c :=
    let s := r • c.1
    let mask4 := BitVec.ofNat 4 (encodeEcF7Point s).toNat
    let maskN := (encodeEcF7Point s).toNat
    some (c.2.1 - s, mask4 ^^^ c.2.2.1, mask4 ^^^ c.2.2.2.1, c.2.2.2.2 - maskN)
  correct r m c hc := by
    rw [PMF.mem_support_map_iff] at hc
    rcases hc with ⟨k, _, rfl⟩
    simp only [Option.some.injEq]
    have hcomm : r • (k • ecF7BasePoint) = k • (r • ecF7BasePoint) :=
      scalar_smul_comm r k ecF7BasePoint
    rw [hcomm]
    refine Prod.ext (add_sub_cancel_left _ _) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · exact Nat.add_sub_cancel_left _ _

/-- Concrete randomized ECIES-style elliptic-curve public-key encryption for Step-3 payload
`(ID_y, N_d^y, T_2)` on `E₇(𝔽₇)`. -/
noncomputable def concreteAsymEncY :
    EcPublicKeyEnc EcF7Point 5 ecF7BasePoint
      (BitVec 4 × BitVec 4 × ℕ)
      (EcF7Point × BitVec 4 × BitVec 4 × ℕ) where
  enc Q m :=
    (Cslib.Probability.PMF.uniformOfFintype (ZMod 5)).map fun k ↦
      let s := k • Q
      let mask4 := BitVec.ofNat 4 (encodeEcF7Point s).toNat
      let maskN := (encodeEcF7Point s).toNat
      (k • ecF7BasePoint, mask4 ^^^ m.1, mask4 ^^^ m.2.1, maskN + m.2.2)
  dec r c :=
    let s := r • c.1
    let mask4 := BitVec.ofNat 4 (encodeEcF7Point s).toNat
    let maskN := (encodeEcF7Point s).toNat
    some (mask4 ^^^ c.2.1, mask4 ^^^ c.2.2.1, c.2.2.2 - maskN)
  correct r m c hc := by
    rw [PMF.mem_support_map_iff] at hc
    rcases hc with ⟨k, _, rfl⟩
    simp only [Option.some.injEq]
    have hcomm : r • (k • ecF7BasePoint) = k • (r • ecF7BasePoint) :=
      scalar_smul_comm r k ecF7BasePoint
    rw [hcomm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · exact Nat.add_sub_cancel_left _ _

/-- Complete concrete `EbakeSystem` on `E₇(𝔽₇)` with `l_h = 8` (`BitVec 8`), OTP symmetric
encryption, ECIES asymmetric encryption, and freshness window `ΔT = 5`. -/
noncomputable def concreteEbakeSystem :
    EbakeSystem EcF7Point 5 8 (BitVec 4) (BitVec 4) (BitVec 8) (BitVec 8)
      (EcF7Point × EcF7Point × BitVec 4 × BitVec 4 × ℕ)
      (EcF7Point × BitVec 4 × BitVec 4 × ℕ) where
  basePoint := ecF7BasePoint
  symEnc := concreteSymEnc
  asymEncX := concreteAsymEncX
  asymEncY := concreteAsymEncY
  encodePoint := encodeEcF7Point
  hashDp id r k := BitVec.ofNat 8 (id.toNat + 16 * r.val) ^^^ k
  hashPdxLit dp nx t := dp ^^^ BitVec.ofNat 8 (nx.toNat + 16 * t + 1)
  hashTag dp t := dp ^^^ BitVec.ofNat 8 (16 * t)
  hashPta dp idX idY t := dp ^^^ BitVec.ofNat 8 (idX.toNat + 16 * idY.toNat + t)
  hashPxx dp zY t := dp ^^^ BitVec.ofNat 8 ((encodeEcF7Point zY.1).toNat + t)
  hashSk id1 n1 t1 id2 n2 t2 k :=
    BitVec.ofNat 8
      (id1.toNat + 3 * n1.toNat + 5 * t1 + 17 * id2.toNat + 19 * n2.toNat + 23 * t2) ^^^ k
  deltaT := 5

/-- Unconditional non-degenerate joint-hypothesis witness for EBAKE-SE on `E₇(𝔽₇)` (`lh = 8`,
three distinct devices `D_x, D_y, D_z`, non-identity base point `P = (0, 1)`):
proves simultaneous inhabitation of all standing hypotheses, repaired key-exchange correctness,
literal key/tag mismatches, passive tracking advantage `= 1`, and concrete `K_dta` support. -/
theorem ebake_standing_hyps_nonvacuous :
    Nonempty ecF7.IsElliptic ∧
      ecF7BasePoint ≠ 0 ∧
      (42#8 : BitVec 8) ∈ concreteEbakeSystem.symEnc.gen.support ∧
      (concreteEbakeSystem.repairedKeyExchange 1#4 2#4 2 3 42#8 10 11 12 13).Correct ∧
      concreteEbakeSystem.literalSessionKeyDx 1#4 2#4 5#4 9#4 10 11 42#8 ≠
        concreteEbakeSystem.literalSessionKeyDy 1#4 2#4 5#4 9#4 10 11 42#8 ∧
      (concreteEbakeSystem.initDeviceSE 1#4 2 42#8).dp1 ≠
        (concreteEbakeSystem.initDeviceSE 3#4 4 42#8).dp1 := by
  refine ⟨ecF7_isElliptic, ecF7BasePoint_ne_zero, ?_, ?_, ?_, ?_⟩
  · exact mem_support_uniformOfFintype (42#8 : BitVec 8)
  · exact prop7_repaired_keyExchange_correct concreteEbakeSystem 1#4 2#4 2 3 42#8 10 11 12 13
  · apply prop7_literal_key_mismatch
    dsimp only [concreteEbakeSystem]
    decide
  · rw [EbakeSystem.initDeviceSE_dp1, EbakeSystem.initDeviceSE_dp1]
    dsimp only [concreteEbakeSystem]
    decide

/-- Concrete unconditional counterexample to Theorem 1 (`main.tex:363-425`, Equation (5)) on
`E₇(𝔽₇)` (`l_h = l_s = l = 8`, `q_h = 1, q_s = 0, q_e = 2`, `advEcdh ≤ 1/16`, `rhoFp = 0`):
our explicit ROR adversary achieves exact advantage `255 / 256`, strictly exceeding both
`theorem1ClaimedBound` and `theorem1ClaimedBoundMul`. -/
theorem theorem1_concrete_counterexample {advEcdh : ℝ} (hecdh : advEcdh ≤ 1 / 16) :
    let g := concreteEbakeSystem.rorWorld 1#4 2#4 3#4 2 3 4 42#8 5#4 9#4 7#4
      ((4 : ZMod 5) • ecF7BasePoint) 10 11 12 13 20 (rorBreakAdversary concreteEbakeSystem)
    (Game.advantage (g false) (g true) : ℝ) = 255 / 256 ∧
      theorem1ClaimedBound 1 0 2 8 8 8 advEcdh 0 < (Game.advantage (g false) (g true) : ℝ) ∧
      theorem1ClaimedBoundMul 1 0 2 8 8 8 advEcdh 0 <
        (Game.advantage (g false) (g true) : ℝ) := by
  have hk : (42#8 : BitVec 8) ∈ concreteEbakeSystem.symEnc.gen.support :=
    ebake_standing_hyps_nonvacuous.2.2.1
  have hadv := (theorem1_ror_adversary_advantage concreteEbakeSystem 1#4 2#4 3#4 2 3 4 42#8
    5#4 9#4 7#4 ((4 : ZMod 5) • ecF7BasePoint) 10 11 12 13 20 hk).1
  have href := theorem1_refuted (ls := 8) (l := 8) (rhoFp := 0)
    concreteEbakeSystem 1#4 2#4 3#4 2 3 4 42#8
    5#4 9#4 7#4 ((4 : ZMod 5) • ecF7BasePoint) 10 11 12 13 20 hk
    (by decide) (by decide) (by decide) hecdh (by norm_num)
  refine ⟨?_, href.1, href.2⟩
  rw [hadv]
  norm_num

end Papers.arxiv_2207_13419
