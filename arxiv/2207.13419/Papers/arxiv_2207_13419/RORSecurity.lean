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

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Probability.IID
public import Papers.arxiv_2207_13419.Defs
public import Papers.arxiv_2207_13419.InformalSecurity
import Mathlib.Data.FinEnum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal ROR Security Analysis (`arXiv:2207.13419`, Section 7, Theorem 1)

This module formalizes and audits Section 7 (`main.tex:329-425`) of `arXiv:2207.13419` on
canonical `Cslib` and `CslibFrontier` carriers:

- **ROR Game and Advantage Equations (3)–(4) (`main.tex:332-360`)**: Real-or-Random challenge games
  built on `Cslib.Crypto.Game` and `Cslib.Crypto.Game.HiddenBit`, proving the exact link
  `Adv = 2 * Pr[u' = u] - 1`.
- **Case-2 Refutation of Theorem 1 (`main.tex:363-425`)**: An explicit ROR adversary
  (`rorBreakAdversary`) making `q_s = 0` Send queries, `q_h = 1` Hash query, `q_e = 2` Execute
  queries, and one Corrupt query on an uninvolved third device `D_z` (leaving the tested session
  `(D_x, D_y)` completely fresh and uncorrupted) achieves exact advantage `1 - 1 / 2 ^ l_h`
  (`theorem1_ror_adversary_advantage`), strictly violating Theorem 1's bound (`theorem1_refuted`).
  A companion theorem (`theorem1_refuted_gm3_profile`) shows the same exact advantage
  `1 - 1 / 2^l_h` under Game `Gm_3`'s `q_e = 1, q_h = 1, q_s = 0` query profile
  (`main.tex:406-409`).
- **Algebraic Refutation and Sound Repair of the 4-Game Hopping Argument (`main.tex:373-425`)**:
  Concrete counterexamples disproving both the literal derivation
  (`game_hopping_literal_step_false`) and the missing factor of `2`
  (`game_hopping_abs_missing_factor_two`), paired with the sound game-hopping inequality on
  `Cslib.Crypto.Game` (`game_hopping_repaired_bound`).
- **Sound Supporting Bounds**: The birthday collision upper bound `q^2 / 2^(l+1)` for Game `Gm_2`
  (`birthday_collision_upper_bound`) and a positive passive ROM session-key secrecy bound when
  `K_dta` is uncorrupted (`passive_rom_session_key_bound`, delegating to
  `Cslib.Crypto.KeyDerivation.roAdvantage_le_mul_guessAdvantage`).
-/

public section

namespace Papers.arxiv_2207_13419

open Cslib.Crypto

/-! ### ROR Security Model and Theorem 1 Claimed Bound (`main.tex:332-372`) -/

/-- The adversary view provided by the ROR challenger in our fresh-session attack:
the corrupted third device `D_z`'s SE (`Corrupt(D_z)`), the target session transcript `trXY`
(`Execute(D_x, TA, D_y)`), an auxiliary Step-1 message from `D_y` (`Execute(D_y, TA, ·)`), and
the Test-query challenge key `kChallenge : BitVec lh` (either real `SK_xy` or uniform random). -/
@[ext] structure RorAttackView (q lh : ℕ) (Id SymKey SymCt AsymCtX AsymCtY : Type) where
  /-- Corrupted credentials of an uninvolved third device `D_z`. -/
  corruptedSE : DeviceSE q lh Id SymKey
  /-- Transcript of the fresh target session between `D_x` and `D_y`. -/
  targetTranscript : EbakeTranscript lh SymCt AsymCtX AsymCtY
  /-- Step-1 message from an auxiliary session initiated by `D_y`. -/
  auxStep1Y : Step1Msg lh SymCt AsymCtX
  /-- Challenge key returned by the `Test` query (`u = 1` real, `u = 0` uniform random). -/
  challengeKey : BitVec lh

/-- ROR world parameterized by the hidden bit `u : Bool` (`u = true` returns the real session key
`out.aliceKey`; `u = false` returns an independent uniform random key in `BitVec lh`), matching
`main.tex:347-360`. -/
noncomputable def EbakeSystem.rorWorld {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (adv : RorAttackView q lh Id SymKey SymCt AsymCtX AsymCtY → Bool) (u : Bool) : Game :=
  let seZ := sys.initDeviceSE idZ privZ kDta
  (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).bind fun out ↦
    (sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother).bind fun m1Y ↦
      if u then
        PMF.pure (adv ⟨seZ, out.transcript, m1Y, out.aliceKey⟩)
      else
        (Cslib.Probability.PMF.uniformOfFintype (BitVec lh)).map fun kRand ↦
          adv ⟨seZ, out.transcript, m1Y, kRand⟩

/-- Hidden-bit ROR guessing game: samples uniform `u : Bool`, executes `rorWorld ... u`, and
outputs `true` iff the adversary's guess `u'` equals `u` (`main.tex:347-360`). -/
noncomputable def EbakeSystem.rorBitGuessingGame {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (adv : RorAttackView q lh Id SymKey SymCt AsymCtX AsymCtY → Bool) : Game :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun u ↦
    (sys.rorWorld idX idY idZ privX privY privZ kDta nx ny nYother pubOther
      t1 t2 t3 t4 tYother adv u).map (· == u)

/-- Exact connection between `Cslib.Crypto.Game.advantage` and the ROR bit-guessing advantage
(Equations (3)–(4), `main.tex:354, 359`), delegating directly to
`Cslib.Crypto.Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq`. -/
theorem rorAdvantage_eq_two_mul_guessingAdvantage (g : Bool → Game) :
    Game.advantage (g false) (g true) =
      2 * Game.guessingAdvantage
        ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun u ↦ (g u).map (· == u)) :=
  Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq g

/-- When `Pr[u' = u] ≥ 1/2`, the ROR advantage equals `2 * Pr[u' = u] - 1` (Equations (3)–(4),
`main.tex:354, 359`). -/
theorem rorAdvantage_eq_two_mul_succ_sub_one (g : Bool → Game)
    (hge : (1 / 2 : ℝ) ≤
      (Game.succProbability
        ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun u ↦ (g u).map (· == u)) : ℝ)) :
    (Game.advantage (g false) (g true) : ℝ) =
      2 * (Game.succProbability
        ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun u ↦ (g u).map (· == u)) : ℝ) -
        1 := by
  rw [rorAdvantage_eq_two_mul_guessingAdvantage, NNReal.coe_mul, NNReal.coe_ofNat,
    Game.coe_guessingAdvantage, abs_of_nonneg (sub_nonneg.mpr hge)]
  ring

/-- Literal claimed upper bound of Theorem 1 (`main.tex:368`, Equation (5)):
`q_h^2 / 2^(l_h + 1) + (q_s + q_e)^2 / 2^(l_s + 1) + (4*q_e + 2*q_s) * Adv_ECDH +
  max(q_s, max(1/2^l, ρ_fp))`. -/
noncomputable def theorem1ClaimedBound (qh qs qe lh ls l : ℕ) (advEcdh rhoFp : ℝ) : ℝ :=
  (qh : ℝ) ^ 2 / (2 : ℝ) ^ (lh + 1) +
    ((qs + qe : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (ls + 1) +
    (4 * (qe : ℝ) + 2 * (qs : ℝ)) * advEcdh +
    max (qs : ℝ) (max (1 / (2 : ℝ) ^ l) rhoFp)

/-- Multiplicative reading of the final term of Equation (5) (`main.tex:368`):
`q_s * max(1/2^l, ρ_fp)` instead of `max(q_s, max(1/2^l, ρ_fp))`. -/
noncomputable def theorem1ClaimedBoundMul (qh qs qe lh ls l : ℕ) (advEcdh rhoFp : ℝ) : ℝ :=
  (qh : ℝ) ^ 2 / (2 : ℝ) ^ (lh + 1) +
    ((qs + qe : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (ls + 1) +
    (4 * (qe : ℝ) + 2 * (qs : ℝ)) * advEcdh +
    (qs : ℝ) * max (1 / (2 : ℝ) ^ l) rhoFp

/-! ### Explicit ROR Adversary and Case-2 Refutation of Theorem 1 (`main.tex:363-425`) -/

/-- Explicit ROR adversary breaking EBAKE-SE using `q_h = 1` Hash query, `q_s = 0` Send queries,
`q_e = 2` Execute queries, and one `Corrupt` query on an uninvolved third device `D_z`: recovers
`SK_xy` via `recoverSessionKeyFromKdta` and outputs `true` iff it matches `challengeKey`. -/
def rorBreakAdversary {G : Type} [AddCommGroup G] {q lh : ℕ} [Module (ZMod q) G]
    {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (v : RorAttackView q lh Id SymKey SymCt AsymCtX AsymCtY) : Bool :=
  decide (recoverSessionKeyFromKdta sys v.corruptedSE.sharedKey v.targetTranscript v.auxStep1Y =
    some v.challengeKey)

private lemma card_bitVec_eq (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  have h : Fintype.card (BitVec n) = FinEnum.card (BitVec n) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (@FinEnum.equiv (BitVec n) _)
  rw [h, FinEnum.card_bitVec]

private lemma uniformBitVec_eq_prob (lh : ℕ) (target : BitVec lh) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitVec lh)).map
      (fun k ↦ decide (some target = some k))) true = ((2 ^ lh : ℕ) : ENNReal)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single target]
  · simp [Cslib.Probability.PMF.uniformOfFintype_apply, card_bitVec_eq]
  · intro k hk
    have hne : some target ≠ some k := fun h ↦ hk (Option.some.inj h).symm
    simp [hne]

private lemma pmf_bind_const_of_support {α β : Type*} (p : PMF α) (f : α → PMF β) (q : PMF β)
    (hconst : ∀ a ∈ p.support, f a = q) : p.bind f = q := by
  ext b
  rw [PMF.bind_apply]
  have htsum : (∑' a, p a * f a b) = ∑' a, p a * q b := by
    refine tsum_congr fun a ↦ ?_
    by_cases ha : a ∈ p.support
    · rw [hconst a ha]
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  rw [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Exact real-world (`u = true`) behavior of `rorBreakAdversary`: outputs `true` with
probability `1`. -/
theorem rorBreakAdversary_real_eq_pure_true {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support) :
    sys.rorWorld idX idY idZ privX privY privZ kDta nx ny nYother pubOther t1 t2 t3 t4 tYother
      (rorBreakAdversary sys) true = PMF.pure true := by
  dsimp only [EbakeSystem.rorWorld]
  refine pmf_bind_const_of_support _ _ (PMF.pure true) fun out hout ↦ ?_
  refine pmf_bind_const_of_support _ _ (PMF.pure true) fun m1Y hm1Y ↦ ?_
  have hrec := (recoverSessionKeyFromKdta_eq_some sys idX idY privX privY kDta nx ny nYother
    pubOther t1 t2 t3 t4 tYother hk hout hm1Y).1
  have hkey : (sys.initDeviceSE idZ privZ kDta).sharedKey = kDta :=
    EbakeSystem.initDeviceSE_sharedKey sys idZ privZ kDta
  simp only [↓reduceIte, rorBreakAdversary, hkey, hrec, decide_true]

/-- Exact ideal-world (`u = false`) probability that `rorBreakAdversary` outputs `true`:
equals `1 / 2 ^ lh`. -/
theorem rorBreakAdversary_ideal_succProbability {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support) :
    (Game.succProbability
      (sys.rorWorld idX idY idZ privX privY privZ kDta nx ny nYother pubOther t1 t2 t3 t4 tYother
        (rorBreakAdversary sys) false) : ℝ) = ((2 : ℝ) ^ lh)⁻¹ := by
  have hpmf :
      (sys.rorWorld idX idY idZ privX privY privZ kDta nx ny nYother pubOther t1 t2 t3 t4 tYother
        (rorBreakAdversary sys) false) true = ((2 ^ lh : ℕ) : ENNReal)⁻¹ := by
    dsimp only [EbakeSystem.rorWorld]
    rw [PMF.bind_apply]
    have houter :
        (∑' out, (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4) out *
          ((sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother).bind fun m1Y ↦
            if false = true then
              PMF.pure (rorBreakAdversary sys
                ⟨sys.initDeviceSE idZ privZ kDta, out.transcript, m1Y, out.aliceKey⟩)
            else
              (Cslib.Probability.PMF.uniformOfFintype (BitVec lh)).map fun kRand ↦
                rorBreakAdversary sys
                  ⟨sys.initDeviceSE idZ privZ kDta, out.transcript, m1Y, kRand⟩) true) =
        ∑' out, (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4) out *
          ((2 ^ lh : ℕ) : ENNReal)⁻¹ := by
      refine tsum_congr fun out ↦ ?_
      by_cases hout :
          out ∈ (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support
      · congr 1
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [PMF.bind_apply]
        have hinner :
            (∑' m1Y,
              (sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother) m1Y *
                ((Cslib.Probability.PMF.uniformOfFintype (BitVec lh)).map fun kRand ↦
                  rorBreakAdversary sys
                    ⟨sys.initDeviceSE idZ privZ kDta, out.transcript, m1Y, kRand⟩) true) =
            ∑' m1Y,
              (sys.genStep1 (sys.initDeviceSE idY privY kDta) pubOther nYother tYother) m1Y *
                ((2 ^ lh : ℕ) : ENNReal)⁻¹ := by
          refine tsum_congr fun m1Y ↦ ?_
          by_cases hm1Y :
              m1Y ∈ (sys.genStep1 (sys.initDeviceSE idY privY kDta)
                pubOther nYother tYother).support
          · congr 1
            have hrec := (recoverSessionKeyFromKdta_eq_some sys idX idY privX privY kDta
              nx ny nYother pubOther t1 t2 t3 t4 tYother hk hout hm1Y).1
            have hkey : (sys.initDeviceSE idZ privZ kDta).sharedKey = kDta :=
              EbakeSystem.initDeviceSE_sharedKey sys idZ privZ kDta
            have hfun :
                (fun kRand ↦ rorBreakAdversary sys
                  ⟨sys.initDeviceSE idZ privZ kDta, out.transcript, m1Y, kRand⟩) =
                (fun kRand ↦ decide (some out.aliceKey = some kRand)) := by
              funext kRand
              simp only [rorBreakAdversary, hkey, hrec]
            rw [hfun]
            exact uniformBitVec_eq_prob lh out.aliceKey
          · rw [PMF.mem_support_iff, not_not] at hm1Y
            simp [hm1Y]
        rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · rw [PMF.mem_support_iff, not_not] at hout
        simp [hout]
    rw [houter, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  change ((sys.rorWorld idX idY idZ privX privY privZ kDta nx ny nYother pubOther
    t1 t2 t3 t4 tYother (rorBreakAdversary sys) false) true).toReal = ((2 : ℝ) ^ lh)⁻¹
  rw [hpmf, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- Exact ROR advantage and bit-guessing probability of `rorBreakAdversary`:
`Adv_P(C) = 2 * Pr[u' = u] - 1 = 1 - 1 / 2 ^ l_h` for every valid EBAKE-SE instantiation. -/
theorem theorem1_ror_adversary_advantage {G : Type} [AddCommGroup G] {q lh : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support) :
    let g := sys.rorWorld idX idY idZ privX privY privZ kDta nx ny nYother pubOther
      t1 t2 t3 t4 tYother (rorBreakAdversary sys)
    let bitGame := sys.rorBitGuessingGame idX idY idZ privX privY privZ kDta nx ny nYother
      pubOther t1 t2 t3 t4 tYother (rorBreakAdversary sys)
    (Game.advantage (g false) (g true) : ℝ) = 1 - ((2 : ℝ) ^ lh)⁻¹ ∧
      (Game.succProbability bitGame : ℝ) = 1 - ((2 : ℝ) ^ (lh + 1))⁻¹ ∧
      2 * (Game.succProbability bitGame : ℝ) - 1 = 1 - ((2 : ℝ) ^ lh)⁻¹ := by
  intro g bitGame
  have hreal : (Game.succProbability (g true) : ℝ) = 1 := by
    have hr := rorBreakAdversary_real_eq_pure_true sys idX idY idZ privX privY privZ kDta
      nx ny nYother pubOther t1 t2 t3 t4 tYother hk
    change (Game.succProbability (g true) : ℝ) = 1
    rw [show g true = PMF.pure true from hr]
    simp [Game.succProbability]
  have hideal : (Game.succProbability (g false) : ℝ) = ((2 : ℝ) ^ lh)⁻¹ :=
    rorBreakAdversary_ideal_succProbability sys idX idY idZ privX privY privZ kDta
      nx ny nYother pubOther t1 t2 t3 t4 tYother hk
  have hle1 : ((2 : ℝ) ^ lh)⁻¹ ≤ 1 := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ lh := one_le_pow₀ (by norm_num)
    exact inv_le_one_of_one_le₀ hpow
  have hadv : (Game.advantage (g false) (g true) : ℝ) = 1 - ((2 : ℝ) ^ lh)⁻¹ := by
    rw [Game.coe_advantage, hideal, hreal]
    have hneg : ((2 : ℝ) ^ lh)⁻¹ - 1 ≤ 0 := sub_nonpos.mpr hle1
    rw [abs_of_nonpos hneg]
    ring
  have hbit : (Game.succProbability bitGame : ℝ) = 1 - ((2 : ℝ) ^ (lh + 1))⁻¹ := by
    change (Game.succProbability
      ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun u ↦ (g u).map (· == u)) : ℝ) = _
    rw [Game.succProbability_uniform_bool_beq, hideal, hreal]
    rw [pow_succ, mul_inv]
    ring
  refine ⟨hadv, hbit, ?_⟩
  rw [hbit, pow_succ, mul_inv]
  ring

/-- Case-2 refutation of Theorem 1 (`main.tex:363-425`, Equation (5)): for any valid EBAKE-SE
instantiation with digest/nonce/parameter lengths `lh, ls, l ≥ 4`, ECDH advantage `advEcdh ≤ 1/16`,
and `rhoFp ≤ 1/16`, the explicit ROR adversary `rorBreakAdversary` (`q_h = 1`, `q_s = 0`, `q_e = 2`,
testing an uncorrupted fresh session `(D_x, D_y)`) achieves ROR advantage strictly exceeding BOTH
the literal Equation (5) bound (`theorem1ClaimedBound`) and its multiplicative reading
(`theorem1ClaimedBoundMul`). -/
theorem theorem1_refuted {G : Type} [AddCommGroup G] {q lh ls l : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    (hlh : 4 ≤ lh) (hls : 4 ≤ ls) (hl : 4 ≤ l)
    {advEcdh rhoFp : ℝ} (hecdh : advEcdh ≤ 1 / 16) (hrho : rhoFp ≤ 1 / 16) :
    let g := sys.rorWorld idX idY idZ privX privY privZ kDta nx ny nYother pubOther
      t1 t2 t3 t4 tYother (rorBreakAdversary sys)
    theorem1ClaimedBound 1 0 2 lh ls l advEcdh rhoFp < (Game.advantage (g false) (g true) : ℝ) ∧
      theorem1ClaimedBoundMul 1 0 2 lh ls l advEcdh rhoFp <
        (Game.advantage (g false) (g true) : ℝ) := by
  intro g
  have hadv := (theorem1_ror_adversary_advantage sys idX idY idZ privX privY privZ kDta
    nx ny nYother pubOther t1 t2 t3 t4 tYother hk).1
  rw [hadv]
  have h2lh : (16 : ℝ) ≤ (2 : ℝ) ^ lh := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ lh := pow_le_pow_right₀ (by norm_num) hlh
  have h2ls : (16 : ℝ) ≤ (2 : ℝ) ^ ls := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ ls := pow_le_pow_right₀ (by norm_num) hls
  have h2l : (16 : ℝ) ≤ (2 : ℝ) ^ l := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hl
  have hinv_lh : ((2 : ℝ) ^ lh)⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2lh
  have hterm1 : (1 : ℝ) ^ 2 / (2 : ℝ) ^ (lh + 1) ≤ 1 / 32 := by
    rw [one_pow, pow_succ]
    have hden : (32 : ℝ) ≤ (2 : ℝ) ^ lh * 2 := by linarith
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hterm2 : ((0 + 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (ls + 1) ≤ 4 / 32 := by
    have hnum : ((0 + 2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
    rw [hnum, pow_succ]
    have hden : (32 : ℝ) ≤ (2 : ℝ) ^ ls * 2 := by linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  have hterm4_lit : max (0 : ℝ) (max (1 / (2 : ℝ) ^ l) rhoFp) ≤ 1 / 16 := by
    refine max_le (by norm_num) (max_le ?_ hrho)
    exact one_div_le_one_div_of_le (by norm_num) h2l
  constructor
  · dsimp only [theorem1ClaimedBound]
    simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    linarith
  · dsimp only [theorem1ClaimedBoundMul]
    simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero]
    linarith

/-- Literal negated disproof of Theorem 1 (`main.tex:363-425`, Equation (5)): the claimed ROR
security inequality `Adv_P(C) ≤ theorem1ClaimedBound ...` fails for `rorBreakAdversary`. -/
theorem theorem1_not_satisfied {G : Type} [AddCommGroup G] {q lh ls l : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY idZ : Id) (privX privY privZ : ZMod q) (kDta : SymKey)
    (nx ny nYother : Nonce) (pubOther : G) (t1 t2 t3 t4 tYother : ℕ)
    (hk : kDta ∈ sys.symEnc.gen.support)
    (hlh : 4 ≤ lh) (hls : 4 ≤ ls) (hl : 4 ≤ l)
    {advEcdh rhoFp : ℝ} (hecdh : advEcdh ≤ 1 / 16) (hrho : rhoFp ≤ 1 / 16) :
    let g := sys.rorWorld idX idY idZ privX privY privZ kDta nx ny nYother pubOther
      t1 t2 t3 t4 tYother (rorBreakAdversary sys)
    ¬ ((Game.advantage (g false) (g true) : ℝ) ≤
        theorem1ClaimedBound 1 0 2 lh ls l advEcdh rhoFp) :=
  not_le.mpr (theorem1_refuted sys idX idY idZ privX privY privZ kDta nx ny nYother pubOther
    t1 t2 t3 t4 tYother hk hlh hls hl hecdh hrho).1

/-- Companion Game-`Gm_3`-profile refutation of Theorem 1 (`main.tex:404-417`): under Game `Gm_3`'s
exact query profile (`q_h = 1`, `q_s = 0`, `q_e = 1`, corrupting `D_x` and `D_y` to recover
`(r_d^x, r_d^y, K_dta)` as written in `main.tex:406-409`), `pfsRecoverFromLongTermKeys` achieves
ROR advantage `1 - 1 / 2 ^ lh`, strictly violating Theorem 1 even for `advEcdh ≤ 1 / 8`. -/
theorem theorem1_refuted_gm3_profile {G : Type} [AddCommGroup G] {q lh ls l : ℕ}
    [Module (ZMod q) G] {Id Nonce SymKey SymCt AsymCtX AsymCtY : Type}
    (sys : EbakeSystem G q lh Id Nonce SymKey SymCt AsymCtX AsymCtY)
    (idX idY : Id) (privX privY : ZMod q) (kDta : SymKey)
    (nx ny : Nonce) (t1 t2 t3 t4 : ℕ)
    (hlh : 4 ≤ lh) (hls : 4 ≤ ls) (hl : 4 ≤ l)
    {advEcdh rhoFp : ℝ} (hecdh : advEcdh ≤ 1 / 8) (hrho : rhoFp ≤ 1 / 16) :
    let gReal : Game :=
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).map fun out ↦
        decide (pfsRecoverFromLongTermKeys sys kDta privX privY out.transcript = some out.aliceKey)
    let gIdeal : Game :=
      (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).bind fun out ↦
        (Cslib.Probability.PMF.uniformOfFintype (BitVec lh)).map fun kRand ↦
          decide (pfsRecoverFromLongTermKeys sys kDta privX privY out.transcript = some kRand)
    (Game.advantage gIdeal gReal : ℝ) = 1 - ((2 : ℝ) ^ lh)⁻¹ ∧
      theorem1ClaimedBound 1 0 1 lh ls l advEcdh rhoFp < (Game.advantage gIdeal gReal : ℝ) := by
  intro gReal gIdeal
  have hreal_pure : gReal = PMF.pure true := by
    classical
    ext b
    rw [PMF.map_apply, PMF.pure_apply]
    have hconst : ∀ out ∈
        (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support,
        decide (pfsRecoverFromLongTermKeys sys kDta privX privY out.transcript =
          some out.aliceKey) = true := by
      intro out hout
      rw [prop8_refuted_pfs_long_term_keys sys idX idY privX privY kDta nx ny t1 t2 t3 t4 hout]
      simp only [decide_true]
    by_cases hb : b = true
    · subst hb
      simp only [↓reduceIte]
      calc _ = ∑' out,
            (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4) out := by
            refine tsum_congr fun out ↦ ?_
            by_cases hout :
                out ∈ (sys.honestSessionWithNonces idX idY privX privY kDta
                  nx ny t1 t2 t3 t4).support
            · simp [hconst out hout]
            · rw [PMF.mem_support_iff, not_not] at hout
              simp [hout]
        _ = 1 := PMF.tsum_coe _
    · have hbf : b = false := by cases b <;> simp_all
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [tsum_eq_zero_iff]
      intro out
      by_cases hout :
          out ∈ (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support
      · simp [hconst out hout]
      · rw [PMF.mem_support_iff, not_not] at hout
        simp [hout]
  have hideal_prob : gIdeal true = ((2 ^ lh : ℕ) : ENNReal)⁻¹ := by
    dsimp only [gIdeal]
    rw [PMF.bind_apply]
    have htsum :
        (∑' out, (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4) out *
          ((Cslib.Probability.PMF.uniformOfFintype (BitVec lh)).map fun kRand ↦
            decide (pfsRecoverFromLongTermKeys sys kDta privX privY out.transcript =
              some kRand)) true) =
        ∑' out, (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4) out *
          ((2 ^ lh : ℕ) : ENNReal)⁻¹ := by
      refine tsum_congr fun out ↦ ?_
      by_cases hout :
          out ∈ (sys.honestSessionWithNonces idX idY privX privY kDta nx ny t1 t2 t3 t4).support
      · congr 1
        have hrec := prop8_refuted_pfs_long_term_keys sys idX idY privX privY kDta
          nx ny t1 t2 t3 t4 hout
        have hfun :
            (fun kRand ↦ decide (pfsRecoverFromLongTermKeys sys kDta privX privY out.transcript =
              some kRand)) =
            (fun kRand ↦ decide (some out.aliceKey = some kRand)) := by
          funext kRand
          rw [hrec]
        rw [hfun]
        exact uniformBitVec_eq_prob lh out.aliceKey
      · rw [PMF.mem_support_iff, not_not] at hout
        simp [hout]
    rw [htsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hadv : (Game.advantage gIdeal gReal : ℝ) = 1 - ((2 : ℝ) ^ lh)⁻¹ := by
    rw [Game.coe_advantage, hreal_pure]
    have hr : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by simp [Game.succProbability]
    have hi : (Game.succProbability gIdeal : ℝ) = ((2 : ℝ) ^ lh)⁻¹ := by
      change (gIdeal true).toReal = ((2 : ℝ) ^ lh)⁻¹
      rw [hideal_prob, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [hr, hi]
    have hle1 : ((2 : ℝ) ^ lh)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    ring
  refine ⟨hadv, ?_⟩
  rw [hadv]
  have h2lh : (16 : ℝ) ≤ (2 : ℝ) ^ lh :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hlh)
  have h2ls : (16 : ℝ) ≤ (2 : ℝ) ^ ls :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hls)
  have h2l : (16 : ℝ) ≤ (2 : ℝ) ^ l :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hl)
  have hinv_lh : ((2 : ℝ) ^ lh)⁻¹ ≤ 1 / 16 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h2lh
  have hterm1 : (1 : ℝ) ^ 2 / (2 : ℝ) ^ (lh + 1) ≤ 1 / 32 := by
    rw [one_pow, pow_succ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hterm2 : ((0 + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (ls + 1) ≤ 1 / 32 := by
    have hnum : ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    rw [hnum, pow_succ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hterm4 : max (0 : ℝ) (max (1 / (2 : ℝ) ^ l) rhoFp) ≤ 1 / 16 := by
    refine max_le (by norm_num) (max_le ?_ hrho)
    exact one_div_le_one_div_of_le (by norm_num) h2l
  dsimp only [theorem1ClaimedBound]
  simp only [Nat.cast_one, Nat.cast_zero]
  linarith

/-! ### Algebraic Refutation and Repair of the 4-Game Hopping Derivation (`main.tex:373-425`) -/

/-- Counterexample disproving the literal algebraic step combining Equations (6)–(9) and
`Pr[Suc_3] ≤ 1/2` to obtain Equation (10) (`main.tex:380, 393, 401, 415, 419-424`): the signs
in `p₂ - p₁ ≤ A` and `p₃ - p₂ ≤ B` are inverted, allowing `p₀ = p₁ = 1`, `p₂ = p₃ = 0`,
`A = B = 0`, so `2 * p₀ - 1 = 1 > 0 = A + B`. -/
theorem game_hopping_literal_step_false :
    ∃ (p₀ p₁ p₂ p₃ A B : ℝ),
      (0 ≤ p₀ ∧ p₀ ≤ 1) ∧ (0 ≤ p₁ ∧ p₁ ≤ 1) ∧ (0 ≤ p₂ ∧ p₂ ≤ 1) ∧ (0 ≤ p₃ ∧ p₃ ≤ 1) ∧
      0 ≤ A ∧ 0 ≤ B ∧
      p₁ = p₀ ∧ p₂ - p₁ ≤ A ∧ p₃ - p₂ ≤ B ∧ p₃ ≤ 1 / 2 ∧
      ¬ (2 * p₀ - 1 ≤ A + B) := by
  refine ⟨1, 1, 0, 0, 0, 0, ?_⟩
  norm_num

/-- Counterexample showing that even after repairing Equations (8)–(9) to symmetric absolute
differences `|p₂ - p₁| ≤ A` and `|p₃ - p₂| ≤ B` with `p₃ = 1/2`, Equation (10) (`main.tex:423`)
omits a mandatory factor of `2`: `p₀ = p₁ = 3/4, p₂ = 5/8, p₃ = 1/2, A = B = 1/8` gives
`2 * p₀ - 1 = 1/2 > 1/4 = A + B`. -/
theorem game_hopping_abs_missing_factor_two :
    ∃ (p₀ p₁ p₂ p₃ A B : ℝ),
      (0 ≤ p₀ ∧ p₀ ≤ 1) ∧ (0 ≤ p₁ ∧ p₁ ≤ 1) ∧ (0 ≤ p₂ ∧ p₂ ≤ 1) ∧ (0 ≤ p₃ ∧ p₃ ≤ 1) ∧
      0 ≤ A ∧ 0 ≤ B ∧
      p₁ = p₀ ∧ |p₂ - p₁| ≤ A ∧ |p₃ - p₂| ≤ B ∧ p₃ = 1 / 2 ∧
      ¬ (2 * p₀ - 1 ≤ A + B) := by
  refine ⟨3 / 4, 3 / 4, 5 / 8, 1 / 2, 1 / 8, 1 / 8, ?_⟩
  norm_num

/-- Sound 4-game hopping inequality on `Cslib.Crypto.Game` (with the mandatory factor of `2`):
if `Gm₁` and `Gm₀` have equal success probability, `advantage Gm₁ Gm₂ ≤ ε₁`,
`advantage Gm₂ Gm₃ ≤ ε₂`, and `Pr[Gm₃] = 1/2`, then `2 * guessingAdvantage Gm₀ ≤ 2 * (ε₁ + ε₂)`. -/
theorem game_hopping_repaired_bound (Gm₀ Gm₁ Gm₂ Gm₃ : Game) (ε₁ ε₂ : NNReal)
    (h01 : Game.succProbability Gm₁ = Game.succProbability Gm₀)
    (h12 : Game.advantage Gm₁ Gm₂ ≤ ε₁)
    (h23 : Game.advantage Gm₂ Gm₃ ≤ ε₂)
    (h3 : (Game.succProbability Gm₃ : ℝ) = 1 / 2) :
    2 * (Game.guessingAdvantage Gm₀ : ℝ) ≤ 2 * ((ε₁ : ℝ) + (ε₂ : ℝ)) := by
  have htri : Game.advantage Gm₁ Gm₃ ≤ ε₁ + ε₂ :=
    (Game.advantage_triangle Gm₁ Gm₂ Gm₃).trans (add_le_add h12 h23)
  have htriR : (Game.advantage Gm₁ Gm₃ : ℝ) ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := by
    exact_mod_cast htri
  rw [Game.coe_advantage, h01, h3] at htriR
  rw [Game.coe_guessingAdvantage]
  linarith

/-! ### Sound Birthday Collision Bound (Game `Gm_2`, `main.tex:398`) -/

private lemma card_fin_fun_eq_at {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {i j : Fin q} (hij : i ≠ j) :
    (Finset.univ.filter (fun v : Fin q → α ↦ v i = v j)).card * Fintype.card α =
      (Fintype.card α) ^ q := by
  classical
  let e : {v : Fin q → α // v i = v j} × α ≃ (Fin q → α) :=
    { toFun := fun ⟨⟨v, _⟩, a⟩ ↦ Function.update v j a
      invFun := fun w ↦ (⟨Function.update w j (w i), by simp [hij]⟩, w j)
      left_inv := by
        rintro ⟨⟨v, hv⟩, a⟩
        apply Prod.ext
        · apply Subtype.ext
          funext k
          by_cases hkj : k = j
          · subst hkj
            simp [hij, hv]
          · simp [hkj]
        · simp
      right_inv := by
        intro w
        funext k
        by_cases hkj : k = j
        · subst hkj
          simp
        · simp [hkj] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard

private lemma pair_collision_measure_le {α : Type*} [Fintype α] [Nonempty α]
    (q : ℕ) {i j : Fin q} (hij : i ≠ j) :
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) q).toOuterMeasure
      {v | v i = v j} = ((Fintype.card α : ENNReal))⁻¹ := by
  classical
  rw [Cslib.Probability.PMF.iid_uniformOfFintype]
  have hset : {v : Fin q → α | v i = v j} =
      ((Finset.univ.filter (fun v : Fin q → α ↦ v i = v j) : Finset (Fin q → α)) :
        Set (Fin q → α)) := by
    ext v; simp
  rw [hset, PMF.toOuterMeasure_apply_finset]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hcard :
      ((Finset.univ.filter (fun v : Fin q → α ↦ v i = v j)).card : ENNReal) *
          (Fintype.card α : ENNReal) =
        (Fintype.card α : ENNReal) ^ q := by
    exact_mod_cast card_fin_fun_eq_at (α := α) hij
  have hpos : (Fintype.card α : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow_ne_zero : (Fintype.card α : ENNReal) ^ q ≠ 0 := pow_ne_zero q hpos
  have hpow_ne_top : (Fintype.card α : ENNReal) ^ q ≠ ⊤ := ENNReal.pow_ne_top htop
  calc ((Finset.univ.filter (fun v : Fin q → α ↦ v i = v j)).card : ENNReal) *
          ((Fintype.card α : ENNReal) ^ q)⁻¹
      = ((Finset.univ.filter (fun v : Fin q → α ↦ v i = v j)).card : ENNReal) *
          ((Fintype.card α : ENNReal) * (Fintype.card α : ENNReal)⁻¹) *
          ((Fintype.card α : ENNReal) ^ q)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hpos htop, mul_one]
    _ = (((Finset.univ.filter (fun v : Fin q → α ↦ v i = v j)).card : ENNReal) *
          (Fintype.card α : ENNReal)) * ((Fintype.card α : ENNReal) ^ q)⁻¹ *
          (Fintype.card α : ENNReal)⁻¹ := by ring
    _ = ((Fintype.card α : ENNReal) ^ q * ((Fintype.card α : ENNReal) ^ q)⁻¹) *
          (Fintype.card α : ENNReal)⁻¹ := by rw [hcard]
    _ = (Fintype.card α : ENNReal)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hpow_ne_zero hpow_ne_top, one_mul]

/-- Exact birthday collision upper bound for `q` independent uniform draws from any finite nonempty
type `α` (used in Game `Gm_2`, `main.tex:398`):
`Pr[∃ i ≠ j, v i = v j] ≤ q.choose 2 / |α| ≤ q^2 / (2 * |α|)`. -/
theorem birthday_collision_upper_bound {α : Type*} [Fintype α] [Nonempty α] (q : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) q).toOuterMeasure
      {v : Fin q → α | ¬ Function.Injective v}).toReal ≤
      (q : ℝ) ^ 2 / (2 * (Fintype.card α : ℝ)) := by
  classical
  let pairs : Finset (Fin q × Fin q) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hsub : {v : Fin q → α | ¬ Function.Injective v} ⊆
      ⋃ p ∈ pairs, {v : Fin q → α | v p.1 = v p.2} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hv
    rcases hv with ⟨i, j, heq, hne⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(i, j), by simp [pairs, hlt], heq⟩
    · exact ⟨(j, i), by simp [pairs, hgt], heq.symm⟩
  have hle_enn :
      (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) q).toOuterMeasure
        {v : Fin q → α | ¬ Function.Injective v} ≤
      (pairs.card : ENNReal) * (Fintype.card α : ENNReal)⁻¹ := by
    calc (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) q).toOuterMeasure
            {v : Fin q → α | ¬ Function.Injective v}
        ≤ (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) q).toOuterMeasure
            (⋃ p ∈ pairs, {v : Fin q → α | v p.1 = v p.2}) :=
          MeasureTheory.OuterMeasure.mono _ hsub
      _ ≤ ∑ p ∈ pairs,
            (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) q).toOuterMeasure
              {v : Fin q → α | v p.1 = v p.2} :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _p ∈ pairs, (Fintype.card α : ENNReal)⁻¹ := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          exact pair_collision_measure_le q (ne_of_lt hlt)
      _ = (pairs.card : ENNReal) * (Fintype.card α : ENNReal)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hpair_card : 2 * pairs.card ≤ q * q := by
    let revPairs : Finset (Fin q × Fin q) := Finset.univ.filter fun p ↦ p.2 < p.1
    have hdisj : Disjoint pairs revPairs := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    have hrev_card : revPairs.card = pairs.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [revPairs, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        exact ⟨(p.2, p.1), by
          simp only [revPairs, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp, rfl⟩
    have hunion : (pairs ∪ revPairs).card ≤ (Finset.univ : Finset (Fin q × Fin q)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hrev_card, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hunion
    omega
  have hfin_rhs : ((pairs.card : ENNReal) * (Fintype.card α : ENNReal)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have hle_real :
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) q).toOuterMeasure
        {v : Fin q → α | ¬ Function.Injective v}).toReal ≤
      (pairs.card : ℝ) / (Fintype.card α : ℝ) := by
    have htr := ENNReal.toReal_mono hfin_rhs hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← div_eq_mul_inv] at htr
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpair_real : (pairs.card : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by
    have hcast : (2 : ℝ) * (pairs.card : ℝ) ≤ (q : ℝ) * (q : ℝ) := by exact_mod_cast hpair_card
    nlinarith
  calc ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) q).toOuterMeasure
          {v : Fin q → α | ¬ Function.Injective v}).toReal
      ≤ (pairs.card : ℝ) / (Fintype.card α : ℝ) := hle_real
    _ ≤ ((q : ℝ) ^ 2 / 2) / (Fintype.card α : ℝ) :=
        div_le_div_of_nonneg_right hpair_real hcard_pos.le
    _ = (q : ℝ) ^ 2 / (2 * (Fintype.card α : ℝ)) := by rw [div_div]

/-- Specialization of `birthday_collision_upper_bound` to `l`-bit strings (`BitVec l`), yielding
the exact Game `Gm_2` birthday bound `q^2 / 2^(l + 1)` (`main.tex:398`). -/
theorem birthday_collision_upper_bound_bitVec (l q : ℕ) :
    ((Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFintype (BitVec l)) q).toOuterMeasure
      {v : Fin q → BitVec l | ¬ Function.Injective v}).toReal ≤
      (q : ℝ) ^ 2 / (2 : ℝ) ^ (l + 1) := by
  have h := birthday_collision_upper_bound (α := BitVec l) q
  rw [card_bitVec_eq, Nat.cast_pow, Nat.cast_ofNat] at h
  simpa only [pow_succ, mul_comm (2 : ℝ)] using h

/-! ### Positive Passive ROM Secrecy Without Corrupt Queries (via `CslibFrontier`) -/

/-- Positive passive ROM security bound when NO device or TA is corrupted and the secret material
`K_dta : BitVec lk` is uniform and independent of the public transcript distribution `trDist`:
any `qh`-query random-oracle distinguisher trying to distinguish the hashed session key
`H(tr, K_dta)` from an independent uniform `lh`-bit key has ROR advantage at most `qh / 2 ^ lk`.
Delegates directly to `Cslib.Crypto.KeyDerivation.roAdvantage_le_mul_guessAdvantage` and
`Cslib.Crypto.KeyDerivation.guessAdvantage_bind_uniformOfFintype_fst_le`. -/
theorem passive_rom_session_key_bound {Tr : Type} [Fintype Tr] [Nonempty Tr] [DecidableEq Tr]
    (lk lh qh : ℕ) (trDist : PMF Tr)
    (D : Cslib.Crypto.KeyDerivation.RODistinguisher Tr (Tr × BitVec lk) (BitVec lh))
    (hQ : D.IsOracleQueryBounded qh) :
    Cslib.Crypto.KeyDerivation.roAdvantage
      (trDist.bind fun tr ↦
        (Cslib.Probability.PMF.uniformOfFintype (BitVec lk)).map (tr, ·))
      Prod.fst D ≤
      (qh : NNReal) / ((2 : NNReal) ^ lk) := by
  have h1 := Cslib.Crypto.KeyDerivation.roAdvantage_le_mul_guessAdvantage
    (trDist.bind fun tr ↦ (Cslib.Probability.PMF.uniformOfFintype (BitVec lk)).map (tr, ·))
    Prod.fst hQ
  have h2 := Cslib.Crypto.KeyDerivation.guessAdvantage_bind_uniformOfFintype_fst_le
    (Y := BitVec lk) trDist (Cslib.Crypto.KeyDerivation.roToGuess qh D)
  have hmul : (qh : NNReal) *
      Cslib.Crypto.KeyDerivation.guessAdvantage
        (trDist.bind fun tr ↦ (Cslib.Probability.PMF.uniformOfFintype (BitVec lk)).map (tr, ·))
        Prod.fst (Cslib.Crypto.KeyDerivation.roToGuess qh D) ≤
      (qh : NNReal) * ((Fintype.card (BitVec lk) : NNReal)⁻¹) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hcard : (Fintype.card (BitVec lk) : NNReal) = (2 : NNReal) ^ lk := by
    rw [card_bitVec_eq]
    norm_cast
  rw [hcard, ← div_eq_mul_inv] at hmul
  exact h1.trans hmul

end Papers.arxiv_2207_13419
