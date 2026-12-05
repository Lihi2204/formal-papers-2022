module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Murthy, Srinivas Vivek, "Driver
   Locations Harvesting Attack on pRide", arXiv:2210.13263, https://arxiv.org/abs/2210.13263,
   DOI: https://doi.org/10.1007/978-3-031-23020-2_36. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13263.Defs
public import Papers.arxiv_2210_13263.DistanceRecovery
public import Papers.arxiv_2210_13263.LocationRecovery
public import Cslib.Crypto.Negligible
public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cryptographic Security Break of Enhanced pRide Against Semi-Honest Riders

Formalizes the security-invalidation claim in Section 1.2 (`main.tex:286-290`), Section 2.1
(`main.tex:441-443`), and Section 2.2 (`main.tex:450-485`) of Shyam Murthy and Srinivas Vivek,
*Driver Locations Harvesting Attack on pRide* (`arXiv:2210.13263`), which demonstrates that the
enhanced pRide blinding protocol fails semi-honest location privacy (invalidating Theorem 4 of
Huang et al. [IEEE TVT 2021]).

## Main definitions

* `Papers.arxiv_2210_13263.pRideBlindingEncScheme`: `Cslib` `EncScheme`
  instantiation of enhanced pRide's affine corner-distance blinding over integer driver coordinates.
* `Papers.arxiv_2210_13263.pRideProtocol`: 3-party (`Rider`, `Driver`, `SP`)
  `Cslib.Crypto.Protocols.MPC.Protocol` modeling the enhanced pRide private comparison step with
  arbitrary SP blinding distribution `(e, r) : ℕ+ × ℕ+` and arbitrary corner-order permutation
  `σ : Equiv.Perm Corner`.
* `Papers.arxiv_2210_13263.pRideFunctionality`: the ideal `L_access` + comparison-bit
  functionality revealing only `(sqDist riderLoc driverLoc, decide (D_maxdist < D'))` to the rider.
* `Papers.arxiv_2210_13263.pRideAttackDistinguisher`: deterministic semi-honest rider
  distinguisher executing the permutation-invariant Section 3.1 GCD unblinding attack.

## Main results

* `Papers.arxiv_2210_13263.pRideBlindingEncScheme_not_ciphertextIndist` and
  `Papers.arxiv_2210_13263.pRideBlindingEncScheme_not_perfectlySecret`: enhanced pRide blinding
  fails `CiphertextIndist` and `PerfectlySecret` for every rectangular grid and every positive
  blinding distribution.
* `Papers.arxiv_2210_13263.pRideProtocol_correct`: every execution of `pRideProtocol` outputs
  the exact ideal functionality output `pRideOutputs g x`.
* `Papers.arxiv_2210_13263.pRide_semiHonest_advantage_sum_ge_one` and
  `Papers.arxiv_2210_13263.pRide_semiHonest_advantage_ge_half`: for ANY SP blinding/permutation
  sampler `sampleBlind` and ANY unbounded `CoalitionSimulator S` for the semi-honest rider `{0}`,
  our concrete pair of distinct driver locations `(3, 3)` and `(1, 5)` in `[0, 10] × [0, 12]`
  (with identical rider-to-driver distance `δ = 20` and identical `D_maxdist = 130` for rider
  `(-1, 1)`) forces `semiHonestAdvantage ≥ 1/2`.
* `Papers.arxiv_2210_13263.pRide_not_perfectSemiHonestPrivateLe_one`,
  `Papers.arxiv_2210_13263.pRide_not_perfectSemiHonestPrivate`, and
  `Papers.arxiv_2210_13263.pRide_advantage_not_negligible`: enhanced pRide is neither
  1-private, perfectly semi-honest private, nor asymptotically secure (`¬ Negligible`).
* `Papers.arxiv_2210_13263.end_to_end_attack_nonvacuity_witness`: concrete non-degenerate
  intended-domain witness exercising all protocol and attack invariants simultaneously.
-/

public section

namespace Papers.arxiv_2210_13263

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Crypto.Protocols.MPC
open scoped NNReal

/-! ### Part 1: Failure of `Cslib` Perfect Secrecy and Ciphertext Indistinguishability -/

/-- The enhanced pRide affine corner-distance blinding modeled as a `Cslib` private-key
`EncScheme` encrypting driver coordinates `p : ℤ × ℤ` under key `(e, r) : ℕ+ × ℕ+`.
Decryption unblinds the corner distances and reconstructs `p` via `reconstructPoint`. -/
noncomputable def pRideBlindingEncScheme (g : RectGrid) (dThreshold : ℤ)
    (blindDist : PMF (ℕ+ × ℕ+)) :
    EncScheme (ℤ × ℤ) (ℕ+ × ℕ+) BlindedComparison :=
  EncScheme.ofPure blindDist
    (fun er p => blindComparison (er.1 : ℤ) (er.2 : ℤ) dThreshold g p)
    (fun er bc =>
      reconstructPoint g
        (recoverCornerDist er.1.val er.2.val (bc.vCorner .ll))
        (recoverCornerDist er.1.val er.2.val (bc.vCorner .lu))
        (recoverCornerDist er.1.val er.2.val (bc.vCorner .rl)))
    (fun er p => by
      have he : (0 : ℤ) < (er.1 : ℤ) := by exact_mod_cast er.1.pos
      have hll : recoverCornerDist er.1.val er.2.val
          ((blindComparison (er.1 : ℤ) (er.2 : ℤ) dThreshold g p).vCorner .ll) =
          g.cornerSqDist p .ll := by
        simpa only [blindComparison_vCorner, Int.natAbs_natCast] using
          recoverCornerDist_eq he (er.2 : ℤ) (g.cornerSqDist p .ll)
      have hlu : recoverCornerDist er.1.val er.2.val
          ((blindComparison (er.1 : ℤ) (er.2 : ℤ) dThreshold g p).vCorner .lu) =
          g.cornerSqDist p .lu := by
        simpa only [blindComparison_vCorner, Int.natAbs_natCast] using
          recoverCornerDist_eq he (er.2 : ℤ) (g.cornerSqDist p .lu)
      have hrl : recoverCornerDist er.1.val er.2.val
          ((blindComparison (er.1 : ℤ) (er.2 : ℤ) dThreshold g p).vCorner .rl) =
          g.cornerSqDist p .rl := by
        simpa only [blindComparison_vCorner, Int.natAbs_natCast] using
          recoverCornerDist_eq he (er.2 : ℤ) (g.cornerSqDist p .rl)
      dsimp only
      rw [hll, hlu, hrl, reconstructPoint_eq])

/-- Enhanced pRide blinding fails `CiphertextIndist` for EVERY rectangular grid `g`, EVERY
threshold `dThreshold`, and EVERY positive blinding distribution `blindDist`. -/
theorem pRideBlindingEncScheme_not_ciphertextIndist (g : RectGrid) (dThreshold : ℤ)
    (blindDist : PMF (ℕ+ × ℕ+)) :
    ¬ (pRideBlindingEncScheme g dThreshold blindDist).CiphertextIndist := by
  intro hind
  let p₁ : ℤ × ℤ := (g.xMin, g.yMin)
  let p₂ : ℤ × ℤ := (g.xMax, g.yMin)
  have hci := hind p₁ p₂
  obtain ⟨c, hc₁⟩ :=
    ((pRideBlindingEncScheme g dThreshold blindDist).ciphertextDist p₁).support_nonempty
  have hc₂ : c ∈ ((pRideBlindingEncScheme g dThreshold blindDist).ciphertextDist p₂).support := by
    rwa [← hci]
  change c ∈ (blindDist.bind fun er =>
    PMF.pure (blindComparison (er.1 : ℤ) (er.2 : ℤ) dThreshold g p₁)).support at hc₁
  change c ∈ (blindDist.bind fun er =>
    PMF.pure (blindComparison (er.1 : ℤ) (er.2 : ℤ) dThreshold g p₂)).support at hc₂
  rw [PMF.mem_support_bind_iff] at hc₁ hc₂
  rcases hc₁ with ⟨er₁, _, hc₁'⟩
  rcases hc₂ with ⟨er₂, _, hc₂'⟩
  rw [PMF.mem_support_pure_iff] at hc₁' hc₂'
  subst hc₁'
  have hEq := hc₂'
  have h1 : (blindComparison (er₁.1 : ℤ) (er₁.2 : ℤ) dThreshold g p₁).vCorner .ll <
      (blindComparison (er₁.1 : ℤ) (er₁.2 : ℤ) dThreshold g p₁).vCorner .rl := by
    rw [blindComparison_vCorner, blindComparison_vCorner,
        blind_lt_blind_iff (by exact_mod_cast er₁.1.pos),
        RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_rl]
    dsimp only [p₁]
    have hw : 0 < g.xMax - g.xMin := sub_pos.mpr g.hx
    nlinarith
  have h2 : (blindComparison (er₂.1 : ℤ) (er₂.2 : ℤ) dThreshold g p₂).vCorner .rl <
      (blindComparison (er₂.1 : ℤ) (er₂.2 : ℤ) dThreshold g p₂).vCorner .ll := by
    rw [blindComparison_vCorner, blindComparison_vCorner,
        blind_lt_blind_iff (by exact_mod_cast er₂.1.pos),
        RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_rl]
    dsimp only [p₂]
    have hw : 0 < g.xMax - g.xMin := sub_pos.mpr g.hx
    nlinarith
  rw [hEq] at h1
  linarith

/-- Enhanced pRide blinding fails `PerfectlySecret` for EVERY rectangular grid `g`, EVERY
threshold `dThreshold`, and EVERY positive blinding distribution `blindDist`. -/
theorem pRideBlindingEncScheme_not_perfectlySecret (g : RectGrid) (dThreshold : ℤ)
    (blindDist : PMF (ℕ+ × ℕ+)) :
    ¬ (pRideBlindingEncScheme g dThreshold blindDist).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  exact pRideBlindingEncScheme_not_ciphertextIndist g dThreshold blindDist

/-! ### Part 2: 3-Party Enhanced pRide MPC Protocol and Semi-Honest Security Break -/

/-- Party inputs for the 3-party enhanced pRide private comparison protocol:
- Party `0` (Rider): `(riderLoc, dThreshold)`
- Party `1` (Driver): `driverLoc`
- Party `2` (SP): `Unit` -/
@[expose, reducible] def PRideIn : Fin 3 → Type
  | ⟨0, _⟩ => (ℤ × ℤ) × ℤ
  | ⟨1, _⟩ => ℤ × ℤ
  | ⟨2, _⟩ => Unit

/-- Party private coins for the 3-party enhanced pRide protocol:
- Party `0` (Rider): `Unit`
- Party `1` (Driver): `Unit`
- Party `2` (SP): positive blinding pair `(e, r) : ℕ+ × ℕ+` and corner permutation
  `σ : Equiv.Perm Corner` (`main.tex:408-420, 529, 592-594`). -/
@[expose, reducible] def PRideCoins : Fin 3 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Unit
  | ⟨2, _⟩ => (ℕ+ × ℕ+) × Equiv.Perm Corner

/-- Party outputs for the 3-party enhanced pRide protocol:
- Party `0` (Rider): `(δ, comparisonBit)` where `δ = sqDist riderLoc driverLoc` and
  `comparisonBit = decide (D_maxdist < dThreshold)`
- Party `1` (Driver): `Unit`
- Party `2` (SP): `Unit` -/
@[expose, reducible] def PRideOut : Fin 3 → Type
  | ⟨0, _⟩ => ℤ × Bool
  | ⟨1, _⟩ => Unit
  | ⟨2, _⟩ => Unit

/-- 3-round communication schedule for enhanced pRide private comparison:
1. Rider (`0`) → SP (`2`): `(riderLoc, dThreshold)`
2. Driver (`1`) → SP (`2`): `driverLoc`
3. SP (`2`) → Rider (`0`): `(δ, blindedComparison)` -/
@[expose, reducible] def pRideSchedule : Schedule 3 noOracleSpec :=
  [.message 0 2 ((ℤ × ℤ) × ℤ),
   .message 1 2 (ℤ × ℤ),
   .message 2 0 (ℤ × BlindedComparison)]

/-- Deterministic ideal outputs of enhanced pRide (`L_access` + comparison bit): reveals only
`(sqDist riderLoc driverLoc, decide (g.maxCornerSqDist driverLoc < dThreshold))` to the rider
and `()` to the driver and SP. -/
@[expose] def pRideOutputs (g : RectGrid) (x : (i : Fin 3) → PRideIn i) : (i : Fin 3) → PRideOut i
  | ⟨0, _⟩ =>
      let riderInput : (ℤ × ℤ) × ℤ := x 0
      let driverLoc : ℤ × ℤ := x 1
      (sqDist riderInput.1 driverLoc, decide (g.maxCornerSqDist driverLoc < riderInput.2))
  | ⟨1, _⟩ => ()
  | ⟨2, _⟩ => ()

/-- Ideal functionality of enhanced pRide private comparison. -/
@[expose] def pRideFunctionality (g : RectGrid) : Functionality 3 PRideIn PRideOut :=
  Functionality.ofDeterministic (pRideOutputs g)

/-- Permuted blinded comparison payload produced by the SP from `(e, r, σ)`, `dThreshold`, `g`,
and `driverLoc` (`main.tex:408-420, 529, 592-594`). -/
@[expose, simps] def permutedBlindComparison (e r dThreshold : ℤ) (σ : Equiv.Perm Corner)
    (g : RectGrid) (p : ℤ × ℤ) : BlindedComparison where
  vThreshold := blind e r dThreshold
  vCorner c := blind e r (g.cornerSqDist p (σ c))

/-- Private comparison is invariant under arbitrary corner permutations `σ : Equiv.Perm Corner`. -/
theorem privateCompare_permutedBlindComparison {e : ℤ} (he : 0 < e) (r dThreshold : ℤ)
    (σ : Equiv.Perm Corner) (g : RectGrid) (p : ℤ × ℤ) :
    privateCompare (permutedBlindComparison e r dThreshold σ g p) =
      decide (g.maxCornerSqDist p < dThreshold) := by
  rw [privateCompare_eq_decide]
  apply decide_eq_decide.mpr
  rw [g.maxCornerSqDist_lt_iff]
  simp only [permutedBlindComparison_vCorner, permutedBlindComparison_vThreshold,
    blind_lt_blind_iff he]
  exact ⟨fun h c => by simpa using h (σ.symm c), fun h c => h (σ c)⟩

/-- The 3-party enhanced pRide private comparison protocol in `Cslib.Crypto.Protocols.MPC`
parameterized by an arbitrary SP coin sampler `sampleBlind : ProbComp ((ℕ+ × ℕ+) × Equiv.Perm
Corner)`. -/
@[expose] def pRideProtocol (g : RectGrid)
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    Protocol 3 noOracleSpec pRideSchedule PRideIn PRideCoins PRideOut where
  sampleCoins
    | ⟨0, _⟩ => pure ()
    | ⟨1, _⟩ => pure ()
    | ⟨2, _⟩ => sampleBlind
  steps :=
    .message (sender := 0) (receiver := 2) (Msg := (ℤ × ℤ) × ℤ)
      (fun st => st.1)
      (.message (sender := 1) (receiver := 2) (Msg := ℤ × ℤ)
        (fun st => st.1.1)
        (.message (sender := 2) (receiver := 0) (Msg := ℤ × BlindedComparison)
          (fun st =>
            let coins : (ℕ+ × ℕ+) × Equiv.Perm Corner := st.1.1.2
            let riderInput : (ℤ × ℤ) × ℤ := st.1.2 rfl
            let driverLoc : ℤ × ℤ := st.2 rfl
            (sqDist riderInput.1 driverLoc,
             permutedBlindComparison (coins.1.1 : ℤ) (coins.1.2 : ℤ) riderInput.2 coins.2 g
               driverLoc))
          (.done (fun
            | ⟨0, _⟩, st =>
                let msg : ℤ × BlindedComparison := st.2 rfl
                (msg.1, privateCompare msg.2)
            | ⟨1, _⟩, _ => ()
            | ⟨2, _⟩, _ => ()))))

/-- Helper constructing a 3-party input tuple `(riderLoc, dThreshold)` / `driverLoc` / `()`. -/
@[expose] def mkPRideInput (riderLoc : ℤ × ℤ) (dThreshold : ℤ) (driverLoc : ℤ × ℤ) :
    (i : Fin 3) → PRideIn i
  | ⟨0, _⟩ => (riderLoc, dThreshold)
  | ⟨1, _⟩ => driverLoc
  | ⟨2, _⟩ => ()

/-- Extract the blinded comparison payload from the semi-honest rider's (`party 0`) view. -/
@[expose] def riderBlindedPayload (v : PartyView PRideIn PRideCoins pRideSchedule 0) :
    BlindedComparison :=
  (v.received.2.2.1 rfl).2

private lemma pRideProtocol_steps_evalWith (g : RectGrid)
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (x : (i : Fin 3) → PRideIn i) (r : (i : Fin 3) → PRideCoins i) :
    (pRideProtocol g sampleBlind).steps.evalWith noOracleWorld (fun i => (x i, r i)) =
      PMF.pure (fun i =>
        (Round.deliverMessage (x 0) i,
          (Round.deliverMessage (x 1) i,
            (Round.deliverMessage
              (sqDist (x 0).1 (x 1),
                permutedBlindComparison ((r 2).1.1 : ℤ) ((r 2).1.2 : ℤ)
                  (x 0).2 (r 2).2 g (x 1)) i,
              ())))) := by
  change (Steps.message _ (Steps.message _ (Steps.message _ (Steps.done _)))).evalWith _ _ = _
  rw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_message,
      Steps.evalWith_done, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  rfl

/-- **Protocol Correctness**: every supported execution of `pRideProtocol g sampleBlind` computes
the exact ideal functionality output `pRideOutputs g x`. -/
theorem pRideProtocol_correct (g : RectGrid)
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (x : (i : Fin 3) → PRideIn i)
    {res : ((i : Fin 3) → PartyView PRideIn PRideCoins pRideSchedule i) ×
           ((i : Fin 3) → PRideOut i)}
    (hres : res ∈ ((pRideProtocol g sampleBlind).evalWith noOracleWorld x).support) :
    res.2 = pRideOutputs g x := by
  simp only [Protocol.evalWith_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨r, _, recv, hrecv, rfl⟩
  rw [pRideProtocol_steps_evalWith, PMF.mem_support_pure_iff] at hrecv
  subst hrecv
  funext i
  fin_cases i
  · change ((sqDist (x 0).1 (x 1),
        privateCompare (permutedBlindComparison ((r 2).1.1 : ℤ) ((r 2).1.2 : ℤ)
          (x 0).2 (r 2).2 g (x 1))) : ℤ × Bool) = pRideOutputs g x 0
    have he : (0 : ℤ) < ((r 2).1.1 : ℤ) := by exact_mod_cast (r 2).1.1.pos
    rw [privateCompare_permutedBlindComparison he]
    rfl
  · rfl
  · rfl

/-! ### Concrete semi-honest rider distinguisher and universal `≥ 1/2` advantage bound -/

/-- Concrete non-square rectangular grid `[0, 10] × [0, 12]` used to witness the attack
(`W = 10`, `H = 12`). -/
@[expose] def attackGrid : RectGrid :=
  ⟨0, 10, 0, 12, by omega, by omega⟩

/-- Uniform non-square grid system with `cell (0, 0) = attackGrid`. -/
@[expose] def attackGridSystem : GridSystem :=
  ⟨0, 0, 10, 12, by omega, by omega⟩

/-- Concrete adversary rider location `(-1, 1)` strictly inside the adjacent West cell `(-1, 0)`. -/
@[expose] def attackRiderLoc : ℤ × ℤ := (-1, 1)

/-- First concrete driver location `(3, 3)` strictly inside `attackGrid` (`δ = 20`,
`D_maxdist = 130`, sorted corner distances `[18, 58, 90, 130]`, coprime offsets `(-2, -3)`). -/
@[expose] def attackDriver1 : ℤ × ℤ := (3, 3)

/-- Second concrete driver location `(1, 5)` strictly inside `attackGrid` (`δ = 20`,
`D_maxdist = 130`, sorted corner distances `[26, 50, 106, 130]`, coprime offsets `(-4, -1)`). -/
@[expose] def attackDriver2 : ℤ × ℤ := (1, 5)

/-- The two concrete driver locations are distinct, both strictly inside `attackGrid`, and
indistinguishable under the ideal functionality (`sqDist = 20` and `D_maxdist = 130` for both). -/
theorem attackDrivers_same_ideal_leakage (dThreshold : ℤ) :
    attackDriver1 ≠ attackDriver2 ∧
    attackGrid.ContainsStrict attackDriver1 ∧
    attackGrid.ContainsStrict attackDriver2 ∧
    sqDist attackRiderLoc attackDriver1 = sqDist attackRiderLoc attackDriver2 ∧
    attackGrid.maxCornerSqDist attackDriver1 = attackGrid.maxCornerSqDist attackDriver2 ∧
    pRideOutputs attackGrid (mkPRideInput attackRiderLoc dThreshold attackDriver1) =
      pRideOutputs attackGrid (mkPRideInput attackRiderLoc dThreshold attackDriver2) := by
  refine ⟨by decide, ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_⟩
  funext i
  fin_cases i
  · change (sqDist attackRiderLoc attackDriver1,
      decide (attackGrid.maxCornerSqDist attackDriver1 < dThreshold)) =
      (sqDist attackRiderLoc attackDriver2,
      decide (attackGrid.maxCornerSqDist attackDriver2 < dThreshold))
    have hd : sqDist attackRiderLoc attackDriver1 = sqDist attackRiderLoc attackDriver2 := by decide
    have hm : attackGrid.maxCornerSqDist attackDriver1 =
        attackGrid.maxCornerSqDist attackDriver2 := by decide
    rw [hd, hm]
  · rfl
  · rfl

/-- Deterministic semi-honest rider distinguisher executing the permutation-invariant Section 3.1
GCD unblinding attack on the rider's view: recovers `eHat = recoverEFromSorted fW fH bc.vCorner`
and `rHat = recoverR eHat dThreshold bc.vThreshold`, then tests whether the sorted blinded corner
distances equal the blinding of `[18, 58, 90, 130]`. -/
@[expose] def pRideAttackDistinguisher :
    (((i : ({0} : Finset (Fin 3))) → PartyView PRideIn PRideCoins pRideSchedule i) ×
      ((i : Fin 3) → PRideOut i)) → Cslib.ProbComp Bool := fun res =>
  let v := res.1 ⟨0, by simp⟩
  let dThreshold : ℤ := v.input.2
  let bc := riderBlindedPayload v
  let fW := attackGrid.width.natAbs * Nat.gcd 2 attackGrid.width.natAbs
  let fH := attackGrid.height.natAbs * Nat.gcd 2 attackGrid.height.natAbs
  let eHat := recoverEFromSorted fW fH bc.vCorner
  let rHat := recoverR eHat dThreshold bc.vThreshold
  let s := sortedBlindedCorners bc.vCorner
  pure (decide (0 < eHat ∧ s = ([18, 58, 90, 130] : List ℤ).map (blind (eHat : ℤ) rHat)))

private lemma attack_accepts_driver1 (dThreshold : ℤ) (e r : ℕ+) (σ : Equiv.Perm Corner) :
    let bc := permutedBlindComparison (e : ℤ) (r : ℤ) dThreshold σ attackGrid attackDriver1
    let fW := attackGrid.width.natAbs * Nat.gcd 2 attackGrid.width.natAbs
    let fH := attackGrid.height.natAbs * Nat.gcd 2 attackGrid.height.natAbs
    let eHat := recoverEFromSorted fW fH bc.vCorner
    let rHat := recoverR eHat dThreshold bc.vThreshold
    0 < eHat ∧
      sortedBlindedCorners bc.vCorner =
        ([18, 58, 90, 130] : List ℤ).map (blind (eHat : ℤ) rHat) := by
  intro bc fW fH eHat rHat
  have he_pos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast e.pos
  have hsort : sortedBlindedCorners bc.vCorner =
      [(e : ℤ) * 18 + (r : ℤ), (e : ℤ) * 58 + (r : ℤ),
       (e : ℤ) * 90 + (r : ℤ), (e : ℤ) * 130 + (r : ℤ)] := by
    have hs := sortedBlindedCorners_perm he_pos (r : ℤ) attackGrid attackDriver1 σ
    have ha : |attackGrid.cornerSqDist attackDriver1 .ll -
        attackGrid.cornerSqDist attackDriver1 .rl| = 40 := by decide
    have hb : |attackGrid.cornerSqDist attackDriver1 .ll -
        attackGrid.cornerSqDist attackDriver1 .lu| = 72 := by decide
    have hm : min ((attackDriver1.1 - attackGrid.xMin) ^ 2)
        ((attackGrid.xMax - attackDriver1.1) ^ 2) +
        min ((attackDriver1.2 - attackGrid.yMin) ^ 2)
        ((attackGrid.yMax - attackDriver1.2) ^ 2) = 18 := by decide
    dsimp only at hs
    rw [ha, hb, hm] at hs
    norm_num at hs
    exact hs
  have heHat : eHat = e.val := by
    dsimp only [eHat]
    rw [recoverEFromSorted_of_sorted hsort]
    have hfW : (fW : ℤ) = 20 := by decide
    have hfH : (fH : ℤ) = 24 := by decide
    rw [hfW, hfH]
    have h1 : ((e : ℤ) * 58 + (r : ℤ) - ((e : ℤ) * 18 + (r : ℤ))) / (20 : ℤ) =
        (e : ℤ) * 2 := by
      have : (e : ℤ) * 58 + (r : ℤ) - ((e : ℤ) * 18 + (r : ℤ)) = 20 * ((e : ℤ) * 2) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by omega)]
    have h2 : ((e : ℤ) * 90 + (r : ℤ) - ((e : ℤ) * 18 + (r : ℤ))) / (24 : ℤ) =
        (e : ℤ) * 3 := by
      have : (e : ℤ) * 90 + (r : ℤ) - ((e : ℤ) * 18 + (r : ℤ)) = 24 * ((e : ℤ) * 3) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by omega)]
    rw [h1, h2]
    simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]
  have hrHat : rHat = (r : ℤ) := by
    dsimp only [rHat, bc]
    rw [heHat]
    simpa only [permutedBlindComparison_vThreshold, Int.natAbs_natCast] using
      recoverR_eq he_pos (r : ℤ) dThreshold
  refine ⟨heHat ▸ e.pos, ?_⟩
  rw [hsort, heHat, hrHat]
  simp only [List.map_cons, List.map_nil, blind_eq_mul_add]

private lemma attack_rejects_driver2 (dThreshold : ℤ) (e r : ℕ+) (σ : Equiv.Perm Corner) :
    let bc := permutedBlindComparison (e : ℤ) (r : ℤ) dThreshold σ attackGrid attackDriver2
    let fW := attackGrid.width.natAbs * Nat.gcd 2 attackGrid.width.natAbs
    let fH := attackGrid.height.natAbs * Nat.gcd 2 attackGrid.height.natAbs
    let eHat := recoverEFromSorted fW fH bc.vCorner
    let rHat := recoverR eHat dThreshold bc.vThreshold
    ¬ (0 < eHat ∧
      sortedBlindedCorners bc.vCorner =
        ([18, 58, 90, 130] : List ℤ).map (blind (eHat : ℤ) rHat)) := by
  intro bc fW fH eHat rHat
  rintro ⟨_, hs_eq⟩
  have he_pos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast e.pos
  have hsort : sortedBlindedCorners bc.vCorner =
      [(e : ℤ) * 26 + (r : ℤ), (e : ℤ) * 50 + (r : ℤ),
       (e : ℤ) * 106 + (r : ℤ), (e : ℤ) * 130 + (r : ℤ)] := by
    have hs := sortedBlindedCorners_perm he_pos (r : ℤ) attackGrid attackDriver2 σ
    have ha : |attackGrid.cornerSqDist attackDriver2 .ll -
        attackGrid.cornerSqDist attackDriver2 .rl| = 80 := by decide
    have hb : |attackGrid.cornerSqDist attackDriver2 .ll -
        attackGrid.cornerSqDist attackDriver2 .lu| = 24 := by decide
    have hm : min ((attackDriver2.1 - attackGrid.xMin) ^ 2)
        ((attackGrid.xMax - attackDriver2.1) ^ 2) +
        min ((attackDriver2.2 - attackGrid.yMin) ^ 2)
        ((attackGrid.yMax - attackDriver2.2) ^ 2) = 26 := by decide
    dsimp only at hs
    rw [ha, hb, hm] at hs
    norm_num at hs
    exact hs
  rw [hsort] at hs_eq
  simp only [List.map_cons, List.map_nil, blind_eq_mul_add, List.cons.injEq, and_true] at hs_eq
  rcases hs_eq with ⟨h0, h1, h2, _⟩
  omega

private lemma real_game_driver1 (dThreshold : ℤ)
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    ((pRideProtocol attackGrid sampleBlind).realJoint noOracleWorld {0}
        (mkPRideInput attackRiderLoc dThreshold attackDriver1)).bind
      (fun r => Cslib.ProbComp.eval (pRideAttackDistinguisher r)) = PMF.pure true := by
  rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.bind_bind]
  have hconst : ∀ coins : (i : Fin 3) → PRideCoins i,
      ((((pRideProtocol attackGrid sampleBlind).steps.evalWith noOracleWorld
          (fun i => (mkPRideInput attackRiderLoc dThreshold attackDriver1 i, coins i))).map
          fun recv =>
            let views : (i : Fin 3) → PartyView PRideIn PRideCoins pRideSchedule i :=
              fun i => ⟨mkPRideInput attackRiderLoc dThreshold attackDriver1 i, coins i, recv i⟩
            (views, fun i => (pRideProtocol attackGrid sampleBlind).outputOfView i (views i))).map
          (Prod.map ({0} : Finset (Fin 3)).restrict id)).bind
        (fun r => Cslib.ProbComp.eval (pRideAttackDistinguisher r)) = PMF.pure true := by
    intro coins
    rw [pRideProtocol_steps_evalWith, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    simp only [pRideAttackDistinguisher, Cslib.ProbComp.eval_pure]
    have hacc := attack_accepts_driver1 dThreshold (coins 2).1.1 (coins 2).1.2 (coins 2).2
    exact congrArg PMF.pure (decide_eq_true hacc)
  simp_rw [hconst]
  exact PMF.bind_const _ _

private lemma real_game_driver2 (dThreshold : ℤ)
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    ((pRideProtocol attackGrid sampleBlind).realJoint noOracleWorld {0}
        (mkPRideInput attackRiderLoc dThreshold attackDriver2)).bind
      (fun r => Cslib.ProbComp.eval (pRideAttackDistinguisher r)) = PMF.pure false := by
  rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.bind_bind]
  have hconst : ∀ coins : (i : Fin 3) → PRideCoins i,
      ((((pRideProtocol attackGrid sampleBlind).steps.evalWith noOracleWorld
          (fun i => (mkPRideInput attackRiderLoc dThreshold attackDriver2 i, coins i))).map
          fun recv =>
            let views : (i : Fin 3) → PartyView PRideIn PRideCoins pRideSchedule i :=
              fun i => ⟨mkPRideInput attackRiderLoc dThreshold attackDriver2 i, coins i, recv i⟩
            (views, fun i => (pRideProtocol attackGrid sampleBlind).outputOfView i (views i))).map
          (Prod.map ({0} : Finset (Fin 3)).restrict id)).bind
        (fun r => Cslib.ProbComp.eval (pRideAttackDistinguisher r)) = PMF.pure false := by
    intro coins
    rw [pRideProtocol_steps_evalWith, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    simp only [pRideAttackDistinguisher, Cslib.ProbComp.eval_pure]
    have hrej := attack_rejects_driver2 dThreshold (coins 2).1.1 (coins 2).1.2 (coins 2).2
    exact congrArg PMF.pure (decide_eq_false hrej)
  simp_rw [hconst]
  exact PMF.bind_const _ _

private lemma idealJoint_driver1_eq_driver2 (dThreshold : ℤ)
    (S : CoalitionSimulator pRideSchedule PRideIn PRideCoins PRideOut {0}) :
    idealJoint (pRideFunctionality attackGrid) {0} S
      (mkPRideInput attackRiderLoc dThreshold attackDriver1) =
    idealJoint (pRideFunctionality attackGrid) {0} S
      (mkPRideInput attackRiderLoc dThreshold attackDriver2) := by
  unfold idealJoint pRideFunctionality Functionality.ofDeterministic
  have hin : ({0} : Finset (Fin 3)).restrict
      (mkPRideInput attackRiderLoc dThreshold attackDriver1) =
      ({0} : Finset (Fin 3)).restrict
      (mkPRideInput attackRiderLoc dThreshold attackDriver2) := by
    funext ⟨i, hi⟩
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    rfl
  have hout := (attackDrivers_same_ideal_leakage dThreshold).2.2.2.2.2
  rw [hin, hout]

/-- **Main Cryptographic Invalidation Theorem (Refutation of pRide Theorem 4, `main.tex:286-290`)**:
for EVERY threshold `dThreshold : ℤ`, EVERY SP blinding & corner-permutation sampler
`sampleBlind : ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)`, and EVERY (even computationally
unbounded!) `CoalitionSimulator S` for the semi-honest rider `{0}`, the sum of distinguishing
advantages of `pRideAttackDistinguisher` on the two identically-leaking inputs `x₁, x₂` is at
least `1`. -/
theorem pRide_semiHonest_advantage_sum_ge_one (dThreshold : ℤ)
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (S : CoalitionSimulator pRideSchedule PRideIn PRideCoins PRideOut {0}) :
    (1 : ℝ≥0) ≤
      semiHonestAdvantage (pRideProtocol attackGrid sampleBlind) noOracleWorld
        (pRideFunctionality attackGrid) {0} S
        (mkPRideInput attackRiderLoc dThreshold attackDriver1) pRideAttackDistinguisher +
      semiHonestAdvantage (pRideProtocol attackGrid sampleBlind) noOracleWorld
        (pRideFunctionality attackGrid) {0} S
        (mkPRideInput attackRiderLoc dThreshold attackDriver2) pRideAttackDistinguisher := by
  unfold semiHonestAdvantage
  rw [real_game_driver1 dThreshold sampleBlind, real_game_driver2 dThreshold sampleBlind,
      idealJoint_driver1_eq_driver2 dThreshold S]
  set G_ideal := Cslib.ProbComp.eval
    (idealJoint (pRideFunctionality attackGrid) {0} S
      (mkPRideInput attackRiderLoc dThreshold attackDriver2) >>= pRideAttackDistinguisher)
  have h1 : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
    simp [Game.advantage_pure_false, Game.succProbability]
  calc (1 : ℝ≥0)
      = Game.advantage (PMF.pure true) (PMF.pure false) := h1.symm
    _ ≤ Game.advantage (PMF.pure true) G_ideal + Game.advantage G_ideal (PMF.pure false) :=
        Game.advantage_triangle _ _ _
    _ = Game.advantage G_ideal (PMF.pure true) + Game.advantage G_ideal (PMF.pure false) := by
        rw [Game.advantage_comm (PMF.pure true) G_ideal]

/-- Universal `≥ 1/2` semi-honest distinguishing advantage lower bound against EVERY simulator `S`
and EVERY SP blinding/permutation distribution `sampleBlind`. -/
theorem pRide_semiHonest_advantage_ge_half (dThreshold : ℤ)
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (S : CoalitionSimulator pRideSchedule PRideIn PRideCoins PRideOut {0}) :
    (1 / 2 : ℝ≥0) ≤
      max
        (semiHonestAdvantage (pRideProtocol attackGrid sampleBlind) noOracleWorld
          (pRideFunctionality attackGrid) {0} S
          (mkPRideInput attackRiderLoc dThreshold attackDriver1) pRideAttackDistinguisher)
        (semiHonestAdvantage (pRideProtocol attackGrid sampleBlind) noOracleWorld
          (pRideFunctionality attackGrid) {0} S
          (mkPRideInput attackRiderLoc dThreshold attackDriver2) pRideAttackDistinguisher) := by
  have hsum := pRide_semiHonest_advantage_sum_ge_one dThreshold sampleBlind S
  set a := semiHonestAdvantage (pRideProtocol attackGrid sampleBlind) noOracleWorld
    (pRideFunctionality attackGrid) {0} S
    (mkPRideInput attackRiderLoc dThreshold attackDriver1) pRideAttackDistinguisher
  set b := semiHonestAdvantage (pRideProtocol attackGrid sampleBlind) noOracleWorld
    (pRideFunctionality attackGrid) {0} S
    (mkPRideInput attackRiderLoc dThreshold attackDriver2) pRideAttackDistinguisher
  have hR : (1 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hsum
  have hmax : (1 / 2 : ℝ) ≤ max (a : ℝ) (b : ℝ) := by
    rcases le_total (a : ℝ) (b : ℝ) with hab | hba
    · rw [max_eq_right hab]; linarith
    · rw [max_eq_left hba]; linarith
  exact_mod_cast hmax

/-- Enhanced pRide is NOT 1-private (`PerfectSemiHonestPrivateLe 1`) against a semi-honest rider
for ANY SP blinding/permutation distribution. -/
theorem pRide_not_perfectSemiHonestPrivateLe_one
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    ¬ ∃ S, PerfectSemiHonestPrivateLe 1 (pRideProtocol attackGrid sampleBlind) noOracleWorld
      (pRideFunctionality attackGrid) S := by
  rintro ⟨S, hpriv⟩
  have hsum := pRide_semiHonest_advantage_sum_ge_one 200 sampleBlind (S {0})
  have h1 := hpriv.semiHonestAdvantage_eq_zero (I := {0}) (by simp)
    (mkPRideInput attackRiderLoc 200 attackDriver1) pRideAttackDistinguisher
  have h2 := hpriv.semiHonestAdvantage_eq_zero (I := {0}) (by simp)
    (mkPRideInput attackRiderLoc 200 attackDriver2) pRideAttackDistinguisher
  rw [h1, h2, add_zero] at hsum
  exact absurd hsum (by norm_num)

/-- Enhanced pRide is NOT perfectly semi-honest private for ANY SP blinding/permutation
distribution. -/
theorem pRide_not_perfectSemiHonestPrivate
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    ¬ ∃ S, PerfectSemiHonestPrivate (pRideProtocol attackGrid sampleBlind) noOracleWorld
      (pRideFunctionality attackGrid) S := by
  rintro ⟨S, hpriv⟩
  exact pRide_not_perfectSemiHonestPrivateLe_one sampleBlind ⟨S, hpriv.le 1⟩

/-- **Asymptotic Security Break (`¬ Negligible`)**: for ANY family of SP blinding/permutation
samplers `sampleBlind : ℕ → ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)` (e.g. uniform on
`[1, 2^n]² × S₄`, generalizing `[1, 2^24]` in `main.tex:711`) and ANY family of unbounded
simulators `S`, the worst-case semi-honest advantage is bounded below by `1/2` and therefore
NOT `Negligible`. -/
theorem pRide_advantage_not_negligible (dThreshold : ℤ)
    (sampleBlind : ℕ → Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (S : ℕ → CoalitionSimulator pRideSchedule PRideIn PRideCoins PRideOut {0}) :
    ¬ Negligible (fun n =>
      max
        (semiHonestAdvantage (pRideProtocol attackGrid (sampleBlind n)) noOracleWorld
          (pRideFunctionality attackGrid) {0} (S n)
          (mkPRideInput attackRiderLoc dThreshold attackDriver1) pRideAttackDistinguisher)
        (semiHonestAdvantage (pRideProtocol attackGrid (sampleBlind n)) noOracleWorld
          (pRideFunctionality attackGrid) {0} (S n)
          (mkPRideInput attackRiderLoc dThreshold attackDriver2) pRideAttackDistinguisher)) := by
  intro hneg
  rw [negligible_iff] at hneg
  obtain ⟨m, hm⟩ := hneg 0 (1 / 2) (by norm_num)
  have hlt := hm m le_rfl
  have hge := pRide_semiHonest_advantage_ge_half dThreshold (sampleBlind m) (S m)
  simp only [pow_zero, one_mul] at hlt
  exact not_lt_of_ge hge hlt

/-! ### Part 3: Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint non-degenerate intended-domain witness verifying all components of the enhanced pRide
protocol and our complete harvesting attack simultaneously on non-square grid `[0, 10] × [0, 12]`,
rider `(-1, 1)` in adjacent West cell `(-1, 0)`, driver `(3, 3)` in cell `(0, 0)`, and positive
blinding parameters `(e, r) = (17, 43)`. -/
theorem end_to_end_attack_nonvacuity_witness :
    let sys := attackGridSystem
    let riderCell : ℤ × ℤ := (-1, 0)
    let driverCell : ℤ × ℤ := (0, 0)
    let g := sys.cell driverCell
    let riderLoc := attackRiderLoc
    let p := attackDriver1
    let e : ℤ := 17
    let r : ℤ := 43
    let dThreshold : ℤ := 200
    let bc := blindComparison e r dThreshold g p
    sys.width ≠ sys.height ∧
    driverCell ∈ GridSystem.adjacentCells riderCell ∧
    (sys.cell riderCell).ContainsStrict riderLoc ∧
    g.ContainsStrict p ∧
    0 < e ∧ 0 < r ∧
    privateCompare bc = true ∧
    recoverE g bc = 17 ∧
    recoverR (recoverE g bc) dThreshold bc.vThreshold = 43 ∧
    reconstructPoint g (g.cornerSqDist p .ll) (g.cornerSqDist p .lu) (g.cornerSqDist p .rl) = p ∧
    (rectReflections g p).card = 4 ∧
    (candidatesInCells sys (GridSystem.adjacentCells riderCell)
      [g.cornerSqDist p .ll, g.cornerSqDist p .lu,
       g.cornerSqDist p .rl, g.cornerSqDist p .ru]).card = 16 ∧
    p ∈ harvestLocations sys riderCell riderLoc dThreshold (sqDist riderLoc p) bc := by
  refine ⟨by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact card_sr1_candidates_eq_sixteen (sys := attackGridSystem) (by decide) (-1, 0) (0, 0)
      attackDriver1 ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) rfl
  · exact mem_harvestLocations_self attackGridSystem (by decide) attackRiderLoc attackDriver1
      (by omega : (0 : ℤ) < 17) 43 200 (by decide)

end Papers.arxiv_2210_13263
