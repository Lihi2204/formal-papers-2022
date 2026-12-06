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
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
import CslibFrontier.Crypto.Game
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
  instantiation of enhanced pRide's affine corner-distance blinding over integer driver coordinates,
  including both positive blinding integers `(e, r)` and corner-order permutation `σ`.
* `Papers.arxiv_2210_13263.pRideProtocol`: 3-party (`Rider`, `Driver`, `SP`)
  `Cslib.Crypto.Protocols.MPC.Protocol` modeling the enhanced pRide private comparison step over
  an arbitrary `SHE PK SK CT`, with Rider key generation `(pk, sk)` and SP blinding/permutation
  `(e, r, σ)`, passing SHE ciphertexts between Rider, Driver, and SP.
* `Papers.arxiv_2210_13263.pRideFunctionality`: the ideal `L_access` + comparison-bit
  functionality revealing only `(sqDist riderLoc driverLoc, decide (D_maxdist < D'))` to the rider.
* `Papers.arxiv_2210_13263.pRideAttackDistinguisher`: deterministic semi-honest rider
  distinguisher executing the permutation-invariant Section 3.1 GCD unblinding attack.

## Main results

* `Papers.arxiv_2210_13263.pRideBlindingEncScheme_not_ciphertextIndist` and
  `Papers.arxiv_2210_13263.pRideBlindingEncScheme_not_perfectlySecret`: enhanced pRide blinding
  fails `CiphertextIndist` and `PerfectlySecret` for every rectangular grid and every positive
  blinding/permutation distribution.
* `Papers.arxiv_2210_13263.pRideProtocol_correct`: for every sound `SHE`, every execution of
  `pRideProtocol` outputs the exact ideal functionality output `pRideOutputs g x`.
* `Papers.arxiv_2210_13263.pRide_semiHonest_advantage_sum_ge_one` and
  `Papers.arxiv_2210_13263.pRide_semiHonest_advantage_ge_half`: for ANY sound `SHE`, ANY Rider
  key-pair sampler `sampleKey`, ANY SP blinding/permutation sampler `sampleBlind`, and ANY
  unbounded `CoalitionSimulator S` for the semi-honest rider `{0}`, our concrete pair of distinct
  driver locations `(3, 3)` and `(1, 5)` in `[0, 10] × [0, 12]` (with identical rider-to-driver
  distance `δ = 20` and identical `D_maxdist = 130` for rider `(-1, 1)`) forces
  `semiHonestAdvantage ≥ 1/2`.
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
`EncScheme` encrypting driver coordinates `p : ℤ × ℤ` under key
`((e, r), σ) : (ℕ+ × ℕ+) × Equiv.Perm Corner` (`main.tex:408-420, 529, 592-594`).
Decryption unpermutes by `σ.symm`, unblinds the corner distances, and reconstructs `p` via
`reconstructPoint`. -/
@[expose] noncomputable def pRideBlindingEncScheme (g : RectGrid) (dThreshold : ℤ)
    (blindDist : PMF ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    EncScheme (ℤ × ℤ) ((ℕ+ × ℕ+) × Equiv.Perm Corner) BlindedComparison :=
  EncScheme.ofPure blindDist
    (fun erσ p =>
      permutedBlindComparison (erσ.1.1 : ℤ) (erσ.1.2 : ℤ) dThreshold erσ.2 g p)
    (fun erσ bc =>
      reconstructPoint g
        (recoverCornerDist erσ.1.1.val erσ.1.2.val (bc.vCorner (erσ.2.symm .ll)))
        (recoverCornerDist erσ.1.1.val erσ.1.2.val (bc.vCorner (erσ.2.symm .lu)))
        (recoverCornerDist erσ.1.1.val erσ.1.2.val (bc.vCorner (erσ.2.symm .rl))))
    (fun erσ p => by
      have he : (0 : ℤ) < (erσ.1.1 : ℤ) := by exact_mod_cast erσ.1.1.pos
      have hll : recoverCornerDist erσ.1.1.val erσ.1.2.val
          ((permutedBlindComparison (erσ.1.1 : ℤ) (erσ.1.2 : ℤ)
            dThreshold erσ.2 g p).vCorner (erσ.2.symm .ll)) = g.cornerSqDist p .ll := by
        simpa only [permutedBlindComparison_vCorner, Equiv.apply_symm_apply, Int.natAbs_natCast]
          using recoverCornerDist_eq he (erσ.1.2 : ℤ) (g.cornerSqDist p .ll)
      have hlu : recoverCornerDist erσ.1.1.val erσ.1.2.val
          ((permutedBlindComparison (erσ.1.1 : ℤ) (erσ.1.2 : ℤ)
            dThreshold erσ.2 g p).vCorner (erσ.2.symm .lu)) = g.cornerSqDist p .lu := by
        simpa only [permutedBlindComparison_vCorner, Equiv.apply_symm_apply, Int.natAbs_natCast]
          using recoverCornerDist_eq he (erσ.1.2 : ℤ) (g.cornerSqDist p .lu)
      have hrl : recoverCornerDist erσ.1.1.val erσ.1.2.val
          ((permutedBlindComparison (erσ.1.1 : ℤ) (erσ.1.2 : ℤ)
            dThreshold erσ.2 g p).vCorner (erσ.2.symm .rl)) = g.cornerSqDist p .rl := by
        simpa only [permutedBlindComparison_vCorner, Equiv.apply_symm_apply, Int.natAbs_natCast]
          using recoverCornerDist_eq he (erσ.1.2 : ℤ) (g.cornerSqDist p .rl)
      dsimp only
      rw [hll, hlu, hrl, reconstructPoint_eq])

private lemma nat_sq_mul_eq_sq_mul_add_two_false {x y w : ℕ} (hy : 0 < y) (hw : 0 < w)
    (h : x ^ 2 = y ^ 2 * (w ^ 2 + 2 * w)) : False := by
  set d := Nat.gcd x y
  have hd : 0 < d := Nat.gcd_pos_of_pos_right x hy
  set x' := x / d
  set y' := y / d
  have hx : x = d * x' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have hy' : y = d * y' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have hcop : Nat.Coprime x' y' := Nat.coprime_div_gcd_div_gcd hd
  have h' : d ^ 2 * x' ^ 2 = d ^ 2 * (y' ^ 2 * (w ^ 2 + 2 * w)) := by
    calc d ^ 2 * x' ^ 2 = (d * x') ^ 2 := by ring
      _ = x ^ 2 := by rw [← hx]
      _ = y ^ 2 * (w ^ 2 + 2 * w) := h
      _ = (d * y') ^ 2 * (w ^ 2 + 2 * w) := by rw [hy']
      _ = d ^ 2 * (y' ^ 2 * (w ^ 2 + 2 * w)) := by ring
  have hred : x' ^ 2 = y' ^ 2 * (w ^ 2 + 2 * w) := Nat.mul_left_cancel (pow_pos hd 2) h'
  have hy_dvd : y' ^ 2 ∣ x' ^ 2 := ⟨w ^ 2 + 2 * w, hred⟩
  have hcop2 : Nat.Coprime (x' ^ 2) (y' ^ 2) := hcop.pow 2 2
  have hdvd1 : y' ^ 2 ∣ 1 := by
    rw [← hcop2.gcd_eq_one]
    exact Nat.dvd_gcd hy_dvd dvd_rfl
  have hy1 : y' ^ 2 = 1 := Nat.dvd_one.mp hdvd1
  rw [hy1, one_mul] at hred
  have hgt : w < x' := by nlinarith
  have hlt : x' < w + 1 := by nlinarith
  omega

/-- Enhanced pRide blinding fails `CiphertextIndist` for EVERY rectangular grid `g`, EVERY
threshold `dThreshold`, and EVERY positive blinding/permutation distribution `blindDist`, even
against a permutation-invariant distinguisher comparing `sortedBlindedCorners`. -/
theorem pRideBlindingEncScheme_not_ciphertextIndist (g : RectGrid) (dThreshold : ℤ)
    (blindDist : PMF ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    ¬ (pRideBlindingEncScheme g dThreshold blindDist).CiphertextIndist := by
  intro hind
  let p₁ : ℤ × ℤ := (g.xMin, g.yMin)
  let p₂ : ℤ × ℤ := (g.xMin - 1, g.yMin)
  have hci := hind p₁ p₂
  obtain ⟨c, hc₁⟩ :=
    ((pRideBlindingEncScheme g dThreshold blindDist).ciphertextDist p₁).support_nonempty
  have hc₂ : c ∈ ((pRideBlindingEncScheme g dThreshold blindDist).ciphertextDist p₂).support := by
    rwa [← hci]
  change c ∈ (blindDist.bind fun erσ =>
    PMF.pure (permutedBlindComparison (erσ.1.1 : ℤ) (erσ.1.2 : ℤ) dThreshold erσ.2 g p₁)).support
      at hc₁
  change c ∈ (blindDist.bind fun erσ =>
    PMF.pure (permutedBlindComparison (erσ.1.1 : ℤ) (erσ.1.2 : ℤ) dThreshold erσ.2 g p₂)).support
      at hc₂
  rw [PMF.mem_support_bind_iff] at hc₁ hc₂
  rcases hc₁ with ⟨⟨⟨e₁, r₁⟩, σ₁⟩, _, hc₁'⟩
  rcases hc₂ with ⟨⟨⟨e₂, r₂⟩, σ₂⟩, _, hc₂'⟩
  rw [PMF.mem_support_pure_iff] at hc₁' hc₂'
  subst hc₁'
  have hsort_eq :
      sortedBlindedCorners
          (permutedBlindComparison (e₁ : ℤ) (r₁ : ℤ) dThreshold σ₁ g p₁).vCorner =
        sortedBlindedCorners
          (permutedBlindComparison (e₂ : ℤ) (r₂ : ℤ) dThreshold σ₂ g p₂).vCorner :=
    congrArg (fun bc => sortedBlindedCorners bc.vCorner) hc₂'
  have he₁_pos : (0 : ℤ) < (e₁ : ℤ) := by exact_mod_cast e₁.pos
  have he₂_pos : (0 : ℤ) < (e₂ : ℤ) := by exact_mod_cast e₂.pos
  have hw_pos : 0 < g.width := g.width_pos
  have hh_pos : 0 < g.height := g.height_pos
  have hs1 := sortedBlindedCorners_perm he₁_pos (r₁ : ℤ) g p₁ σ₁
  have hs2 := sortedBlindedCorners_perm he₂_pos (r₂ : ℤ) g p₂ σ₂
  have ha1 : |g.cornerSqDist p₁ .ll - g.cornerSqDist p₁ .rl| = g.width ^ 2 := by
    simp only [p₁, RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_rl]
    rw [g.width_eq_sub, show ((g.xMin - g.xMin) ^ 2 + (g.yMin - g.yMin) ^ 2 -
        ((g.xMax - g.xMin) ^ 2 + (g.yMin - g.yMin) ^ 2)) = -((g.xMax - g.xMin) ^ 2) by ring,
      abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hb1 : |g.cornerSqDist p₁ .ll - g.cornerSqDist p₁ .lu| = g.height ^ 2 := by
    simp only [p₁, RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_lu]
    rw [g.height_eq_sub, show ((g.xMin - g.xMin) ^ 2 + (g.yMin - g.yMin) ^ 2 -
        ((g.xMin - g.xMin) ^ 2 + (g.yMax - g.yMin) ^ 2)) = -((g.yMax - g.yMin) ^ 2) by ring,
      abs_neg, abs_of_nonneg (sq_nonneg _)]
  have ha2 : |g.cornerSqDist p₂ .ll - g.cornerSqDist p₂ .rl| = g.width ^ 2 + 2 * g.width := by
    simp only [p₂, RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_rl]
    rw [g.width_eq_sub, show ((g.xMin - (g.xMin - 1)) ^ 2 + (g.yMin - g.yMin) ^ 2 -
        ((g.xMax - (g.xMin - 1)) ^ 2 + (g.yMin - g.yMin) ^ 2)) =
        -((g.xMax - g.xMin) ^ 2 + 2 * (g.xMax - g.xMin)) by ring,
      abs_neg, abs_of_nonneg (by have := g.width_eq_sub; nlinarith)]
  have hb2 : |g.cornerSqDist p₂ .ll - g.cornerSqDist p₂ .lu| = g.height ^ 2 := by
    simp only [p₂, RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_lu]
    rw [g.height_eq_sub, show ((g.xMin - (g.xMin - 1)) ^ 2 + (g.yMin - g.yMin) ^ 2 -
        ((g.xMin - (g.xMin - 1)) ^ 2 + (g.yMax - g.yMin) ^ 2)) = -((g.yMax - g.yMin) ^ 2) by ring,
      abs_neg, abs_of_nonneg (sq_nonneg _)]
  change sortedBlindedCorners (fun c => blind (e₁ : ℤ) (r₁ : ℤ) (g.cornerSqDist p₁ (σ₁ c))) =
      sortedBlindedCorners (fun c => blind (e₂ : ℤ) (r₂ : ℤ) (g.cornerSqDist p₂ (σ₂ c)))
    at hsort_eq
  rw [hs1, hs2, ha1, hb1, ha2, hb2] at hsort_eq
  simp only [List.cons.injEq, and_true] at hsort_eq
  rcases hsort_eq with ⟨h0, h1, h2, _⟩
  have hd1 : (e₁ : ℤ) * min (g.width ^ 2) (g.height ^ 2) =
      (e₂ : ℤ) * min (g.width ^ 2 + 2 * g.width) (g.height ^ 2) := by linarith
  have hd2 : (e₁ : ℤ) * max (g.width ^ 2) (g.height ^ 2) =
      (e₂ : ℤ) * max (g.width ^ 2 + 2 * g.width) (g.height ^ 2) := by linarith
  rcases le_total (g.width ^ 2) (g.height ^ 2) with hwh1 | hwh1 <;>
    rcases le_total (g.width ^ 2 + 2 * g.width) (g.height ^ 2) with hwh2 | hwh2
  · rw [min_eq_left hwh1, min_eq_left hwh2] at hd1
    rw [max_eq_right hwh1, max_eq_right hwh2] at hd2
    have he_eq : (e₁ : ℤ) = (e₂ : ℤ) := mul_right_cancel₀ (by positivity) hd2
    rw [he_eq] at hd1
    have hsq : g.width ^ 2 = g.width ^ 2 + 2 * g.width := mul_left_cancel₀ (ne_of_gt he₂_pos) hd1
    linarith
  · rw [min_eq_left hwh1, min_eq_right hwh2] at hd1
    rw [max_eq_right hwh1, max_eq_left hwh2] at hd2
    have hprod : ((e₁ : ℤ) * g.width) ^ 2 * g.height ^ 2 =
        ((e₂ : ℤ) ^ 2 * (g.width ^ 2 + 2 * g.width)) * g.height ^ 2 := by
      calc ((e₁ : ℤ) * g.width) ^ 2 * g.height ^ 2
          = ((e₁ : ℤ) * g.width ^ 2) * ((e₁ : ℤ) * g.height ^ 2) := by ring
        _ = ((e₂ : ℤ) * g.height ^ 2) * ((e₂ : ℤ) * (g.width ^ 2 + 2 * g.width)) := by
            rw [hd1, hd2]
        _ = ((e₂ : ℤ) ^ 2 * (g.width ^ 2 + 2 * g.width)) * g.height ^ 2 := by ring
    have hsqZ : ((e₁ : ℤ) * g.width) ^ 2 = (e₂ : ℤ) ^ 2 * (g.width ^ 2 + 2 * g.width) :=
      mul_right_cancel₀ (by positivity) hprod
    have hsqN : (e₁.val * g.width.natAbs) ^ 2 =
        e₂.val ^ 2 * (g.width.natAbs ^ 2 + 2 * g.width.natAbs) := by
      zify
      simpa only [abs_of_pos hw_pos] using hsqZ
    exact nat_sq_mul_eq_sq_mul_add_two_false e₂.pos (Int.natAbs_pos.mpr (ne_of_gt hw_pos)) hsqN
  · rw [min_eq_right hwh1, min_eq_left hwh2] at hd1
    nlinarith
  · rw [min_eq_right hwh1, min_eq_right hwh2] at hd1
    rw [max_eq_left hwh1, max_eq_left hwh2] at hd2
    have he_eq : (e₁ : ℤ) = (e₂ : ℤ) := mul_right_cancel₀ (by positivity) hd1
    rw [he_eq] at hd2
    have hsq : g.width ^ 2 = g.width ^ 2 + 2 * g.width := mul_left_cancel₀ (ne_of_gt he₂_pos) hd2
    linarith

/-- Enhanced pRide blinding fails `PerfectlySecret` for EVERY rectangular grid `g`, EVERY
threshold `dThreshold`, and EVERY positive blinding/permutation distribution `blindDist`. -/
theorem pRideBlindingEncScheme_not_perfectlySecret (g : RectGrid) (dThreshold : ℤ)
    (blindDist : PMF ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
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

/-- Party private coins for the 3-party enhanced pRide protocol over `he : SHE PK SK CT`:
- Party `0` (Rider): valid SHE key pair `{ kp : PK × SK // he.validKeyPair kp.1 kp.2 = true }`
  (`main.tex:347-348`)
- Party `1` (Driver): `Unit`
- Party `2` (SP): positive blinding pair `(e, r) : ℕ+ × ℕ+` and corner permutation
  `σ : Equiv.Perm Corner` (`main.tex:408-420, 529, 592-594`). -/
@[expose, reducible] def PRideCoins {PK SK CT : Type} (he : SHE PK SK CT) : Fin 3 → Type
  | ⟨0, _⟩ => { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true }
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

/-- 4-round communication schedule for enhanced pRide private comparison using SHE ciphertexts
(`main.tex:347-427`):
1. Rider (`0`) → SP (`2`): `(pk, Enc_pk(riderLoc), Enc_pk(D'))` (Steps 4 & 15)
2. SP (`2`) → Driver (`1`): `pk` (Step 6)
3. Driver (`1`) → SP (`2`): `(Enc_pk(driverLoc), fun c => Enc_pk(D_c))` (Steps 7 & 12)
4. SP (`2`) → Rider (`0`): `(ct_δ, (ct_V', fun c => ct_V_{σ c}))` computed homomorphically by SP
   (Steps 8 & 16). -/
@[expose, reducible] def pRideSchedule (PK CT : Type) : Schedule 3 noOracleSpec :=
  [.message 0 2 (PK × (CT × CT) × CT),
   .message 2 1 PK,
   .message 1 2 ((CT × CT) × (Corner → CT)),
   .message 2 0 (CT × (CT × (Corner → CT)))]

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

/-- The 3-party enhanced pRide private comparison protocol in `Cslib.Crypto.Protocols.MPC` over
an arbitrary `he : SHE PK SK CT`, parameterized by a Rider key-pair sampler `sampleKey` and an SP
coin sampler `sampleBlind : ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)`. All rider and driver
locations and distances transmitted to the SP are SHE-encrypted under `pk`. -/
@[expose] def pRideProtocol (g : RectGrid) {PK SK CT : Type} (he : SHE PK SK CT)
    (sampleKey : Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    Protocol 3 noOracleSpec (pRideSchedule PK CT) PRideIn (PRideCoins he) PRideOut where
  sampleCoins
    | ⟨0, _⟩ => sampleKey
    | ⟨1, _⟩ => pure ()
    | ⟨2, _⟩ => sampleBlind
  steps :=
    .message (sender := 0) (receiver := 2) (Msg := PK × (CT × CT) × CT)
      (fun st =>
        let pk := st.2.1.1
        let riderLoc := st.1.1
        let dThreshold := st.1.2
        (pk, (he.enc pk riderLoc.1, he.enc pk riderLoc.2), he.enc pk dThreshold))
      (.message (sender := 2) (receiver := 1) (Msg := PK)
        (fun st => (st.2 rfl).1)
        (.message (sender := 1) (receiver := 2) (Msg := (CT × CT) × (Corner → CT))
          (fun st =>
            let driverLoc := st.1.1.1
            let pk := st.2 rfl
            ((he.enc pk driverLoc.1, he.enc pk driverLoc.2),
             fun c => he.enc pk (g.cornerSqDist driverLoc c)))
          (.message (sender := 2) (receiver := 0) (Msg := CT × (CT × (Corner → CT)))
            (fun st =>
              let coins : (ℕ+ × ℕ+) × Equiv.Perm Corner := st.1.1.1.2
              let msg1 : PK × (CT × CT) × CT := st.1.1.2 rfl
              let pk := msg1.1
              let ctRiderLoc := msg1.2.1
              let ctDThreshold := msg1.2.2
              let msg3 : (CT × CT) × (Corner → CT) := st.2 rfl
              let ctDriverLoc := msg3.1
              let ctCorners := msg3.2
              let e : ℤ := (coins.1.1 : ℤ)
              let r : ℤ := (coins.1.2 : ℤ)
              let σ := coins.2
              (he.sqDistCT pk ctRiderLoc ctDriverLoc,
               (he.blindCT pk e r ctDThreshold,
                fun c => he.blindCT pk e r (ctCorners (σ c)))))
            (.done (fun
              | ⟨0, _⟩, st =>
                  let sk := st.1.1.1.1.2.1.2
                  let msg4 : CT × (CT × (Corner → CT)) := st.2 rfl
                  let δ := he.dec sk msg4.1
                  let bc : BlindedComparison :=
                    ⟨he.dec sk msg4.2.1, fun c => he.dec sk (msg4.2.2 c)⟩
                  (δ, privateCompare bc)
              | ⟨1, _⟩, _ => ()
              | ⟨2, _⟩, _ => ())))))

/-- Helper constructing a 3-party input tuple `(riderLoc, dThreshold)` / `driverLoc` / `()`. -/
@[expose] def mkPRideInput (riderLoc : ℤ × ℤ) (dThreshold : ℤ) (driverLoc : ℤ × ℤ) :
    (i : Fin 3) → PRideIn i
  | ⟨0, _⟩ => (riderLoc, dThreshold)
  | ⟨1, _⟩ => driverLoc
  | ⟨2, _⟩ => ()

/-- Extract and decrypt the blinded comparison payload from the semi-honest rider's (`party 0`)
view using the rider's secret key `sk = v.coins.1.2`. -/
@[expose] def riderBlindedPayload {PK SK CT : Type} (he : SHE PK SK CT)
    (v : PartyView PRideIn (PRideCoins he) (pRideSchedule PK CT) 0) : BlindedComparison :=
  let sk := v.coins.1.2
  let msg4 := v.received.2.2.2.1 rfl
  ⟨he.dec sk msg4.2.1, fun c => he.dec sk (msg4.2.2 c)⟩

private lemma pRideProtocol_steps_evalWith (g : RectGrid) {PK SK CT : Type} (he : SHE PK SK CT)
    (sampleKey : Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (x : (i : Fin 3) → PRideIn i) (r : (i : Fin 3) → PRideCoins he i) :
    (pRideProtocol g he sampleKey sampleBlind).steps.evalWith noOracleWorld
        (fun i => (x i, r i)) =
      PMF.pure (fun i =>
        let pk := (r 0).1.1
        let msg1 : PK × (CT × CT) × CT :=
          (pk, (he.enc pk (x 0).1.1, he.enc pk (x 0).1.2), he.enc pk (x 0).2)
        let msg3 : (CT × CT) × (Corner → CT) :=
          ((he.enc pk (x 1).1, he.enc pk (x 1).2), fun c => he.enc pk (g.cornerSqDist (x 1) c))
        let msg4 : CT × (CT × (Corner → CT)) :=
          (he.sqDistCT pk msg1.2.1 msg3.1,
            (he.blindCT pk ((r 2).1.1 : ℤ) ((r 2).1.2 : ℤ) msg1.2.2,
             fun c => he.blindCT pk ((r 2).1.1 : ℤ) ((r 2).1.2 : ℤ) (msg3.2 ((r 2).2 c))))
        (Round.deliverMessage msg1 i,
          (Round.deliverMessage pk i,
            (Round.deliverMessage msg3 i,
              (Round.deliverMessage msg4 i, ()))))) := by
  change (Steps.message _ (Steps.message _ (Steps.message _
    (Steps.message _ (Steps.done _))))).evalWith _ _ = _
  rw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_message,
      Steps.evalWith_message, Steps.evalWith_done,
      PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  rfl

private lemma riderDec_eq_permutedBlindComparison {PK SK CT : Type} (he : SHE PK SK CT)
    (hhe : he.Sound) (g : RectGrid) (x : (i : Fin 3) → PRideIn i)
    (r : (i : Fin 3) → PRideCoins he i) :
    let pk := (r 0).1.1
    let sk := (r 0).1.2
    let e : ℤ := ((r 2).1.1 : ℤ)
    let rBlind : ℤ := ((r 2).1.2 : ℤ)
    let σ := (r 2).2
    let bc := permutedBlindComparison e rBlind (x 0).2 σ g (x 1)
    he.dec sk (he.sqDistCT pk (he.enc pk (x 0).1.1, he.enc pk (x 0).1.2)
        (he.enc pk (x 1).1, he.enc pk (x 1).2)) = sqDist (x 0).1 (x 1) ∧
    he.dec sk (he.blindCT pk e rBlind (he.enc pk (x 0).2)) = bc.vThreshold ∧
    (fun c => he.dec sk (he.blindCT pk e rBlind (he.enc pk (g.cornerSqDist (x 1) (σ c))))) =
      bc.vCorner := by
  have hkp : he.validKeyPair (r 0).1.1 (r 0).1.2 = true := (r 0).2
  refine ⟨?_, ?_, ?_⟩
  · exact he.dec_sqDistCT hhe hkp (x 0).1 (x 1)
  · exact he.toAffineHE.dec_blindCT hhe.1 hkp ((r 2).1.1 : ℤ) ((r 2).1.2 : ℤ) (x 0).2
  · funext c
    exact he.toAffineHE.dec_blindCT hhe.1 hkp ((r 2).1.1 : ℤ) ((r 2).1.2 : ℤ)
      (g.cornerSqDist (x 1) ((r 2).2 c))

/-- **Protocol Correctness**: for every sound `SHE` scheme `he`, every supported execution of
`pRideProtocol g he sampleKey sampleBlind` computes the exact ideal functionality output
`pRideOutputs g x`. -/
theorem pRideProtocol_correct (g : RectGrid) {PK SK CT : Type} (he : SHE PK SK CT)
    (hhe : he.Sound)
    (sampleKey : Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (x : (i : Fin 3) → PRideIn i)
    {res : ((i : Fin 3) → PartyView PRideIn (PRideCoins he) (pRideSchedule PK CT) i) ×
           ((i : Fin 3) → PRideOut i)}
    (hres : res ∈ ((pRideProtocol g he sampleKey sampleBlind).evalWith noOracleWorld x).support) :
    res.2 = pRideOutputs g x := by
  simp only [Protocol.evalWith_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨r, _, recv, hrecv, rfl⟩
  rw [pRideProtocol_steps_evalWith, PMF.mem_support_pure_iff] at hrecv
  subst hrecv
  funext i
  fin_cases i
  · obtain ⟨hδ, hVT, hVC⟩ := riderDec_eq_permutedBlindComparison he hhe g x r
    dsimp only [Protocol.outputOfView, pRideProtocol, Steps.outputAt, Round.deliverMessage,
      pRideOutputs]
    erw [hδ, hVT, hVC]
    have hePos : (0 : ℤ) < ((r 2).1.1 : ℤ) := by exact_mod_cast (r 2).1.1.pos
    have hpc := privateCompare_permutedBlindComparison hePos ((r 2).1.2 : ℤ) (x 0).2 (r 2).2 g (x 1)
    exact congrArg (sqDist (x 0).1 (x 1), ·) hpc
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
GCD unblinding attack on the rider's decrypted view: recovers
`eHat = recoverEFromSorted fW fH bc.vCorner` and `rHat = recoverR eHat dThreshold bc.vThreshold`,
then tests whether the sorted blinded corner distances equal the blinding of `[18, 58, 90, 130]`.
-/
@[expose] def pRideAttackDistinguisher {PK SK CT : Type} (he : SHE PK SK CT) :
    (((i : ({0} : Finset (Fin 3))) →
        PartyView PRideIn (PRideCoins he) (pRideSchedule PK CT) i) ×
      ((i : Fin 3) → PRideOut i)) → Cslib.ProbComp Bool := fun res =>
  let v := res.1 ⟨0, Finset.mem_singleton_self 0⟩
  let dThreshold : ℤ := v.input.2
  let bc := riderBlindedPayload he v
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

private lemma real_game_driver1 (dThreshold : ℤ) {PK SK CT : Type} (he : SHE PK SK CT)
    (hhe : he.Sound)
    (sampleKey : Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    ((pRideProtocol attackGrid he sampleKey sampleBlind).realJoint noOracleWorld {0}
        (mkPRideInput attackRiderLoc dThreshold attackDriver1)).bind
      (fun r => Cslib.ProbComp.eval (pRideAttackDistinguisher he r)) = PMF.pure true := by
  rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.bind_bind]
  have hconst : ∀ coins : (i : Fin 3) → PRideCoins he i,
      ((((pRideProtocol attackGrid he sampleKey sampleBlind).steps.evalWith noOracleWorld
          (fun i => (mkPRideInput attackRiderLoc dThreshold attackDriver1 i, coins i))).map
          fun recv =>
            let views : (i : Fin 3) → PartyView PRideIn (PRideCoins he) (pRideSchedule PK CT) i :=
              fun i => ⟨mkPRideInput attackRiderLoc dThreshold attackDriver1 i, coins i, recv i⟩
            (views, fun i =>
              (pRideProtocol attackGrid he sampleKey sampleBlind).outputOfView i (views i))).map
          (Prod.map ({0} : Finset (Fin 3)).restrict id)).bind
        (fun r => Cslib.ProbComp.eval (pRideAttackDistinguisher he r)) = PMF.pure true := by
    intro coins
    rw [pRideProtocol_steps_evalWith, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    simp only [pRideAttackDistinguisher, Cslib.ProbComp.eval_pure]
    dsimp only [Prod.map, Function.id_def, Finset.restrict, riderBlindedPayload,
      Round.deliverMessage, mkPRideInput]
    obtain ⟨_, hVT, hVC⟩ := riderDec_eq_permutedBlindComparison he hhe attackGrid
      (mkPRideInput attackRiderLoc dThreshold attackDriver1) coins
    dsimp only [mkPRideInput] at hVT hVC
    refine congrArg PMF.pure (decide_eq_true ?_)
    rw [hVT, hVC]
    exact attack_accepts_driver1 dThreshold (coins 2).1.1 (coins 2).1.2 (coins 2).2
  simp_rw [hconst]
  exact PMF.bind_const _ _

private lemma real_game_driver2 (dThreshold : ℤ) {PK SK CT : Type} (he : SHE PK SK CT)
    (hhe : he.Sound)
    (sampleKey : Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    ((pRideProtocol attackGrid he sampleKey sampleBlind).realJoint noOracleWorld {0}
        (mkPRideInput attackRiderLoc dThreshold attackDriver2)).bind
      (fun r => Cslib.ProbComp.eval (pRideAttackDistinguisher he r)) = PMF.pure false := by
  rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.bind_bind]
  have hconst : ∀ coins : (i : Fin 3) → PRideCoins he i,
      ((((pRideProtocol attackGrid he sampleKey sampleBlind).steps.evalWith noOracleWorld
          (fun i => (mkPRideInput attackRiderLoc dThreshold attackDriver2 i, coins i))).map
          fun recv =>
            let views : (i : Fin 3) → PartyView PRideIn (PRideCoins he) (pRideSchedule PK CT) i :=
              fun i => ⟨mkPRideInput attackRiderLoc dThreshold attackDriver2 i, coins i, recv i⟩
            (views, fun i =>
              (pRideProtocol attackGrid he sampleKey sampleBlind).outputOfView i (views i))).map
          (Prod.map ({0} : Finset (Fin 3)).restrict id)).bind
        (fun r => Cslib.ProbComp.eval (pRideAttackDistinguisher he r)) = PMF.pure false := by
    intro coins
    rw [pRideProtocol_steps_evalWith, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    simp only [pRideAttackDistinguisher, Cslib.ProbComp.eval_pure]
    dsimp only [Prod.map, Function.id_def, Finset.restrict, riderBlindedPayload,
      Round.deliverMessage, mkPRideInput]
    obtain ⟨_, hVT, hVC⟩ := riderDec_eq_permutedBlindComparison he hhe attackGrid
      (mkPRideInput attackRiderLoc dThreshold attackDriver2) coins
    dsimp only [mkPRideInput] at hVT hVC
    refine congrArg PMF.pure (decide_eq_false ?_)
    rw [hVT, hVC]
    exact attack_rejects_driver2 dThreshold (coins 2).1.1 (coins 2).1.2 (coins 2).2
  simp_rw [hconst]
  exact PMF.bind_const _ _

private lemma idealJoint_driver1_eq_driver2 (dThreshold : ℤ) {PK SK CT : Type} (he : SHE PK SK CT)
    (S : CoalitionSimulator (pRideSchedule PK CT) PRideIn (PRideCoins he) PRideOut {0}) :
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
for EVERY threshold `dThreshold : ℤ`, EVERY sound SHE scheme `he : SHE PK SK CT`, EVERY Rider
key-pair sampler `sampleKey`, EVERY SP blinding & corner-permutation sampler
`sampleBlind : ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)`, and EVERY (even computationally
unbounded!) `CoalitionSimulator S` for the semi-honest rider `{0}`, the sum of distinguishing
advantages of `pRideAttackDistinguisher he` on the two identically-leaking inputs `x₁, x₂` is at
least `1`. -/
theorem pRide_semiHonest_advantage_sum_ge_one (dThreshold : ℤ) {PK SK CT : Type}
    (he : SHE PK SK CT) (hhe : he.Sound)
    (sampleKey : Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (S : CoalitionSimulator (pRideSchedule PK CT) PRideIn (PRideCoins he) PRideOut {0}) :
    (1 : ℝ≥0) ≤
      semiHonestAdvantage (pRideProtocol attackGrid he sampleKey sampleBlind) noOracleWorld
        (pRideFunctionality attackGrid) {0} S
        (mkPRideInput attackRiderLoc dThreshold attackDriver1) (pRideAttackDistinguisher he) +
      semiHonestAdvantage (pRideProtocol attackGrid he sampleKey sampleBlind) noOracleWorld
        (pRideFunctionality attackGrid) {0} S
        (mkPRideInput attackRiderLoc dThreshold attackDriver2) (pRideAttackDistinguisher he) := by
  unfold semiHonestAdvantage
  rw [real_game_driver1 dThreshold he hhe sampleKey sampleBlind,
      real_game_driver2 dThreshold he hhe sampleKey sampleBlind,
      idealJoint_driver1_eq_driver2 dThreshold he S]
  set G_ideal := Cslib.ProbComp.eval
    (idealJoint (pRideFunctionality attackGrid) {0} S
      (mkPRideInput attackRiderLoc dThreshold attackDriver2) >>= pRideAttackDistinguisher he)
  have h1 : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
    simp [Game.advantage_pure_false, Game.succProbability]
  calc (1 : ℝ≥0)
      = Game.advantage (PMF.pure true) (PMF.pure false) := h1.symm
    _ ≤ Game.advantage (PMF.pure true) G_ideal + Game.advantage G_ideal (PMF.pure false) :=
        Game.advantage_triangle _ _ _
    _ = Game.advantage G_ideal (PMF.pure true) + Game.advantage G_ideal (PMF.pure false) := by
        rw [Game.advantage_comm (PMF.pure true) G_ideal]

/-- Universal `≥ 1/2` semi-honest distinguishing advantage lower bound against EVERY simulator `S`,
EVERY sound `SHE`, EVERY Rider key-pair sampler `sampleKey`, and EVERY SP blinding/permutation
distribution `sampleBlind`. -/
theorem pRide_semiHonest_advantage_ge_half (dThreshold : ℤ) {PK SK CT : Type}
    (he : SHE PK SK CT) (hhe : he.Sound)
    (sampleKey : Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (S : CoalitionSimulator (pRideSchedule PK CT) PRideIn (PRideCoins he) PRideOut {0}) :
    (1 / 2 : ℝ≥0) ≤
      max
        (semiHonestAdvantage (pRideProtocol attackGrid he sampleKey sampleBlind) noOracleWorld
          (pRideFunctionality attackGrid) {0} S
          (mkPRideInput attackRiderLoc dThreshold attackDriver1) (pRideAttackDistinguisher he))
        (semiHonestAdvantage (pRideProtocol attackGrid he sampleKey sampleBlind) noOracleWorld
          (pRideFunctionality attackGrid) {0} S
          (mkPRideInput attackRiderLoc dThreshold attackDriver2)
          (pRideAttackDistinguisher he)) := by
  have hsum := pRide_semiHonest_advantage_sum_ge_one dThreshold he hhe sampleKey sampleBlind S
  set a := semiHonestAdvantage (pRideProtocol attackGrid he sampleKey sampleBlind) noOracleWorld
    (pRideFunctionality attackGrid) {0} S
    (mkPRideInput attackRiderLoc dThreshold attackDriver1) (pRideAttackDistinguisher he)
  set b := semiHonestAdvantage (pRideProtocol attackGrid he sampleKey sampleBlind) noOracleWorld
    (pRideFunctionality attackGrid) {0} S
    (mkPRideInput attackRiderLoc dThreshold attackDriver2) (pRideAttackDistinguisher he)
  have hR : (1 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hsum
  have hmax : (1 / 2 : ℝ) ≤ max (a : ℝ) (b : ℝ) := by
    rcases le_total (a : ℝ) (b : ℝ) with hab | hba
    · rw [max_eq_right hab]; linarith
    · rw [max_eq_left hba]; linarith
  exact_mod_cast hmax

/-- Enhanced pRide is NOT 1-private (`PerfectSemiHonestPrivateLe 1`) against a semi-honest rider
for ANY sound `SHE`, ANY key sampler `sampleKey`, and ANY SP blinding/permutation distribution. -/
theorem pRide_not_perfectSemiHonestPrivateLe_one {PK SK CT : Type}
    (he : SHE PK SK CT) (hhe : he.Sound)
    (sampleKey : Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    ¬ ∃ S, PerfectSemiHonestPrivateLe 1 (pRideProtocol attackGrid he sampleKey sampleBlind)
      noOracleWorld (pRideFunctionality attackGrid) S := by
  rintro ⟨S, hpriv⟩
  have hsum := pRide_semiHonest_advantage_sum_ge_one 200 he hhe sampleKey sampleBlind (S {0})
  have h1 := hpriv.semiHonestAdvantage_eq_zero (I := {0}) (by simp)
    (mkPRideInput attackRiderLoc 200 attackDriver1) (pRideAttackDistinguisher he)
  have h2 := hpriv.semiHonestAdvantage_eq_zero (I := {0}) (by simp)
    (mkPRideInput attackRiderLoc 200 attackDriver2) (pRideAttackDistinguisher he)
  rw [h1, h2, add_zero] at hsum
  exact absurd hsum (by norm_num)

/-- Enhanced pRide is NOT perfectly semi-honest private for ANY sound `SHE`, ANY key sampler
`sampleKey`, and ANY SP blinding/permutation distribution. -/
theorem pRide_not_perfectSemiHonestPrivate {PK SK CT : Type}
    (he : SHE PK SK CT) (hhe : he.Sound)
    (sampleKey : Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)) :
    ¬ ∃ S, PerfectSemiHonestPrivate (pRideProtocol attackGrid he sampleKey sampleBlind)
      noOracleWorld (pRideFunctionality attackGrid) S := by
  rintro ⟨S, hpriv⟩
  exact pRide_not_perfectSemiHonestPrivateLe_one he hhe sampleKey sampleBlind ⟨S, hpriv.le 1⟩

/-- **Asymptotic Security Break (`¬ Negligible`)**: for ANY sound `SHE`, ANY family of Rider
key-pair samplers `sampleKey`, ANY family of SP blinding/permutation samplers `sampleBlind : ℕ →
ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner)` (e.g. uniform on `[1, 2^n]² × S₄`, generalizing
`[1, 2^24]` in `main.tex:711`), and ANY family of unbounded simulators `S`, the worst-case
semi-honest advantage is bounded below by `1/2` and therefore NOT `Negligible`. -/
theorem pRide_advantage_not_negligible (dThreshold : ℤ) {PK SK CT : Type}
    (he : SHE PK SK CT) (hhe : he.Sound)
    (sampleKey : ℕ → Cslib.ProbComp { kp : PK × SK // he.validKeyPair kp.1 kp.2 = true })
    (sampleBlind : ℕ → Cslib.ProbComp ((ℕ+ × ℕ+) × Equiv.Perm Corner))
    (S : ℕ → CoalitionSimulator (pRideSchedule PK CT) PRideIn (PRideCoins he) PRideOut {0}) :
    ¬ Negligible (fun n =>
      max
        (semiHonestAdvantage (pRideProtocol attackGrid he (sampleKey n) (sampleBlind n))
          noOracleWorld (pRideFunctionality attackGrid) {0} (S n)
          (mkPRideInput attackRiderLoc dThreshold attackDriver1) (pRideAttackDistinguisher he))
        (semiHonestAdvantage (pRideProtocol attackGrid he (sampleKey n) (sampleBlind n))
          noOracleWorld (pRideFunctionality attackGrid) {0} (S n)
          (mkPRideInput attackRiderLoc dThreshold attackDriver2)
          (pRideAttackDistinguisher he))) := by
  intro hneg
  rw [negligible_iff] at hneg
  obtain ⟨m, hm⟩ := hneg 0 (1 / 2) (by norm_num)
  have hlt := hm m le_rfl
  have hge := pRide_semiHonest_advantage_ge_half dThreshold he hhe
    (sampleKey m) (sampleBlind m) (S m)
  simp only [pow_zero, one_mul] at hlt
  exact not_lt_of_ge hge hlt

/-! ### Part 3: Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint non-degenerate intended-domain witness verifying all components of the enhanced pRide
protocol (including sound `SHE.polyEvalInst` and non-trivial corner permutation `σ`) and our
complete harvesting attack simultaneously on non-square grid `[0, 10] × [0, 12]`, rider `(-1, 1)`
in adjacent West cell `(-1, 0)`, driver `(3, 3)` in cell `(0, 0)`, and positive blinding
parameters `(e, r) = (17, 43)`. -/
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
    let σ : Equiv.Perm Corner := Equiv.swap .ll .ru
    let bc := blindComparison e r dThreshold g p
    let pbc := permutedBlindComparison e r dThreshold σ g p
    SHE.polyEvalInst.Sound ∧
    SHE.polyEvalInst.validKeyPair 5 5 = true ∧
    sys.width ≠ sys.height ∧
    driverCell ∈ GridSystem.adjacentCells riderCell ∧
    (sys.cell riderCell).ContainsStrict riderLoc ∧
    g.ContainsStrict p ∧
    0 < e ∧ 0 < r ∧
    privateCompare pbc = true ∧
    recoverE g bc = 17 ∧
    recoverR (recoverE g bc) dThreshold bc.vThreshold = 43 ∧
    reconstructPoint g (g.cornerSqDist p .ll) (g.cornerSqDist p .lu) (g.cornerSqDist p .rl) = p ∧
    (rectReflections g p).card = 4 ∧
    (candidatesInCells sys (GridSystem.adjacentCells riderCell)
      [g.cornerSqDist p .ll, g.cornerSqDist p .lu,
       g.cornerSqDist p .rl, g.cornerSqDist p .ru]).card = 16 ∧
    p ∈ harvestLocations sys riderCell riderLoc dThreshold (sqDist riderLoc p) pbc := by
  refine ⟨SHE.polyEvalInst_sound, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩, by decide, by decide,
    ?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [privateCompare_permutedBlindComparison (by omega : (0 : ℤ) < 17)]
    decide
  · exact card_sr1_candidates_eq_sixteen (sys := attackGridSystem) (by decide) (-1, 0) (0, 0)
      attackDriver1 ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) rfl
  · exact mem_harvestLocations_self attackGridSystem (by decide) attackRiderLoc attackDriver1
      (by omega : (0 : ℤ) < 17) 43 200 (Equiv.swap .ll .ru) (by decide)

end Papers.arxiv_2210_13263
