module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahina, Shwetha U, Poorna, Supriya, Rama
   Moorthy H, Dr. Vasudeva, "Securing the data in cloud using Algebra Homomorphic Encryption
   scheme based on updated Elgamal(AHEE)", arXiv:2202.00250, https://arxiv.org/abs/2202.00250.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00250.Correctness
public import CslibFrontier.Crypto.Computational.ElGamal

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-!
# Security Refutations and Prime-Order Subgroup Repair (`arXiv:2202.00250`)

This module formally audits the security claims of `arXiv:2202.00250` (Section 3, `paper.md:127`:
*"The security in AHEE is the highest level of security. This algorithm is proved to be secure
because it is able to prevent from plaintext attack because of the random number k in the
E1()"*; Section 4, `paper.md:139`: *"...uses the random number of k in Eg() which makes AHEE
able to resist plaintext attack"*).

All four attacks below are proved unconditionally under standard Lean axioms on genuine
`AHEEGroup` / `AHEEKey` and `Cslib.Crypto.Protocols.ExplicitCoinPKE` carriers:

1. **Zero-plaintext chosen-plaintext attack (all primes `p`)**:
   `b = 0 ↔ M ≡ 0 (mod p)` holds identically for every choice of `r` and `k`
   (`encryptEg_snd_eq_zero_iff`). A trivial deterministic adversary testing `ct.2 ≠ 0` —
   without even inspecting the public key — achieves exact advantage `1` in both
   `ExplicitCoinPKE.indCpaAdvantage` and two-stage `ExplicitCoinPKE.cpaAdvantage`
   (`zeroPlaintext_indCpaAdvantage_eq_one`, `zeroPlaintext_cpaAdvantage_eq_one`).
2. **Quadratic-residuosity (Legendre-symbol) chosen-plaintext attack on nonzero plaintexts
   (all odd primes `p > 2`)**:
   Because Figure 2 Step 3 selects a primitive root `g` of `GF(p)` (order `p - 1`, which is even
   for `p > 2`), `g ^ (p / 2) = -1` (`g_pow_half_eq_neg_one`), leaking `M ^ (p / 2)` — and hence
   whether `M` is a square in `GF(p)` — directly from `(y, a, b)` (`euler_encryptEg_leak`,
   `isSquare_encryptEg_leak`). A deterministic adversary distinguishes the two nonzero plaintexts
   `1` and `g` with exact advantage `1` in both `indCpaAdvantage` and two-stage `cpaAdvantage`
   (`legendre_indCpaAdvantage_eq_one`, `legendre_cpaAdvantage_eq_one`).
3. **Same-randomness plaintext recovery (Section 4, `paper.md:139`)**:
   Reusing `k` to obtain additive homomorphism exposes `M₂ = b₂ * b₁⁻¹ * M₁` in `ZMod p` from a
   single known nonzero plaintext `M₁` (`sameRand_plaintext_recovery`).
4. **Known-plaintext modulus factorization of `E₁` (Figure 2, Step 5.1, `paper.md:116`)**:
   For `M < p` and `0 < r < q`, `Nat.gcd (E₁(M; r) - M) N = p` recovers both confidential primes
   `p` and `q` directly (`e1_knownPlaintext_recovers_p`, `e1_knownPlaintext_recovers_q`).
5. **Honest-but-curious cloud server attack (Section 4, `paper.md:141-155`)**:
   A server possessing its own decryption key peels off the outer layer of `cloudStoragePKE`,
   recovering zero-plaintext and quadratic-residuosity leaks (`cloudStorage_serverView_leaks`).
6. **Positive repair on prime-order Schnorr subgroups**:
   Restricting AHEE's `E_g` layer to `Cslib.Crypto.schnorrGroups` eliminates both `M = 0` and
   the even-order Legendre subgroup, inheriting DDH-based IND-CPA security via
   `Cslib.Crypto.PrimeOrderGroupFamily.DDH.elGamalIdealINDCPA`
   (`schnorr_elGamal_idealINDCPA_of_ddh`).

## Main definitions

- `Papers.arxiv_2202_00250.zeroPlaintextDistinguisher` / `zeroPlaintextTwoStageAdversary`:
  deterministic CPA distinguishers separating `M = 0` from `M = 1`.
- `Papers.arxiv_2202_00250.eulerMask`: computable Legendre parity mask from `(y, a)`.
- `Papers.arxiv_2202_00250.legendreDistinguisher` / `legendreTwoStageAdversary`:
  deterministic CPA distinguishers separating nonzero plaintexts `1` and `g`.

## Main results

- `Papers.arxiv_2202_00250.AHEEGroup.zeroPlaintext_indCpaAdvantage_eq_one`: advantage `1` on
  `(0, 1)`.
- `Papers.arxiv_2202_00250.AHEEGroup.zeroPlaintext_cpaAdvantage_eq_one`: two-stage CPA
  advantage `1`.
- `Papers.arxiv_2202_00250.AHEEGroup.legendre_indCpaAdvantage_eq_one`: advantage `1` on
  nonzero `(1, g)`.
- `Papers.arxiv_2202_00250.AHEEGroup.legendre_cpaAdvantage_eq_one`: two-stage CPA advantage `1`
  on nonzero `(1, g)`.
- `Papers.arxiv_2202_00250.AHEEKey.sameRand_plaintext_recovery`: nonce-reuse recovery.
- `Papers.arxiv_2202_00250.AHEEGroup.e1_knownPlaintext_recovers_p`: factoring `N` from `E₁`.
- `Papers.arxiv_2202_00250.schnorr_elGamal_idealINDCPA_of_ddh`: prime-order subgroup repair.
-/

public section

namespace Papers.arxiv_2202_00250

open Cslib Cslib.Crypto Cslib.Crypto.Protocols

/-! ### Helper Lemma for Pure-Constant `PMF.bind` -/

private theorem pmf_bind_pure_const {α β : Type*} (μ : PMF α) (b : β) :
    (μ.bind fun _ ↦ PMF.pure b) = PMF.pure b := by
  ext y
  rw [PMF.bind_apply, PMF.pure_apply]
  by_cases hy : y = b
  · subst hy
    simp
  · simp [hy]

private theorem game_advantage_pure_false_pure_true :
    Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
  rw [Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-! ### Attack 1: Zero-Plaintext Chosen-Plaintext Attack (All Primes `p`) -/

namespace AHEEKey

/-- **Exact zero-plaintext leakage**: the second AHEE ciphertext component `b` vanishes in `ZMod p`
if and only if the plaintext `M` vanishes modulo `p`, for *every* choice of `r` and `k`. -/
theorem encryptEg_snd_eq_zero_iff (K : AHEEKey) (M r k : ℤ) :
    (K.encryptEg M r k).2 = 0 ↔ (M : ZMod K.p) = 0 := by
  let _ : Fact K.p.Prime := ⟨K.hp⟩
  rw [K.encryptEg_eq_elGamal]
  exact mul_eq_zero.trans (or_iff_right (Units.ne_zero _))

/-- Natural-number form of zero-plaintext leakage: `(E_g(M)).2 = 0 ↔ p ∣ M`. -/
theorem encryptEgNat_snd_eq_zero_iff (K : AHEEKey) (M r k : ℕ) :
    (K.encryptEgNat M r k).2 = 0 ↔ K.p ∣ M := by
  let _ : NeZero K.p := ⟨K.hp.ne_zero⟩
  have hlt : (K.encryptEgNat M r k).2 < K.p := Nat.mod_lt _ K.hp.pos
  have hcast : ((K.encryptEgNat M r k).2 : ZMod K.p) = 0 ↔ (K.encryptEgNat M r k).2 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · intro hdvd
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
    · intro h0
      simp [h0]
  rw [← hcast, K.natCast_encryptEgNat_snd, K.encryptEg_snd_eq_zero_iff, Int.cast_natCast,
    ZMod.natCast_eq_zero_iff]

end AHEEKey

/-- Deterministic zero-plaintext distinguisher: outputs `true` iff the second ciphertext component
is nonzero (does not even inspect the public key `pk`). -/
@[expose]
def zeroPlaintextDistinguisher (p : ℕ) : ZMod p → (ZMod p × ZMod p) → ProbComp Bool :=
  fun _ ct ↦ pure (decide (ct.2 ≠ 0))

/-- Two-stage CPA adversary submitting challenge pair `(0, 1)` and testing `ct.2 ≠ 0`. -/
@[expose]
def zeroPlaintextTwoStageAdversary (p : ℕ) :
    TwoStage (ZMod p) (MessagePair (ZMod p)) (ZMod p × ZMod p) Bool Unit where
  choose _ := pure (⟨0, 1⟩, ())
  guess _ ct := pure (decide (ct.2 ≠ 0))

namespace AHEEGroup

/-- **Refutation of AHEE CPA security (fixed-challenge IND-CPA advantage = 1)**
(refuting Section 3 `paper.md:127` and Section 4 `paper.md:139`): for every `AHEEGroup`, every
key sampler, and every coin sampler, `zeroPlaintextDistinguisher` distinguishes `0` from `1`
with exact advantage `1`. -/
theorem zeroPlaintext_indCpaAdvantage_eq_one (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ)) :
    (G.explicitCoinPKE keySampler coinSampler).indCpaAdvantage 0 1
      (zeroPlaintextDistinguisher G.p) = 1 := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  have hfalse :
      ProbComp.eval ((G.explicitCoinPKE keySampler coinSampler).indCpaGame 0 1 false
        (zeroPlaintextDistinguisher G.p)) = PMF.pure false := by
    simp only [ExplicitCoinPKE.indCpaGame, ExplicitCoinPKE.encrypt,
      G.explicitCoinPKE_keyGen, G.explicitCoinPKE_sampleCoins, G.explicitCoinPKE_encDet,
      zeroPlaintextDistinguisher, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    have hstep : ∀ (x : Fin G.p) (rc : ℕ × ℕ),
        decide (((G.g : ZMod G.p) ^ x.val) ^ rc.2 *
          G.projModP (G.encryptE1 ((0 : ZMod G.p).val : ℤ) (rc.1 : ℤ)) ≠ 0) = false := by
      intro x rc
      rw [G.projModP_encryptE1]
      simp
    simp_rw [hstep, pmf_bind_pure_const]
  have htrue :
      ProbComp.eval ((G.explicitCoinPKE keySampler coinSampler).indCpaGame 0 1 true
        (zeroPlaintextDistinguisher G.p)) = PMF.pure true := by
    simp only [ExplicitCoinPKE.indCpaGame, ExplicitCoinPKE.encrypt,
      G.explicitCoinPKE_keyGen, G.explicitCoinPKE_sampleCoins, G.explicitCoinPKE_encDet,
      zeroPlaintextDistinguisher, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    have hstep : ∀ (x : Fin G.p) (rc : ℕ × ℕ),
        decide (((G.g : ZMod G.p) ^ x.val) ^ rc.2 *
          G.projModP (G.encryptE1 ((1 : ZMod G.p).val : ℤ) (rc.1 : ℤ)) ≠ 0) = true := by
      intro x rc
      rw [G.projModP_encryptE1, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one]
      have hne : ((G.g : ZMod G.p) ^ x.val) ^ rc.2 ≠ 0 :=
        pow_ne_zero rc.2 (pow_ne_zero x.val G.g_cast_ne_zero)
      simp [hne]
    simp_rw [hstep, pmf_bind_pure_const]
  rw [ExplicitCoinPKE.indCpaAdvantage, hfalse, htrue]
  exact game_advantage_pure_false_pure_true

/-- **Refutation of AHEE CPA security (two-stage `cpaAdvantage = 1`)**
(refuting Section 3 `paper.md:127` and Section 4 `paper.md:139`): for every `AHEEGroup`, every
key sampler, and every coin sampler, `zeroPlaintextTwoStageAdversary` achieves exact two-stage
IND-CPA advantage `1`. -/
theorem zeroPlaintext_cpaAdvantage_eq_one (G : AHEEGroup)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ)) :
    (G.explicitCoinPKE keySampler coinSampler).cpaAdvantage
      (zeroPlaintextTwoStageAdversary G.p) = 1 := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  have hfalse :
      ProbComp.eval ((G.explicitCoinPKE keySampler coinSampler).toPKE.cpaExperiment
        (fun _ _ _ ↦ true) (zeroPlaintextTwoStageAdversary G.p) false) = PMF.pure false := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      G.explicitCoinPKE_keyGen, G.explicitCoinPKE_sampleCoins, G.explicitCoinPKE_encDet,
      zeroPlaintextTwoStageAdversary, MessagePair.select_false,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    have hstep : ∀ (x : Fin G.p) (rc : ℕ × ℕ),
        decide (((G.g : ZMod G.p) ^ x.val) ^ rc.2 *
          G.projModP (G.encryptE1 ((0 : ZMod G.p).val : ℤ) (rc.1 : ℤ)) ≠ 0) = false := by
      intro x rc
      rw [G.projModP_encryptE1]
      simp
    simp_rw [hstep, pmf_bind_pure_const]
  have htrue :
      ProbComp.eval ((G.explicitCoinPKE keySampler coinSampler).toPKE.cpaExperiment
        (fun _ _ _ ↦ true) (zeroPlaintextTwoStageAdversary G.p) true) = PMF.pure true := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      G.explicitCoinPKE_keyGen, G.explicitCoinPKE_sampleCoins, G.explicitCoinPKE_encDet,
      zeroPlaintextTwoStageAdversary, MessagePair.select_true,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    have hstep : ∀ (x : Fin G.p) (rc : ℕ × ℕ),
        decide (((G.g : ZMod G.p) ^ x.val) ^ rc.2 *
          G.projModP (G.encryptE1 ((1 : ZMod G.p).val : ℤ) (rc.1 : ℤ)) ≠ 0) = true := by
      intro x rc
      rw [G.projModP_encryptE1, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one]
      have hne : ((G.g : ZMod G.p) ^ x.val) ^ rc.2 ≠ 0 :=
        pow_ne_zero rc.2 (pow_ne_zero x.val G.g_cast_ne_zero)
      simp [hne]
    simp_rw [hstep, pmf_bind_pure_const]
  rw [ExplicitCoinPKE.cpaAdvantage, Experiment.advantage, hfalse, htrue]
  exact game_advantage_pure_false_pure_true

/-! ### Attack 2: Quadratic-Residuosity (Legendre-Symbol) Attack on Nonzero Plaintexts (`p > 2`) -/

/-- For every odd prime `p > 2`, a primitive root `g` of `GF(p)` satisfies `g ^ (p / 2) = -1`
in `ZMod p` (i.e., `g` is a quadratic non-residue). -/
theorem g_pow_half_eq_neg_one (G : AHEEGroup) (hp2 : 2 < G.p) :
    (G.g : ZMod G.p) ^ (G.p / 2) = -1 := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  have hne0 : G.p / 2 ≠ 0 := by omega
  have hlt : G.p / 2 < G.p - 1 := by omega
  have hne1 : (G.g : ZMod G.p) ^ (G.p / 2) ≠ 1 :=
    G.hg_prim.pow_ne_one_of_pos_of_lt hne0 hlt
  rcases ZMod.pow_div_two_eq_neg_one_or_one G.p G.g_cast_ne_zero with h1 | hm1
  · exact absurd h1 hne1
  · exact hm1

/-- For every odd prime `p > 2`, the primitive root `g` is not a square in `ZMod p`. -/
theorem not_isSquare_g (G : AHEEGroup) (hp2 : 2 < G.p) :
    ¬ IsSquare (G.g : ZMod G.p) := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  rw [ZMod.euler_criterion G.p G.g_cast_ne_zero, G.g_pow_half_eq_neg_one hp2]
  intro heq
  have h2 : (2 : ZMod G.p) = 0 := by
    calc
      (2 : ZMod G.p) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [heq]
      _ = 0 := sub_self 1
  have hdvd : G.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 G.p).mp (by simpa using h2)
  have hle : G.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

end AHEEGroup

/-- Publicly computable Euler-criterion mask predicting `(y ^ k) ^ (p / 2)` from `(y, a)` alone
without knowing `x` or `k`. -/
@[expose]
def eulerMask (p : ℕ) (pk a : ZMod p) : ZMod p :=
  if pk ^ (p / 2) = -1 ∧ a ^ (p / 2) = -1 then -1 else 1

private theorem neg_one_pow_mul_eq_ite {R : Type*} [CommRing R] [DecidableEq R] (x k : ℕ) :
    ((-1 : R) ^ x) ^ k =
      if (-1 : R) ^ x = -1 ∧ (-1 : R) ^ k = -1 then (-1 : R) else 1 := by
  rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hx : (-1 : R) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hx, one_pow]
    split_ifs with h
    · exact h.1
    · rfl
  · have hx : (-1 : R) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hx]
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hk : (-1 : R) ^ (n + n) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hk]
      split_ifs with h
      · exact h.2
      · rfl
    · have hk : (-1 : R) ^ (2 * n + 1) = -1 := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hk]
      simp

/-- **Exact Euler-criterion leakage of AHEE (odd primes `p > 2`)**:
from public key `y` and ciphertext `(a, b) = E_g(M; r, k)` alone, `b ^ (p / 2) * eulerMask p y a`
recovers `M ^ (p / 2)` identically for every `M : ZMod p` and every `r, k : ℕ`. -/
theorem AHEEGroup.euler_encryptEg_leak (G : AHEEGroup) (hp2 : 2 < G.p)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (x : Fin G.p) (m : ZMod G.p) (r k : ℕ) :
    let pk : ZMod G.p := (G.g : ZMod G.p) ^ x.val
    let ct := (G.explicitCoinPKE keySampler coinSampler).encDet pk m (r, k)
    ct.2 ^ (G.p / 2) * eulerMask G.p pk ct.1 = m ^ (G.p / 2) := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  dsimp only [eulerMask]
  rw [G.explicitCoinPKE_encDet, G.projModP_encryptE1, Int.cast_natCast, ZMod.natCast_zmod_val,
    mul_pow]
  have hpk_pow : ((G.g : ZMod G.p) ^ x.val) ^ (G.p / 2) = (-1 : ZMod G.p) ^ x.val := by
    rw [← pow_mul, mul_comm, pow_mul, G.g_pow_half_eq_neg_one hp2]
  have ha_pow : ((G.g : ZMod G.p) ^ k) ^ (G.p / 2) = (-1 : ZMod G.p) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul, G.g_pow_half_eq_neg_one hp2]
  have hyk_pow : (((G.g : ZMod G.p) ^ x.val) ^ k) ^ (G.p / 2) =
      ((-1 : ZMod G.p) ^ x.val) ^ k := by
    rw [← pow_mul, mul_comm k (G.p / 2), pow_mul, hpk_pow]
  rw [hpk_pow, ha_pow, hyk_pow, ← neg_one_pow_mul_eq_ite]
  have hsq : (((-1 : ZMod G.p) ^ x.val) ^ k) * (((-1 : ZMod G.p) ^ x.val) ^ k) = 1 := by
    rw [← pow_two, ← pow_mul, ← pow_mul, show x.val * (k * 2) = 2 * (x.val * k) by ring,
      pow_mul, neg_one_sq, one_pow]
  calc
    (((-1 : ZMod G.p) ^ x.val) ^ k * m ^ (G.p / 2)) * ((-1 : ZMod G.p) ^ x.val) ^ k
        = (((-1 : ZMod G.p) ^ x.val) ^ k * ((-1 : ZMod G.p) ^ x.val) ^ k) * m ^ (G.p / 2) := by
          ring
    _ = m ^ (G.p / 2) := by rw [hsq, one_mul]

/-- **Quadratic-residuosity leakage**: for every odd prime `p > 2` and every nonzero plaintext
`m : ZMod p`, whether `m` is a square in `GF(p)` is completely determined by `(y, a, b)`. -/
theorem AHEEGroup.isSquare_encryptEg_leak (G : AHEEGroup) (hp2 : 2 < G.p)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (x : Fin G.p) {m : ZMod G.p} (hm : m ≠ 0) (r k : ℕ) :
    let pk : ZMod G.p := (G.g : ZMod G.p) ^ x.val
    let ct := (G.explicitCoinPKE keySampler coinSampler).encDet pk m (r, k)
    IsSquare m ↔ ct.2 ^ (G.p / 2) * eulerMask G.p pk ct.1 = 1 := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  dsimp only
  rw [G.euler_encryptEg_leak hp2 keySampler coinSampler x m r k, ZMod.euler_criterion G.p hm]

/-- Deterministic Legendre-symbol distinguisher: returns `true` iff the publicly recovered Euler
character `b ^ (p / 2) * eulerMask p pk a` equals `-1` (non-square). -/
@[expose]
def legendreDistinguisher (p : ℕ) : ZMod p → (ZMod p × ZMod p) → ProbComp Bool :=
  fun pk ct ↦ pure (decide (ct.2 ^ (p / 2) * eulerMask p pk ct.1 = -1))

/-- Two-stage chosen-plaintext adversary submitting the two *nonzero* plaintexts `(1, g)` and
recovering the plaintext's quadratic-residuosity character from `(pk, ct)`. -/
@[expose]
def legendreTwoStageAdversary (G : AHEEGroup) :
    TwoStage (ZMod G.p) (MessagePair (ZMod G.p)) (ZMod G.p × ZMod G.p) Bool (ZMod G.p) where
  choose pk := pure (⟨1, (G.g : ZMod G.p)⟩, pk)
  guess pk ct := pure (decide (ct.2 ^ (G.p / 2) * eulerMask G.p pk ct.1 = -1))

namespace AHEEGroup

/-- **Refutation of AHEE CPA security even on nonzero plaintexts `(ZMod p)ˣ`**
(refuting Section 3 `paper.md:127` and Section 4 `paper.md:139`): for every odd prime `p > 2`,
every key sampler, and every coin sampler, `legendreDistinguisher` distinguishes the nonzero
plaintexts `1` and `g` with exact advantage `1`. -/
theorem legendre_indCpaAdvantage_eq_one (G : AHEEGroup) (hp2 : 2 < G.p)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ)) :
    (G.explicitCoinPKE keySampler coinSampler).indCpaAdvantage 1 (G.g : ZMod G.p)
      (legendreDistinguisher G.p) = 1 := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  have h1_ne_neg1 : (1 : ZMod G.p) ≠ -1 := by
    intro heq
    have h2 : (2 : ZMod G.p) = 0 := by
      calc
        (2 : ZMod G.p) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [← heq]
        _ = 0 := sub_self 1
    have hdvd : G.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 G.p).mp (by simpa using h2)
    have hle : G.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hfalse :
      ProbComp.eval ((G.explicitCoinPKE keySampler coinSampler).indCpaGame 1 (G.g : ZMod G.p)
        false (legendreDistinguisher G.p)) = PMF.pure false := by
    simp only [ExplicitCoinPKE.indCpaGame, ExplicitCoinPKE.encrypt,
      G.explicitCoinPKE_keyGen, G.explicitCoinPKE_sampleCoins, G.explicitCoinPKE_encDet,
      legendreDistinguisher, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    have hstep : ∀ (x : Fin G.p) (rc : ℕ × ℕ),
        decide ((((G.g : ZMod G.p) ^ x.val) ^ rc.2 *
          G.projModP (G.encryptE1 ((1 : ZMod G.p).val : ℤ) (rc.1 : ℤ))) ^ (G.p / 2) *
          eulerMask G.p ((G.g : ZMod G.p) ^ x.val) ((G.g : ZMod G.p) ^ rc.2) = -1) = false := by
      intro x rc
      have hleak := G.euler_encryptEg_leak hp2 keySampler coinSampler x 1 rc.1 rc.2
      simp only [G.explicitCoinPKE_encDet, one_pow] at hleak
      rw [hleak]
      simp [h1_ne_neg1]
    simp_rw [hstep, pmf_bind_pure_const]
  have htrue :
      ProbComp.eval ((G.explicitCoinPKE keySampler coinSampler).indCpaGame 1 (G.g : ZMod G.p)
        true (legendreDistinguisher G.p)) = PMF.pure true := by
    simp only [ExplicitCoinPKE.indCpaGame, ExplicitCoinPKE.encrypt,
      G.explicitCoinPKE_keyGen, G.explicitCoinPKE_sampleCoins, G.explicitCoinPKE_encDet,
      legendreDistinguisher, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    have hstep : ∀ (x : Fin G.p) (rc : ℕ × ℕ),
        decide ((((G.g : ZMod G.p) ^ x.val) ^ rc.2 *
          G.projModP (G.encryptE1 (((G.g : ZMod G.p)).val : ℤ) (rc.1 : ℤ))) ^ (G.p / 2) *
          eulerMask G.p ((G.g : ZMod G.p) ^ x.val) ((G.g : ZMod G.p) ^ rc.2) = -1) = true := by
      intro x rc
      have hleak := G.euler_encryptEg_leak hp2 keySampler coinSampler x (G.g : ZMod G.p) rc.1 rc.2
      simp only [G.explicitCoinPKE_encDet, G.g_pow_half_eq_neg_one hp2] at hleak
      rw [hleak]
      simp
    simp_rw [hstep, pmf_bind_pure_const]
  rw [ExplicitCoinPKE.indCpaAdvantage, hfalse, htrue]
  exact game_advantage_pure_false_pure_true

/-- **Two-stage IND-CPA advantage = 1 on nonzero plaintexts `(1, g)`** (all odd primes `p > 2`). -/
theorem legendre_cpaAdvantage_eq_one (G : AHEEGroup) (hp2 : 2 < G.p)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ)) :
    (G.explicitCoinPKE keySampler coinSampler).cpaAdvantage
      (legendreTwoStageAdversary G) = 1 := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  have h1_ne_neg1 : (1 : ZMod G.p) ≠ -1 := by
    intro heq
    have h2 : (2 : ZMod G.p) = 0 := by
      calc
        (2 : ZMod G.p) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [← heq]
        _ = 0 := sub_self 1
    have hdvd : G.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 G.p).mp (by simpa using h2)
    have hle : G.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hfalse :
      ProbComp.eval ((G.explicitCoinPKE keySampler coinSampler).toPKE.cpaExperiment
        (fun _ _ _ ↦ true) (legendreTwoStageAdversary G) false) = PMF.pure false := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      G.explicitCoinPKE_keyGen, G.explicitCoinPKE_sampleCoins, G.explicitCoinPKE_encDet,
      legendreTwoStageAdversary, MessagePair.select_false,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    have hstep : ∀ (x : Fin G.p) (rc : ℕ × ℕ),
        decide ((((G.g : ZMod G.p) ^ x.val) ^ rc.2 *
          G.projModP (G.encryptE1 ((1 : ZMod G.p).val : ℤ) (rc.1 : ℤ))) ^ (G.p / 2) *
          eulerMask G.p ((G.g : ZMod G.p) ^ x.val) ((G.g : ZMod G.p) ^ rc.2) = -1) = false := by
      intro x rc
      have hleak := G.euler_encryptEg_leak hp2 keySampler coinSampler x 1 rc.1 rc.2
      simp only [G.explicitCoinPKE_encDet, one_pow] at hleak
      rw [hleak]
      simp [h1_ne_neg1]
    simp_rw [hstep, pmf_bind_pure_const]
  have htrue :
      ProbComp.eval ((G.explicitCoinPKE keySampler coinSampler).toPKE.cpaExperiment
        (fun _ _ _ ↦ true) (legendreTwoStageAdversary G) true) = PMF.pure true := by
    simp only [PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt,
      G.explicitCoinPKE_keyGen, G.explicitCoinPKE_sampleCoins, G.explicitCoinPKE_encDet,
      legendreTwoStageAdversary, MessagePair.select_true,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    have hstep : ∀ (x : Fin G.p) (rc : ℕ × ℕ),
        decide ((((G.g : ZMod G.p) ^ x.val) ^ rc.2 *
          G.projModP (G.encryptE1 (((G.g : ZMod G.p)).val : ℤ) (rc.1 : ℤ))) ^ (G.p / 2) *
          eulerMask G.p ((G.g : ZMod G.p) ^ x.val) ((G.g : ZMod G.p) ^ rc.2) = -1) = true := by
      intro x rc
      have hleak := G.euler_encryptEg_leak hp2 keySampler coinSampler x (G.g : ZMod G.p) rc.1 rc.2
      simp only [G.explicitCoinPKE_encDet, G.g_pow_half_eq_neg_one hp2] at hleak
      rw [hleak]
      simp
    simp_rw [hstep, pmf_bind_pure_const]
  rw [ExplicitCoinPKE.cpaAdvantage, Experiment.advantage, hfalse, htrue]
  exact game_advantage_pure_false_pure_true

end AHEEGroup

/-! ### Attack 3: Nonce-Reuse Plaintext Recovery under Same-`k` Additive Homomorphism -/

/-- **Nonce-reuse plaintext recovery** (exposing the security cost of Section 4 `paper.md:139`'s
same-`k` additive homomorphism): when two ciphertexts reuse the same `k`, their first components
match publicly (`c₁.1 = c₂.1`) and knowing a single nonzero plaintext `M₁` deterministically
recovers `M₂ = c₂.2 * c₁.2⁻¹ * M₁` without the secret key `x`. -/
theorem AHEEKey.sameRand_plaintext_recovery (K : AHEEKey) (M₁ M₂ r₁ r₂ k : ℤ)
    (hM₁ : (M₁ : ZMod K.p) ≠ 0) :
    let c₁ := K.encryptEg M₁ r₁ k
    let c₂ := K.encryptEg M₂ r₂ k
    c₁.1 = c₂.1 ∧ c₂.2 * c₁.2⁻¹ * (M₁ : ZMod K.p) = (M₂ : ZMod K.p) := by
  let _ : Fact K.p.Prime := ⟨K.hp⟩
  dsimp only
  rw [K.encryptEg_eq_elGamal M₁ r₁ k, K.encryptEg_eq_elGamal M₂ r₂ k]
  refine ⟨rfl, ?_⟩
  set yk : ZMod K.p := ((K.yUnit ^ k : (ZMod K.p)ˣ) : ZMod K.p)
  have hyk_ne : yk ≠ 0 := Units.ne_zero _
  dsimp only
  rw [mul_inv]
  calc
    yk * (M₂ : ZMod K.p) * (yk⁻¹ * (M₁ : ZMod K.p)⁻¹) * (M₁ : ZMod K.p)
        = (yk * yk⁻¹) * ((M₁ : ZMod K.p)⁻¹ * (M₁ : ZMod K.p)) * (M₂ : ZMod K.p) := by ring
    _ = (M₂ : ZMod K.p) := by rw [mul_inv_cancel₀ hyk_ne, inv_mul_cancel₀ hM₁, one_mul, one_mul]

/-! ### Attack 4: Known-Plaintext Modulus Factorization of Inner Layer `E₁` (`paper.md:110,116`) -/

namespace AHEEGroup

/-- **Known-plaintext recovery of confidential prime `p` from `E₁`**:
given a single plaintext `M < p` and its Step 5.1 ciphertext `E₁(M; r)` with `0 < r < q`,
`Nat.gcd (E₁(M; r) - M) N = p` deterministically factors `N = p * q`. -/
theorem e1_knownPlaintext_recovers_p (G : AHEEGroup) {M r : ℕ}
    (hM : M < G.p) (hr_pos : 0 < r) (hr_lt : r < G.q) :
    Nat.gcd (G.encryptE1Nat M r - M) G.modulus = G.p := by
  have hlt : M + r * G.p < G.modulus := by
    have hr_le : r + 1 ≤ G.q := hr_lt
    calc
      M + r * G.p < G.p + r * G.p := Nat.add_lt_add_right hM _
      _ = (r + 1) * G.p := by ring
      _ ≤ G.q * G.p := Nat.mul_le_mul_right G.p hr_le
      _ = G.modulus := by rw [G.modulus_eq, mul_comm]
  have he1 : G.encryptE1Nat M r = M + r * G.p := by
    rw [G.encryptE1Nat_eq, Nat.mod_eq_of_lt hlt]
  have hsub : G.encryptE1Nat M r - M = r * G.p := by
    rw [he1, Nat.add_sub_cancel_left]
  have hcop : r.Coprime G.q :=
    (G.hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr_pos hr_lt)).symm
  rw [hsub, G.modulus_eq, mul_comm G.p G.q, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]

/-- Known-plaintext recovery of the confidential second prime `q = N / p` from `E₁`. -/
theorem e1_knownPlaintext_recovers_q (G : AHEEGroup) {M r : ℕ}
    (hM : M < G.p) (hr_pos : 0 < r) (hr_lt : r < G.q) :
    G.modulus / Nat.gcd (G.encryptE1Nat M r - M) G.modulus = G.q := by
  rw [G.e1_knownPlaintext_recovers_p hM hr_pos hr_lt, G.modulus_eq,
    Nat.mul_div_cancel_left G.q G.p_pos]

end AHEEGroup

/-! ### Attack 5: Honest-but-Curious Server Leakage in Section 4 (`paper.md:141-155`) -/

/-- **Honest-but-curious server reduction for Section 4 (`paper.md:141-155`)**:
in `cloudStoragePKE`, a server holding its own decryption key `ssk` peels off `server.decrypt`,
obtaining the raw AHEE ciphertext `ctAhee` and immediately observing both the zero-plaintext
predicate `m = 0` and (for `p > 2`) the Euler character `m ^ (p / 2)`. -/
theorem cloudStorage_serverView_leaks {SPK SSK SCT : Type} (G : AHEEGroup) (hp2 : 2 < G.p)
    (keySampler : ProbComp (Fin G.p)) (coinSampler : ProbComp (ℕ × ℕ))
    (server : PKE SPK SSK (ZMod G.p × ZMod G.p) SCT) (hserver : server.Correct)
    {keys : (ZMod G.p × SPK) × (Fin G.p × SSK)}
    (hkeys :
      keys ∈ (ProbComp.eval (cloudStoragePKE G keySampler coinSampler server).keyGen).support)
    (m : ZMod G.p) {ct : SCT}
    (hct : ct ∈ (ProbComp.eval
      ((cloudStoragePKE G keySampler coinSampler server).encrypt keys.1 m)).support) :
    ∃ ctAhee : ZMod G.p × ZMod G.p,
      server.decrypt keys.2.2 ct = some ctAhee ∧
      (ctAhee.2 = 0 ↔ m = 0) ∧
      ctAhee.2 ^ (G.p / 2) * eulerMask G.p keys.1.1 ctAhee.1 = m ^ (G.p / 2) := by
  let _ : Fact G.p.Prime := ⟨G.hp⟩
  simp only [cloudStoragePKE_keyGen, cloudStoragePKE_encrypt, ExplicitCoinPKE.toPKE,
    G.explicitCoinPKE_keyGen, G.explicitCoinPKE_sampleCoins, G.explicitCoinPKE_encDet,
    ExplicitCoinPKE.encrypt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys hct
  obtain ⟨⟨pkA, skA⟩, ⟨x, _, hx_eq⟩, serverKeys, hserverKeys, rfl⟩ := hkeys
  cases hx_eq
  obtain ⟨ctAhee, ⟨⟨r, k⟩, _, rfl⟩, hct⟩ := hct
  refine ⟨_, hserver serverKeys hserverKeys _ ct hct, ?_, ?_⟩
  · rw [G.projModP_encryptE1, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hne : ((G.g : ZMod G.p) ^ skA.val) ^ k ≠ 0 :=
      pow_ne_zero k (pow_ne_zero skA.val G.g_cast_ne_zero)
    exact mul_eq_zero.trans (or_iff_right hne)
  · exact G.euler_encryptEg_leak hp2 keySampler coinSampler skA m r k

/-! ### Positive Repair: Prime-Order Schnorr Subgroup IND-CPA Security under DDH -/

/-- **Positive repair via upstream `CslibFrontier`**:
when AHEE's outer layer `E_g` is restricted to a prime-order Schnorr subgroup
`Cslib.Crypto.schnorrGroups` (where `Correctness.schnorrAHEEEncryptEg_eq_elGamal` shows it
coincides identically with `schnorrGroups.elGamalEncrypt`), both the zero-plaintext attack and
the Legendre-symbol attack are eliminated, and ideal-exponent bit ElGamal is IND-CPA secure under
DDH, directly recalling `Cslib.Crypto.PrimeOrderGroupFamily.DDH.elGamalIdealINDCPA`. -/
theorem schnorr_elGamal_idealINDCPA_of_ddh {setup : ℕ → PMF SchnorrGroup.Desc}
    (hDDH : schnorrGroups.DDH setup) :
    schnorrGroups.elGamalIdealINDCPA setup :=
  PrimeOrderGroupFamily.DDH.elGamalIdealINDCPA hDDH

end Papers.arxiv_2202_00250

end
