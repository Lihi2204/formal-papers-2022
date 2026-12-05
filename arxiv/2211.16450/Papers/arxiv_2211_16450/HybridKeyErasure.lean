module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikio Fujiwara, Hiroki Hashimoto, Kazuaki
   Doi, Mamiko Kujiraoka, Yoshimichi Tanizawa, Yusuke Ishida, Masahide Sasaki, Masao Nagasaki,
   "Secure secondary utilization system of genomic data using quantum secure cloud",
   arXiv:2211.16450, https://arxiv.org/abs/2211.16450, DOI:
   https://doi.org/10.1038/s41598-022-22804-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Asymptotic
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Crypto.Protocols.MAC.CarterWegman
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hybrid QKD + PRG OTP Key Generation, Key Erasure, and Wegman–Carter Authentication

Formalization of the cryptographic transmission, authentication, and key-erasure constructions in
Fujiwara et al., *Secure secondary utilization system of genomic data using quantum secure cloud*,
`arXiv:2211.16450` (`paper.md` lines 44, 71, 131, 248–263, and Fig. 5):

1. **Vernam one-time pad (`paper.md` lines 44, 71, 98, 119, 131)**: 1:1 recall of
   `Cslib.Crypto.Protocols.PerfectSecrecy.otp` and `otp_perfectlySecret`.
2. **Hybrid QKD + PRG key generation and erasure (Section "Security Enhancement of Trusted Node",
   `paper.md` lines 250–263, Fig. 5)**:
   - Step 1: Split QKD key `K₀ = (K₁, K₂)` into long-term SSD part `K₁ : BitVec n₁` and short DRAM
     seed `K₂ : BitVec n₂` (`n₂ < n₁`).
   - Step 2: Expand `K₂` in DRAM via a deterministic generator `G : PRG.Generator (BitVec n₂)
     (BitVec n₁)` to obtain `K₃ = G K₂` with `size(K₃) = size(K₁)`.
   - Step 3: Form the OTP key `K₄ = K₁ ⊕ K₃ = K₁ ⊕ G K₂` in DRAM.
   - Steps 4–5: Erase DRAM (`K₂, K₃, K₄`), then erase SSD (`K₁`).
3. **Wegman–Carter authentication (`paper.md` line 131)**: 1:1 recall of information-theoretic
   one-time and multi-query counter Carter–Wegman MAC security from
   `CslibFrontier.Crypto.Protocols.MAC.CarterWegman`, plus direct composition with `K₄`.

## Main definitions

- `Papers.arxiv_2211_16450.vernamOtp`: recall of `Cslib.Crypto.Protocols.PerfectSecrecy.otp`.
- `Papers.arxiv_2211_16450.deriveOtpKey`: `K₄ = K₁ ⊕ G K₂`.
- `Papers.arxiv_2211_16450.hybridOtp`: OTP encryption scheme using `K₄`.
- `Papers.arxiv_2211_16450.hybridOtpWithDramSeed`: variant exposing `(K₂, C)` to model DRAM-seed
  leakage without SSD compromise.
- `Papers.arxiv_2211_16450.ssdViewGenerator`: real-vs-ideal key game `(K₁, K₄)` modeling an
  adversary who recovers `K₁` from a stolen SSD after DRAM erasure.
- `Papers.arxiv_2211_16450.ssdToPrgReduction`, `Papers.arxiv_2211_16450.ssdCiphertextReduction`:
  tight loss-free reductions from SSD-theft distinguishers to PRG distinguishers on `G`.
- `Papers.arxiv_2211_16450.ssdResidualOtp`: residual encryption scheme conditioned on a fixed
  stolen SSD key `k₁`.

## Main results

- `deriveOtpKey_uniform`, `dramSeedAndOtpKey_uniform`: for *any* expansion map `G`, `K₄` is
  uniform on `BitVec n₁` and independent of `K₂`.
- `hybridOtp_perfectlySecret`, `hybridOtpWithDramSeed_perfectlySecret`,
  `hybridOtp_mutualInfo_eq_zero`: exact information-theoretic secrecy against channel eavesdropping
  (even if `K₂` is also leaked; `paper.md` lines 252–253).
- `ssdViewGenerator_advantage_eq`, `ssdViewGenerator_secure`, `ssdCiphertext_indist_advantage_le`,
  `ssdViewFamily_secure`: exact (loss-0) concrete and asymptotic PRG reductions establishing
  computational security against SSD-probing attacks (`paper.md` lines 253, 262).
- `ssdViewGenerator_isExpanding`, `ssdViewGenerator_not_secure_unbounded`,
  `ssdResidualOtp_not_perfectlySecret`, `ssdView_conditionalEntropy_le`: sharpness theorems proving
  that when `n₂ < n₁`, SSD compromise breaks information-theoretic security (dropping conditional
  key entropy from `n₁` bits to at most `n₂` bits and enabling an unbounded range distinguisher
  with advantage `≥ 1 - 2^n₂ / 2^n₁`).
- `wegmanCarter_oneTime_euf_le`, `wegmanCarter_oneTime_suf_le`, `wegmanCarter_counter_euf_le`,
  `wegmanCarter_counter_suf_le`, `wegmanCarter_hybridPad_oneTime_le`: information-theoretic
  Wegman–Carter authentication bounds (`paper.md` line 131).
-/

public section

namespace Papers.arxiv_2211_16450

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Crypto.Protocols.CarterWegman
open Cslib.Probability
open Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### Vernam one-time pad recall (`paper.md` lines 44, 71, 98, 119, 131) -/

/-- Vernam's one-time pad over `l`-bit strings (`paper.md` line 44; recalls
`Cslib.Crypto.Protocols.PerfectSecrecy.otp`). -/
noncomputable abbrev vernamOtp (l : ℕ) : EncScheme (BitVec l) (BitVec l) (BitVec l) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp l

/-- The ciphertext distribution of Vernam's OTP is uniform on `BitVec l` for every plaintext. -/
theorem vernamOtp_ciphertextDist_eq_uniform (l : ℕ) (m : BitVec l) :
    (vernamOtp l).ciphertextDist m = uniformOfFintype (BitVec l) :=
  otp_ciphertextDist_eq_uniform l m

/-- Vernam's OTP is information-theoretically (perfectly) secret (`paper.md` line 44). -/
theorem vernamOtp_perfectlySecret (l : ℕ) : (vernamOtp l).PerfectlySecret :=
  otp_perfectlySecret l

/-! ### Hybrid QKD + PRG key derivation and channel perfect secrecy (Fig. 5) -/

/-- Derived OTP transmission key `K₄ = K₁ ⊕ K₃` where `K₃ = G K₂` is the expansion of the DRAM
seed `K₂` (`paper.md` lines 252, 262; Fig. 5, Steps 1–3). -/
def deriveOtpKey {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁))
    (k₁ : BitVec n₁) (k₂ : BitVec n₂) : BitVec n₁ :=
  k₁ ^^^ G k₂

/-- Bijection `(k₁, k₂) ↦ (k₂, k₁ ⊕ G k₂)` on `BitVec n₁ × BitVec n₂ ≃ BitVec n₂ × BitVec n₁`. -/
def dramKeyEquiv {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    BitVec n₁ × BitVec n₂ ≃ BitVec n₂ × BitVec n₁ where
  toFun k := (k.2, deriveOtpKey G k.1 k.2)
  invFun p := (p.2 ^^^ G p.1, p.1)
  left_inv k := by
    ext : 1
    · simp only [deriveOtpKey, xor_cancel_right]
    · rfl
  right_inv p := by
    ext : 1
    · rfl
    · simp only [deriveOtpKey, xor_cancel_right]

/-- Under uniform QKD key material `(K₁, K₂)`, the pair `(K₂, K₄)` is uniformly distributed on
`BitVec n₂ × BitVec n₁` for *any* expansion function `G`. -/
theorem dramSeedAndOtpKey_uniform {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    (uniformOfFintype (BitVec n₁ × BitVec n₂)).map (fun k => (k.2, deriveOtpKey G k.1 k.2)) =
      uniformOfFintype (BitVec n₂ × BitVec n₁) :=
  uniformOfFintype_map_equiv (dramKeyEquiv G)

/-- Under uniform QKD key material `(K₁, K₂)`, the derived OTP key `K₄ = K₁ ⊕ G K₂` is uniformly
distributed on `BitVec n₁` for *any* expansion function `G`. -/
theorem deriveOtpKey_uniform {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    (uniformOfFintype (BitVec n₁ × BitVec n₂)).map (fun k => deriveOtpKey G k.1 k.2) =
      uniformOfFintype (BitVec n₁) := by
  have hcomp : (fun k : BitVec n₁ × BitVec n₂ => deriveOtpKey G k.1 k.2) =
      Prod.snd ∘ fun k => (k.2, deriveOtpKey G k.1 k.2) := rfl
  rw [hcomp, ← PMF.map_comp, dramSeedAndOtpKey_uniform G, uniformOfFintype_prod_map_snd]

/-- The unconditional Shannon entropy of the derived key `K₄` is exactly `n₁` bits. -/
theorem deriveOtpKey_entropy_eq {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    entropy ((uniformOfFintype (BitVec n₁ × BitVec n₂)).map (fun k => deriveOtpKey G k.1 k.2)) =
      (n₁ : ℝ) := by
  rw [deriveOtpKey_uniform G, entropy_uniform, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- OTP encryption using the hybrid QKD + PRG derived key `K₄ = K₁ ⊕ G K₂`
(`paper.md` lines 252–253, Fig. 5). -/
noncomputable def hybridOtp {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    EncScheme (BitVec n₁) (BitVec n₁ × BitVec n₂) (BitVec n₁) :=
  EncScheme.ofPure (uniformOfFintype (BitVec n₁ × BitVec n₂))
    (fun k m => deriveOtpKey G k.1 k.2 ^^^ m)
    (fun k c => deriveOtpKey G k.1 k.2 ^^^ c)
    (fun k m => by simp only [xor_cancel_left])

/-- For every plaintext `m` and every expansion map `G`, the ciphertext `K₄ ⊕ m` is uniformly
distributed on `BitVec n₁`. -/
theorem hybridOtp_ciphertextDist_eq_uniform {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) (m : BitVec n₁) :
    (hybridOtp G).ciphertextDist m = uniformOfFintype (BitVec n₁) := by
  have hcomp : (fun k : BitVec n₁ × BitVec n₂ => deriveOtpKey G k.1 k.2 ^^^ m) =
      ⇑(Equiv.xor m) ∘ fun k => deriveOtpKey G k.1 k.2 := by
    ext k : 1
    exact xor_comm _ _
  change (uniformOfFintype (BitVec n₁ × BitVec n₂)).bind
    (fun k => PMF.pure (deriveOtpKey G k.1 k.2 ^^^ m)) = _
  rw [show (fun k : BitVec n₁ × BitVec n₂ => PMF.pure (deriveOtpKey G k.1 k.2 ^^^ m)) =
    PMF.pure ∘ fun k => deriveOtpKey G k.1 k.2 ^^^ m from rfl, PMF.bind_pure_comp, hcomp,
    ← PMF.map_comp, deriveOtpKey_uniform G, uniformOfFintype_map_equiv]

/-- The hybrid QKD + PRG OTP scheme is information-theoretically (perfectly) secret against
eavesdropping on the communication path, regardless of `G` (`paper.md` lines 252–253). -/
theorem hybridOtp_perfectlySecret {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    (hybridOtp G).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ =>
    (hybridOtp_ciphertextDist_eq_uniform G m₀).trans
      (hybridOtp_ciphertextDist_eq_uniform G m₁).symm

/-- Mutual information between any plaintext prior and the hybrid OTP ciphertext is zero. -/
theorem hybridOtp_mutualInfo_eq_zero {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁))
    (msgDist : PMF (BitVec n₁)) :
    mutualInfo ((hybridOtp G).jointDist msgDist) = 0 := by
  rw [mutualInfo_eq_zero_iff]
  have hind := (EncScheme.perfectlySecret_iff_indep (hybridOtp G)).mp
    (hybridOtp_perfectlySecret G) msgDist
  have hfst : ((hybridOtp G).jointDist msgDist).map Prod.fst = msgDist := by
    ext m
    rw [PMF.map_apply, tsum_prod', tsum_eq_single m]
    · simp only [↓reduceIte, EncScheme.jointDist_eq, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · intro m' hm'
      simp [Ne.symm hm']
  have hsnd : ((hybridOtp G).jointDist msgDist).map Prod.snd =
      (hybridOtp G).marginalCiphertextDist msgDist := by
    ext c
    rw [PMF.map_apply, tsum_prod', ← EncScheme.jointDist_tsum_fst]
    refine tsum_congr fun m => ?_
    rw [tsum_eq_single c]
    · simp
    · intro c' hc'
      simp [Ne.symm hc']
  rw [hfst, hsnd]
  ext ⟨m, c⟩
  rw [hind m c]
  symm
  simpa [PMF.map, Function.comp_def] using
    bind_pair_apply msgDist (fun _ => (hybridOtp G).marginalCiphertextDist msgDist) m c

/-- Extended ciphertext channel exposing the DRAM seed `K₂` alongside `C = K₄ ⊕ m`, modeling
DRAM-seed compromise without SSD compromise. -/
noncomputable def hybridOtpWithDramSeed {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    EncScheme (BitVec n₁) (BitVec n₁ × BitVec n₂) (BitVec n₂ × BitVec n₁) :=
  EncScheme.ofPure (uniformOfFintype (BitVec n₁ × BitVec n₂))
    (fun k m => (k.2, deriveOtpKey G k.1 k.2 ^^^ m))
    (fun k c => deriveOtpKey G k.1 k.2 ^^^ c.2)
    (fun k m => by simp only [xor_cancel_left])

/-- Even if an adversary learns the DRAM seed `K₂` (and hence `K₃ = G K₂`) alongside the
ciphertext `C`, the joint output `(K₂, C)` remains uniformly distributed on
`BitVec n₂ × BitVec n₁`, preserving information-theoretic secrecy. -/
theorem hybridOtpWithDramSeed_ciphertextDist_eq_uniform {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) (m : BitVec n₁) :
    (hybridOtpWithDramSeed G).ciphertextDist m = uniformOfFintype (BitVec n₂ × BitVec n₁) := by
  let e : BitVec n₁ × BitVec n₂ ≃ BitVec n₂ × BitVec n₁ :=
    (dramKeyEquiv G).trans (Equiv.prodCongr (Equiv.refl (BitVec n₂)) (Equiv.xor m))
  have hfn : (fun k : BitVec n₁ × BitVec n₂ => (k.2, deriveOtpKey G k.1 k.2 ^^^ m)) = ⇑e := by
    funext k
    ext : 1
    · rfl
    · exact xor_comm _ _
  change (uniformOfFintype (BitVec n₁ × BitVec n₂)).bind
    (fun k => PMF.pure (k.2, deriveOtpKey G k.1 k.2 ^^^ m)) = _
  rw [show (fun k : BitVec n₁ × BitVec n₂ => PMF.pure (k.2, deriveOtpKey G k.1 k.2 ^^^ m)) =
    PMF.pure ∘ fun k => (k.2, deriveOtpKey G k.1 k.2 ^^^ m) from rfl,
    PMF.bind_pure_comp, hfn, uniformOfFintype_map_equiv]

/-- Hybrid OTP encryption remains perfectly secret even under full compromise of the DRAM seed
`K₂` (as long as the SSD key `K₁` remains secret). -/
theorem hybridOtpWithDramSeed_perfectlySecret {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    (hybridOtpWithDramSeed G).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ =>
    (hybridOtpWithDramSeed_ciphertextDist_eq_uniform G m₀).trans
      (hybridOtpWithDramSeed_ciphertextDist_eq_uniform G m₁).symm

/-! ### Computational security against SSD-probing attack (`paper.md` lines 253, 262) -/

/-- The SSD-compromise key generator mapping `(K₁, K₂) ↦ (K₁, K₄) = (K₁, K₁ ⊕ G K₂)`:
distinguishing its output from uniform `(K₁, U)` models an adversary who recovers `K₁` from a
stolen SSD after DRAM erasure (`paper.md` lines 253, 262). -/
def ssdViewGenerator {n₁ n₂ : ℕ} (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    PRG.Generator (BitVec n₁ × BitVec n₂) (BitVec n₁ × BitVec n₁) where
  toFun k := (k.1, deriveOtpKey G k.1 k.2)

/-- Explicit single-sample reduction converting an SSD-compromise distinguisher `A` on
`(K₁, K₄)` into a PRG distinguisher on `K₃ = G K₂`. -/
noncomputable def ssdToPrgReduction {n₁ : ℕ}
    (A : PRG.Adversary (BitVec n₁ × BitVec n₁)) : PRG.Adversary (BitVec n₁) :=
  fun y => (uniformOfFintype (BitVec n₁)).bind fun k₁ => A (k₁, k₁ ^^^ y)

private def xorSecondEquiv (n₁ : ℕ) (m : BitVec n₁) :
    BitVec n₁ × BitVec n₁ ≃ BitVec n₁ × BitVec n₁ where
  toFun p := (p.1, (p.1 ^^^ p.2) ^^^ m)
  invFun q := (q.1, q.1 ^^^ (q.2 ^^^ m))
  left_inv p := by
    ext : 1
    · rfl
    · simp only [xor_cancel_right, xor_cancel_left]
  right_inv q := by
    ext : 1
    · rfl
    · simp only [xor_cancel_left, xor_cancel_right]

/-- The real SSD-compromise experiment equals the real PRG experiment on `ssdToPrgReduction A`. -/
theorem ssdViewGenerator_realExperiment {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁))
    (A : PRG.Adversary (BitVec n₁ × BitVec n₁)) :
    (ssdViewGenerator G).realExperiment A = G.realExperiment (ssdToPrgReduction A) := by
  simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map,
    ssdViewGenerator, deriveOtpKey]
  rw [← uniformOfFintype_prod (BitVec n₁) (BitVec n₂), PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  exact PMF.bind_comm (uniformOfFintype (BitVec n₁)) (uniformOfFintype (BitVec n₂)) _

/-- The ideal SSD-compromise experiment equals the ideal PRG experiment on
`ssdToPrgReduction A`. -/
theorem ssdViewGenerator_idealExperiment {n₁ : ℕ}
    (A : PRG.Adversary (BitVec n₁ × BitVec n₁)) :
    PRG.Generator.idealExperiment A = PRG.Generator.idealExperiment (ssdToPrgReduction A) := by
  change (uniformOfFintype (BitVec n₁ × BitVec n₁)).bind A =
    (uniformOfFintype (BitVec n₁)).bind
      (fun y => (uniformOfFintype (BitVec n₁)).bind fun k₁ => A (k₁, k₁ ^^^ y))
  rw [PMF.bind_comm (uniformOfFintype (BitVec n₁)) (uniformOfFintype (BitVec n₁))]
  have h := uniformOfFintype_bind_bind_equiv (xorSecondEquiv n₁ 0) A
  simp only [xorSecondEquiv, Equiv.coe_fn_mk, xor_zero] at h
  exact h.symm

/-- Exact (loss-0) advantage identity: the distinguishing advantage of any adversary `A` against
`(K₁, K₄)` equals the PRG distinguishing advantage of `ssdToPrgReduction A` against `G`. -/
theorem ssdViewGenerator_advantage_eq {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁))
    (A : PRG.Adversary (BitVec n₁ × BitVec n₁)) :
    (ssdViewGenerator G).advantage A = G.advantage (ssdToPrgReduction A) := by
  simp only [PRG.Generator.advantage, ssdViewGenerator_realExperiment,
    ssdViewGenerator_idealExperiment]

/-- Concrete computational security against SSD-probing attacks (`paper.md` lines 253, 262):
if `G` is `ε`-secure against `Admissible₁`, then `(K₁, K₄)` is `ε`-secure against every
adversary class `Admissible₂` whose `ssdToPrgReduction` lies in `Admissible₁`. -/
theorem ssdViewGenerator_secure {n₁ n₂ : ℕ}
    {G : PRG.Generator (BitVec n₂) (BitVec n₁)}
    {Admissible₁ : PRG.Adversary (BitVec n₁) → Prop}
    {Admissible₂ : PRG.Adversary (BitVec n₁ × BitVec n₁) → Prop}
    {ε : ℝ≥0}
    (hG : G.Secure Admissible₁ ε)
    (hRed : ∀ A, Admissible₂ A → Admissible₁ (ssdToPrgReduction A)) :
    (ssdViewGenerator G).Secure Admissible₂ ε := by
  intro A hA
  rw [ssdViewGenerator_advantage_eq]
  exact hG (ssdToPrgReduction A) (hRed A hA)

/-- Distribution of `(K₁, K₄ ⊕ m)` observed by an eavesdropper who also steals `K₁` from the
SSD. -/
noncomputable def ssdCiphertextDist {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) (m : BitVec n₁) :
    PMF (BitVec n₁ × BitVec n₁) :=
  (uniformOfFintype (BitVec n₁ × BitVec n₂)).map fun k => (k.1, deriveOtpKey G k.1 k.2 ^^^ m)

/-- PRG reduction associated with a fixed plaintext `m` in the SSD-compromise ciphertext game. -/
noncomputable def ssdCiphertextReduction {n₁ : ℕ} (m : BitVec n₁)
    (A : PRG.Adversary (BitVec n₁ × BitVec n₁)) : PRG.Adversary (BitVec n₁) :=
  fun y => (uniformOfFintype (BitVec n₁)).bind fun k₁ => A (k₁, (k₁ ^^^ y) ^^^ m)

private theorem ssdCiphertextDist_bind_eq {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) (m : BitVec n₁)
    (A : PRG.Adversary (BitVec n₁ × BitVec n₁)) :
    (ssdCiphertextDist G m).bind A = G.realExperiment (ssdCiphertextReduction m A) := by
  simp only [ssdCiphertextDist, PRG.Generator.realExperiment, PRG.Generator.outputDist,
    PMF.bind_map, deriveOtpKey]
  rw [← uniformOfFintype_prod (BitVec n₁) (BitVec n₂), PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  exact PMF.bind_comm (uniformOfFintype (BitVec n₁)) (uniformOfFintype (BitVec n₂)) _

private theorem ssdCiphertext_idealExperiment_eq {n₁ : ℕ} (m : BitVec n₁)
    (A : PRG.Adversary (BitVec n₁ × BitVec n₁)) :
    PRG.Generator.idealExperiment (ssdCiphertextReduction m A) =
      PRG.Generator.idealExperiment A := by
  change (uniformOfFintype (BitVec n₁)).bind
      (fun y => (uniformOfFintype (BitVec n₁)).bind fun k₁ => A (k₁, (k₁ ^^^ y) ^^^ m)) =
    (uniformOfFintype (BitVec n₁ × BitVec n₁)).bind A
  rw [PMF.bind_comm (uniformOfFintype (BitVec n₁)) (uniformOfFintype (BitVec n₁))]
  exact uniformOfFintype_bind_bind_equiv (xorSecondEquiv n₁ m) A

/-- Message-indistinguishability bound under SSD compromise: any test `A` distinguishing
`(K₁, K₄ ⊕ m₀)` from `(K₁, K₄ ⊕ m₁)` has advantage at most the sum of the two PRG advantages
against `G`. -/
theorem ssdCiphertext_indist_advantage_le {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) (m₀ m₁ : BitVec n₁)
    (A : PRG.Adversary (BitVec n₁ × BitVec n₁)) :
    |((ssdCiphertextDist G m₀).bind A true).toReal -
      ((ssdCiphertextDist G m₁).bind A true).toReal| ≤
      G.advantage (ssdCiphertextReduction m₀ A) + G.advantage (ssdCiphertextReduction m₁ A) := by
  rw [ssdCiphertextDist_bind_eq, ssdCiphertextDist_bind_eq]
  have h0 : G.advantage (ssdCiphertextReduction m₀ A) =
      |(G.realExperiment (ssdCiphertextReduction m₀ A) true).toReal -
        (PRG.Generator.idealExperiment A true).toReal| := by
    rw [PRG.Generator.advantage, ssdCiphertext_idealExperiment_eq]
  have h1 : G.advantage (ssdCiphertextReduction m₁ A) =
      |(G.realExperiment (ssdCiphertextReduction m₁ A) true).toReal -
        (PRG.Generator.idealExperiment A true).toReal| := by
    rw [PRG.Generator.advantage, ssdCiphertext_idealExperiment_eq]
  rw [h0, h1, abs_sub_comm ((G.realExperiment (ssdCiphertextReduction m₁ A) true).toReal)]
  exact abs_sub_le _ (PRG.Generator.idealExperiment A true).toReal _

/-- If `G` is `ε`-secure, any admissible SSD-probing adversary distinguishes encryptions of any
two messages `m₀, m₁` with advantage at most `2 * ε`. -/
theorem ssdCiphertext_indist_le_two_mul {n₁ n₂ : ℕ}
    {G : PRG.Generator (BitVec n₂) (BitVec n₁)}
    {Admissible₁ : PRG.Adversary (BitVec n₁) → Prop}
    {ε : ℝ≥0} (hG : G.Secure Admissible₁ ε) (m₀ m₁ : BitVec n₁)
    {A : PRG.Adversary (BitVec n₁ × BitVec n₁)}
    (h0 : Admissible₁ (ssdCiphertextReduction m₀ A))
    (h1 : Admissible₁ (ssdCiphertextReduction m₁ A)) :
    |((ssdCiphertextDist G m₀).bind A true).toReal -
      ((ssdCiphertextDist G m₁).bind A true).toReal| ≤ 2 * (ε : ℝ) := by
  calc
    |((ssdCiphertextDist G m₀).bind A true).toReal -
        ((ssdCiphertextDist G m₁).bind A true).toReal|
      ≤ G.advantage (ssdCiphertextReduction m₀ A) + G.advantage (ssdCiphertextReduction m₁ A) :=
        ssdCiphertext_indist_advantage_le G m₀ m₁ A
    _ ≤ (ε : ℝ) + (ε : ℝ) := add_le_add (hG _ h0) (hG _ h1)
    _ = 2 * (ε : ℝ) := by ring

/-- Asymptotic computational security against SSD-probing attacks: if a family of expansion
generators `G` is asymptotically secure (`PRG.Family.Secure`), then the induced family of
SSD-compromise generators `n ↦ ssdViewGenerator (G n)` is asymptotically secure. -/
theorem ssdViewFamily_secure {keyLen seedLen : ℕ → ℕ}
    {G : PRG.Family (fun n => BitVec (seedLen n)) (fun n => BitVec (keyLen n))}
    {Admissible₁ : (∀ n, PRG.Adversary (BitVec (keyLen n))) → Prop}
    {Admissible₂ : (∀ n, PRG.Adversary (BitVec (keyLen n) × BitVec (keyLen n))) → Prop}
    (hG : G.Secure Admissible₁)
    (hRed : ∀ A, Admissible₂ A → Admissible₁ (fun n => ssdToPrgReduction (A n))) :
    PRG.Family.Secure (fun n => ssdViewGenerator (G n)) Admissible₂ := by
  intro A hA
  have h := hG (fun n => ssdToPrgReduction (A n)) (hRed A hA)
  simpa only [ssdViewGenerator_advantage_eq] using h

/-! ### Sharpness: impossibility of information-theoretic security under SSD theft (`n₂ < n₁`) -/

/-- Whenever `size(K₂) < size(K₁)` (`paper.md` line 252: `size(K₁) ≫ size(K₂)`), the SSD-compromise
generator `(K₁, K₂) ↦ (K₁, K₁ ⊕ G K₂)` is strictly expanding. -/
theorem ssdViewGenerator_isExpanding {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) (h : n₂ < n₁) :
    (ssdViewGenerator G).IsExpanding := by
  rw [PRG.Generator.IsExpanding, Fintype.card_prod, Fintype.card_prod,
    ← FinEnum.card_eq_fintypeCard, ← FinEnum.card_eq_fintypeCard,
    FinEnum.card_bitVec, FinEnum.card_bitVec]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) h) (by positivity)

/-- Against an unbounded adversary who steals `K₁` from the SSD, `(K₁, K₄)` cannot achieve
information-theoretic (zero-error) security whenever `n₂ < n₁` (`paper.md` line 253:
"computational security against SSD attacks"). -/
theorem ssdViewGenerator_not_secure_unbounded {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) (h : n₂ < n₁) :
    ¬ (ssdViewGenerator G).Secure (fun _ => True) 0 :=
  PRG.Generator.not_secure_zero_of_isExpanding (ssdViewGenerator G)
    (ssdViewGenerator_isExpanding G h)

/-- Quantitative unbounded distinguishing attack after SSD compromise: the exhaustive range test
achieves advantage at least `1 - 2^n₂ / 2^n₁` (which is at least `1 / 2` whenever `n₂ < n₁`). -/
theorem ssdViewGenerator_rangeAdversary_advantage_ge {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    1 - (2 : ℝ) ^ n₂ / (2 : ℝ) ^ n₁ ≤
      (ssdViewGenerator G).advantage (ssdViewGenerator G).rangeAdversary := by
  have h := (ssdViewGenerator G).one_sub_card_div_le_advantage_rangeAdversary
  have hratio :
      (Fintype.card (BitVec n₁ × BitVec n₂) : ℝ) / Fintype.card (BitVec n₁ × BitVec n₁) =
        (2 : ℝ) ^ n₂ / (2 : ℝ) ^ n₁ := by
    rw [Fintype.card_prod, Fintype.card_prod,
      ← FinEnum.card_eq_fintypeCard, ← FinEnum.card_eq_fintypeCard,
      FinEnum.card_bitVec, FinEnum.card_bitVec]
    push_cast
    have hpos : (2 : ℝ) ^ n₁ ≠ 0 := by positivity
    exact mul_div_mul_left ((2 : ℝ) ^ n₂) ((2 : ℝ) ^ n₁) hpos
  rwa [hratio] at h

/-- Residual OTP encryption scheme conditioned on a fixed stolen SSD key `k₁ : BitVec n₁`, where
the only remaining secrecy lies in the DRAM seed `K₂ : BitVec n₂`. -/
noncomputable def ssdResidualOtp {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) (k₁ : BitVec n₁) :
    EncScheme (BitVec n₁) (BitVec n₂) (BitVec n₁) :=
  EncScheme.ofPure (uniformOfFintype (BitVec n₂))
    (fun k₂ m => deriveOtpKey G k₁ k₂ ^^^ m)
    (fun k₂ c => deriveOtpKey G k₁ k₂ ^^^ c)
    (fun k₂ m => by simp only [xor_cancel_left])

/-- By Shannon's key-space theorem (`perfectlySecret_keySpace_ge`), once `K₁` is compromised from
the SSD, the residual encryption scheme cannot be perfectly secret whenever `n₂ < n₁`. -/
theorem ssdResidualOtp_not_perfectlySecret {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) (k₁ : BitVec n₁) (h : n₂ < n₁) :
    ¬ (ssdResidualOtp G k₁).PerfectlySecret := by
  intro hsec
  have hcard := EncScheme.perfectlySecret_keySpace_ge (ssdResidualOtp G k₁) hsec
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← FinEnum.card_eq_fintypeCard, ← FinEnum.card_eq_fintypeCard,
    FinEnum.card_bitVec, FinEnum.card_bitVec] at hcard
  have hlt : 2 ^ n₂ < 2 ^ n₁ := Nat.pow_lt_pow_right (by norm_num) h
  omega

/-- Entropy drop under SSD compromise: conditioned on the SSD key `K₁`, the remaining Shannon
entropy of `K₄ = K₁ ⊕ G K₂` is at most `n₂` bits (compared with `n₁` bits unconditionally). -/
theorem ssdView_conditionalEntropy_le {n₁ n₂ : ℕ}
    (G : PRG.Generator (BitVec n₂) (BitVec n₁)) :
    conditionalEntropy
      ((uniformOfFintype (BitVec n₁ × BitVec n₂)).map fun k => (k.1, deriveOtpKey G k.1 k.2)) ≤
      (n₂ : ℝ) := by
  let kernel : BitVec n₁ → PMF (BitVec n₁) :=
    fun k₁ => (uniformOfFintype (BitVec n₂)).map (deriveOtpKey G k₁)
  have hjoint :
      (uniformOfFintype (BitVec n₁ × BitVec n₂)).map (fun k => (k.1, deriveOtpKey G k.1 k.2)) =
        (uniformOfFintype (BitVec n₁)).bind fun k₁ => (kernel k₁).map (k₁, ·) := by
    rw [← uniformOfFintype_prod (BitVec n₁) (BitVec n₂), PMF.map_bind]
    refine congrArg (uniformOfFintype (BitVec n₁)).bind (funext fun k₁ => ?_)
    simp only [kernel, PMF.map_comp]
    rfl
  rw [hjoint, conditionalEntropy_bind_pair]
  have hkern (k₁ : BitVec n₁) : entropy (kernel k₁) ≤ (n₂ : ℝ) := by
    calc
      entropy (kernel k₁)
        ≤ entropy (uniformOfFintype (BitVec n₂)) := entropy_map_le _ _
      _ = Real.logb 2 (Fintype.card (BitVec n₂)) := entropy_uniform
      _ = (n₂ : ℝ) := by
          rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
          push_cast
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  calc
    ∑ k₁ : BitVec n₁, ((uniformOfFintype (BitVec n₁)) k₁).toReal * entropy (kernel k₁)
      ≤ ∑ k₁ : BitVec n₁, ((uniformOfFintype (BitVec n₁)) k₁).toReal * (n₂ : ℝ) :=
        Finset.sum_le_sum fun k₁ _ =>
          mul_le_mul_of_nonneg_left (hkern k₁) ENNReal.toReal_nonneg
    _ = (∑ k₁ : BitVec n₁, ((uniformOfFintype (BitVec n₁)) k₁).toReal) * (n₂ : ℝ) :=
        (Finset.sum_mul ..).symm
    _ = (n₂ : ℝ) := by
        have hsum : ∑ k₁ : BitVec n₁, ((uniformOfFintype (BitVec n₁)) k₁).toReal = 1 := by
          simp only [uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
          have hpos : (Fintype.card (BitVec n₁) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
          exact mul_inv_cancel₀ hpos
        rw [hsum, one_mul]

/-! ### Wegman–Carter authentication recall (`paper.md` line 131, ref [45]) -/

/-- Wegman–Carter MAC tag generation `sign hash k r m = hash k m + r` (`paper.md` line 131;
recalls `Cslib.Crypto.Protocols.CarterWegman.sign`). -/
abbrev wegmanCarterSign {K M Y : Type} [AddGroup Y]
    (hash : K → M → Y) (k : K) (r : Y) (m : M) : Y :=
  Cslib.Crypto.Protocols.CarterWegman.sign hash k r m

/-- Wegman–Carter MAC verification (`paper.md` line 131; recalls
`Cslib.Crypto.Protocols.CarterWegman.verify`). -/
abbrev wegmanCarterVerify {K M Y : Type} [AddGroup Y] [DecidableEq Y]
    (hash : K → M → Y) (k : K) (r : Y) (m : M) (t : Y) : Bool :=
  Cslib.Crypto.Protocols.CarterWegman.verify hash k r m t

/-- Information-theoretic one-time EUF-CMA security of Wegman–Carter authentication
(`paper.md` line 131; recalls `Cslib.Crypto.Protocols.CarterWegman.oneTimeGame_le`). -/
theorem wegmanCarter_oneTime_euf_le {K M Y : Type} [AddGroup Y] [Fintype Y] [Nonempty Y]
    [DecidableEq M] [DecidableEq Y] {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0∞}
    (hh : IsDeltaUniversalHash seed hash ε) (forger : OneTimeForger M Y) :
    oneTimeGame seed hash forger true ≤ ε :=
  oneTimeGame_le hh forger

/-- Information-theoretic one-time SUF-CMA security of Wegman–Carter authentication
(`paper.md` line 131; recalls `Cslib.Crypto.Protocols.CarterWegman.oneTimeStrongGame_le`). -/
theorem wegmanCarter_oneTime_suf_le {K M Y : Type} [AddGroup Y] [Fintype Y] [Nonempty Y]
    [DecidableEq M] [DecidableEq Y] {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0∞}
    (hh : IsDeltaUniversalHash seed hash ε) (forger : OneTimeForger M Y) :
    oneTimeStrongGame seed hash forger true ≤ ε :=
  oneTimeStrongGame_le hh forger

/-- Information-theoretic multi-query issued-counter EUF-CMA security of Wegman–Carter
authentication (`paper.md` line 131; recalls
`Cslib.Crypto.Protocols.CarterWegman.counterGame_le`). -/
theorem wegmanCarter_counter_euf_le {K M Y : Type} [AddGroup Y] [Fintype Y] [Nonempty Y]
    [DecidableEq M] [DecidableEq Y] {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0∞}
    (hh : IsDeltaUniversalHash seed hash ε) (forger : CounterForger M Y) :
    counterGame seed hash forger true ≤ ε :=
  counterGame_le hh forger

/-- Information-theoretic multi-query issued-counter SUF-CMA security of Wegman–Carter
authentication (`paper.md` line 131; recalls
`Cslib.Crypto.Protocols.CarterWegman.counterStrongGame_le`). -/
theorem wegmanCarter_counter_suf_le {K M Y : Type} [AddGroup Y] [Fintype Y] [Nonempty Y]
    [DecidableEq M] [DecidableEq Y] {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0∞}
    (hh : IsDeltaUniversalHash seed hash ε) (forger : CounterForger M Y) :
    counterStrongGame seed hash forger true ≤ ε :=
  counterStrongGame_le hh forger

/-- Composing the hybrid QKD + PRG key derivation (`K₄ = K₁ ⊕ G K₂`) with XOR-group
Wegman–Carter authentication (`Cslib.BitString n₁`) preserves exact information-theoretic one-time
unforgeability (`≤ ε`) against channel adversaries, because `K₄` is unconditionally uniform. -/
theorem wegmanCarter_hybridPad_oneTime_le {K M : Type} {n₁ n₂ : ℕ} [DecidableEq M]
    (G : PRG.Generator (BitVec n₂) (BitVec n₁))
    {seed : PMF K} {hash : K → M → Cslib.BitString n₁} {ε : ℝ≥0∞}
    (hh : IsDeltaUniversalHash seed hash ε) (forger : OneTimeForger M (Cslib.BitString n₁)) :
    maskedOneTimeGame seed
      ((uniformOfFintype (BitVec n₁ × BitVec n₂)).map
        fun k => Cslib.BitString.equivBitVec.symm (deriveOtpKey G k.1 k.2))
      hash forger true ≤ ε := by
  have hcomp :
      (uniformOfFintype (BitVec n₁ × BitVec n₂)).map
        (fun k => Cslib.BitString.equivBitVec.symm (deriveOtpKey G k.1 k.2)) =
      uniformOfFintype (Cslib.BitString n₁) := by
    rw [show (fun k : BitVec n₁ × BitVec n₂ =>
        Cslib.BitString.equivBitVec.symm (deriveOtpKey G k.1 k.2)) =
        ⇑(Cslib.BitString.equivBitVec.symm) ∘ fun k => deriveOtpKey G k.1 k.2 from rfl,
      ← PMF.map_comp, deriveOtpKey_uniform G, uniformOfFintype_map_equiv]
  rw [hcomp, maskedOneTimeGame_uniform]
  exact oneTimeGame_le hh forger

end Papers.arxiv_2211_16450
