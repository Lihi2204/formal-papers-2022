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
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Preliminaries for EBAKE-SE (`arXiv:2207.13419`, Section 2.2)

This module formalizes the cryptographic preliminaries from Section 2.2 (`main.tex:122-178`) of
Patela, Bashirb, AlZubic, and Jhaveri (*EBAKE-SE*, `arXiv:2207.13419`) on canonical `Mathlib`,
`Cslib`, and `CslibFrontier` carriers:

- Short Weierstrass elliptic curves `y² = x³ + α x + β` over a field `F` (`shortWeierstrass`),
  together with the nonsingularity criterion `4 α³ + 27 β² ≠ 0` (Equations (1)–(2),
  `main.tex:126-133`), explicit affine group-law formulas (`shortWeierstrass_negY`,
  `shortWeierstrass_addX`, `shortWeierstrass_addY`), and scalar-multiplication commutativity
  (`scalar_smul_comm`).
- The Elliptic Curve Discrete Logarithm Problem (ECDLP) and Elliptic Curve Diffie–Hellman Problem
  (ECDHP) (`main.tex:134`) directly instantiating
  `CslibFrontier.Crypto.Computational.DiffieHellman.Finite`.
- Generic public-key encryption keyed by an elliptic-curve scalar/point pair `(r, r • P)`
  (`EcPublicKeyEnc`), together with an ECIES / hashed-ElGamal construction (`eciesEnc`) and direct
  reuse of `Cslib.Crypto.Protocols.PerfectSecrecy.otp`.
-/

public section

namespace Papers.arxiv_2207_13419

open Cslib.Crypto

/-! ### Elliptic Curve Preliminaries (Section 2.2.1, Equations (1)–(2)) -/

/-- Short Weierstrass elliptic curve `E(α, β) : y² = x³ + α x + β` over a commutative ring `R`,
matching Equation (1) (`main.tex:128`). -/
@[expose] def shortWeierstrass {R : Type*} [CommRing R] (α β : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := α
  a₆ := β

/-- The affine equation of `shortWeierstrass α β` is `y² = x³ + α * x + β`, matching Equation (1)
(`main.tex:128`). -/
theorem shortWeierstrass_equation_iff {R : Type*} [CommRing R] (α β x y : R) :
    (shortWeierstrass α β).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + α * x + β := by
  simp only [WeierstrassCurve.Affine.equation_iff, shortWeierstrass, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linear_combination h

/-- Sufficient condition for affine nonsingularity on `shortWeierstrass α β`:
`y² = x³ + α x + β` and `y ≠ -y`. -/
theorem shortWeierstrass_nonsingular_of_eq {R : Type*} [CommRing R] {α β x y : R}
    (heq : y ^ 2 = x ^ 3 + α * x + β) (hy : y ≠ -y) :
    (shortWeierstrass α β).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨(shortWeierstrass_equation_iff α β x y).mpr heq, Or.inr ?_⟩
  simpa [shortWeierstrass, WeierstrassCurve.toAffine] using hy

/-- Negated y-coordinate on `shortWeierstrass α β` is `-y`. -/
theorem shortWeierstrass_negY {R : Type*} [CommRing R] (α β x y : R) :
    (shortWeierstrass α β).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, shortWeierstrass, WeierstrassCurve.toAffine]

/-- Doubling slope formula `(3 * x^2 + α) / (y - -y)` on `shortWeierstrass α β`. -/
theorem shortWeierstrass_slope_self {F : Type*} [Field F] [DecidableEq F] (α β x y : F)
    (hy : y ≠ -y) :
    (shortWeierstrass α β).toAffine.slope x x y y = (3 * x ^ 2 + α) / (y - -y) := by
  have hne : y ≠ (shortWeierstrass α β).toAffine.negY x y := by
    rwa [shortWeierstrass_negY]
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne, shortWeierstrass_negY]
  simp [shortWeierstrass, WeierstrassCurve.toAffine]

/-- Addition x-coordinate formula `L^2 - x₁ - x₂` on `shortWeierstrass α β`. -/
theorem shortWeierstrass_addX {R : Type*} [CommRing R] (α β x₁ x₂ L : R) :
    (shortWeierstrass α β).toAffine.addX x₁ x₂ L = L ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, shortWeierstrass, WeierstrassCurve.toAffine]

/-- Addition y-coordinate formula `-(L * ((L^2 - x₁ - x₂) - x₁) + y₁)` on
`shortWeierstrass α β`. -/
theorem shortWeierstrass_addY {R : Type*} [CommRing R] (α β x₁ x₂ y₁ L : R) :
    (shortWeierstrass α β).toAffine.addY x₁ x₂ y₁ L = -(L * (L ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, shortWeierstrass,
    WeierstrassCurve.toAffine]

/-- Discriminant formula `Δ = -16 * (4 * α^3 + 27 * β^2)` for a short Weierstrass curve. -/
theorem shortWeierstrass_Δ {R : Type*} [CommRing R] (α β : R) :
    (shortWeierstrass α β).Δ = -16 * (4 * α ^ 3 + 27 * β ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortWeierstrass]
  ring

/-- Over a field of characteristic not `2`, a short Weierstrass curve `y² = x³ + α x + β` is
elliptic (nonsingular) if and only if `4 * α^3 + 27 * β^2 ≠ 0`, matching Equation (2)
(`main.tex:132`). -/
theorem shortWeierstrass_isElliptic_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (α β : F) :
    Nonempty (shortWeierstrass α β).IsElliptic ↔ 4 * α ^ 3 + 27 * β ^ 2 ≠ 0 := by
  have h16 : (-16 : F) ≠ 0 := by
    have h16_eq : (-16 : F) = -(2 ^ 4) := by norm_num
    rw [h16_eq, neg_ne_zero]
    exact pow_ne_zero 4 h2
  constructor
  · rintro ⟨hE⟩ hzero
    have hunit : IsUnit (shortWeierstrass α β).Δ := hE.isUnit
    rw [shortWeierstrass_Δ, hzero, mul_zero] at hunit
    exact not_isUnit_zero hunit
  · intro hne
    refine ⟨⟨isUnit_iff_ne_zero.mpr ?_⟩⟩
    rw [shortWeierstrass_Δ]
    exact mul_ne_zero h16 hne

/-- Over `ZMod p` for any odd prime `p ≠ 2`, `shortWeierstrass α β` is elliptic iff
`4 * α^3 + 27 * β^2 ≠ 0`, matching Equation (2) (`main.tex:132`). -/
theorem shortWeierstrass_zmod_isElliptic_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (α β : ZMod p) :
    Nonempty (shortWeierstrass α β).IsElliptic ↔ 4 * α ^ 3 + 27 * β ^ 2 ≠ 0 := by
  have hprime : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    exact hp (le_antisymm hle hprime.two_le)
  exact shortWeierstrass_isElliptic_iff h2 α β

/-- Commutativity of scalar multiplication on any `ZMod q`-module (including prime-order subgroups
of elliptic curve affine points), backing Diffie–Hellman shared-secret symmetry (`main.tex:134`). -/
theorem scalar_smul_comm {G : Type*} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]
    (a b : ZMod q) (P : G) : a • (b • P) = b • (a • P) := by
  rw [smul_smul, mul_comm, ← smul_smul]

/-- Every element of a finite nonempty type lies in the support of
`Cslib.Probability.PMF.uniformOfFintype`. -/
theorem mem_support_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    a ∈ (Cslib.Probability.PMF.uniformOfFintype α).support := by
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-! ### ECDLP and ECDHP via `CslibFrontier` (`main.tex:134`) -/

/-- Elliptic Curve Discrete Logarithm experiment on a cyclic group `G` of order `q` with base point
`P`, delegating directly to `Cslib.Crypto.dlExperiment`. -/
noncomputable abbrev ecdlExperiment {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (P : G) (A : G → Cslib.ProbComp (ZMod q)) : Cslib.Crypto.Experiment :=
  Cslib.Crypto.dlExperiment q P A

/-- Elliptic Curve Discrete Logarithm advantage, delegating directly to
`Cslib.Crypto.dlAdvantage`. -/
noncomputable abbrev ecdlAdvantage {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (P : G) (A : G → Cslib.ProbComp (ZMod q)) : NNReal :=
  Cslib.Crypto.dlAdvantage q P A

/-- Elliptic Curve Diffie–Hellman experiment on a cyclic group `G` of order `q` with base point
`P`, delegating directly to `Cslib.Crypto.cdhExperiment`. -/
noncomputable abbrev ecdhExperiment {G : Type} [AddCommGroup G] [DecidableEq G] (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (P : G) (A : G → G → Cslib.ProbComp G) : Cslib.Crypto.Experiment :=
  Cslib.Crypto.cdhExperiment q P A

/-- Elliptic Curve Diffie–Hellman advantage, delegating directly to
`Cslib.Crypto.cdhAdvantage`. -/
noncomputable abbrev ecdhAdvantage {G : Type} [AddCommGroup G] [DecidableEq G] (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (P : G) (A : G → G → Cslib.ProbComp G) : NNReal :=
  Cslib.Crypto.cdhAdvantage q P A

/-- Solving ECDLP reduces directly to solving ECDHP (`main.tex:134`), recalled 1:1 from
`Cslib.Crypto.dlAdvantage_le_cdhAdvantage_dlToCDH`. -/
theorem ecdlAdvantage_le_ecdhAdvantage {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (P : G) (A : G → Cslib.ProbComp (ZMod q)) :
    ecdlAdvantage q P A ≤ ecdhAdvantage q P (Cslib.Crypto.dlToCDH A) :=
  Cslib.Crypto.dlAdvantage_le_cdhAdvantage_dlToCDH q P A

/-! ### Generic ECC Public-Key Encryption Interface and ECIES Construction -/

/-- Randomized public-key encryption keyed by an elliptic-curve scalar `r : ZMod q` and public
point `r • P : G`, matching EBAKE-SE's `Enc(Q_d, m)` / `Dec(r_d, c)` interface
(`main.tex:172, 247, 251, 255`). -/
structure EcPublicKeyEnc (G : Type) [AddCommGroup G] (q : ℕ) [Module (ZMod q) G] (P : G)
    (Message Ciphertext : Type) where
  /-- Randomized encryption under a public curve point `Q : G`. -/
  enc : G → Message → PMF Ciphertext
  /-- Deterministic decryption under a private scalar `r : ZMod q`. -/
  dec : ZMod q → Ciphertext → Option Message
  /-- Correctness: every ciphertext in the support of `enc (r • P) m` decrypts to `some m`. -/
  correct : ∀ (r : ZMod q) (m : Message) (c : Ciphertext),
    c ∈ (enc (r • P) m).support → dec r c = some m

/-- Standard ECIES / hashed-ElGamal public-key encryption for `BitVec w` payloads on any cyclic
group `G` of order `q` with base point `P` and key-derivation mask `kdf : G → BitVec w`. -/
noncomputable def eciesEnc {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (P : G) (w : ℕ) (kdf : G → BitVec w) : EcPublicKeyEnc G q P (BitVec w) (G × BitVec w) where
  enc Q m :=
    (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).map fun k ↦ (k • P, kdf (k • Q) ^^^ m)
  dec r c := some (kdf (r • c.1) ^^^ c.2)
  correct r m c hc := by
    rw [PMF.mem_support_map_iff] at hc
    rcases hc with ⟨k, _, rfl⟩
    simp only [Option.some.injEq]
    have hcomm : r • (k • P) = k • (r • P) := scalar_smul_comm r k P
    rw [hcomm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Symmetric encryption of `BitVec w` messages via one-time pad masking, reusing
`Cslib.Crypto.Protocols.PerfectSecrecy.otp`. -/
noncomputable abbrev bitVecXorSymEnc (w : ℕ) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (BitVec w) (BitVec w) (BitVec w) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp w

end Papers.arxiv_2207_13419
