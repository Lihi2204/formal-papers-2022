# Distributed Key Generation with Smart Contracts using zk-SNARKs (`arXiv:2212.10324`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the cryptographic primitives, off-chain zk-SNARK circuit
specifications, threshold and quorum arithmetic, Proof-of-Stake Sybil cost bounds, and `zkDKG`
smart-contract state machine from:

> Michael Sober, Max Kobelt, Giulia Scaffino, Dominik Kaaser, and Stefan Schulte,
> *Distributed Key Generation with Smart Contracts using zk-SNARKs*,
> `arXiv:2212.10324` (ACM SAC '23, DOI: `10.1145/3555776.3577677`).

## Source & Attribution

- **Title**: *Distributed Key Generation with Smart Contracts using zk-SNARKs*
- **Author(s)**: Michael Sober, Max Kobelt, Giulia Scaffino, Dominik Kaaser, Stefan Schulte
- **Copyright**: Copyright © 2022–2023 Michael Sober, Max Kobelt, Giulia Scaffino, Dominik Kaaser, Stefan Schulte (`\copyrightyear{2023}`)
- **Source**: https://arxiv.org/abs/2212.10324 (`arXiv:2212.10324v1`); DOI: https://doi.org/10.1145/3555776.3577677
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper (`main.tex`) is a protocol design and systems
paper containing a three-phase smart-contract protocol specification (Protocol 1), two off-chain
zk-SNARK circuit algorithms (Algorithms 1 and 2), threshold and quorum formulas (§4.1), dynamic
participation / Proof-of-Stake Sybil-resistance analysis (§3.4), and an empirical
Ethereum/Hardhat/ZoKrates evaluation (§5, Figures 1–3), without formal theorem environments.

This formalization models all mathematical and protocol components of Sections 2–4 under
standard Lean axioms:

- **Shamir Secret Sharing, Feldman's VSS, and Pedersen's DKG (§2.1–2.2)**: polynomial commitment
  verification completeness and exactness, discrete-log-free Lagrange binding to `C 0`, Pedersen
  DKG public-key and share aggregation, threshold reconstruction consistency, single-honest-dealer
  unauthorized coalition uniformity, and specialization to `Cslib.Crypto.PrimeOrderGroupFamily`.
- **Diffie-Hellman OTP Share Encryption & zk-SNARK Circuits (§3.1, §3.5, Algorithms 1–2)**:
  perfect secrecy of the additive finite-field one-time pad, Diffie-Hellman shared key symmetry
  and per-round uniqueness, Horner evaluation correctness (`evalpubpoly`), and completeness and
  soundness of Algorithm 1 (`justify`) and Algorithm 2 (`derive`).
- **`zkDKG` Smart Contract State Machine, Thresholds & Dynamic Participation (§3.3–3.5, Protocol 1,
  §4.1)**: exact ceiling formulas `⌈(n + 1)/2⌉` and `⌈(2n + 1)/3⌉`, Proof-of-Stake Sybil stake
  lower bounds, deterministic state transitions (`distribute`, `dispute`, `justify`,
  `enterKeyDerivation`, `derive`), honest-dealer dispute immunity with false-disputer exclusion,
  impossibility of justifying invalid shares, worst-case `minQualified = n` abort boundary,
  collateral preservation/slashing, and end-to-end key consistency.
- **Intended-Domain Joint Non-Vacuity Witnesses**: concrete non-degenerate 4-party `ZMod 7`
  (`G = 3 ≠ 0`, `t = 3`, `q_min = 3`, `collateral = 100`) witnesses inhabiting all-honest
  execution, false-dispute justification, dishonest-dealer exclusion/slashing, and worst-case
  abort.

The empirical gas consumption, proof-generation latency, and memory usage measurements in
Section 5 (`Fig. 1–3`, `main.tex:436–619`) are experimental benchmarks and are not formalized.

## Module Structure

| Module | Source sections (`main.tex`) | Key declarations (`Papers.arxiv_2212_10324.*`) |
| :--- | :--- | :--- |
| `FeldmanVSS.lean` | §2.1–2.2 (`193–216`) | `feldmanCommitments`, `evalPublicPoly`, `feldman_verify_iff_eq_share`, `feldman_reconstruct_smul_eq_commit_zero`, `dkgPublicKey_eq_aggSecret_smul`, `dkg_reconstruct_smul_eq_publicKey`, `dkg_unauthorized_view_uniform_of_honest_dealer`, `primeOrderGroup_dkg_reconstruct_smul_eq_publicKey` |
| `EncryptionAndAlgorithms.lean` | §3.1, §3.5, Alg. 1–2 (`241, 329–407`) | `fieldOTP`, `fieldOTP_perfectlySecret`, `dhSharedKey_symm`, `decryptShare_encryptShare`, `evalPubPolyLoop_eq_evalPubPolyHorner`, `evalPubPolyHorner_eq_sum`, `justify_complete`, `justify_sound_of_injective_hash`, `justify_unsatisfiable_of_invalid_share`, `derivePublicKey_qualified`, `derive_complete`, `derive_sound_of_injective_hash` |
| `ThresholdsAndProtocol.lean` | §3.3–3.5, Protocol 1, §4.1 (`250–388, 414–425`) | `dkgThreshold_eq_ceil`, `dkgMinQualified_eq_ceil`, `dkg_quorum_is_authorized`, `stepDistribute`, `stepDispute`, `stepJustify`, `stepEnterKeyDerivation`, `stepDerive`, `honest_dealer_justify_succeeds`, `dishonest_dealer_justify_fails`, `stepEnterKeyDerivation_aborts_of_worst_case`, `zkDKG_end_to_end_correctness`, `sybil_control_stake_lower_bound` |
| `Witnesses.lean` | §5 committee size `n = 4` (`457`) | `witness_honest_zkDKG_run`, `witness_false_dispute_honest_dealer_justifies`, `witness_dishonest_dealer_excluded_and_slashed`, `witness_worst_case_abort` |
| `Papers/arxiv_2212_10324.lean` | Root umbrella | Re-exports all four submodules |

### Upstream Libraries Reused

- `Cslib.Crypto.Protocols.SecretSharing.Shamir` (`Params`, `Randomness`, `authorized`, `share`,
  `reconstruct`, `authorized_univ`)
- `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear` (`reconstruct_share_eq_secret`,
  `reconstruct_share_sum`, `uniformOfFintype_map_restrict_share`,
  `Polynomial.lagrangeWeightAtZero`, `Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero`)
- `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir`
  (`shamirUniformAccessScheme`, `shamirUniform_mutualInfo_eq_zero`)
- `Cslib.Crypto.Protocols.PerfectSecrecy.Basic` & `Encryption` (`EncScheme`, `EncScheme.ofPure`,
  `EncScheme.perfectlySecret_iff_ciphertextIndist`)
- `CslibFrontier.Crypto.Computational.DiscreteLog` (`PrimeOrderGroupFamily`,
  `PrimeOrderGroupFamily.generator_ne_zero`)

## Formalization Notes

During formalization of `main.tex` (`arXiv:2212.10324`), four
literal indexing or notation discrepancies were identified in the printed specification of
Protocol 1 and Algorithms 1–2. In each case, the prose specification in Section 3 is internally
consistent; we formalize the intended repaired definitions while also recording compiling
witnesses for the literal printed expressions under standard Lean axioms:

1. **Protocol 1 Step 1(c) share index upper bound (`main.tex:290`, `arXiv:2212.10324`)**:
   Step 1(c) writes $S_i = \{ f_i(j) \mid 0 < j < n, j \neq i \}$, whereas participant indices
   range over $1 \le j \le n$ (`main.tex:197, 280`) and Step 1(d)(iii) (`main.tex:295`) checks
   $|S_i| = |P \setminus P_i| = n - 1$. For $n \ge 2$ and $1 \le i < n$, the strict upper bound
   $j < n$ yields only $n - 2$ indices (`protocol_step1c_literal_card_ne`), whereas $0 < j \le n$
   yields $n - 1$ (`protocol_step1c_repaired_card`).
2. **Protocol 1 Step 1(d)(iv) commitment count (`main.tex:296`, `arXiv:2212.10324`)**:
   Step 1(b) (`main.tex:289`) defines a degree-$(t - 1)$ polynomial with commitment list
   $C_i = \{c_0^i G, \dots, c_{t-1}^i G\}$ of length $t$, whereas Step 1(d)(iv) (`main.tex:296`)
   writes $|C_i| = t - 1$. For every $t \ge 1$, a degree-$(t - 1)$ polynomial carries $t \neq t - 1$
   coefficients (`protocol_step1d_commit_count_ne`), and `stepDistribute` checks
   `commits.length = cfg.threshold`.
3. **Algorithm 1 `evalpubpoly` loop indexing (`main.tex:369–371`, `arXiv:2212.10324`)**:
   Lines 369–371 iterate $k \leftarrow 1$ to $\mathrm{len}(c)$ and write
   `result <- add(c[len(c)-1-k]` (omitting the accumulator argument and closing parenthesis, and
   indexing `len(c) - 1 - k`). For 0-indexed arrays, $k = 1$ skips the leading term
   `c[len(c) - 1]` and $k = \mathrm{len}(c)$ evaluates index $-1$ (`evalPubPolyLiteral_index_oob`),
   disagreeing with the public polynomial `F(x)` (`evalPubPolyLiteral_counterexample`). The
   repaired 0-indexed loop (`evalPubPolyLoop`, `evalPubPolyHorner`) iterates $k = 0, \dots,
   \mathrm{len}(c) - 1$ with `result ← x • result + c[len(c) - 1 - k]` and is proved equal to
   $\sum_{r} x^r \cdot c_r$ (`evalPubPolyLoop_eq_evalPubPolyHorner`, `evalPubPolyHorner_eq_sum`).
4. **Algorithm 2 `derive` loop operation and index (`main.tex:400–401`, `arXiv:2212.10324`)**:
   Lines 400–401 iterate $k \leftarrow 1$ to $\mathrm{len}(coef)$ and write
   `pk <- mult(pk, coef[i])`, using a free index $i$ instead of the loop variable $k$ and `mult`
   instead of elliptic-curve point addition `add` (whereas the prose at `main.tex:381` and
   Protocol 1 Step 3(c) at `main.tex:320` specify $pk = \sum_{j=1}^n c_0^j G$ with `Infinity` as
   the additive identity). Fixing a constant index disagrees with the public-key sum
   (`deriveLiteral_counterexample`); `derivePublicKey` formalizes the intended point summation
   and is proved equal to `dkgPublicKey Q C` (`derivePublicKey_qualified`).
5. **Shamir threshold indexing convention**:
   In `main.tex:195–216`, $t$ denotes the minimum reconstructing coalition size (polynomial degree
   $\le t - 1$), whereas `Cslib.Crypto.Protocols.SecretSharing.Shamir.Params.threshold` denotes
   the maximum unauthorized coalition size $d = t - 1$. The alignment `params.threshold + 1 = t`
   makes authorized sets (`params.threshold + 1 ≤ s.card`) and commitment counts (`Fin (d + 1)`)
   match `main.tex` verbatim.
