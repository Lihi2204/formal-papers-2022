# Hardware Implementation of a Polar Code-based Public Key Cryptosystem (`arXiv:2212.13421`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the polar-code foundations, public key cryptosystem based on polar codes
(PKC-PC), algebraic and probabilistic decryption correctness and error bounds, and analytical
complexity, memory, and energy formulas of Reza Hooshmand, Farhad Naserizadeh, and Jalil Mazloum,
*"Hardware Implementation of a Polar Code-based Public Key Cryptosystem"* (`arXiv:2212.13421`).

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Hardware Implementation of a Polar Code-based Public Key Cryptosystem*
- **Author(s)**: Reza Hooshmand, Farhad Naserizadeh, Jalil Mazloum
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.13421 (`arXiv:2212.13421v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2212_13421.lean`: Umbrella export importing all five modules below.
- `Papers/arxiv_2212_13421/PolarCode.lean`: Arıkan kernel $F$, Kronecker power
  $G_{2^m} = F^{\otimes m}$, polar codes on `TauCeti.LinearCode`, exact minimum Hamming distance,
  parity-check matrix $H_P$ (Section 2.1 Step 6), invertibility of principal submatrices
  $(G_{2^m})_{\mathcal{A}, \mathcal{A}}$, `TauCeti.IsInformationSet`, encoding decomposition
  Equation (4), and rate Equation (5) via `PaperLib`'s `Coding.linearCodeRate`.
- `Papers/arxiv_2212_13421/Channels.lean`: Finite-output B-DMC symmetric capacity $I(W)$
  (Equation (1)) and Bhattacharyya parameter $Z(W)$ (Equation (2)) via
  `Cslib.Probability.PMF.bhattacharyya`, $\mathrm{BEC}(\varepsilon)$ and $\mathrm{BSC}(p)$
  identities, one-step channel polarization bounds, Equation (3) BEC recursion, and Bhattacharyya
  channel sorting (Section 2.1 Steps 2–4).
- `Papers/arxiv_2212_13421/SuccessiveCancellation.lean`: $2^m$-fold DMC extension via
  `Cslib.Probability.PMF.pi`, synthetic subchannels $W_{2^m}^{(i)}$, successive-cancellation
  decoding Equations (6)–(7), Arıkan's SC block error bound Equation (8), translation-invariant
  all-zero-frozen invariance and $\mathrm{BSC}(p)$ error bound, noiseless SC exact recovery for
  $0 \le p < 1/2$, and scaling-exponent rate threshold Equation (9).
- `Papers/arxiv_2212_13421/PkcPc.lean`: PKC-PC KeyGen (Algorithm 1), Encryption (Algorithm 2),
  Decryption (Section 3.3 / Algorithm 2), systematic key identity
  $S^{-1} G_{\mathcal{A}} P = [I_k \mid Q]$, permutation equivalence via
  `TauCeti.IsPermutationEquivalent`, public and secret syndrome invariance via
  `Cslib.Code.syndrome`, exact SC decryption failure rate reduction and Bhattacharyya bound,
  bounded-weight exact decryption, and probabilistic `Cslib.Crypto.PKE` instantiation with
  `Cslib.Crypto.PKE.Correct`.
- `Papers/arxiv_2212_13421/ComplexityAndMetrics.lean`: Table 1 encryption and decryption
  complexity dominance of PKC-PC over McEliece, Section 4.2 memory formulas and exact comparison,
  Section 4.3 energy consumption formula and execution-time monotonicity, and concrete
  non-degenerate end-to-end witnesses on the $[8, 4, 4]_2$ polar code, $\mathrm{BEC}(1/2)$, and
  $(n, k, t) = (256, 16, 16)$.

## Main Results

All public declarations live in `namespace Papers.arxiv_2212_13421`.

| Source item (`arXiv:2212.13421`) | Lean declarations |
| :--- | :--- |
| Section 2, Eq. (1)–(2) | `BDMC`, `channelCapacity`, `channelBhattacharyya`, `channelCapacity_mem_Icc`, `channelBhattacharyya_mem_Icc`, `becChannel`, `bec_bhattacharyya_eq`, `bec_capacity_eq`, `bscZMod2`, `channelBhattacharyya_bscZMod2` |
| Section 2.1, Step 1 | `arikanKernel`, `polarTransformMatrix`, `polarTransformMatrix_mul_self`, `polarTransformMatrix_isLowerTriangular`, `polarTransformMatrix_diag`, `polarEncodeEquiv` |
| Section 2.1, Step 2, Eq. (3) | `polarMinusChannel`, `polarPlusChannel`, `channelBhattacharyya_polarPlusChannel`, `channelBhattacharyya_polarMinusChannel_le`, `channelBhattacharyya_polarMinusChannel_bec`, `becBhattacharyyaRec`, `becBhattacharyyaRec_mem_Icc`, `becBhattacharyyaRec_eq_polarBecPoly_reverse` |
| Section 2.1, Steps 3–4 | `bhattacharyyaSortPerm`, `bhattacharyyaSortPerm_monotone`, `bhattacharyyaInfoSet`, `bhattacharyyaFrozenSet`, `card_bhattacharyyaInfoSet`, `card_bhattacharyyaFrozenSet`, `bhattacharyyaInfoSet_le_frozen` |
| Section 2.1, Steps 5–6 | `polarGeneratorMatrix`, `polarCode`, `isGeneratorMatrix_polarGeneratorMatrix`, `finrank_polarCode`, `hammingMinDist_polarCode_eq_inf'`, `polarParityCheckMatrix`, `polarGeneratorMatrix_mul_parityCheck_transpose_eq_zero`, `isParityCheckMatrix_polarParityCheckMatrix` |
| Section 2.1, principal submatrix | `polarPrincipalSubmatrix`, `polarPrincipalSubmatrix_isLowerTriangular`, `polarPrincipalSubmatrix_diag`, `polarPrincipalSubmatrix_det`, `isUnit_polarPrincipalSubmatrix`, `isInformationSet_polarCode` |
| Section 2.2, Eq. (4)–(5) | `polarEncode_eq_add_frozen`, `linearCodeRate_polarCode` |
| Section 2.3, Eq. (6)–(8) | `dmcExtend`, `polarizedSubchannel`, `polarSCBitDecision`, `polarSCBitDecision_eq_zero_iff_ratio_ge_one`, `polarSCDecode`, `polarSCDecode_eq_frozen_of_notMem`, `polarSCDecode_eq_decision_of_mem`, `sc_mean_blockError_le_sum_bhattacharyya`, `polarSCBlockError_eq_zero_of_add_invariant`, `sc_zeroFrozen_bsc_blockError_le_sum_bhattacharyya`, `polarSCDecode_noiseless_bsc` |
| Section 2.3, Eq. (9) | `scalingRateThreshold`, `scalingRateThreshold_lt_capacity`, `scalingRateThreshold_mono_length` |
| Section 3.1, Algorithm 1 | `pkcPermLeft`, `pkcPermRight`, `pkcPermMatrix`, `isUnit_pkcPermMatrix`, `pkcPermMatrix_inv_eq_transpose`, `pkcSecretGen`, `generatedBy_pkcSecretGen`, `pkcScrambleMatrix`, `isUnit_pkcScrambleMatrix`, `pkcPublicKey`, `pkcEncMatrix`, `pkcKeyGen_systematic_form`, `isPermutationEquivalent_pkcPublicCode`, `finrank_pkcPublicCode`, `hammingMinDist_pkcPublicCode`, `pkcPublicParityCheck`, `isParityCheckMatrix_pkcPublicParityCheck` |
| Section 3.2, Algorithm 2 (Enc) | `pkcEncrypt`, `pkcEncrypt_apply_lt`, `pkcEncrypt_apply_ge`, `pkcPublicSyndrome_encrypt` |
| Section 3.3, Algorithm 2 (Dec) | `pkcUnpermute`, `hammingNorm_vecMul_pkcPermMatrix_inv`, `pkcUnpermute_encrypt`, `pkcUnpermute_encrypt_eq_polarEncode_add`, `pkcSecretSyndrome_unpermute_encrypt`, `pkcRecoverMessage`, `pkcRecoverMessage_encoderInput`, `pkcDecryptSC`, `pkcDecryptSC_encrypt_zero_err`, `pkcSCDecryptionFailureRate`, `pkcSCDecryptionFailureRate_le_sum_bhattacharyya`, `pkcDecryptMinDist`, `pkcDecryptMinDist_encrypt_eq_some`, `pkcPKE`, `pkcPKE_correct` |
| Section 3.3, Table 1 | `pkcPublicKey_bitSize_eq`, `mcElieceEncOps`, `pkcEncOps`, `mcElieceDecOps`, `pkcDecOps`, `pkcDecOpsNatLog`, `encOps_div_eq_perBit`, `pkcEncOps_lt_mcElieceEncOps`, `pkcDecOps_lt_mcElieceDecOps`, `pkcDecOpsPerBit_lt_mcElieceDecOpsPerBit`, `pkcDecOpsNatLog_lt_mcElieceDecOps` |
| Section 4.2, memory formulas | `pkcEncMemory`, `pkcDecMemory`, `pkcDecMemory_eq_encMemory_add`, `pkcEncMemory_lt_pkcDecMemory`, `pkcEncMemory_mono`, `pkcDecMemory_mono` |
| Section 4.3, energy formula | `energyConsumption`, `energyConsumption_eq_execTime`, `energyConsumption_lt_of_execTime_lt` |
| Concrete end-to-end witnesses | `polar844_pkc_witness`, `pkcPKE_844_correct_witness`, `bec_half_844_infoSet_witness`, `table1_256_16_16_witness` |

## Upstream Dependencies

- **`Mathlib`**: linear algebra, matrices, `ZMod 2`, `PMF`, `Finset`, `hammingDist`/`hammingNorm`,
  and real analysis (`Real.log`, `Real.logb`, `Real.rpow`).
- **`TauCeti`**: `TauCeti.LinearCode`, `Matrix.generatedBy`, `Matrix.checkedBy`,
  `LinearCode.IsGeneratorMatrix`, `LinearCode.IsParityCheckMatrix`, `Set.hammingMinDist`,
  `TauCeti.IsPermutationEquivalent`, and `TauCeti.IsInformationSet`.
- **`CslibFrontier` / `Cslib`**: `Cslib.Probability.PMF.bhattacharyya`, `Cslib.Probability.PMF.pi`,
  `Cslib.Code.syndrome`, `Cslib.ProbComp`, `Cslib.Crypto.PKE`, and `Cslib.Crypto.PKE.Correct`.
- **`PaperLib`**: `PaperLib.InformationTheory.Coding.linearCodeRate`
  (`PaperLib.InformationTheory.Coding.CyclicGenerator`).

## Scope

This formalization covers all mathematical definitions, constructions, algebraic identities,
probabilistic decoding bounds, PKE correctness theorems, Table 1 complexity comparisons, and
analytical memory and energy formulas in Sections 2–4 of `arXiv:2212.13421`. Section 3.4 summarizes
cryptographic security reductions proved in reference [16] without proofs in this paper, and
Sections 4.1–4.4 report empirical Raspberry Pi 3 hardware benchmarks (execution times, measured
kBytes, CPU utilization, and temperature) rather than mathematical theorems; those empirical
measurements are outside formal theorem-proving scope.

In addition, four minor typographical conventions in the source preprint (`arXiv:2212.13421`) are
normalized to standard mathematical definitions:
- Equation (1) (Section 2) omits the numerator $W(y \mid x)$ inside the logarithm in the
  typeset display; `channelCapacity` implements the standard Arıkan [20] symmetric capacity
  $\sum_{y, x} \frac{1}{2} W(y \mid x) \log_2 \frac{W(y \mid x)}{\frac{1}{2} W(y \mid 0) + \frac{1}{2} W(y \mid 1)}$.
- Section 2.1, Step 2 prints the upper loop limit as $2^{n-1}$ whereas Section 3.1, Algorithm 1,
  Step 3 gives the intended bound $2^{m-1}$ for $n = 2^m$.
- Section 3.2 prose writes $w_H(e) < t$ while Algorithm 2 (Enc), Step 2 writes $w_H(e) \le t$;
  `pkcDecryptMinDist_encrypt_eq_some` and `pkcPKE_correct` establish exact recovery for the sharper
  inclusive bound $w_H(e) \le t$ whenever $2 t < d_{\min}$.
- Algorithm 2 (Dec), Step 3 writes shorthand $u_{\mathcal{A}(s)} := \mathrm{Msb}_k(u)$, while
  Section 3.3 prose specifies selecting the coordinates indexed by $\mathcal{A}(s)$;
  `pkcRecoverMessage` follows the coordinate projection onto $\mathcal{A}(s)$.

## Formalization Notes

- **Equation (3) bit-reversal indexing relative to natural Kronecker order** (Section 2.1,
  Steps 1–2, Equation (3), and Section 3.1, Algorithm 1, Steps 2–3 of `arXiv:2212.13421`):
  Section 2.1 Step 1 defines $G_n = F^{\otimes m}$ in natural Kronecker order (without the
  bit-reversal permutation $B_n$), while Equation (3) defines the BEC Bhattacharyya recursion by
  $Z(W_{2k}^{(i)}) = 2 Z(W_k^{(i)}) - Z^2(W_k^{(i)})$ for $1 \le i \le k$ and
  $Z(W_{2k}^{(i)}) = Z^2(W_k^{(i-k)})$ for $k + 1 \le i \le 2k$. That recursion evaluates the
  iterated BEC polarization polynomial along the *reversed* binary path of $i$
  (`Papers.arxiv_2212_13421.becBhattacharyyaRec_eq_polarBecPoly_reverse`), matching Arıkan's
  bit-reversed convention rather than the natural-order path of $F^{\otimes m}$. Concretely, at
  $m = 2$, $i = 1$ (1-based index $2$), and $\varepsilon = 1/2$, Equation (3) evaluates to $7/16$,
  whereas the natural-order path `[false, true]` evaluates to $9/16$; this distinction is witnessed
  under standard Lean axioms by
  `Papers.arxiv_2212_13421.becBhattacharyyaRec_vs_natural_path_witness`.
