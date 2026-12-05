# Hardware Acceleration for Third-Generation FHE and PSI Based on It (`arXiv:2204.11334`)

## Source & Attribution

- **Title**: *Hardware Acceleration for Third-Generation FHE and PSI Based on It*
- **Author(s)**: Zhehong Wang, Dennis Sylvester, Hun-Seok Kim, David Blaauw
- **Copyright**: Copyright © 2022 Zhehong Wang, Dennis Sylvester, Hun-Seok Kim, David Blaauw (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11334 (`arXiv:2204.11334`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes in Lean 4 (`v4.36.0`) the mathematical definitions, cryptographic subroutines, homomorphic lookup-table and unbalanced Private Set Intersection (PSI) constructions, negacyclic NTT/INTT and Barrett-reduction algorithms, and analytical compute-pipeline resource bounds from Sections 2–4 and Appendices A–E of *Hardware Acceleration for Third-Generation FHE and PSI Based on It* (`arXiv:2204.11334`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using canonical polynomial-ring and modular-arithmetic carriers from `Mathlib` and `CslibFrontier`:

- `Cslib.Negacyclic` (`CslibFrontier.Foundations.Algebra.Negacyclic`) for the negacyclic ring $\mathbb{Z}_Q[X]/(X^N + 1)$, `Cslib.Negacyclic.rotMatrix`, and `Cslib.Negacyclic.abs_negacyclicMul_le`.
- `Cslib.Crypto.negacyclicEquiv` (`CslibFrontier.Crypto.Computational.SIS.Polynomial`) witnessing $\mathbb{Z}_Q[X]/(X^N + 1) \simeq_{\mathbb{Z}_Q} \mathrm{AdjoinRoot}(X^N + 1)$.
- `ZMod.modulusSwitch` (`CslibFrontier.Foundations.Data.ZMod.ModulusSwitch`) for LWE/RLWE decryption rounding $\lfloor (t/q) \cdot x \rceil \bmod t$.
- `Cslib.dft` (`CslibFrontier.Foundations.Algebra.DFT`) and `IsPrincipalRoot` (`CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal`) for the twisted DFT bridge and principal-root characterization of the negacyclic NTT.

**Scope note on empirical measurements:** Section 5 (`main.tex:395–568`, Tables 2 and 4–6) reports empirical runtime, throughput, and PCIe I/O measurements collected on an AWS F1 FPGA instance. Those experimental hardware timings are outside the scope of formal mathematical proof; the algebraic parameter consistency checks for Table 1 (`main.tex:401–424`) and Section 5.3 (`main.tex:463`) are formalized in `table1_parameter_sets_witness`.

## Modules

- `Papers/arxiv_2204_11334.lean` — Top-level umbrella re-exporting all six submodules.
- `Papers/arxiv_2204_11334/Defs.lean` — Core definitions and API lemmas for LWE, RLWE, `RLWE'`, RGSW, gadget decomposition, `RLWE ⊗ RGSW`, `CMUX`, `BlindRotate`, RLWE-to-LWE extraction, RLWE key switch, and coefficientwise noise bounds (`PolyNoiseBound`).
- `Papers/arxiv_2204_11334/CryptoPrimitives.lean` — Decryption correctness, additive homomorphism, homomorphic NAND, RLWE-to-LWE sample extraction, gadget decomposition, external product `RLWE ⊗ RGSW`, FHEW accumulator, `CMUX`, `BlindRotate`, RLWE key switching, and formalization-note counterexamples.
- `Papers/arxiv_2204_11334/HomomorphicLUT.lean` — Unpacked `CMUX` tree, vertically packed homomorphic LUT, odd-index Galois substitution (`galoisSub`), RLWE substitution, even/odd extraction, and full recursive RLWE expansion (`rlweExpand`).
- `Papers/arxiv_2204_11334/PSIProtocol.lean` — Polynomial-difference vs. LUT-indicator PSI, permutation-based hashing, RGSW second-column reconstruction, end-to-end optimized unbalanced PSI correctness (`optimized_psi_correct`), and communication/CMUX complexity bounds.
- `Papers/arxiv_2204_11334/NTT.lean` — Iterative Cooley–Tukey NTT (`alg:alg2`), Gentleman–Sande INTT (`alg:alg1`), exact inversion and negacyclic convolution theorems, `Cslib.dft` bridge, prime-modulus $2N$-th root existence, Barrett modular reduction, and Section 4.4 asymmetric vs. symmetric pipeline analysis.
- `Papers/arxiv_2204_11334/Witnesses.lean` — Unconditional non-degenerate joint-hypothesis witnesses for all headline theorems and Table 1 / Section 5.3 parameter sets.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2204_11334`.

| Source Location (`main.tex`) | Mathematical Content | Lean Declarations |
|---|---|---|
| §2.2, `eq:LWE` (`L118–126`) | LWE encryption, decryption, additive homomorphism | `LWECiphertext`, `lweEncrypt`, `lweDecrypt`, `lweDecrypt_lweEncrypt`, `isLWEEnc_add` |
| §2.2, `eq:RLWE` (`L127–137`) | RLWE in $\mathbb{Z}_Q[X]/(X^N+1)$, decryption, ring equivalence | `RLWECiphertext`, `rlweEncrypt`, `rlweDecrypt`, `rlweDecrypt_rlweEncrypt`, `rlweRingEquiv` |
| §2.2, `eq:RGSW`, `eq:RLWEPrime`, `eq:RLWEtimesRGSW` (`L142–164`) | `RLWE'`, RGSW, base-$B_G$ gadget decomposition, external product `RLWE ⊗ RGSW` + noise bound | `RLWEPrime`, `RGSWCiphertext`, `IsGadgetDecomp`, `gadgetDecomp_isGadgetDecomp`, `gadgetDecomp_polyNoiseBound`, `rlweMulRGSWWithDecomp_enc`, `rlweMulRGSW_enc`, `polyNoiseBound_rgsw_gadget_sum` |
| §2.3 (`L173–180`) | Homomorphic NAND MSB encoding and FHEW homomorphic accumulator | `nand_msb_encoding`, `nand_literal_text_counterexample`, `fhewAccum`, `fhewAccum_enc` |
| §2.4, `eq:CMUX` (`L186–198`) | Homomorphic `CMUX` multiplexer and noise growth | `cmux`, `cmux_enc`, `cmux_enc_bounded` |
| §2.4, `eq:blindrotate` (`L199–210`) | Single-step and multi-bit `BlindRotate` | `blindRotate`, `blindRotate_enc`, `blindRotateBits`, `blindRotateBits_enc` |
| §2.4 (`L217–223`) | Unpacked `CMUX` tree ($2^k - 1$ gates) and vertically packed LUT ($2^m - 1 + r$ gates; $138$ for $k=18, N=2048$) | `cmuxTree`, `cmuxTreeCount_eq`, `cmuxTree_enc`, `packLUTPoly`, `verticalPackedLUT`, `verticalPackedLUTCmuxCount_eq`, `verticalPackedLUT_benchmark_18_2048`, `verticalPackedLUT_enc`, `verticalPackedLUT_decrypt` |
| §2.4, `eq:KSvector`, `eq:KS` (`L224–236`) | RLWE key switching (scaled & raw) | `RLWEKeySwitchKey`, `rlweKeySwitch`, `rlweKeySwitch_enc`, `rlweKeySwitch_encRaw` |
| §3.1, `eq:PSIprod` (`L246–260`) | Product-of-differences PSI vs. LUT indicator (zero non-member leakage) | `psiDiffProd`, `psiDiffProd_eq_zero_iff`, `psiIndicator`, `psiIndicator_eq_of_not_mem`, `psiDiffProd_leaks_nonmember` |
| §3.2 & App. B, `eq:RLWEsubseven` (`L269–277`, `L587–599`) | Odd-index Galois substitution $X \mapsto X^k$, RLWE substitution, even/odd extraction, recursive RLWE expansion with $N^{-1}$ pre-scaling | `galoisSub`, `galoisSub_mul`, `galoisSub_polyNoiseBound`, `rlweSubstitute`, `rlweSubstitute_encRaw`, `galoisSub_N_add_one_extract_even`, `galoisSub_N_add_one_extract_odd`, `rlweExpand`, `rlweExpand_encRaw`, `rlweExpand_prescaled_encRaw` |
| §3.3 & App. C, `eq:permhash`, `eq:permhashdeduce` (`L278–288`, `L600–613`) | Permutation-based hashing bin-position bijection and bin-local LUT correctness | `permHashHigh`, `permHashLow`, `permHashPos`, `permHash_eq_iff`, `permHashBinLUT`, `permHashBinLUT_correct` |
| §3.3, `eq:RGSWseccol` (`L289–293`) | RGSW second-column reconstruction via `RLWE(-z)` | `reconstructRGSW`, `reconstructRGSW_enc` |
| §3.3 (`L294–308`) | End-to-end optimized unbalanced PSI protocol correctness and communication/CMUX bounds ($2N\times$ comm reduction; $4096\times$ at $N=2048$) | `packQueryBitsPoly`, `unpackQueryRGSW`, `evalOptimizedPSI`, `optimized_psi_correct`, `comm_reduction_factor`, `comm_benchmark_18_6_2048`, `optimizedTotalCMUX_eq` |
| §4.1 (`L320–328`) | Barrett modular reduction | `barrettReduce`, `barrettReduce_eq_mod` |
| §4.4 (`L374–394`) | Asymmetric vs. symmetric INTT/NTT pipeline latency, TF memory ($> \log_2 N \times$), 50% buffer saving, $\log_2 N \times$ poly-mult reduction, utilization $< 1$, $N=2048$ benchmark | `PipelineConfig`, `asym_higher_throughput_than_single_sym`, `asymTFMemory_eq`, `asym_tfMemory_reduction`, `asym_polyBuffers_half`, `asym_polyMult_reduction`, `symRuntimeUtilization_lt_one`, `pipeline_benchmark_N2048` |
| App. A, `eq:RLWE2LWE` (`L578–586`) | RLWE-to-LWE sample extraction | `rlweToLWEAt`, `rlweToLWE`, `rlweToLWE_a_eq`, `isLWEEnc_rlweToLWEAt`, `lweDecrypt_rlweToLWE` |
| App. D–E, `alg:alg1`, `alg:alg2` (`L614–667`) | Iterative Cooley–Tukey NTT, Gentleman–Sande INTT, exact inversion, twisted `Cslib.dft` equivalence, negacyclic convolution theorem, prime-modulus root existence | `bitRev`, `twiddleTable`, `ntt`, `intt`, `intt_ntt`, `ntt_intt`, `ntt_spec`, `ntt_eq_dft_twist`, `isPrincipalRoot_sq_of_negacyclic`, `ntt_negacyclicMul`, `intt_ntt_mul`, `exists_negacyclic_root_zmod` |
| §5.1, §5.3 (`L401–424`, `L463`) & Non-vacuity | Non-degenerate witnesses for LWE, vertical-packed LUT, optimized PSI, NTT convolution, and Table 1 / PSI parameter checks | `lwe_nonvacuity_witness`, `verticalPackedLUT_nonvacuity_witness`, `optimized_psi_nonvacuity_witness`, `ntt_convolution_nonvacuity_witness`, `table1_parameter_sets_witness` |

## Formalization Notes

During formalization against `main.tex` (`arXiv:2204.11334`), three typographical slips in the source statements were identified, verified by counterexample under standard Lean axioms, and formalized alongside their intended mathematical formulations:

1. **Homomorphic NAND value assignment (`main.tex:175`, `arXiv:2204.11334`)**: Section 2.3 writes: *"The result of the NAND can be extracted from the sum $m_1+m_2+2 \bmod 4$. If the sum is $2$ or $3$, then $NAND(m_1,m_2) = 0$. Otherwise, if the sum is $0$, then $NAND(m_1,m_2) = 1$. Thus, the NAND is encoded in the MSB of the sum."* The prose swaps $0$ and $1$: for $(m_1,m_2) \in \{(0,0),(0,1),(1,0)\}$, the sum modulo $4$ is $2$ or $3$, whose MSB is $1 = \mathrm{NAND}(m_1,m_2)$, whereas for $(1,1)$ the sum is $0$, whose MSB is $0 = \mathrm{NAND}(1,1)$. We prove both the refutation of the literal prose assignment (`Papers.arxiv_2204_11334.nand_literal_text_counterexample`) and the intended MSB encoding (`Papers.arxiv_2204_11334.nand_msb_encoding`).
2. **Omitted radix weights in gadget decomposition equations (`main.tex:156` and `main.tex:232`, `arXiv:2204.11334`)**: Section 2.2 (`main.tex:156`) writes $\boldsymbol{a} = \sum_{i=0}^{dc-1}\boldsymbol{a}'[i]$ and $\boldsymbol{b} = \sum_{i=0}^{dc-1}\boldsymbol{b}'[i]$ without the radix powers $B_G^i$, and Section 2.4 (`main.tex:232`) similarly writes $\boldsymbol{a} = \sum_{j=0}^{dc-1}\boldsymbol{a}[j]$ without $B_{KS}^j$, even though `eq:RLWEPrime` (`main.tex:152`) and `eq:KSvector` (`main.tex:229`) multiply entry $i$ by $B_G^i$ and $B_{KS}^j$. Without the radix weights, `eq:RLWEtimesRGSW` and `eq:KS` fail for any $B > 1$ (`Papers.arxiv_2204_11334.unweighted_rgsw_decomp_counterexample` and `Papers.arxiv_2204_11334.unweighted_keySwitch_counterexample`). Formalizing base-$B$ decomposition with the standard weights $\sum_{i=0}^{dc-1} B^i d[i] = p$ (`IsGadgetDecomp`, `gadgetDecomp_isGadgetDecomp`) yields the full correctness theorems `rlweMulRGSW_enc`, `rlweKeySwitch_enc`, and `rlweKeySwitch_encRaw`.
3. **Algorithm 2 NTT outer-loop initialization (`main.tex:651`, `alg:alg2`, `arXiv:2204.11334`)**: Algorithm 2 initializes its outer loop as `\For{$(m\gets N;\ m < N;\ m\gets 2m)$}`. Because $N < N$ is always false, the literal loop executes zero iterations and acts as the identity map (`Papers.arxiv_2204_11334.nttLiteral_eq_id`), failing to invert `alg:alg1` or compute negacyclic convolution (`Papers.arxiv_2204_11334.nttLiteral_counterexample` at $Q=17, N=4, \psi=2$). With the standard Cooley–Tukey initialization $m \gets 1$ (doubling $m$ while $m < N$, matching the paper's reference to Longa–Naehrig), `Papers.arxiv_2204_11334.ntt` satisfies exact left/right inversion (`intt_ntt`, `ntt_intt`), the twisted DFT specification (`ntt_spec`, `ntt_eq_dft_twist`), and the negacyclic convolution theorem (`ntt_negacyclicMul`, `intt_ntt_mul`).

Minor notation notes handled quietly in the formalization:
- In Appendix B (`main.tex:598`), the text writes $k = n/2^s + 1$ using the LWE dimension symbol $n$ where the RLWE degree $N$ is meant (cf. `main.tex:589`, $k = N + 1$), and leaves implicit the monomial shift $X^{-2^s}$ on the subtraction branch that aligns extracted odd-indexed sub-polynomials back to index $0$. Both are formalized cleanly in `rlweExpandAux` and `rlweExpand_prescaled_encRaw`.
- In Section 2.2 (`main.tex:129–132`), the prose refers to the RLWE secret polynomial as $\boldsymbol{s}$ while `eq:RLWE` and the rest of the paper denote it by $\boldsymbol{z}$; our formalization uniformly uses `z`.
