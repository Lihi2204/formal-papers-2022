# Heal the Privacy: Functional Encryption and Privacy-Preserving Analytics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Heal the Privacy: Functional Encryption and Privacy-Preserving Analytics*
by Alexandros Bakas and Antonis Michalas (`arXiv:2205.03083`), verified with zero `sorry` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Heal the Privacy: Functional Encryption and Privacy-Preserving Analytics*
- **Author(s)**: Alexandros Bakas, Antonis Michalas
- **Copyright**: Copyright © 2022 Alexandros Bakas, Antonis Michalas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03083 (`arXiv:2205.03083v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2205_03083` across the modules under
`Papers/arxiv_2205_03083/`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2205_03083/MIFE.lean` | Definition 1 (`SymmetricMIFE`), Figure 1 (`mifeL1`), linear-combination MIFE (`mifeLinear`), structured datasets & Table 1 witness, Algorithm 1 (`encryptDataset`), and `PSFE.Read` noisy decryption identities. |
| `Papers/arxiv_2205_03083/DifferentialPrivacy.lean` | Definitions 2–5 (`NeighbouringDatasets`, `EpsDP`, Laplace distribution via `TauCeti`, `laplaceMechanism`) and Section 7.3 Theorem (`psfeRead_epsDP`, `psfeReadMifeL1_epsDP`, `psfeReadMifeLinear_epsDP`, `psfeRead_not_epsDP_of_unbounded_sensitivity`). |
| `Papers/arxiv_2205_03083/ProtocolSecurity.lean` | Section 6 cryptographic setup (`PSFECryptoSuite`, `psfeGen`), Section 7.1 Attack 1 (`rsaGame`), and Section 7.2 Proposition 1 (`proposition_RSA`) plus collision sharpness witness (`rsa_succeeds_of_hash_collision`). |
| `Papers/arxiv_2205_03083/KeySubstitution.lean` | Section 7.1 Attack 2 (`ksaGame`) and Section 7.2 Proposition 2 (`proposition_KSA_wordSig`) via a two-channel uniform strict oracle-PPT union bound against MA (`m₉`) and CSP (`m₈`). |
| `Papers/arxiv_2205_03083/KeySubstitutionPKE.lean` | Full `PSFECryptoSuite` Key Substitution Attack (`ksaPKEGame`) with `pk_A` public-key encryption around `sk_f'` in `m₉` (`main.tex:503`), replay rejection (`ksa_pke_ma_replay_rejected`), and Proposition 2 (`proposition_KSA`). |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition 1: Symmetric-key MIFE (`main.tex:314-323`) | `SymmetricMIFE`, `SymmetricMIFE.Correct`, `SymmetricMIFE.UniversalCorrect` |
| Figure 1: `MIFE_{ℓ₁}` (`main.tex:327-353`) | `mifeL1Enc`, `mifeL1KeyGen`, `mifeL1Dec`, `mifeL1`, `mifeL1_universalCorrect`, `mifeL1_correct` |
| Definition 2: Neighbouring datasets (`main.tex:369-374`) | `NeighbouringDatasets`, `neighbouringDatasets_iff_l1Norm_le_one`, `neighbouringDatasets_imp_hammingAdjacent` |
| Definition 3: `ε`-DP (`main.tex:376-384`) | `EpsDP`, `DatasetEpsDP`, `epsDP_toMeasure_iff_differentiallyPrivate` |
| Definition 4: Laplace distribution (`main.tex:392-400`) | `TauCeti.Probability.laplacePDFReal`, `TauCeti.Probability.laplaceMeasure`, `laplacePDFReal_formula`, `laplace_mean_zero`, `laplace_variance_eq` |
| Definition 5: Laplace Mechanism (`main.tex:404-412`) | `laplaceMechanism`, `laplaceMechanism_eq_laplaceMeasure`, `laplaceMechanism_epsDP` |
| Algorithm 1: Dataset Encryption (`main.tex:446-476`) | `CellValue`, `EncryptedCell`, `MAKeyTables`, `encryptDataset`, `encryptDataset_categorical`, `encryptDataset_ordinal`, `encryptDataset_numerical` |
| Section 6: `PSFE.Gen` & `PSFE.Read` (`main.tex:433-542`) | `PSFECryptoSuite`, `PSFEEntityKeys`, `psfeGen`, `psfeRead_dec_eq_sub`, `psfeRead_linear_dec_eq_sub` |
| Attack 1: Result Substitution Attack (`main.tex:555-557`) | `RSAAdversary`, `IsRSAAdversaryPPT`, `rsaOracle`, `rsaAccepts`, `rsaGame` |
| Attack 2: Key Substitution Attack (`main.tex:559-561`) | `KSAAdversary`, `IsKSAAdversaryPPT`, `ksaOracle`, `ksaAccepts`, `ksaGame`, `ksaPKEOracle`, `ksaPKEAccepts`, `ksaPKEGame` |
| Proposition 1: Result Substitution Attack Soundness (`main.tex:568-586`) | `rsa_replay_rejected`, `rsaToForger`, `isOraclePPT_rsaToForger`, `succProbability_rsaGame_le_eufCmaGame`, `proposition_RSA_wordSig`, `proposition_RSA` |
| Proposition 2: Key Substitution Attack Soundness (`main.tex:588-607`) | `ksa_ma_replay_rejected`, `ksa_csp_replay_rejected`, `ksa_pke_ma_replay_rejected`, `ksaToMAForger`, `ksaToCSPForger`, `ksaPKEToMAForger`, `ksaPKEToCSPForger`, `succProbability_ksaGame_le_add`, `succProbability_ksaPKEGame_le_add`, `proposition_KSA_wordSig`, `proposition_KSA` |
| Theorem (Section 7.3): Differential Privacy of `PSFE.Read` (`main.tex:612-630`) | `laplacePDFReal_ratio_le_exp`, `psfeReadMechanism`, `psfeRead_epsDP`, `psfeReadMifeL1Mechanism`, `psfeReadMifeL1_epsDP`, `psfeReadMifeLinear_epsDP` |

## Upstream Dependencies Used

- **`TauCeti`**: `TauCeti.Probability.Distributions.Laplace.Basic` (`laplacePDFReal`,
  `laplacePDF`, `laplaceMeasure`, `laplacePDFReal_of_pos`, `integral_id_laplaceMeasure`,
  `variance_id_laplaceMeasure`, `laplaceMeasure_map_add_const`,
  `isProbabilityMeasure_laplaceMeasure`).
- **`CslibFrontier`**:
  - `CslibFrontier.Privacy.DifferentialPrivacy.{Basic,Hamming,Sensitivity}`
    (`Cslib.Privacy.DifferentiallyPrivate`, `Cslib.Privacy.HammingAdjacent`,
    `Cslib.Privacy.Sensitivity`).
  - `CslibFrontier.Crypto.Computational.{Signature,WordSignature,HashAndSign,CollisionResistant}`
    (`SignatureScheme`, `WordSignatureScheme`, `HashAndSign.scheme`,
    `SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign`, `CollisionResistant`).
  - `CslibFrontier.Crypto.Computational.Encryption.CCA` (`Encryption.WordINDCCA2`).
  - `CslibFrontier.Crypto.Negligible` (`Negligible`, `negligible_of_le`, `Negligible.add_fun`).

## Formalization Notes

All discrepancies below refer to the compiled LaTeX source `main.tex`
(`arXiv:2205.03083`):

1. **Right-hand side dataset variable in Definition 3 (`main.tex:381`)**:
   The displayed inequality prints `Pr[\mathcal{M}(DS) \in \mathcal{S}] \le e^\epsilon Pr[\mathcal{M}(DS) \in \mathcal{S}]`
   with `DS` instead of `DS'` on the right-hand side. As witnessed by
   `literal_defDP_vacuous_counterexample`, the literal formula holds vacuously for the
   deterministic identity mechanism `Measure.dirac` for every `ε ≥ 0`, whereas the standard
   definition with `DS'` (used in the proof of Section 7.3, `main.tex:628`) rules it out.
   The formalization adopts the standard definition `EpsDP` comparing `DS` against `DS'`.
2. **Signed sum vs. `ℓ₁` norm in Figure 1 (`main.tex:344`)**:
   Figure 1 writes `\mathsf{sk}_f = \|\mathbf{K}\|_1 = \sum_{i=1}^n \mathsf{k}_i` for
   `\mathsf{k}_i \in \mathbb{Z}`. For nonnegative entries these agree
   (`mifeL1KeyGen_eq_l1Norm_of_nonneg`, `mifeL1_sum_eq_l1Norm_of_nonneg`), but for negative
   keys in `ℤ`, decryption `(∑ (x_i + k_i)) - sk_f = ∑ x_i` requires the signed sum
   `mifeL1KeyGen K = ∑ i, K i` rather than `∑ i, |K i|`, as witnessed by
   `mifeL1_abs_keyGen_counterexample`.
3. **Noise symbol and sign in `PSFE.Read` (`main.tex:503, 509`)**:
   Line 503 prints `\mathsf{sk}_f' = \mathsf{sk}_f + \epsilon`, whereas Figure 3 (`main.tex:532`)
   and Section 7.3 (`main.tex:618`) write `\mathsf{sk}_f' = \mathsf{sk}_f + e`. Subtracting
   `\mathsf{sk}_f + e` from `\sum c_i` yields `\sum x_i - e` (`psfeRead_dec_eq_sub`) rather
   than `\sum x_i + e` (`main.tex:509`); by symmetry of the centered Laplace distribution
   (`laplaceMeasure_map_neg`, `laplaceMeasure_map_sub`), `\sum x_i - e` and `\sum x_i + e`
   have the exact same probability distribution `laplaceMeasure (∑ x_i) b`
   (`psfeReadMechanism_eq_laplaceMechanism`).
4. **Sensitivity hypothesis and ratio algebra in Section 7.3 (`main.tex:386-391, 612-630`)**:
   The `\ell_1`-sensitivity definition is commented out in the source TeX (`main.tex:386-391`),
   and the theorem statement (`main.tex:612-614`) omits explicit positivity (`ε > 0`, `Δq > 0`)
   and finite-sensitivity (`Sensitivity NeighbouringDatasets q Δ`) conditions, though the proof
   (`main.tex:618, 628`) uses `e ~ Lap(Δq / ε)` and `|q(EDS') - q(EDS)| ≤ Δq` (and `main.tex:628`
   contains minor sign/parenthesis slips and an `=` where the reverse triangle inequality gives
   `≤`). Theorem `psfeRead_epsDP` states these explicit hypotheses for general queries (with
   sharpness witnessed by `laplacePDFReal_ratio_gt_exp_of_gt` and
   `psfeRead_not_epsDP_of_unbounded_sensitivity`), while `psfeReadMifeL1_epsDP`
   establishes `ε`-DP directly for `MIFE_{ℓ₁}` subset-sum queries with noise `Lap(1/ε)` where
   sensitivity `Δ = 1` holds automatically (`sensitivity_subsetSum`).
5. **Message numbering, hash-timestamp subscripts, and subject typo in Sections 6–7.2 (`main.tex:503, 574-606`)**:
   Section 6 (`main.tex:503`) numbers the `PSFE.Read` messages `m₅`–`m₉` (with `t₆, t₇, t₈`
   inside the signature hashes of `m₇, m₈, m₉`, matching `t₇, t₈` in Figure 3, `main.tex:526, 540`,
   and the proofs in `main.tex:574, 606`), whereas the proofs of Propositions 1 and 2 retain the
   earlier labels `m₆, m₇, m₈` and Proposition 2 (`main.tex:590`) prints "Then **A** cannot"
   instead of "Then `\mathcal{ADV}` cannot". The formalization authenticates each message with
   its own timestamp, models the external adversary `\mathcal{ADV}`, and in `ksaPKEGame` /
   `proposition_KSA` also models `pk_A` public-key encryption around `sk_f'` in `m₉`
   (`main.tex:503`).
6. **Collision resistance of `H` for hash-and-sign (`main.tex:433, 568-607`)**:
   Section 6 assumes a first- and second-preimage-resistant hash function `H`, while Propositions 1
   and 2 authenticate variable-length timestamped payloads via `\sigma(H(t \| \mathrm{payload}))`.
   In the standard computational model, EUF-CMA security of hash-and-sign against adaptive
   adversaries requires collision resistance (`Cslib.Crypto.CollisionResistant H`, via
   `Cslib.Crypto.SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign`). As witnessed by
   `rsa_succeeds_of_hash_collision`, a key-independent hash collision breaks Result Substitution
   Attack soundness with probability `1` even when the underlying signature scheme is EUF-CMA
   secure.
