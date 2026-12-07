# Formalising Decentralised Exchanges in Coq (`arXiv:2203.08016`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formalising Decentralised Exchanges in Coq*
- **Author(s)**: Eske Hoy Nielsen, Danil Annenkov, Bas Spitters
- **Copyright**: Copyright © 2022 Eske Hoy Nielsen, Danil Annenkov and Bas Spitters
- **Source**: https://arxiv.org/abs/2203.08016 (`arXiv:2203.08016v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the blockchain execution semantics, Dexter2 smart contract
implementations, functional correctness specifications, and inter-contract safety theorems of
Nielsen, Annenkov, and Spitters, *Formalising Decentralised Exchanges in Coq*
(`arXiv:2203.08016`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Specifically, all declarations live under `namespace Papers.arxiv_2203_08016` and cover:

1. **ConCert smart contract execution layer (§2.2)** built directly on `Cslib.LTS`
   (`Cslib.Foundations.Semantics.LTS.Basic`), including tagged computable serialization,
   weakly-typed and typed contracts, trace extractors, arbitrary action-queue permutations
   (subsuming both depth-first and breadth-first execution), and the single-contract
   `contract_induction` principle (handling self-calls automatically).
2. **Inter-contract communication and modular proof technique (§4.2)** proving **Theorem 1**
   (`incoming_eq_outgoing`, `incoming_eq_outgoing_set`) and the modular two-contract composition
   principle (`inter_contract_composition`).
3. **Dexter2 FA1.2 liquidity token contract (§3.1, §4.1.1, §4.3.1, §4.3.2, §4.4)** built on
   computable finite functions `Cslib.FinFun`, with complete 3-part functional correctness for all
   6 entrypoints, conservation of total supply across holder balances, safe partial arithmetic
   prelude equivalences, **Definition 1** (`LqtTokenInterface`), and a constructive proof that
   `dexter2FA12Contract` satisfies it (`dexter2FA12LqtInterface`).
4. **Dexter2 Constant Product Market Maker contract (§3.1, §4.1.2, §4.3.1)** implementing all 11
   entrypoints (including verbatim `xtzToToken` from Figure 3), complete 3-part functional
   correctness for every entrypoint, and constant-product reserve monotonicity ($k' \ge k$ at the
   $0.3\%$ trading fee, plus exact $k' = k$ at zero fee).
5. **Inter-contract safety theorems (§4.3.2)** proving **Theorem 2** (`contract_balance_correct`),
   its general balance invariant (`cpmm_xtzPool_balance_invariant`) and solvency corollary
   (`cpmm_never_overdraws_balance`), **Theorem 4** (`lqt_total_correct`), **Theorem 3**
   (`lqt_pool_correct_interface`), concrete end-to-end instantiation
   (`lqt_pool_correct_lqt_fa12`), and unconditional three-contract non-vacuity and sharpness
   witnesses.

Section 4.4's MetaCoq-to-CameLIGO code extraction and pretty-printing infrastructure is
Coq-toolchain engineering rather than a mathematical theorem; the semantic equivalence of the
partial arithmetic prelude (`subNat`, `divNat`, `ceildivNat`, `zToNat`) discussed in Section 4.4
is verified directly in `Dexter2FA12.lean`.

## Module Structure

- `Papers/arxiv_2203_08016.lean` — Root export module.
- `Papers/arxiv_2203_08016/ExecutionModel.lean` — ConCert execution layer on `Cslib.LTS`,
  `Address`, `SerializedValue` / `Serializable`, `Contract` / `WeakContract`, `ChainStep`,
  `ChainTrace`, DFS/BFS admissibility, and trace extractors.
- `Papers/arxiv_2203_08016/InterContract.lean` — `ReachableInvariants`, `contract_induction`,
  Theorem 1 (`incoming_eq_outgoing`, `incoming_eq_outgoing_set`), and
  `inter_contract_composition`.
- `Papers/arxiv_2203_08016/Dexter2FA12.lean` — Safe arithmetic helpers, `Cslib.FinFun`
  serialization and sum conservation, `Dexter2FA12` contract, functional correctness for all 6
  entrypoints, total supply conservation, and Definition 1 (`LqtTokenInterface`).
- `Papers/arxiv_2203_08016/Dexter2CPMM.lean` — FA2 communication types, `Dexter2CPMM` contract
  (all 11 entrypoints), functional correctness for all 11 entrypoints, and constant-product AMM
  monotonicity.
- `Papers/arxiv_2203_08016/Safety.lean` — Theorems 2, 3, and 4, solvency corollary, concrete
  end-to-end exchange consistency, and unconditional three-contract non-vacuity and hypothesis
  sharpness witnesses.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2203_08016.*`) |
| :--- | :--- |
| ConCert execution model & DFS/BFS scheduling (§2.2, L408–440) | `blockchainLTS`, `ChainStep`, `ChainTrace`, `chainTrace_step_dfs`, `chainTrace_step_bfs` |
| Single-contract induction (§2.2 L435, §4.2 L597–609) | `contract_induction` |
| Modular two-contract composition (§4.2, L600–610) | `inter_contract_composition` |
| Theorem 1: Incoming equal to outgoing (`theorem:tx-eq-calls`, L612–616) | `incoming_eq_outgoing`, `incoming_eq_outgoing_set`, `incomingRawCallsFrom_eq_outgoingCallsTo` |
| Liquidity token contract & functional correctness (§4.1.1 L517–546, §4.3.1 L623–635) | `dexter2FA12Contract`, `lqtTransfer_correct`, `lqtApprove_correct`, `lqtMintOrBurn_correct`, `lqtGetAllowance_correct`, `lqtGetBalance_correct`, `lqtGetTotalSupply_correct`, `lqt_totalSupply_eq_sum_tokens` |
| Main CPMM contract, functional correctness & AMM invariant (§3.1 L482–490, §4.1.2 L548–591, §4.3.1 L623–635) | `dexter2CpmmContract`, `addLiquidity_correct`, `removeLiquidity_correct`, `xtzToToken_correct`, `tokenToXtz_correct`, `tokenToToken_correct`, `setBaker_correct`, `setManager_correct`, `setLqtAddress_correct`, `updateTokenPool_correct`, `updateTokenPoolInternal_correct`, `defaultEntrypoint_correct`, `xtzToToken_constant_product_nondecreasing`, `tokenToXtz_constant_product_nondecreasing`, `tokenToToken_constant_product_nondecreasing`, `zeroFee_constant_product` |
| Theorem 2: Tez pool correct (`theorem:xtz-correct`, L652–658) | `cpmm_xtzPool_balance_invariant`, `contract_balance_correct`, `cpmm_never_overdraws_balance` |
| Definition 1: Liquidity token condition (`def:lqt-interface`, L671–676) | `LqtTokenInterface`, `dexter2FA12LqtInterface` |
| Theorem 3: Liquidity supply correct (`theorem:liquidity-correct`, L680–714) | `lqt_pool_correct_interface` |
| Theorem 4: Main contract liquidity counter correct (`lqt-main-correct`, L718–723) | `lqt_total_correct` |
| End-to-end concrete liquidity invariant (`lqt_pool_correct_lqt_fa12`, L727–729) | `lqt_pool_correct_lqt_fa12`, `dexter2_full_exchange_consistency` |
| Partial arithmetic prelude semantics (§4.1.2 L571–572, §4.4 L809–820) | `subNat_eq_some_iff`, `divNat_eq_some_iff`, `ceildivNat_eq_some_iff`, `zToNat_eq_toNat` |
| Joint non-vacuity & sharpness witnesses | `dexter2_joint_nonvacuity_witness`, `theorem2_sharpness_nonzero_init`, `theorem3_sharpness_pending_tx` |

## Modeling and Implementation Notes

- **Baker delegation (`setBaker`)**: Following Section 4.1.2 (`main.tex:565–566`) and Section 4.3.1
  (`main.tex:625`), the blockchain model omits baker delegation actions; `setBaker` validates
  caller authorization and updates `freezeBaker` while emitting an empty action list.
- **List vs. set formulation of Theorem 1**: The paper's prose in Theorem 1 (`main.tex:612–616`)
  describes $T_{\mathrm{inB}}$ and $T_{\mathrm{outA}}$ as sets while the Coq development sums
  over lists of executed calls (`sum (map mintedAndBurnedTokens ...)` in Definition 1 and
  Theorem 4, preserving call multiplicities). We formalize both the trace-ordered typed list
  correspondence (`incoming_eq_outgoing`) and the set equality (`incoming_eq_outgoing_set`).
- **One-time `lqtAddress` initialization**: In `Dexter2CPMM`, `lqtAddressSet : Bool` tracks
  whether `lqtAddress` has been configured (either at deployment via `setup.lqtAddress = some a`
  or once via `setLqtAddress`). Liquidity operations require `lqtAddressSet = true`, mirroring
  the CameLIGO/ConCert `null_address` guard so that no `mintOrBurn` operation is emitted prior
  to pairing.
- **Upstream `Cslib` carriers**: Blockchain traces are realized directly on `Cslib.LTS`
  (`Cslib.Foundations.Semantics.LTS.Basic`), and FA1.2 token/allowance tables use computable
  finite functions `Cslib.FinFun` (`Cslib.Foundations.Data.FinFun.{Basic,Update}`).
