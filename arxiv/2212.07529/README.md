# Homotopy of Periodic Two-by-Two Matrices (`arXiv:2212.07529v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joseph E. Avron and Ari M. Turner, *Homotopy of periodic $2\times 2$
matrices* (`arXiv:2212.07529v3`), proving every compiled definition, example, classification,
and theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Homotopy of periodic two by two matrices*
- **Author(s)**: Joseph E. Avron, Ari M. Turner
- **Copyright**: Copyright © 2022 Joseph E. Avron, Ari M. Turner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07529 (`arXiv:2212.07529v3`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Table 1 representative for `C_- ∧ Θ_+` (Altland–Zirnbauer class `CI`, Table 2)**
  (Table 1, Section 1; and Table 2, Appendix B, `arXiv:2212.07529v3`):
  In Table 1, the single homotopy equivalence class for the symmetry combination
  $C_- \land \Theta_+$ (Altland–Zirnbauer class `CI`), defined by
  $H(k) = -\sigma_y H^*(-k)\sigma_y = H^*(-k)$, is listed with the representative $\{\sigma_y\}$.
  (Table 2 in Appendix B records the single-class classification `0` for `CI` and refers to
  Table 1 for explicit matrix representatives.)
  However, the constant Bloch Hamiltonian $H(k) = \sigma_y$ has purely imaginary entries
  ($\sigma_y^* = -\sigma_y \neq \sigma_y$), so it does not satisfy the $\Theta_+$ time-reversal
  condition $H(k) = H^*(-k)$.
  - `Papers.arxiv_2212_07529.table1_cMinusAndThetaPlus_sigmaY_erratum`
    (`Papers/arxiv_2212_07529/HomotopySimple.lean`) proves under standard Lean axioms that
    `¬ SatisfiesSymmetry .thetaPlus (constBlochLoop sigmaY)` and
    `¬ SatisfiesSymmetry .cMinusAndThetaPlus (constBlochLoop sigmaY)`.
  - `Papers.arxiv_2212_07529.table2_CI_sigmaY_erratum_and_repaired_sigmaZ`
    (`Papers/arxiv_2212_07529/GaugeAndPfaffian.lean`) establishes the corresponding failure
    `¬ AZSatisfies .CI (constBlochLoop sigmaY)` alongside validity and uniqueness of $\{\sigma_z\}$.
  - Both `constBlochLoop sigmaZ` and `constBlochLoop sigmaX` satisfy `C_- ∧ Θ_+`
    (`cMinusAndThetaPlus_sigmaZ_satisfies`, `cMinusAndThetaPlus_sigmaX_satisfies`) and lie in the
    single homotopy phase class (`sigmaX_homotopic_sigmaZ_cMinusAndThetaPlus`,
    `gappedSymmHomotopic_cMinusAndThetaPlus_sigmaZ`,
    `equiv_homotopyPhaseClass_cMinusAndThetaPlus`, `equiv_azHomotopyPhaseClass_CI`), confirming
    the topological classification (one trivial equivalence class `0`) while replacing the invalid
    representative $\sigma_y$ by $\sigma_z$ (or $\sigma_x$).

## Module Map

- `Papers/arxiv_2212_07529.lean`: Root export module for `Papers.arxiv_2212_07529`.
- `Papers/arxiv_2212_07529/Defs.lean`: Pauli decomposition (`TauCeti.pauli`), gapped Hermitian
  matrices, ground-state projection `P`, gauge matrix `G_k`, winding representatives `R_n`,
  real-space `LatticeHamiltonian` with Fourier Bloch matrix `H(z)`, gauge shift, bond/site
  reflections, all fourteen `SymmetryClass`es, `GappedSymmLoop`, and `HomotopyPhaseClass`.
- `Papers/arxiv_2212_07529/SymmetryReduction.lean`: Sphere/gapped homeomorphisms (`S²` and
  `RankOneProj2`), Bloch-coordinate equivalences for all 14 symmetries, and the SSH site-reflection
  model (Example 3.1).
- `Papers/arxiv_2212_07529/AntiunitaryTheory.lean`: General anti-unitary operator congruence
  theory (Section 3), Kenneth's `U(θ, φ, α)` parametrization reducing symmetric unitaries to
  `1`, antisymmetric uniqueness up to phase times `σ_y` (`Θ_-` gapped emptiness), and the
  incompatibility of `Θ_+` and `C_+` sharing the same unitary (Section 3.2.2).
- `Papers/arxiv_2212_07529/HomotopyReduction.lean`: Deformations to `tracelessLoop` and
  `unitBlochLoop` (`1 - 2P`), quotient descent from `[0, 1]` and `[-π, π]` onto `Circle`, and
  `k = 0` symmetric arc gluing.
- `Papers/arxiv_2212_07529/HomotopySimple.lean`: Homotopy classifications for the non-winding
  classes `None` (`{σ_z}`), `Θ_+` (`{σ_z}`), `Θ_-` (empty), `C_+` (`{±σ_x, ±R_1}`), `B`
  (`{±σ_x, ±R_1}`), `C_-` (`{σ_z}`), and repaired `C_- ∧ Θ_+` (`{σ_z}` plus Table 1 `σ_y`
  disproof).
- `Papers/arxiv_2212_07529/HomotopySiteRefl.lean`: Homotopy classifications for site reflection
  `S` and `S ∧ Θ_+` (`{±σ_z}`), plus the SSH phase placement (`sshSiteReflGappedLoop_homotopic_sigmaZ`).
- `Papers/arxiv_2212_07529/HomotopyWinding.lean`: Planar circle projection, `planarWinding`, and
  homotopy classifications for `C_+ ∘ Θ_+` (Chiral, `≃ ℤ`), `B ∘ Θ_+` (`≃ ℤ`), `C_+ ∧ Θ_+`
  (`≃ ℤˣ × ℤ`), and `B ∧ Θ_+` (`≃ ℤˣ × ℤ`), plus the `U_c = U_t` and `U = σ_y` chiral remarks.
- `Papers/arxiv_2212_07529/HomotopySiteThetaPlus.lean`: Rotating-plane world-line amplitude `λ_k`
  and angle-lift sign invariant `(-1)^m ∈ ℤˣ` for `S ∘ Θ_+` (Section 4.6), symmetric closure to
  `+z` with mod-2 degree agreement, and classification `HomotopyPhaseClass .siteThetaPlus ≃ ℤˣ`.
- `Papers/arxiv_2212_07529/GaugeAndPfaffian.lean`: Unit-cell gauge transformation `G_k^ℓ`
  permuting bond-reflection classes (`[±σ_x] ↔ [±R_1]` for odd `ℓ`, Section 5), general `2m × 2m`
  Pfaffian index theorem for Hermitian `C_+`-symmetric matrices, and the 10-class
  Altland–Zirnbauer comparison (Appendix B, Table 2).
- `Papers/arxiv_2212_07529/MultibandPhases.lean`: Real rank-1 projections `RealRankOneProj n ≃ₜ
  RealProjectiveSpace (n - 1)`, periodic/antiperiodic eigenvector lifts, `ℤ` vs. `ℤˣ` free
  homotopy classifications (`n = 2` vs. `n ≥ 3`), and fragile stabilization collapse `ℤ ↠ ℤˣ`
  (Section 6.1).
- `Papers/arxiv_2212_07529/NewReflectionPhases.lean`: Multiband reflection-symmetric negative
  parity count `N_-(0), N_-(π)` via Weyl eigenvalue continuity, `(m + 1)^2` realizability in `2m`
  bands, and specialization to 2-band `B` and `S` (Section 6.2).

## Key Formalized Results

| Source section | Lean declaration(s) | Classification / Result |
| :--- | :--- | :--- |
| Sec. 1–2, 3 (`main.tex:91–615`) | `blochMatrix`, `SatisfiesSymmetry`, `HomotopyPhaseClass`, `sshSiteReflGappedLoop` | 14 symmetry classes, lattice Fourier transform, SSH model |
| Sec. 3.1 (`main.tex:285–386`) | `symmetric_unitary_congruent_one`, `antisymmetric_unitary_eq_smul_sigmaY`, `general_thetaMinus_not_gapped` | General anti-unitary congruence & `Θ_-` obstruction |
| Sec. 4.1–4.3.1, 4.4 (`main.tex:626–711`) | `equiv_homotopyPhaseClass_{none,thetaPlus,cPlus,bondRefl,cMinus}`, `isEmpty_homotopyPhaseClass_thetaMinus` | `{σ_z}`, `{σ_z}`, empty, `{±σ_x, ±R_1}`, `{±σ_x, ±R_1}`, `{σ_z}` |
| Sec. 4.3.2 & Table 1 (`main.tex:128–130`) | `table1_cMinusAndThetaPlus_sigmaY_erratum`, `equiv_homotopyPhaseClass_cMinusAndThetaPlus` | Disproves `σ_y` and proves repaired `{σ_z}` for `C_- ∧ Θ_+` |
| Sec. 4.5, App. A.5 (`main.tex:715–745, 1041–1063`) | `equiv_homotopyPhaseClass_{siteRefl,siteAndThetaPlus}`, `sshSiteReflGappedLoop_homotopic_sigmaZ` | `{±σ_z}` for `S` and `S ∧ Θ_+` |
| Sec. 4.6 (`main.tex:750–825`) | `equiv_homotopyPhaseClass_siteThetaPlus`, `circleDegree_siteThetaPlusClosedLoop_mod_two` | World-line `ℤˣ` invariant and closed-loop parity |
| App. A.1–A.4 (`main.tex:981–1039`) | `equiv_homotopyPhaseClass_{chiral,bondThetaPlus,cPlusAndThetaPlus,bondAndThetaPlus}` | `{R_n ∣ n ∈ ℤ}` (`ℤ`) and `{±R_n ∣ n ∈ ℤ}` (`ℤˣ × ℤ`) |
| Sec. 5 (`main.tex:828–840`) | `gaugeConjLoop`, `gaugePermuteBondRefl`, `gaugePermuteBondRefl_odd_swap` | Gauge shift `ℓ` exchanges `[±σ_x] ↔ [±R_1]` iff `Odd ℓ` |
| App. B (`main.tex:1066–1105`) | `phSkewRealMat_pfaffian_sq`, `cPlusAnchorSign_eq_pfaffian_signs`, `azClass_tenfold_summary` | `Pf(-i W H W†)` weak `ℤ₂` index & 10-class table |
| Sec. 6.1 (`main.tex:856–929`) | `realRankOneProjHomeomorphRealProjective`, `freeHomotopySetRealRankOneProjEquivUnits`, `stabilize_freeHomotopySet_two` | Fragile `ℤ` (`n = 2`) collapsing to `ℤˣ` (`n ≥ 3`) |
| Sec. 6.2 (`main.tex:932–957`) | `negParityCount_homotopy_invariant`, `realizeParityPair_not_homotopic`, `bondReflParityInvariant_realizes_four_pairs` | `(m + 1)^2` reflection parity pairs `(N_-(0), N_-(π))` |
