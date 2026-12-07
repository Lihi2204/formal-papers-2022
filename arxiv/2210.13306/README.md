# Locally almost square Banach lattices (`arXiv:2210.13306`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Stefano Ciaci, *"Locally almost square Banach lattices"*
(`arXiv:2210.13306`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Locally almost square Banach lattices*
- **Author(s)**: Stefano Ciaci
- **Copyright**: Copyright © 2022 Stefano Ciaci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13306 (`arXiv:2210.13306v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Standard Lean axioms only**: Every declaration in `Papers.arxiv_2210_13306` and its supporting
  `PaperLib` modules depends only on `[propext, Classical.choice, Quot.sound]`.
- **Tacit non-triviality**: Non-triviality (`[Nontrivial X]` / `[Nontrivial Y]` / `[Nontrivial Z]`)
  is assumed where unit spheres are non-empty or diameter-two conclusions require `diam B_X = 2 ≠ 0`
  (`not_isPositiveLASQ_of_hasALNorm`, `HasALNorm.exists_normingConst_eq_one`,
  `IsPositiveLASQ.hasD2P`, `hasD2P_koetheBochner`, `hasD2P_banachUltrapower`, and
  `hasD2P_completedProjectiveTensor_of_hasALNorm`).
- **Natural generalizations**:
  - `exists_weaklyNull_net_of_isPositiveLASQ`, `IsPositiveLASQ.isWASQ`, and
    `IsPositiveLASQ.hasD2P` hold for all normed Riesz spaces with solid norm without requiring
    `CompleteSpace X`.
  - `isPositiveLASQ_koetheBochner` and `hasD2P_koetheBochner` hold over arbitrary measure spaces
    `(Ω, μ)` and Köthe function spaces `Z` (via separability of strongly measurable ranges),
    without assuming completeness or $\sigma$-finiteness of `μ`.
  - `isPositiveLASQ_banachUltrapower` and `hasD2P_banachUltrapower` hold for arbitrary ultrafilters
    `U : Ultrafilter ι`, not solely non-principal ultrafilters on `ℕ`.
  - `isPositiveLASQ_completedProjectiveTensor_of_hasALNorm` holds for any complete `AL`-space `Y`
    without needing an explicit norming-constant assumption on `Y*`; `HasALNorm.exists_normingConst_eq_one`
    shows every nontrivial `AL`-space satisfies `∃ y* ∈ S_{Y*}, n(Y*, y*) = 1`, and
    `hasD2P_completedProjectiveTensor_of_normingConst` states the paper's exact hypothesis form.
- **Notation typography**: In `main.tex:237-240`, the display for
  the norming constant prints `n(X, u)` for `n(X, y)`, `rx` for `r ‖x‖`, and `x^* ∈ S_X` for
  `x^* ∈ S_{X^*}`; `Papers.arxiv_2210_13306.normingConst` formalizes the intended dual-sphere
  norming constant.

## Module Architecture

### Paper Modules (`Papers.arxiv_2210_13306`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2210_13306` | Root export module re-exporting all paper modules |
| `Papers.arxiv_2210_13306.Defs` | `IsPositiveLASQ`, `IsPositiveASQ`, `normingConst`, AL obstruction, AM criterion, open question, `c₀` & `L₁[0,1]` witnesses |
| `Papers.arxiv_2210_13306.MainResult` | Weakly null almost-M-orthogonal net (`exists_weaklyNull_net_of_isPositiveLASQ`) and separable-dual `WASQ` criterion (`IsPositiveLASQ.isWASQ`) |
| `Papers.arxiv_2210_13306.L1Counterexample` | `L₁([0, 1])` is `WASQ` and `D2P` (`isWASQ_L1_Icc`, `hasD2P_L1_Icc`) via Rademacher perturbations |
| `Papers.arxiv_2210_13306.DiameterTwo` | `IsPositiveLASQ.hasD2P`, Köthe–Bochner stability (`isPositiveLASQ_koetheBochner`, `hasD2P_koetheBochner`), Banach ultrapower stability (`isPositiveLASQ_banachUltrapower`, `hasD2P_banachUltrapower`) |
| `Papers.arxiv_2210_13306.TensorProduct` | Completed projective tensor stability (`isPositiveLASQ_completedProjectiveTensor_of_hasALNorm`, `hasD2P_completedProjectiveTensor_of_hasALNorm`, `hasD2P_completedProjectiveTensor_of_normingConst`, `completedProjectiveTensor_c0_lpOne_hasD2P`) |

### Shared Library Foundations Used

- `PaperLib.Analysis.DiameterTwo.Basic`, `Bourgain`, and `AlmostSquare` (`NormedSpace.IsLASQ`,
  `IsWASQ`, `IsASQ`, `HasLD2P`, `HasD2P`, `HasSD2P`, `not_finiteDimensional_of_isLASQ`)
- `PaperLib.Analysis.Normed.BanachLattice.ALSpace`, `Ultrapower`, `DualDedekind`, and
  `ProjectiveTensor` (AL-space KB theory, lattice ultrapowers, Dedekind completeness of
  `OrderedDual`, regular-operator duality, Freudenthal simultaneous approximation, and Fremlin's
  Banach-lattice structure & `1E(ii)` density on `CompletedProjectiveTensor`)
- `PaperLib.MeasureTheory.Function.BanachFunctionSpace.KoetheBochnerLattice` (Banach-lattice
  structure on `KoetheBochner μ Z E`)

## Paper-to-Lean Correspondence

| Source Location (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| §1 (`L54–58`, `L64–67`) | `NormedSpace.{IsLASQ,IsWASQ,IsASQ,HasLD2P,HasD2P,HasSD2P}` |
| Definition 2.1 (, `L92–94`) | `Papers.arxiv_2210_13306.IsPositiveLASQ`, `IsPositiveLASQ.isLASQ` |
| Remark (`L96`) | `Papers.arxiv_2210_13306.not_isPositiveLASQ_of_hasALNorm`, `isLASQ_L1_Icc`, `not_isPositiveLASQ_L1_Icc` |
| Remark 2.2 (, `L98–103`) | `Papers.arxiv_2210_13306.isPositiveLASQ_iff_nonneg` |
| Proposition 2.3 (, `L107–119`) | `Papers.arxiv_2210_13306.IsPositiveLASQ.of_hasAMNorm_of_isLASQ` |
| Theorem 2.4 (, `L123–173` & `L75–80`) | `Papers.arxiv_2210_13306.exists_weaklyNull_net_of_isPositiveLASQ` |
| Question 2.5 (, `L177–179`) | `Papers.arxiv_2210_13306.mainResultWithoutLatticeQuestion` |
| Theorem 2.6 (, `L183–191`) | `Papers.arxiv_2210_13306.IsPositiveLASQ.isWASQ`, `isWASQ_c0_via_main` |
| Theorem 3.1 (, `L197–210`) | `Papers.arxiv_2210_13306.IsPositiveLASQ.hasD2P`, `hasD2P_c0_via_main` |
| Remark (`L212`) | `Papers.arxiv_2210_13306.isWASQ_L1_Icc`, `hasD2P_L1_Icc`, `not_isPositiveLASQ_L1_Icc` |
| Corollary 3.2 (, `L216–229`) | `Papers.arxiv_2210_13306.isPositiveLASQ_koetheBochner`, `hasD2P_koetheBochner`, `koetheBochner_lp_two_c0_hasD2P` |
| Corollary 3.3 (, `L233–235`) | `Papers.arxiv_2210_13306.isPositiveLASQ_banachUltrapower`, `hasD2P_banachUltrapower`, `banachUltrapower_hyperfilter_c0_hasD2P` |
| Norming constant (`L237–240`) | `Papers.arxiv_2210_13306.normingConst`, `HasALNorm.exists_normingConst_eq_one` |
| Corollary 3.4 (, `L242–255`) | `Papers.arxiv_2210_13306.IsPositiveASQ`, `isPositiveLASQ_completedProjectiveTensor_of_hasALNorm`, `hasD2P_completedProjectiveTensor_of_hasALNorm`, `hasD2P_completedProjectiveTensor_of_normingConst`, `completedProjectiveTensor_c0_lpOne_hasD2P` |
