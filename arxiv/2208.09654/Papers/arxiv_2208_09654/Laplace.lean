module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "Integral transforms characterized by convolution", arXiv:2208.09654 (v1),
https://arxiv.org/abs/2208.09654. Original paper copyright (c) 2022 Mateusz Krukowski, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/


public import Papers.arxiv_2208_09654.Laplace.Basic
public import Papers.arxiv_2208_09654.Laplace.Characterization

/-!
# Laplace Transform Characterization by Convolution (`arXiv:2208.09654v1`, Section 3)

Re-exports `Papers.arxiv_2208_09654.Laplace.Basic` and
`Papers.arxiv_2208_09654.Laplace.Characterization`, covering the Laplace transform, Laplace
convolution, repaired du Bois--Reymond lemma, repaired Theorem 7 in both `ℓ∞((0, ∞))` and
`L∞((0, ∞))` formulations, non-vacuity witnesses, and counterexamples to the unamended Section 3
statement (`main.tex`, lines 343--465).
-/
