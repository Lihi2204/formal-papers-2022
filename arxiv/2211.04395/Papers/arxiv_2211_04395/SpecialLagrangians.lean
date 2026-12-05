module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Rangarajan, Pan He, Jaemoon Lee,
   Tania Banerjee, Sanjay Ranka, "Expressing linear equality constraints in feedforward neural
   networks", arXiv:2211.04395 (v1), https://arxiv.org/abs/2211.04395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04395.MultiClassLogisticRegression
public import Papers.arxiv_2211_04395.SquaredL2Lagrangian

/-!
# Special Saddle-Point Lagrangian Formulations

Umbrella module re-exporting the two concrete saddle-point Lagrangian formulations of
`arXiv:2211.04395v1`:

- `Papers.arxiv_2211_04395.MultiClassLogisticRegression` (Section 3.1, Lemma 1): multi-class
  logistic regression (MC-LR) saddle-point Lagrangian, unique primal and dual optimality, recovery
  of the softmax predictor and negative log-likelihood, and KL Bregman strong duality.
- `Papers.arxiv_2211_04395.SquaredL2Lagrangian` (Section 3.2, Lemma 2): difference of squared
  $\ell_2$ norms saddle-point Lagrangian, orthogonal projector $P = I - A^T (A A^T)^{-1} A$ and
  right inverse $Q = A^T (A A^T)^{-1}$, single- and multi-instance dual optimality, strong
  duality, and nullspace weight gradients.
-/
