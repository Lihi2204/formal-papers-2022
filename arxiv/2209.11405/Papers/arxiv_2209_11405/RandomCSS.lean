module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Cross, Zhiyang He, Anand Natarajan,
   Mario Szegedy, Guanyu Zhu, "Quantum Locally Testable Code with Constant Soundness",
   arXiv:2209.11405 (v3), https://arxiv.org/abs/2209.11405, DOI:
   https://doi.org/10.22331/q-2024-10-18-1501. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PaperLib.InformationTheory.Coding.CSSCode
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Random CSS Codes with Linear Classical and Dual Distances

This module formalizes the random stacked parity-check construction and high-probability
minimum-distance analysis of random quantum CSS codes over `ZMod 2` under standard Lean axioms:

1. **Stacked parity-check matrices and code hierarchy**: For a block matrix
   $W = \begin{bmatrix} N \\ M \end{bmatrix} \in \mathbb{F}_2^{(\rho_N \oplus \rho_M) \times \iota}$
   with top block `randomCheckN W` ($N$) and bottom block `randomCheckM W` ($M$), we define the
   outer classical code $C = \ker(M)$ (`randomCodeC W`), the random subcode $D = \ker(W)$
   (`randomSubcodeD W`), and its Euclidean dual $D^\perp = \mathrm{rowspace}(W)$
   (`randomDualCodeD W`). We prove $D \le C$, $C^\perp \le D^\perp$,
   `randomDualCodeD W = (randomSubcodeD W).euclideanDual`, and the exact dimensions of $C$, $D$,
   $D^\perp$, and the resulting CSS code when the rows of $W$ are linearly independent.
2. **Exact uniform fiber counting and union bound**: Over $\mathbb{F}_2$, for any nonzero word
   $x \ne 0$ the syndrome map $W \mapsto M x$ is surjective with uniform fibers of size
   $|W| / 2^{|\rho_M|}$, and for any nonzero row-combination vector $a \ne 0$ and target word $w$
   the map $W \mapsto a^T W$ is surjective with uniform fibers of size $|W| / 2^{|\iota|}$. A union
   bound over nonzero low-weight codewords $x \in B_{\mathrm{H}}(0, d - 1) \setminus \{0\}$ and
   nonzero row combinations $a \in \mathbb{F}_2^{\rho_N \oplus \rho_M} \setminus \{0\}$ yields
   explicit finite-sample upper bounds on the probability that $W$ fails to have full row rank or
   that either $C$ or $D^\perp$ has minimum distance strictly less than $d$.
3. **Asymptotic high-probability and existence bounds**: Specializing to
   $|\rho_M| = m = n / 4$, $|\rho_N| = 2m = n / 2$, and $|\iota| = 4m = n$ (giving CSS rate $1/2$),
   we combine the finite-sample union bound with the binary entropy Hamming-ball bound
   $V_2(n, \lfloor \delta n \rfloor) \le 2^{n H_2(\delta)}$ to prove exponential decay of the
   failure probability whenever $H_2(\delta) < 1 / 4$, convergence of the success probability
   `randomCSSSuccessProb` to $1$ as $m \to \infty$, and existence of full-rank matrices $W$ whose
   associated codes $C$ and $D^\perp$ both have linear minimum distance.

## Main declarations

* `Papers.arxiv_2209_11405.randomCheckN`, `Papers.arxiv_2209_11405.randomCheckM`,
  `Papers.arxiv_2209_11405.randomCodeC`, `Papers.arxiv_2209_11405.randomSubcodeD`,
  `Papers.arxiv_2209_11405.randomDualCodeD`.
* `Papers.arxiv_2209_11405.randomSubcodeD_le_randomCodeC`,
  `Papers.arxiv_2209_11405.generatedBy_randomCheckM_le_randomDualCodeD`,
  `Papers.arxiv_2209_11405.euclideanDual_randomCodeC_le_randomDualCodeD`,
  `Papers.arxiv_2209_11405.randomDualCodeD_eq_euclideanDual`.
* `Papers.arxiv_2209_11405.linearIndependent_randomCheckM_of_row`,
  `Papers.arxiv_2209_11405.finrank_randomCodeC_of_linearIndependent`,
  `Papers.arxiv_2209_11405.finrank_randomSubcodeD_of_linearIndependent`,
  `Papers.arxiv_2209_11405.finrank_randomDualCodeD_of_linearIndependent`,
  `Papers.arxiv_2209_11405.finrank_randomCodeC_fin`,
  `Papers.arxiv_2209_11405.finrank_randomSubcodeD_fin`,
  `Papers.arxiv_2209_11405.finrank_randomDualCodeD_fin`,
  `Papers.arxiv_2209_11405.cssDimension_randomCodeC_randomDualCodeD_fin`,
  `Papers.arxiv_2209_11405.cssRate_randomCodeC_randomDualCodeD_fin`.
* `Papers.arxiv_2209_11405.two_pow_mul_card_filter_randomCheckM_mulVec_eq_zero`,
  `Papers.arxiv_2209_11405.card_filter_randomCheckM_mulVec_eq_zero`,
  `Papers.arxiv_2209_11405.two_pow_mul_card_filter_vecMul_eq`,
  `Papers.arxiv_2209_11405.card_filter_vecMul_eq`,
  `Papers.arxiv_2209_11405.IsGoodRandomCSSMatrix`,
  `Papers.arxiv_2209_11405.IsGoodRandomCSSMatrix.le_hammingMinDist_randomCodeC`,
  `Papers.arxiv_2209_11405.IsGoodRandomCSSMatrix.le_hammingMinDist_randomDualCodeD`,
  `Papers.arxiv_2209_11405.card_not_isGoodRandomCSSMatrix_le`,
  `Papers.arxiv_2209_11405.prob_not_isGoodRandomCSSMatrix_le`,
  `Papers.arxiv_2209_11405.prob_not_isGoodRandomCSSMatrix_fin_lt`.
* `Papers.arxiv_2209_11405.randomCSSSuccessProb`,
  `Papers.arxiv_2209_11405.one_sub_randomCSSSuccessProb_lt`,
  `Papers.arxiv_2209_11405.one_sub_randomCSSSuccessProb_le_rpow`,
  `Papers.arxiv_2209_11405.tendsto_randomCSSSuccessProb_one`,
  `Papers.arxiv_2209_11405.exists_isGoodRandomCSSMatrix`,
  `Papers.arxiv_2209_11405.eventually_exists_isGoodRandomCSSMatrix`,
  `Papers.arxiv_2209_11405.exists_pos_delta_qaryEntropyBase_lt_quarter`.
* `Papers.arxiv_2209_11405.IsGoodRandomCSSCode`,
  `Papers.arxiv_2209_11405.IsGoodRandomCSSMatrix.isGoodRandomCSSCode`,
  `Papers.arxiv_2209_11405.randomCSSCodeProb`,
  `Papers.arxiv_2209_11405.randomCSSCodeProb_le_one`,
  `Papers.arxiv_2209_11405.randomCSSSuccessProb_le_randomCSSCodeProb`,
  `Papers.arxiv_2209_11405.thm_dualcode_of_entropy`,
  `Papers.arxiv_2209_11405.thm_dualcode`.

## Source correspondence

* `main.tex`, Lemma 4.5 (`\label{thm:dualcode}`,
  `\RandomQuantumCodes`, lines 536–541) and Appendix B (lines 1043–1122 in `arXiv:2209.11405v3`).
-/

public section

open Filter Finset Function Matrix Set
open scoped Topology

namespace Papers.arxiv_2209_11405

variable {ρN ρM ι : Type*}

/-! ### Part 1: Stacked Random Parity-Check Construction -/

/-- The top block $N \in \mathbb{F}_2^{\rho_N \times \iota}$ of a stacked parity-check matrix
$W \in \mathbb{F}_2^{(\rho_N \oplus \rho_M) \times \iota}$. -/
def randomCheckN (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) : Matrix ρN ι (ZMod 2) :=
  W.submatrix Sum.inl id

/-- The bottom block $M \in \mathbb{F}_2^{\rho_M \times \iota}$ of a stacked parity-check matrix
$W \in \mathbb{F}_2^{(\rho_N \oplus \rho_M) \times \iota}$. -/
def randomCheckM (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) : Matrix ρM ι (ZMod 2) :=
  W.submatrix Sum.inr id

/-- Definitional expansion of `randomCheckN`. -/
theorem randomCheckN_def (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    randomCheckN W = W.submatrix Sum.inl id := by rfl

/-- Definitional expansion of `randomCheckM`. -/
theorem randomCheckM_def (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    randomCheckM W = W.submatrix Sum.inr id := by rfl

/-- Entrywise evaluation of `randomCheckN W`. -/
@[simp, grind =]
theorem randomCheckN_apply (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) (r : ρN) (j : ι) :
    randomCheckN W r j = W (Sum.inl r) j := by rfl

/-- Entrywise evaluation of `randomCheckM W`. -/
@[simp, grind =]
theorem randomCheckM_apply (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) (r : ρM) (j : ι) :
    randomCheckM W r j = W (Sum.inr r) j := by rfl

/-- The rows of `randomCheckN W` are the `Sum.inl`-indexed rows of `W`. -/
@[simp, grind =]
theorem row_randomCheckN (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    (randomCheckN W).row = W.row ∘ Sum.inl := by rfl

/-- The rows of `randomCheckM W` are the `Sum.inr`-indexed rows of `W`. -/
@[simp, grind =]
theorem row_randomCheckM (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    (randomCheckM W).row = W.row ∘ Sum.inr := by rfl

/-- Stacking `randomCheckN W` above `randomCheckM W` via `Matrix.fromRows` recovers `W`. -/
@[simp]
theorem fromRows_randomCheckN_randomCheckM (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    Matrix.fromRows (randomCheckN W) (randomCheckM W) = W := by
  ext (r | r) j <;> rfl

/-- The classical linear code $C = \ker(M) \le \mathbb{F}_2^\iota$ checked by the bottom block
`randomCheckM W`. -/
noncomputable def randomCodeC [Fintype ι] (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) ι :=
  (randomCheckM W).checkedBy

/-- The classical linear subcode $D = \ker(W) \le \mathbb{F}_2^\iota$ checked by the full stacked
matrix `W`. -/
noncomputable def randomSubcodeD [Fintype ι] (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) ι :=
  W.checkedBy

/-- The dual code $D^\perp = \mathrm{rowspace}(W) \le \mathbb{F}_2^\iota$ generated by the rows of
the stacked matrix `W`. -/
noncomputable def randomDualCodeD [Fintype ρN] [Fintype ρM] (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) ι :=
  W.generatedBy

/-- Definitional expansion of `randomCodeC`. -/
theorem randomCodeC_def [Fintype ι] (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    randomCodeC W = (randomCheckM W).checkedBy := by rfl

/-- Definitional expansion of `randomSubcodeD`. -/
theorem randomSubcodeD_def [Fintype ι] (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    randomSubcodeD W = W.checkedBy := by rfl

/-- Definitional expansion of `randomDualCodeD`. -/
theorem randomDualCodeD_def [Fintype ρN] [Fintype ρM] (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    randomDualCodeD W = W.generatedBy := by rfl

/-- Membership in `randomCodeC W` is vanishing of the bottom-block syndrome
`randomCheckM W *ᵥ x = 0`. -/
@[simp, grind =]
theorem mem_randomCodeC_iff [Fintype ι] {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)} {x : ι → ZMod 2} :
    x ∈ randomCodeC W ↔ randomCheckM W *ᵥ x = 0 :=
  Matrix.mem_checkedBy_iff

/-- Membership in `randomSubcodeD W` is vanishing of the full syndrome `W *ᵥ x = 0`. -/
@[simp, grind =]
theorem mem_randomSubcodeD_iff [Fintype ι] {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)} {x : ι → ZMod 2} :
    x ∈ randomSubcodeD W ↔ W *ᵥ x = 0 :=
  Matrix.mem_checkedBy_iff

/-- A word belongs to `randomSubcodeD W` if and only if both block syndromes `randomCheckN W *ᵥ x`
and `randomCheckM W *ᵥ x` vanish. -/
theorem mem_randomSubcodeD_iff_and [Fintype ι] {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)} {x : ι → ZMod 2} :
    x ∈ randomSubcodeD W ↔ randomCheckN W *ᵥ x = 0 ∧ randomCheckM W *ᵥ x = 0 := by
  rw [mem_randomSubcodeD_iff]
  constructor
  · intro h
    exact ⟨funext fun r ↦ congrFun h (Sum.inl r), funext fun r ↦ congrFun h (Sum.inr r)⟩
  · rintro ⟨hN, hM⟩
    ext (r | r)
    · exact congrFun hN r
    · exact congrFun hM r

/-- Membership in `randomDualCodeD W` means being a linear combination `a ᵥ* W` of the rows of
`W`. -/
@[simp, grind =]
theorem mem_randomDualCodeD_iff [Fintype ρN] [Fintype ρM] {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)}
    {w : ι → ZMod 2} :
    w ∈ randomDualCodeD W ↔ ∃ a : ρN ⊕ ρM → ZMod 2, a ᵥ* W = w :=
  Matrix.mem_generatedBy_iff

/-- The code $D = \ker(W)$ checked by the full stacked matrix is a subcode of $C = \ker(M)$. -/
theorem randomSubcodeD_le_randomCodeC [Fintype ι] (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    randomSubcodeD W ≤ randomCodeC W := by
  intro x hx
  rw [mem_randomCodeC_iff]
  exact (mem_randomSubcodeD_iff_and.mp hx).2

/-- The row space of the bottom block $M$ is contained in $D^\perp = \mathrm{rowspace}(W)$. -/
theorem generatedBy_randomCheckM_le_randomDualCodeD [Fintype ρN] [Fintype ρM]
    (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    (randomCheckM W).generatedBy ≤ randomDualCodeD W := by
  rw [Matrix.generatedBy_le_iff]
  intro r
  exact W.row_mem_generatedBy (Sum.inr r)

/-- The row space of the top block $N$ is contained in $D^\perp = \mathrm{rowspace}(W)$. -/
theorem generatedBy_randomCheckN_le_randomDualCodeD [Fintype ρN] [Fintype ρM]
    (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    (randomCheckN W).generatedBy ≤ randomDualCodeD W := by
  rw [Matrix.generatedBy_le_iff]
  intro r
  exact W.row_mem_generatedBy (Sum.inl r)

/-- The row space `randomDualCodeD W` is the Euclidean dual of `randomSubcodeD W`. -/
theorem randomDualCodeD_eq_euclideanDual [Fintype ρN] [Fintype ρM] [Fintype ι]
    (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    randomDualCodeD W = (randomSubcodeD W).euclideanDual := by
  have hcheck : randomSubcodeD W = (randomDualCodeD W).euclideanDual := by
    ext x
    simp only [mem_randomSubcodeD_iff, Submodule.mem_euclideanDual, mem_randomDualCodeD_iff,
      forall_exists_index, forall_apply_eq_imp_iff]
    simp_rw [← dotProduct_mulVec, dotProduct_comm _ (W *ᵥ x)]
    exact dotProduct_eq_zero_iff.symm
  rw [hcheck, Submodule.euclideanDual_euclideanDual]

/-- The Euclidean dual of $C$ is `(randomCheckM W).generatedBy` and therefore lies in $D^\perp$
(the CSS orthogonality condition $C^\perp \le D^\perp$). -/
theorem euclideanDual_randomCodeC_le_randomDualCodeD [Fintype ρN] [Fintype ρM] [Fintype ι]
    (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    (randomCodeC W).euclideanDual ≤ randomDualCodeD W := by
  rw [randomDualCodeD_eq_euclideanDual]
  exact Submodule.euclideanDual_antitone (randomSubcodeD_le_randomCodeC W)

/-- Linear independence of the rows of `W` implies linear independence of the rows of the bottom
block `randomCheckM W`. -/
theorem linearIndependent_randomCheckM_of_row {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) W.row) :
    LinearIndependent (ZMod 2) (randomCheckM W).row :=
  hli.comp Sum.inr Sum.inr_injective

/-- Linear independence of the rows of `W` implies linear independence of the rows of the top
block `randomCheckN W`. -/
theorem linearIndependent_randomCheckN_of_row {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) W.row) :
    LinearIndependent (ZMod 2) (randomCheckN W).row :=
  hli.comp Sum.inl Sum.inl_injective

/-- When the rows of `W` are linearly independent, the dimension of $C = \ker(M)$ is
$|\iota| - |\rho_M|$. -/
theorem finrank_randomCodeC_of_linearIndependent [Fintype ρM] [Fintype ι]
    {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)} (hli : LinearIndependent (ZMod 2) W.row) :
    Module.finrank (ZMod 2) (randomCodeC W) = Fintype.card ι - Fintype.card ρM := by
  rw [randomCodeC_def, Matrix.finrank_checkedBy,
    (linearIndependent_randomCheckM_of_row hli).rank_matrix]

/-- When the rows of `W` are linearly independent, the dimension of $D = \ker(W)$ is
$|\iota| - (|\rho_N| + |\rho_M|)$. -/
theorem finrank_randomSubcodeD_of_linearIndependent [Fintype ρN] [Fintype ρM] [Fintype ι]
    {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)} (hli : LinearIndependent (ZMod 2) W.row) :
    Module.finrank (ZMod 2) (randomSubcodeD W) =
      Fintype.card ι - (Fintype.card ρN + Fintype.card ρM) := by
  rw [randomSubcodeD_def, Matrix.finrank_checkedBy, hli.rank_matrix, Fintype.card_sum]

/-- When the rows of `W` are linearly independent, the dimension of $D^\perp = \mathrm{rowspace}(W)$
is $|\rho_N| + |\rho_M|$. -/
theorem finrank_randomDualCodeD_of_linearIndependent [Fintype ρN] [Fintype ρM] [Finite ι]
    {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)} (hli : LinearIndependent (ZMod 2) W.row) :
    Module.finrank (ZMod 2) (randomDualCodeD W) = Fintype.card ρN + Fintype.card ρM := by
  cases nonempty_fintype ι
  rw [randomDualCodeD_def, Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_sum]

/-- For $n = 4m$, $\rho_M = \mathrm{Fin}\,m$, and $\rho_N = \mathrm{Fin}\,(2m)$, full row rank of
`W` gives $\dim C = 3m = \frac{3n}{4}$. -/
theorem finrank_randomCodeC_fin {m : ℕ}
    {W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) W.row) :
    Module.finrank (ZMod 2) (randomCodeC W) = 3 * m := by
  rw [finrank_randomCodeC_of_linearIndependent hli, Fintype.card_fin, Fintype.card_fin]
  omega

/-- For $n = 4m$, $\rho_M = \mathrm{Fin}\,m$, and $\rho_N = \mathrm{Fin}\,(2m)$, full row rank of
`W` gives $\dim D = m = \frac{n}{4}$. -/
theorem finrank_randomSubcodeD_fin {m : ℕ}
    {W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) W.row) :
    Module.finrank (ZMod 2) (randomSubcodeD W) = m := by
  rw [finrank_randomSubcodeD_of_linearIndependent hli, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- For $n = 4m$, $\rho_M = \mathrm{Fin}\,m$, and $\rho_N = \mathrm{Fin}\,(2m)$, full row rank of
`W` gives $\dim D^\perp = 3m = \frac{3n}{4}$. -/
theorem finrank_randomDualCodeD_fin {m : ℕ}
    {W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) W.row) :
    Module.finrank (ZMod 2) (randomDualCodeD W) = 3 * m := by
  rw [finrank_randomDualCodeD_of_linearIndependent hli, Fintype.card_fin, Fintype.card_fin]
  omega

/-- For $n = 4m$, $\rho_M = \mathrm{Fin}\,m$, and $\rho_N = \mathrm{Fin}\,(2m)$, the CSS code formed
from $C$ and $D^\perp$ encodes $\dim C + \dim D^\perp - n = 2m = \frac{n}{2}$ logical qubits. -/
theorem cssDimension_randomCodeC_randomDualCodeD_fin {m : ℕ}
    {W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) W.row) :
    Module.finrank (ZMod 2) (randomCodeC W) + Module.finrank (ZMod 2) (randomDualCodeD W) -
      Fintype.card (Fin (4 * m)) = 2 * m := by
  rw [finrank_randomCodeC_fin hli, finrank_randomDualCodeD_fin hli, Fintype.card_fin]
  omega

/-- For $m \ge 1$ and $n = 4m$, the CSS code formed from $C$ and $D^\perp$ has rate $1 / 2$. -/
theorem cssRate_randomCodeC_randomDualCodeD_fin {m : ℕ} (hm : 1 ≤ m)
    {W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) W.row) :
    ((Module.finrank (ZMod 2) (randomCodeC W) + Module.finrank (ZMod 2) (randomDualCodeD W) -
        Fintype.card (Fin (4 * m)) : ℕ) : ℝ) /
      (Fintype.card (Fin (4 * m)) : ℝ) = 1 / 2 := by
  rw [cssDimension_randomCodeC_randomDualCodeD_fin hli, Fintype.card_fin]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hm0]
  ring

/-! ### Part 2: Exact Finite-Sample Uniform Fiber Counting and Union Bound -/

/-- If an additive homomorphism `L : E →+ V` between finite additive groups admits a right inverse
`T : V → E`, then every fiber `{w : E | L w = v₀}` has cardinality `|E| / |V|`, expressed in
multiplicative form `|V| * |{w | L w = v₀}| = |E|`. -/
private lemma card_filter_eq_of_rightInverse {E V : Type*} [AddCommGroup E] [Fintype E]
    [AddCommGroup V] [Fintype V] [DecidableEq V]
    (L : E →+ V) (T : V → E) (hT : ∀ v, L (T v) = v) (v₀ : V) :
    Fintype.card V * (Finset.univ.filter fun w : E ↦ L w = v₀).card = Fintype.card E := by
  let e : V × {w : E // L w = v₀} ≃ E :=
    { toFun := fun ⟨v, ⟨w, _⟩⟩ ↦ w + T (v - v₀)
      invFun := fun w ↦
        (L w, ⟨w - T (L w - v₀), by rw [map_sub, hT, sub_sub_cancel]⟩)
      left_inv := fun ⟨v, ⟨w, hw⟩⟩ ↦ by
        have hL : L (w + T (v - v₀)) = v := by rw [map_add, hw, hT, add_sub_cancel]
        ext
        · exact hL
        · simp [hL]
      right_inv := fun w ↦ sub_add_cancel w (T (L w - v₀)) }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype] at hcard
  exact hcard

/-- For any nonzero word `x : ι → ZMod 2`, the syndrome map `M ↦ M *ᵥ x` on `Matrix ρM ι (ZMod 2)`
has an explicit right inverse. -/
private noncomputable def mulVecRightInv [DecidableEq ι] {x : ι → ZMod 2}
    (hx : x ≠ 0) (v : ρM → ZMod 2) : Matrix ρM ι (ZMod 2) :=
  let i₀ := Classical.choose (Function.ne_iff.mp hx)
  Matrix.of fun r j ↦ if j = i₀ then v r * (x i₀)⁻¹ else 0

private lemma mulVec_mulVecRightInv [Fintype ι] [DecidableEq ι] {x : ι → ZMod 2}
    (hx : x ≠ 0) (v : ρM → ZMod 2) :
    mulVecRightInv hx v *ᵥ x = v := by
  have hi₀ : x (Classical.choose (Function.ne_iff.mp hx)) ≠ 0 :=
    Classical.choose_spec (Function.ne_iff.mp hx)
  ext r
  simp only [mulVec, dotProduct, mulVecRightInv, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]

/-- For any nonzero word `x : ι → ZMod 2`, the linear map `M ↦ M *ᵥ x` from `Matrix ρM ι (ZMod 2)`
to `ρM → ZMod 2` is surjective. -/
theorem mulVec_surjective_of_ne_zero [Fintype ι] {x : ι → ZMod 2} (hx : x ≠ 0) :
    Function.Surjective (fun M : Matrix ρM ι (ZMod 2) ↦ M *ᵥ x) := by
  classical
  exact fun v ↦ ⟨mulVecRightInv hx v, mulVec_mulVecRightInv hx v⟩

/-- For any nonzero word `x : ι → ZMod 2`, the bottom-block syndrome map `W ↦ randomCheckM W *ᵥ x`
is surjective. -/
theorem randomCheckM_mulVec_surjective_of_ne_zero [Fintype ι] {x : ι → ZMod 2} (hx : x ≠ 0) :
    Function.Surjective (fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦ randomCheckM W *ᵥ x) := by
  classical
  intro v
  refine ⟨Matrix.fromRows 0 (mulVecRightInv hx v), ?_⟩
  change randomCheckM (Matrix.fromRows (0 : Matrix ρN ι (ZMod 2)) (mulVecRightInv hx v)) *ᵥ x = v
  have hsub : randomCheckM (Matrix.fromRows (0 : Matrix ρN ι (ZMod 2)) (mulVecRightInv hx v)) =
      mulVecRightInv hx v := by
    ext r j
    rfl
  rw [hsub, mulVec_mulVecRightInv]

/-- Exact fiber counting for the bottom-block syndrome: for any nonzero word `x : ι → ZMod 2` and
target syndrome `v : ρM → ZMod 2`,
`2 ^ |ρM| * |{W | randomCheckM W *ᵥ x = v}| = |Matrix (ρN ⊕ ρM) ι (ZMod 2)|`. -/
theorem two_pow_mul_card_filter_randomCheckM_mulVec_eq [Fintype ρN] [DecidableEq ρN]
    [Fintype ρM] [DecidableEq ρM] [Fintype ι] [DecidableEq ι] {x : ι → ZMod 2} (hx : x ≠ 0)
    (v : ρM → ZMod 2) :
    2 ^ Fintype.card ρM *
      (Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦ randomCheckM W *ᵥ x = v).card =
      Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) := by
  let L : Matrix (ρN ⊕ ρM) ι (ZMod 2) →+ (ρM → ZMod 2) :=
    { toFun := fun W ↦ randomCheckM W *ᵥ x
      map_zero' := by
        have h0 : randomCheckM (0 : Matrix (ρN ⊕ ρM) ι (ZMod 2)) = 0 := rfl
        rw [h0, zero_mulVec]
      map_add' := fun W₁ W₂ ↦ by
        have hadd : randomCheckM (W₁ + W₂) = randomCheckM W₁ + randomCheckM W₂ := rfl
        rw [hadd, add_mulVec] }
  let T : (ρM → ZMod 2) → Matrix (ρN ⊕ ρM) ι (ZMod 2) :=
    fun u ↦ Matrix.fromRows 0 (mulVecRightInv hx u)
  have hT : ∀ u, L (T u) = u := fun u ↦ by
    change randomCheckM (Matrix.fromRows (0 : Matrix ρN ι (ZMod 2)) (mulVecRightInv hx u)) *ᵥ x = u
    have hsub : randomCheckM (Matrix.fromRows (0 : Matrix ρN ι (ZMod 2)) (mulVecRightInv hx u)) =
        mulVecRightInv hx u := by ext r j; rfl
    rw [hsub, mulVec_mulVecRightInv]
  have hcard := card_filter_eq_of_rightInverse L T hT v
  rwa [Fintype.card_fun, ZMod.card] at hcard

/-- Exact fiber counting for the bottom-block kernel condition `randomCheckM W *ᵥ x = 0` when
`x ≠ 0`. -/
theorem two_pow_mul_card_filter_randomCheckM_mulVec_eq_zero [Fintype ρN] [DecidableEq ρN]
    [Fintype ρM] [DecidableEq ρM] [Fintype ι] [DecidableEq ι] {x : ι → ZMod 2} (hx : x ≠ 0) :
    2 ^ Fintype.card ρM *
      (Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦ randomCheckM W *ᵥ x = 0).card =
      Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) :=
  two_pow_mul_card_filter_randomCheckM_mulVec_eq hx 0

/-- Division form of `two_pow_mul_card_filter_randomCheckM_mulVec_eq_zero`. -/
theorem card_filter_randomCheckM_mulVec_eq_zero [Fintype ρN] [DecidableEq ρN]
    [Fintype ρM] [DecidableEq ρM] [Fintype ι] [DecidableEq ι] {x : ι → ZMod 2} (hx : x ≠ 0) :
    (Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦ randomCheckM W *ᵥ x = 0).card =
      Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ρM := by
  rw [← two_pow_mul_card_filter_randomCheckM_mulVec_eq_zero (ρN := ρN) hx,
    Nat.mul_div_cancel_left _ (by positivity)]

/-- For any nonzero row-combination vector `a : (ρN ⊕ ρM) → ZMod 2`, the map `W ↦ a ᵥ* W` has an
explicit right inverse. -/
private noncomputable def vecMulRightInv [DecidableEq (ρN ⊕ ρM)] {a : ρN ⊕ ρM → ZMod 2}
    (ha : a ≠ 0) (w : ι → ZMod 2) : Matrix (ρN ⊕ ρM) ι (ZMod 2) :=
  let r₀ := Classical.choose (Function.ne_iff.mp ha)
  Matrix.of fun r j ↦ if r = r₀ then (a r₀)⁻¹ * w j else 0

private lemma vecMul_vecMulRightInv [Fintype ρN] [Fintype ρM] [DecidableEq (ρN ⊕ ρM)]
    {a : ρN ⊕ ρM → ZMod 2} (ha : a ≠ 0) (w : ι → ZMod 2) :
    a ᵥ* vecMulRightInv ha w = w := by
  have hr₀ : a (Classical.choose (Function.ne_iff.mp ha)) ≠ 0 :=
    Classical.choose_spec (Function.ne_iff.mp ha)
  ext j
  simp only [vecMul, dotProduct, vecMulRightInv, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, mul_inv_cancel₀ hr₀, one_mul]

/-- For any nonzero row-combination vector `a : (ρN ⊕ ρM) → ZMod 2`, the linear map `W ↦ a ᵥ* W`
from `Matrix (ρN ⊕ ρM) ι (ZMod 2)` to `ι → ZMod 2` is surjective. -/
theorem vecMul_surjective_of_ne_zero [Fintype ρN] [Fintype ρM] {a : ρN ⊕ ρM → ZMod 2}
    (ha : a ≠ 0) :
    Function.Surjective (fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦ a ᵥ* W) := by
  classical
  exact fun w ↦ ⟨vecMulRightInv ha w, vecMul_vecMulRightInv ha w⟩

/-- Exact fiber counting for row combinations: for any nonzero vector `a : (ρN ⊕ ρM) → ZMod 2` and
target word `w : ι → ZMod 2`,
`2 ^ |ι| * |{W | a ᵥ* W = w}| = |Matrix (ρN ⊕ ρM) ι (ZMod 2)|`. -/
theorem two_pow_mul_card_filter_vecMul_eq [Fintype ρN] [DecidableEq ρN]
    [Fintype ρM] [DecidableEq ρM] [Fintype ι] [DecidableEq ι]
    {a : ρN ⊕ ρM → ZMod 2} (ha : a ≠ 0) (w : ι → ZMod 2) :
    2 ^ Fintype.card ι *
      (Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦ a ᵥ* W = w).card =
      Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) := by
  let L : Matrix (ρN ⊕ ρM) ι (ZMod 2) →+ (ι → ZMod 2) :=
    { toFun := fun W ↦ a ᵥ* W
      map_zero' := vecMul_zero a
      map_add' := fun W₁ W₂ ↦ by
        ext j
        simp [vecMul, dotProduct, mul_add, Finset.sum_add_distrib] }
  have hcard := card_filter_eq_of_rightInverse L (vecMulRightInv ha) (vecMul_vecMulRightInv ha) w
  rwa [Fintype.card_fun, ZMod.card] at hcard

/-- Division form of `two_pow_mul_card_filter_vecMul_eq`. -/
theorem card_filter_vecMul_eq [Fintype ρN] [DecidableEq ρN]
    [Fintype ρM] [DecidableEq ρM] [Fintype ι] [DecidableEq ι]
    {a : ρN ⊕ ρM → ZMod 2} (ha : a ≠ 0) (w : ι → ZMod 2) :
    (Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦ a ᵥ* W = w).card =
      Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ι := by
  rw [← two_pow_mul_card_filter_vecMul_eq ha w, Nat.mul_div_cancel_left _ (by positivity)]

/-- Favorable event for a stacked random parity-check matrix `W`: its rows are linearly
independent, every nonzero codeword of $C = \ker(M)$ has Hamming weight at least $d$, and every
nonzero codeword of $D^\perp = \mathrm{rowspace}(W)$ has Hamming weight at least $d$. -/
def IsGoodRandomCSSMatrix [Fintype ρN] [Fintype ρM] [Fintype ι] (d : ℕ)
    (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) W.row ∧
    (∀ x ∈ randomCodeC W, x ≠ 0 → d ≤ hammingNorm x) ∧
    (∀ w ∈ randomDualCodeD W, w ≠ 0 → d ≤ hammingNorm w)

/-- Definitional expansion of `IsGoodRandomCSSMatrix`. -/
theorem isGoodRandomCSSMatrix_def [Fintype ρN] [Fintype ρM] [Fintype ι] (d : ℕ)
    (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    IsGoodRandomCSSMatrix d W ↔
      LinearIndependent (ZMod 2) W.row ∧
        (∀ x ∈ randomCodeC W, x ≠ 0 → d ≤ hammingNorm x) ∧
        (∀ w ∈ randomDualCodeD W, w ≠ 0 → d ≤ hammingNorm w) := Iff.rfl

/-- When `Fintype.card ρM < Fintype.card ι`, `IsGoodRandomCSSMatrix d W` implies that the minimum
Hamming distance of `randomCodeC W` is at least `d`. -/
theorem IsGoodRandomCSSMatrix.le_hammingMinDist_randomCodeC [Fintype ρN] [Fintype ρM] [Fintype ι]
    {d : ℕ} {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)} (hW : IsGoodRandomCSSMatrix d W)
    (hcard : Fintype.card ρM < Fintype.card ι) :
    d ≤ (randomCodeC W : Set (ι → ZMod 2)).hammingMinDist := by
  have hne : (randomCodeC W).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hSub : randomCodeC W = ⊥ := Submodule.toAddSubgroup_injective hbot
    have hdim := finrank_randomCodeC_of_linearIndependent hW.1
    rw [hSub, finrank_bot] at hdim
    omega
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := (randomCodeC W).toAddSubgroup) hne).mpr hW.2.1

/-- When `0 < Fintype.card ρN + Fintype.card ρM`, `IsGoodRandomCSSMatrix d W` implies that the
minimum Hamming distance of `randomDualCodeD W` is at least `d`. -/
theorem IsGoodRandomCSSMatrix.le_hammingMinDist_randomDualCodeD [Fintype ρN] [Fintype ρM]
    [Fintype ι] {d : ℕ} {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)} (hW : IsGoodRandomCSSMatrix d W)
    (hcard : 0 < Fintype.card ρN + Fintype.card ρM) :
    d ≤ (randomDualCodeD W : Set (ι → ZMod 2)).hammingMinDist := by
  have hne : (randomDualCodeD W).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hSub : randomDualCodeD W = ⊥ := Submodule.toAddSubgroup_injective hbot
    have hdim := finrank_randomDualCodeD_of_linearIndependent hW.1
    rw [hSub, finrank_bot] at hdim
    omega
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := (randomDualCodeD W).toAddSubgroup) hne).mpr
    hW.2.2

/-- When `1 ≤ Fintype.card ρM`, `1 ≤ Fintype.card ρN`, and
`Fintype.card ρN + Fintype.card ρM < Fintype.card ι`, `IsGoodRandomCSSMatrix d W` implies that both
`randomCodeC W` and `randomDualCodeD W` have minimum Hamming distance at least `d`. -/
theorem IsGoodRandomCSSMatrix.le_hammingMinDist_and_dual [Fintype ρN] [Fintype ρM] [Fintype ι]
    {d : ℕ} {W : Matrix (ρN ⊕ ρM) ι (ZMod 2)} (hW : IsGoodRandomCSSMatrix d W)
    (hM : 1 ≤ Fintype.card ρM) (hN : 1 ≤ Fintype.card ρN)
    (hsum : Fintype.card ρN + Fintype.card ρM < Fintype.card ι) :
    d ≤ (randomCodeC W : Set (ι → ZMod 2)).hammingMinDist ∧
      d ≤ (randomDualCodeD W : Set (ι → ZMod 2)).hammingMinDist :=
  ⟨hW.le_hammingMinDist_randomCodeC (by omega),
    hW.le_hammingMinDist_randomDualCodeD (by omega)⟩

/-- Full CSS-code statement for a stacked parity-check matrix
`W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)`: `randomSubcodeD W ≤ randomCodeC W`,
the codes `randomCodeC W`, `randomSubcodeD W`, and `randomDualCodeD W` have dimensions `3 * m`,
`m`, and `3 * m` respectively, both `randomCodeC W` and `randomDualCodeD W` have minimum Hamming
distance at least `d`, and there exists a full-rank `Z`-stabilizer generator matrix `Q.hZ` for
`randomSubcodeD W` forming a CSS code `Q` of logical dimension `2 * m`, rate `1 / 2`, and
quantum minimum distance at least `d`. -/
def IsGoodRandomCSSCode (m d : ℕ)
    (W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)) : Prop :=
  randomSubcodeD W ≤ randomCodeC W ∧
    Module.finrank (ZMod 2) (randomCodeC W) = 3 * m ∧
    Module.finrank (ZMod 2) (randomSubcodeD W) = m ∧
    Module.finrank (ZMod 2) (randomDualCodeD W) = 3 * m ∧
    d ≤ (randomCodeC W : Set (Fin (4 * m) → ZMod 2)).hammingMinDist ∧
    d ≤ (randomDualCodeD W : Set (Fin (4 * m) → ZMod 2)).hammingMinDist ∧
    ∃ Q : InformationTheory.CSSCode (ZMod 2) (Fin m) (Fin m) (Fin (4 * m)),
      Q.hX = randomCheckM W ∧
        Q.xCode = randomCodeC W ∧
        Q.zCode = randomDualCodeD W ∧
        Q.zStabilizer = randomSubcodeD W ∧
        LinearIndependent (ZMod 2) Q.hZ.row ∧
        Q.logicalDim = 2 * m ∧
        (Q.logicalDim : ℝ) / (Fintype.card (Fin (4 * m)) : ℝ) = 1 / 2 ∧
        d ≤ Q.minDistance

/-- For `1 ≤ m`, any stacked matrix `W` satisfying `IsGoodRandomCSSMatrix d W` yields a full-rank
CSS code of rate `1 / 2`, classical and dual distances at least `d`, and quantum minimum distance
at least `d`. -/
theorem IsGoodRandomCSSMatrix.isGoodRandomCSSCode {m d : ℕ} (hm : 1 ≤ m)
    {W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)}
    (hW : IsGoodRandomCSSMatrix d W) : IsGoodRandomCSSCode m d W := by
  have hsub : randomSubcodeD W ≤ randomCodeC W := randomSubcodeD_le_randomCodeC W
  have hdimC : Module.finrank (ZMod 2) (randomCodeC W) = 3 * m := finrank_randomCodeC_fin hW.1
  have hdimD : Module.finrank (ZMod 2) (randomSubcodeD W) = m := finrank_randomSubcodeD_fin hW.1
  have hdimDual : Module.finrank (ZMod 2) (randomDualCodeD W) = 3 * m :=
    finrank_randomDualCodeD_fin hW.1
  have hdC : d ≤ (randomCodeC W : Set (Fin (4 * m) → ZMod 2)).hammingMinDist :=
    hW.le_hammingMinDist_randomCodeC (by simp only [Fintype.card_fin]; omega)
  have hdDual : d ≤ (randomDualCodeD W : Set (Fin (4 * m) → ZMod 2)).hammingMinDist :=
    hW.le_hammingMinDist_randomDualCodeD (by simp only [Fintype.card_fin]; omega)
  let b : Module.Basis (Fin m) (ZMod 2) (randomSubcodeD W) :=
    Module.finBasisOfFinrankEq (ZMod 2) (randomSubcodeD W) hdimD
  let HD : Matrix (Fin m) (Fin (4 * m)) (ZMod 2) :=
    Matrix.of fun i j ↦ (b i : Fin (4 * m) → ZMod 2) j
  have hHD_gen : HD.generatedBy = randomSubcodeD W := by
    have hgen : (randomSubcodeD W).IsGeneratorMatrix HD :=
      TauCeti.LinearCode.isGeneratorMatrix_of_basis b
    exact (TauCeti.LinearCode.isGeneratorMatrix_def (randomSubcodeD W) HD).mp hgen
  have hHD_li : LinearIndependent (ZMod 2) HD.row :=
    TauCeti.LinearCode.linearIndependent_row_of_basis b
  have hcomm : randomCheckM W * HDᵀ = 0 := by
    rw [← Matrix.generatedBy_le_checkedBy_iff, hHD_gen, ← randomCodeC_def]
    exact hsub
  let Q : InformationTheory.CSSCode (ZMod 2) (Fin m) (Fin m) (Fin (4 * m)) :=
    ⟨randomCheckM W, HD, hcomm⟩
  have hxCode : Q.xCode = randomCodeC W := by
    rw [Q.xCode_def, randomCodeC_def]
  have hzStab : Q.zStabilizer = randomSubcodeD W := by
    rw [Q.zStabilizer_def]
    exact hHD_gen
  have hzCode : Q.zCode = randomDualCodeD W := by
    rw [← Q.euclideanDual_zStabilizer, hzStab, ← randomDualCodeD_eq_euclideanDual]
  have hlogDim : Q.logicalDim = 2 * m := by
    rw [Q.logicalDim_eq_zSide, hxCode, hzStab, hdimC, hdimD]
    omega
  have hrate : (Q.logicalDim : ℝ) / (Fintype.card (Fin (4 * m)) : ℝ) = 1 / 2 := by
    rw [hlogDim, Fintype.card_fin]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hm0]
    ring
  have hdQ : d ≤ Q.minDistance := by
    have hdim_pos : 0 < Q.logicalDim := by omega
    rw [Q.le_minDistance_iff hdim_pos]
    intro v hv
    rw [Q.mem_nontrivialLogicalSet_iff] at hv
    rcases hv with hvX | hvZ
    · rw [Q.mem_nontrivialXLogicalSet_iff] at hvX
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hvX.2 Q.xStabilizer.zero_mem
      exact hW.2.2 v (hzCode ▸ hvX.1) hv0
    · rw [Q.mem_nontrivialZLogicalSet_iff] at hvZ
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hvZ.2 Q.zStabilizer.zero_mem
      exact hW.2.1 v (hxCode ▸ hvZ.1) hv0
  exact ⟨hsub, hdimC, hdimD, hdimDual, hdC, hdDual,
    ⟨Q, rfl, hxCode, hzCode, hzStab, hHD_li, hlogDim, hrate, hdQ⟩⟩

/-- Linear independence of the rows of `W` is equivalent to `a ᵥ* W = 0 → a = 0` for all
row-combination vectors `a`. -/
theorem linearIndependent_row_iff_vecMul_eq_zero [Fintype ρN] [Fintype ρM]
    (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    LinearIndependent (ZMod 2) W.row ↔ ∀ a : ρN ⊕ ρM → ZMod 2, a ᵥ* W = 0 → a = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun a ↦ ?_
  have hsum : (∑ r : ρN ⊕ ρM, a r • W.row r) = a ᵥ* W := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, vecMul, dotProduct]
  rw [hsum]
  exact imp_congr_right fun _ ↦ ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

/-- For `1 ≤ d`, `IsGoodRandomCSSMatrix d W` holds if and only if no nonzero word in the Hamming
ball $B_{\mathrm{H}}(0, d - 1)$ lies in $\ker(M)$ and no nonzero row combination $a \ne 0$ maps `W`
into $B_{\mathrm{H}}(0, d - 1)$ (where $a^T W = 0 \in B_{\mathrm{H}}(0, d - 1)$ captures row linear
dependence). -/
theorem isGoodRandomCSSMatrix_iff_hammingBall [Fintype ρN] [Fintype ρM] [Fintype ι]
    {d : ℕ} (hd : 1 ≤ d) (W : Matrix (ρN ⊕ ρM) ι (ZMod 2)) :
    IsGoodRandomCSSMatrix d W ↔
      (∀ x ∈ TauCeti.hammingBall (0 : ι → ZMod 2) (d - 1), x ≠ 0 → randomCheckM W *ᵥ x ≠ 0) ∧
        (∀ a : ρN ⊕ ρM → ZMod 2, a ≠ 0 →
          a ᵥ* W ∉ TauCeti.hammingBall (0 : ι → ZMod 2) (d - 1)) := by
  rw [isGoodRandomCSSMatrix_def, linearIndependent_row_iff_vecMul_eq_zero]
  constructor
  · rintro ⟨hli, hC, hD⟩
    refine ⟨fun x hx hx0 hMx ↦ ?_, fun a ha0 haw ↦ ?_⟩
    · rw [TauCeti.mem_hammingBall, hammingDist_zero_left] at hx
      have hge := hC x (mem_randomCodeC_iff.mpr hMx) hx0
      omega
    · rw [TauCeti.mem_hammingBall, hammingDist_zero_left] at haw
      have haw0 : a ᵥ* W ≠ 0 := fun h0 ↦ ha0 (hli a h0)
      have hge := hD (a ᵥ* W) (mem_randomDualCodeD_iff.mpr ⟨a, rfl⟩) haw0
      omega
  · rintro ⟨hC, hD⟩
    refine ⟨fun a haW ↦ ?_, fun x hx hx0 ↦ ?_, fun w hw hw0 ↦ ?_⟩
    · by_contra ha0
      apply hD a ha0
      rw [haW]
      exact TauCeti.self_mem_hammingBall 0 (d - 1)
    · by_contra hlt
      have hball : x ∈ TauCeti.hammingBall (0 : ι → ZMod 2) (d - 1) := by
        rw [TauCeti.mem_hammingBall, hammingDist_zero_left]
        omega
      exact hC x hball hx0 (mem_randomCodeC_iff.mp hx)
    · obtain ⟨a, rfl⟩ := mem_randomDualCodeD_iff.mp hw
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hw0 (zero_vecMul W)
      have hnot := hD a ha0
      rw [TauCeti.mem_hammingBall, hammingDist_zero_left] at hnot
      omega

/-- **Finite-sample union bound on the number of bad matrices `W`**: for `1 ≤ d`, the number of
matrices `W : Matrix (ρN ⊕ ρM) ι (ZMod 2)` failing `IsGoodRandomCSSMatrix d W` is at most
`(V_2(|ι|, d - 1) - 1) * (|W| / 2 ^ |ρM|) +`
`(2 ^ (|ρN| + |ρM|) - 1) * V_2(|ι|, d - 1) * (|W| / 2 ^ |ι|)`. -/
theorem card_not_isGoodRandomCSSMatrix_le [Fintype ρN] [DecidableEq ρN]
    [Fintype ρM] [DecidableEq ρM] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 1 ≤ d)
    [DecidablePred (IsGoodRandomCSSMatrix (ρN := ρN) (ρM := ρM) (ι := ι) d)] :
    (Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦
        ¬ IsGoodRandomCSSMatrix d W).card ≤
      (TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) - 1) *
        (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ρM) +
      (2 ^ (Fintype.card ρN + Fintype.card ρM) - 1) *
        TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) *
        (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ι) := by
  let B : Finset (ι → ZMod 2) := TauCeti.hammingBall (0 : ι → ZMod 2) (d - 1)
  let B₀ : Finset (ι → ZMod 2) := B.erase 0
  let A₀ : Finset (ρN ⊕ ρM → ZMod 2) := Finset.univ.erase 0
  let E₁ : Finset (Matrix (ρN ⊕ ρM) ι (ZMod 2)) :=
    B₀.biUnion fun x ↦ Finset.univ.filter fun W ↦ randomCheckM W *ᵥ x = 0
  let E₂ : Finset (Matrix (ρN ⊕ ρM) ι (ZMod 2)) :=
    A₀.biUnion fun a ↦ B.biUnion fun w ↦ Finset.univ.filter fun W ↦ a ᵥ* W = w
  have hsub : (Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦
      ¬ IsGoodRandomCSSMatrix d W) ⊆ E₁ ∪ E₂ := by
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    rw [isGoodRandomCSSMatrix_iff_hammingBall hd] at hW
    push Not at hW
    rw [Finset.mem_union]
    by_cases h1 : ∃ x ∈ B, x ≠ 0 ∧ randomCheckM W *ᵥ x = 0
    · obtain ⟨x, hxB, hx0, hMx⟩ := h1
      left
      rw [Finset.mem_biUnion]
      exact ⟨x, Finset.mem_erase.mpr ⟨hx0, hxB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ W, hMx⟩⟩
    · right
      push Not at h1
      obtain ⟨a, ha0, haw⟩ := hW h1
      rw [Finset.mem_biUnion]
      refine ⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩, ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨a ᵥ* W, haw, Finset.mem_filter.mpr ⟨Finset.mem_univ W, rfl⟩⟩
  have hcardB : B.card = TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) := by
    simp [B, ZMod.card]
  have hcardA₀ : A₀.card = 2 ^ (Fintype.card ρN + Fintype.card ρM) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_sum]
  have hE₁ : E₁.card ≤ (TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) - 1) *
      (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ρM) := by
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    have hsum : ∀ x ∈ B₀,
        (Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦ randomCheckM W *ᵥ x = 0).card =
          Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ρM :=
      fun x hx ↦ card_filter_randomCheckM_mulVec_eq_zero (Finset.mem_erase.mp hx).1
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (TauCeti.self_mem_hammingBall 0 (d - 1)), hcardB]
  have hE₂ : E₂.card ≤ (2 ^ (Fintype.card ρN + Fintype.card ρM) - 1) *
      TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) *
      (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ι) := by
    refine Finset.card_biUnion_le.trans ?_
    have hinner : ∀ a ∈ A₀,
        (B.biUnion fun w ↦ Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦
          a ᵥ* W = w).card ≤
          TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) *
            (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ι) := fun a ha ↦ by
      refine Finset.card_biUnion_le.trans (le_of_eq ?_)
      have hsum : ∀ w ∈ B,
          (Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦ a ᵥ* W = w).card =
            Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ι :=
        fun w _ ↦ card_filter_vecMul_eq (Finset.mem_erase.mp ha).1 w
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, hcardB]
    refine (Finset.sum_le_sum hinner).trans (le_of_eq ?_)
    rw [Finset.sum_const, smul_eq_mul, hcardA₀, mul_assoc]
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le E₁ E₂)).trans
    (Nat.add_le_add hE₁ hE₂)

/-- **Uniform probability union bound**: for `1 ≤ d`, the fraction of matrices
`W : Matrix (ρN ⊕ ρM) ι (ZMod 2)` failing `IsGoodRandomCSSMatrix d W` is at most
`(V_2(|ι|, d - 1) - 1) / 2 ^ |ρM| + (2 ^ (|ρN| + |ρM|) - 1) * V_2(|ι|, d - 1) / 2 ^ |ι|`. -/
theorem prob_not_isGoodRandomCSSMatrix_le [Fintype ρN] [DecidableEq ρN]
    [Fintype ρM] [DecidableEq ρM] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 1 ≤ d)
    [DecidablePred (IsGoodRandomCSSMatrix (ρN := ρN) (ρM := ρM) (ι := ι) d)] :
    ((Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦
        ¬ IsGoodRandomCSSMatrix d W).card : ℝ) /
      (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) : ℝ) ≤
      ((TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) : ℝ) - 1) /
        (2 : ℝ) ^ Fintype.card ρM +
      ((2 : ℝ) ^ (Fintype.card ρN + Fintype.card ρM) - 1) *
        (TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) : ℝ) /
        (2 : ℝ) ^ Fintype.card ι := by
  have hW_pos : (0 : ℝ) < (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) : ℝ) := by positivity
  have hcard : ((Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦
      ¬ IsGoodRandomCSSMatrix d W).card : ℝ) ≤
      (((TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) : ℝ) - 1) /
        (2 : ℝ) ^ Fintype.card ρM +
      ((2 : ℝ) ^ (Fintype.card ρN + Fintype.card ρM) - 1) *
        (TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) : ℝ) /
        (2 : ℝ) ^ Fintype.card ι) *
      (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) : ℝ) := by
    have hnat : ((Finset.univ.filter fun W : Matrix (ρN ⊕ ρM) ι (ZMod 2) ↦
        ¬ IsGoodRandomCSSMatrix d W).card : ℝ) ≤
        (((TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) - 1) *
          (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ρM) +
        (2 ^ (Fintype.card ρN + Fintype.card ρM) - 1) *
          TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) *
          (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ι) : ℕ) : ℝ) := by
      exact_mod_cast card_not_isGoodRandomCSSMatrix_le (ρN := ρN) (ρM := ρM) (ι := ι) hd
    refine hnat.trans ?_
    have hV1 : 1 ≤ TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) :=
      TauCeti.hammingBallVolume_pos 2 (Fintype.card ι) (d - 1)
    have hP1 : 1 ≤ 2 ^ (Fintype.card ρN + Fintype.card ρM) := Nat.one_le_two_pow
    have hdivM : ((Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ρM : ℕ) : ℝ) ≤
        (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) : ℝ) / (2 : ℝ) ^ Fintype.card ρM := by
      simpa using Nat.cast_div_le (m := Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)))
        (n := 2 ^ Fintype.card ρM) (α := ℝ)
    have hdivI : ((Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ι : ℕ) : ℝ) ≤
        (Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
      simpa using Nat.cast_div_le (m := Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)))
        (n := 2 ^ Fintype.card ι) (α := ℝ)
    have hV1_r : (1 : ℝ) ≤ (TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) : ℝ) :=
      Nat.one_le_cast.mpr hV1
    have hP1_r : (1 : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ρN + Fintype.card ρM) := by
      exact_mod_cast hP1
    push_cast [Nat.cast_sub hV1, Nat.cast_sub hP1]
    have h1 : ((TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) : ℝ) - 1) *
        ((Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ρM : ℕ) : ℝ) ≤
        ((TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) : ℝ) - 1) *
          ((Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) : ℝ) / (2 : ℝ) ^ Fintype.card ρM) :=
      mul_le_mul_of_nonneg_left hdivM (by linarith)
    have h2 : ((2 : ℝ) ^ (Fintype.card ρN + Fintype.card ρM) - 1) *
        (TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) : ℝ) *
        ((Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) / 2 ^ Fintype.card ι : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ (Fintype.card ρN + Fintype.card ρM) - 1) *
          (TauCeti.hammingBallVolume 2 (Fintype.card ι) (d - 1) : ℝ) *
          ((Fintype.card (Matrix (ρN ⊕ ρM) ι (ZMod 2)) : ℝ) / (2 : ℝ) ^ Fintype.card ι) :=
      mul_le_mul_of_nonneg_left hdivI (mul_nonneg (by linarith) (by positivity))
    exact (add_le_add h1 h2).trans_eq (by ring)
  exact (div_le_iff₀ hW_pos).mpr hcard

/-- For the paper's parameters `ρM = Fin m`, `ρN = Fin (2 * m)`, and `ι = Fin (4 * m)`, the
fraction of matrices `W` failing `IsGoodRandomCSSMatrix d W` is strictly less than
`2 * V_2(4 * m, d - 1) / 2 ^ m`. -/
theorem prob_not_isGoodRandomCSSMatrix_fin_lt (m : ℕ) {d : ℕ} (hd : 1 ≤ d)
    [DecidablePred (IsGoodRandomCSSMatrix
      (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)] :
    ((Finset.univ.filter fun W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2) ↦
        ¬ IsGoodRandomCSSMatrix d W).card : ℝ) /
      (Fintype.card (Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)) : ℝ) <
      2 * (TauCeti.hammingBallVolume 2 (4 * m) (d - 1) : ℝ) / (2 : ℝ) ^ m := by
  refine (prob_not_isGoodRandomCSSMatrix_le
    (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) hd).trans_lt ?_
  simp only [Fintype.card_fin]
  set V : ℝ := (TauCeti.hammingBallVolume 2 (4 * m) (d - 1) : ℝ)
  have hV : 0 < V := Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos 2 (4 * m) (d - 1))
  have hpowm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpow3 : (0 : ℝ) < (2 : ℝ) ^ (2 * m + m) := by positivity
  have hpow4 : (2 : ℝ) ^ (4 * m) = (2 : ℝ) ^ (2 * m + m) * (2 : ℝ) ^ m := by
    rw [← pow_add, show 2 * m + m + m = 4 * m by omega]
  have h1 : (V - 1) / (2 : ℝ) ^ m < V / (2 : ℝ) ^ m :=
    div_lt_div_of_pos_right (by linarith) hpowm
  have h2 : ((2 : ℝ) ^ (2 * m + m) - 1) * V / (2 : ℝ) ^ (4 * m) ≤ V / (2 : ℝ) ^ m := by
    rw [hpow4]
    have hle : ((2 : ℝ) ^ (2 * m + m) - 1) * V ≤ (2 : ℝ) ^ (2 * m + m) * V := by nlinarith
    refine (div_le_div_of_nonneg_right hle (by positivity)).trans_eq ?_
    exact mul_div_mul_left V ((2 : ℝ) ^ m) hpow3.ne'
  linarith [show V / (2 : ℝ) ^ m + V / (2 : ℝ) ^ m = 2 * V / (2 : ℝ) ^ m by ring]

/-! ### Part 3: Asymptotic High-Probability and Existence Theorems -/

/-- The uniform probability over `W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)` that
`IsGoodRandomCSSMatrix d W` holds. -/
noncomputable def randomCSSSuccessProb (m d : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter
    (IsGoodRandomCSSMatrix (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)).card : ℝ) /
    (Fintype.card (Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)) : ℝ)

/-- Definitional expansion of `randomCSSSuccessProb`. -/
theorem randomCSSSuccessProb_def (m d : ℕ)
    [DecidablePred (IsGoodRandomCSSMatrix
      (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)] :
    randomCSSSuccessProb m d =
      ((Finset.univ.filter
        (IsGoodRandomCSSMatrix (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)).card :
          ℝ) /
        (Fintype.card (Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)) : ℝ) := by
  unfold randomCSSSuccessProb
  convert rfl

/-- The success probability `randomCSSSuccessProb m d` is nonnegative. -/
theorem randomCSSSuccessProb_nonneg (m d : ℕ) : 0 ≤ randomCSSSuccessProb m d := by
  classical
  rw [randomCSSSuccessProb_def]
  positivity

/-- The success probability `randomCSSSuccessProb m d` is at most `1`. -/
theorem randomCSSSuccessProb_le_one (m d : ℕ) : randomCSSSuccessProb m d ≤ 1 := by
  classical
  rw [randomCSSSuccessProb_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Finset.card_le_univ _

/-- The complementary failure probability `1 - randomCSSSuccessProb m d` equals the fraction of
matrices failing `IsGoodRandomCSSMatrix d`. -/
theorem one_sub_randomCSSSuccessProb_eq (m d : ℕ)
    [DecidablePred (IsGoodRandomCSSMatrix
      (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)] :
    1 - randomCSSSuccessProb m d =
      ((Finset.univ.filter fun W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2) ↦
          ¬ IsGoodRandomCSSMatrix d W).card : ℝ) /
        (Fintype.card (Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)) : ℝ) := by
  rw [randomCSSSuccessProb_def]
  have hpart : (Finset.univ.filter
      (IsGoodRandomCSSMatrix (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)).card +
      (Finset.univ.filter fun W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2) ↦
        ¬ IsGoodRandomCSSMatrix d W).card =
      Fintype.card (Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)) := by
    simpa using Finset.card_filter_add_card_filter_not
      (p := IsGoodRandomCSSMatrix (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)
      (s := Finset.univ)
  have hW_pos : (0 : ℝ) <
      (Fintype.card (Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)) : ℝ) := by positivity
  have hpart_r : ((Finset.univ.filter
      (IsGoodRandomCSSMatrix (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)).card : ℝ) +
      ((Finset.univ.filter fun W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2) ↦
        ¬ IsGoodRandomCSSMatrix d W).card : ℝ) =
      (Fintype.card (Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)) : ℝ) := by
    exact_mod_cast hpart
  rw [sub_eq_iff_eq_add, ← add_div, add_comm, hpart_r, div_self hW_pos.ne']

/-- For `1 ≤ d`, the failure probability `1 - randomCSSSuccessProb m d` is strictly less than
`2 * V_2(4 * m, d - 1) / 2 ^ m`. -/
theorem one_sub_randomCSSSuccessProb_lt (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    1 - randomCSSSuccessProb m d <
      2 * (TauCeti.hammingBallVolume 2 (4 * m) (d - 1) : ℝ) / (2 : ℝ) ^ m := by
  classical
  rw [one_sub_randomCSSSuccessProb_eq]
  exact prob_not_isGoodRandomCSSMatrix_fin_lt m hd

private lemma hammingBallVolume_two_floor_le_rpow_binEntropy {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) :
    (TauCeti.hammingBallVolume 2 n ⌊δ * (n : ℝ)⌋₊ : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy δ / Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrpow_eq : (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy δ / Real.log 2)) =
      Real.exp ((n : ℝ) * Real.binEntropy δ) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    field_simp [hlog2.ne']
  rw [hrpow_eq]
  rcases eq_or_lt_of_le hδ0 with rfl | hδpos
  · simp [TauCeti.hammingBallVolume_zero_right, Real.binEntropy_zero]
  · have h1m : 0 < 1 - δ := by linarith
    have hpow_le : ∀ j ∈ Finset.range (⌊δ * (n : ℝ)⌋₊ + 1),
        Real.exp (-(n : ℝ) * Real.binEntropy δ) ≤ δ ^ j * (1 - δ) ^ (n - j) := fun j hj ↦ by
      have hj_le : (j : ℝ) ≤ δ * (n : ℝ) := by
        have h1 : j ≤ ⌊δ * (n : ℝ)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      have hj_le_n : j ≤ n := by
        have h1 : (j : ℝ) ≤ (n : ℝ) := hj_le.trans (by nlinarith)
        exact_mod_cast h1
      have hterm : δ ^ j * (1 - δ) ^ (n - j) =
          Real.exp ((j : ℝ) * Real.log δ + ((n : ℝ) - (j : ℝ)) * Real.log (1 - δ)) := by
        rw [Real.exp_add, mul_comm (j : ℝ), mul_comm ((n : ℝ) - (j : ℝ)),
          ← Real.rpow_def_of_pos hδpos, ← Real.rpow_def_of_pos h1m,
          Real.rpow_natCast, ← Nat.cast_sub hj_le_n, Real.rpow_natCast]
      rw [hterm, Real.exp_le_exp]
      have hlog_le : Real.log δ ≤ Real.log (1 - δ) :=
        Real.log_le_log hδpos (by linarith)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      dsimp
      nlinarith
    have hsum_le : (TauCeti.hammingBallVolume 2 n ⌊δ * (n : ℝ)⌋₊ : ℝ) *
        Real.exp (-(n : ℝ) * Real.binEntropy δ) ≤ 1 := by
      rw [TauCeti.hammingBallVolume_def, Nat.cast_sum, Finset.sum_mul]
      have hstep1 :
          ∑ j ∈ Finset.range (⌊δ * (n : ℝ)⌋₊ + 1),
            ((n.choose j * (2 - 1) ^ j : ℕ) : ℝ) * Real.exp (-(n : ℝ) * Real.binEntropy δ) ≤
          ∑ j ∈ Finset.range (⌊δ * (n : ℝ)⌋₊ + 1),
            (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Nat.reduceSub, one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left (hpow_le j hj) (Nat.cast_nonneg _)
      have hsub : Finset.range (⌊δ * (n : ℝ)⌋₊ + 1) ⊆ Finset.range (n + 1) := by
        refine Finset.range_mono (Nat.succ_le_succ ?_)
        exact Nat.floor_le_of_le (by nlinarith)
      have hstep2 :
          ∑ j ∈ Finset.range (⌊δ * (n : ℝ)⌋₊ + 1),
            (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) ≤
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by positivity
      have hbinom :
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) = 1 := by
        have h := add_pow δ (1 - δ) n
        rw [add_sub_cancel, one_pow] at h
        exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h.symm
      linarith
    have hexp_pos : 0 < Real.exp ((n : ℝ) * Real.binEntropy δ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hsum_le hexp_pos.le
    rw [mul_assoc, ← Real.exp_add, show -(n : ℝ) * Real.binEntropy δ +
      (n : ℝ) * Real.binEntropy δ = 0 by ring, Real.exp_zero, mul_one, one_mul] at hmul
    exact hmul

/-- **Exponential tail bound on the random CSS failure probability**: for `1 ≤ m` and
`0 ≤ δ ≤ 1 / 2`, the probability that a random stacked matrix
`W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)` fails `IsGoodRandomCSSMatrix` at distance
`d = ⌊δ * (4 * m)⌋₊ + 1` is at most `2 * 2 ^ (-(4 * m) * (1 / 4 - H_2(δ)))`. -/
theorem one_sub_randomCSSSuccessProb_le_rpow {m : ℕ} (_hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) :
    1 - randomCSSSuccessProb m (⌊δ * (4 * m : ℝ)⌋₊ + 1) ≤
      2 * (2 : ℝ) ^ (-(4 * m : ℝ) * (1 / 4 - Real.binEntropy δ / Real.log 2)) := by
  have hd : 1 ≤ ⌊δ * (4 * m : ℝ)⌋₊ + 1 := Nat.le_add_left 1 _
  have hlt := (one_sub_randomCSSSuccessProb_lt m hd).le
  rw [Nat.add_sub_cancel] at hlt
  refine hlt.trans ?_
  have h4m : (4 * m : ℝ) = ((4 * m : ℕ) : ℝ) := by push_cast; rfl
  have hvol : (TauCeti.hammingBallVolume 2 (4 * m) ⌊δ * (4 * m : ℝ)⌋₊ : ℝ) ≤
      (2 : ℝ) ^ ((4 * m : ℝ) * (Real.binEntropy δ / Real.log 2)) := by
    rw [h4m]
    exact hammingBallVolume_two_floor_le_rpow_binEntropy hδ0 hδ1
  have hmul : 2 * (TauCeti.hammingBallVolume 2 (4 * m) ⌊δ * (4 * m : ℝ)⌋₊ : ℝ) / (2 : ℝ) ^ m ≤
      2 * (2 : ℝ) ^ ((4 * m : ℝ) * (Real.binEntropy δ / Real.log 2)) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol zero_le_two) (by positivity)
  refine hmul.trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_natCast 2 m, ← Real.rpow_sub two_pos]
  congr 2
  ring

/-- **Asymptotic High-Probability Form**: for any relative distance parameter `δ ∈ [0, 1 / 2]`
with binary entropy `Real.binEntropy δ / Real.log 2 < 1 / 4`, the uniform probability that a random
stacked parity-check matrix `W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)` satisfies
`IsGoodRandomCSSMatrix (⌊δ * (4 * m)⌋₊ + 1) W` tends to `1` as `m → ∞`. -/
theorem tendsto_randomCSSSuccessProb_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hH : Real.binEntropy δ / Real.log 2 < 1 / 4) :
    Filter.Tendsto (fun m : ℕ ↦ randomCSSSuccessProb m (⌊δ * (4 * m : ℝ)⌋₊ + 1))
      Filter.atTop (nhds 1) := by
  set r : ℝ := (2 : ℝ) ^ (-4 * (1 / 4 - Real.binEntropy δ / Real.log 2))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hlo : Filter.Tendsto (fun m : ℕ ↦ 1 - 2 * r ^ m) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have htail := one_sub_randomCSSSuccessProb_le_rpow hm hδ0 hδ1
    have hrpow :
        (2 : ℝ) ^ (-(4 * m : ℝ) * (1 / 4 - Real.binEntropy δ / Real.log 2)) = r ^ m := by
      dsimp [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-4 * (1 / 4 - Real.binEntropy δ / Real.log 2))) m,
        ← Real.rpow_mul two_pos.le]
      congr 1
      ring
    rw [hrpow] at htail
    linarith
  · filter_upwards with m
    exact randomCSSSuccessProb_le_one m _

/-- The uniform probability over `W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)` that
`IsGoodRandomCSSCode m d W` holds. -/
noncomputable def randomCSSCodeProb (m d : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (IsGoodRandomCSSCode m d)).card : ℝ) /
    (Fintype.card (Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)) : ℝ)

/-- The good random CSS code probability `randomCSSCodeProb m d` is at most `1`. -/
theorem randomCSSCodeProb_le_one (m d : ℕ) : randomCSSCodeProb m d ≤ 1 := by
  classical
  dsimp [randomCSSCodeProb]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Finset.card_le_univ _

/-- For `1 ≤ m`, every matrix satisfying `IsGoodRandomCSSMatrix d W` also satisfies
`IsGoodRandomCSSCode m d W`, so `randomCSSSuccessProb m d ≤ randomCSSCodeProb m d`. -/
theorem randomCSSSuccessProb_le_randomCSSCodeProb {m d : ℕ} (hm : 1 ≤ m) :
    randomCSSSuccessProb m d ≤ randomCSSCodeProb m d := by
  classical
  rw [randomCSSSuccessProb_def]
  dsimp [randomCSSCodeProb]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.mpr (Finset.card_le_card fun W hW ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
  exact hW.isGoodRandomCSSCode hm

/-- **Asymptotic High-Probability CSS Code Form**: for any relative distance parameter
`δ ∈ [0, 1 / 2]` with binary entropy `Real.binEntropy δ / Real.log 2 < 1 / 4`, the uniform
probability that a random stacked matrix `W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)`
satisfies `IsGoodRandomCSSCode m (⌊δ * (4 * m)⌋₊ + 1) W` tends to `1` as `m → ∞`. -/
theorem thm_dualcode_of_entropy {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hH : Real.binEntropy δ / Real.log 2 < 1 / 4) :
    Filter.Tendsto (fun m : ℕ ↦ randomCSSCodeProb m (⌊δ * (4 * m : ℝ)⌋₊ + 1))
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_randomCSSSuccessProb_one hδ0 hδ1 hH) tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact randomCSSSuccessProb_le_randomCSSCodeProb hm
  · filter_upwards with m
    exact randomCSSCodeProb_le_one m _

/-- **Finite-Sample Existence Form**: whenever `1 ≤ d` and
`2 * V_2(4 * m, d - 1) ≤ 2 ^ m`, there exists a matrix
`W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)` satisfying `IsGoodRandomCSSMatrix d W`. -/
theorem exists_isGoodRandomCSSMatrix {m d : ℕ} (hd : 1 ≤ d)
    (hvol : 2 * TauCeti.hammingBallVolume 2 (4 * m) (d - 1) ≤ 2 ^ m) :
    ∃ W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2),
      IsGoodRandomCSSMatrix d W := by
  classical
  have hlt := one_sub_randomCSSSuccessProb_lt m hd
  have hle : 2 * (TauCeti.hammingBallVolume 2 (4 * m) (d - 1) : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hvol
  have hpos : 0 < randomCSSSuccessProb m d := by linarith
  rw [randomCSSSuccessProb_def] at hpos
  have hcard_pos : 0 < (Finset.univ.filter
      (IsGoodRandomCSSMatrix (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)).card := by
    by_contra h0
    have hzero : ((Finset.univ.filter
        (IsGoodRandomCSSMatrix (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m)) d)).card : ℝ) =
        0 := by
      exact_mod_cast Nat.eq_zero_of_not_pos h0
    rw [hzero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨W, hW⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨W, (Finset.mem_filter.mp hW).2⟩

/-- **Asymptotic Existence Form**: for any relative distance parameter `δ ∈ [0, 1 / 2]` with
`Real.binEntropy δ / Real.log 2 < 1 / 4`, for all sufficiently large `m` there exists a full-rank
stacked parity-check matrix `W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2)` whose
associated codes `randomCodeC W` and `randomDualCodeD W` both have minimum distance at least
`⌊δ * (4 * m)⌋₊ + 1` and yield a rate-`1 / 2` CSS code of quantum minimum distance at least
`⌊δ * (4 * m)⌋₊ + 1`. -/
theorem eventually_exists_isGoodRandomCSSMatrix {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hH : Real.binEntropy δ / Real.log 2 < 1 / 4) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ W : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (4 * m)) (ZMod 2),
        IsGoodRandomCSSMatrix (⌊δ * (4 * m : ℝ)⌋₊ + 1) W ∧
          IsGoodRandomCSSCode m (⌊δ * (4 * m : ℝ)⌋₊ + 1) W := by
  have hlim := (tendsto_randomCSSSuccessProb_one hδ0 hδ1 hH).eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [Filter.eventually_ge_atTop 1, hlim] with m hm1 hm
  classical
  rw [randomCSSSuccessProb_def] at hm
  have hcard_pos : 0 < (Finset.univ.filter
      (IsGoodRandomCSSMatrix (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m))
        (⌊δ * (4 * m : ℝ)⌋₊ + 1))).card := by
    by_contra h0
    have hzero : ((Finset.univ.filter
        (IsGoodRandomCSSMatrix (ρN := Fin (2 * m)) (ρM := Fin m) (ι := Fin (4 * m))
          (⌊δ * (4 * m : ℝ)⌋₊ + 1))).card : ℝ) = 0 := by
      exact_mod_cast Nat.eq_zero_of_not_pos h0
    rw [hzero, zero_div] at hm
    exact lt_irrefl 0 hm
  obtain ⟨W, hW⟩ := Finset.card_pos.mp hcard_pos
  have hgood : IsGoodRandomCSSMatrix (⌊δ * (4 * m : ℝ)⌋₊ + 1) W :=
    (Finset.mem_filter.mp hW).2
  exact ⟨W, hgood, hgood.isGoodRandomCSSCode hm1⟩

/-- Non-vacuity witness for the relative distance regime: there exists a strictly positive relative
distance `δ > 0` with `δ ≤ 1 / 2` and `Real.binEntropy δ / Real.log 2 < 1 / 4`. -/
theorem exists_pos_delta_qaryEntropyBase_lt_quarter :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ Real.binEntropy δ / Real.log 2 < 1 / 4 := by
  have hcont : ContinuousAt (fun x ↦ Real.binEntropy x / Real.log 2) 0 := by
    have hbin : Continuous Real.binEntropy := by
      rw [← Real.qaryEntropy_two]
      exact Real.qaryEntropy_continuous
    exact (hbin.div_const _).continuousAt
  have hmem : {x : ℝ | Real.binEntropy x / Real.log 2 < 1 / 4} ∈ nhds (0 : ℝ) := by
    refine hcont.preimage_mem_nhds (Iio_mem_nhds ?_)
    rw [Real.binEntropy_zero, zero_div]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num), min_le_right _ _, ?_⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hε) (by norm_num))]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- Existence of a positive linear relative-distance regime `δ ∈ (0, 1 / 2]` in which the uniform
probability that a random stacked parity-check matrix yields a rate-`1 / 2` CSS code with linear
classical, dual, and quantum minimum distances converges to `1` as `m → ∞`. -/
theorem thm_dualcode :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      Filter.Tendsto (fun m : ℕ ↦ randomCSSCodeProb m (⌊δ * (4 * m : ℝ)⌋₊ + 1))
        Filter.atTop (nhds 1) := by
  obtain ⟨δ, hδ0, hδ1, hH⟩ := exists_pos_delta_qaryEntropyBase_lt_quarter
  exact ⟨δ, hδ0, hδ1, thm_dualcode_of_entropy hδ0.le hδ1 hH⟩

end Papers.arxiv_2209_11405
