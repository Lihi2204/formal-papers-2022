module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mrinmoy Datta, Trygve Johnsen, "Codes from symmetric
polynomials", arXiv:2201.01930 (v3), https://arxiv.org/abs/2201.01930. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.Coding.ReedMuller.QaryMinimumWeight
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Papers.arxiv_2201_01930.Defs

import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Evaluation Codes from Symmetric Polynomials and Their Generalized Hamming Weights

This module formalizes Section 3 and Section 4 of Mrinmoy Datta and Trygve Johnsen,
*Codes from symmetric polynomials* (`arXiv:2201.01930v3`):

1. The full distinguished-point evaluation map
   $\mathrm{ev} : \Sigma_m \to (\mathbb{A}_D(F)^m \to F)$ (`evalDistinguished`), the symmetric
   polynomial evaluation code $\mathcal{C}_m$ (`symmCode`), and the Hamming weight identity
   $\mathrm{wt}(\mathrm{ev}(f)) = \mathcal{P}(|F|, m) - |Z_{F, D}(f)|$
   (`hammingWeight_evalDistinguished`).
2. The main properties of $\mathcal{C}_m$ for $1 \le m < |F|$: nondegeneracy
   (`subcodeSupport_symmCode`), injectivity of the evaluation map (`evalDistinguished_injective`),
   linear equivalence $\Sigma_m \simeq_F \mathcal{C}_m$ (`symmCodeEquiv`), dimension
   $\dim_F \mathcal{C}_m = m + 1$ (`finrank_symmCode`), minimum Hamming distance
   $d_{\min}(\mathcal{C}_m) = (|F| - m) \mathcal{P}(|F| - 1, m - 1)$ (`hammingMinDist_symmCode`),
   matching relative minimum distance $(|F| - m)/|F|$ with generalized $q$-ary Reed–Muller codes
   of order $m$ (`relMinDist_symmCode_eq_reedMullerCode`, Remark 3.3), characterization of
   minimum-weight codewords as evaluations of Type I polynomials
   (`hammingWeight_eq_minDist_iff_isTypeIPoly`), the exact count $|F|(|F| - 1)$ of minimum-weight
   codewords (`card_minWeightCodewords_symmCode`), and generation of $\mathcal{C}_m$ by its
   minimum-weight codewords (`span_minWeightCodewords_symmCode`).
3. The $S_m$-orbit space $R_D$ of $m$-element subsets of $F$ (`OrbitPoint`), the orbit projection
   $\mathbb{A}_D(F)^m \to R_D$ (`orbitOfDistinguished`) with uniform fiber size $m!$
   (`card_filter_orbitOfDistinguished_eq`), the reduced evaluation map (`evalReduced`) and reduced
   code $\mathcal{C}'_m$ (`reducedSymmCode`), and its length $\binom{|F|}{m}$, nondegeneracy
   (`subcodeSupport_reducedSymmCode`), dimension $m + 1$ (`finrank_reducedSymmCode`), minimum
   distance $\binom{|F|}{m} - \binom{|F| - 1}{m - 1}$ (`hammingMinDist_reducedSymmCode`), shared
   relative minimum distance (`relMinDist_reducedSymmCode_eq_reedMullerCode`), and strictly higher
   rate than $\mathcal{C}_m$ for $m \ge 2$ (`rate_symmCode_lt_rate_reducedSymmCode`).
4. The generalized Hamming weight scaling identity $d_r(\mathcal{C}_m) = m!\, d_r(\mathcal{C}'_m)$
   (`generalizedHammingWeight_symmCode_eq_factorial_mul`), the Type-I subspace upper bounds on
   $d_r(\mathcal{C}'_m)$ and $d_r(\mathcal{C}_m)$ (`generalizedHammingWeight_reducedSymmCode_le`,
   `generalizedHammingWeight_symmCode_le`), exact values for $d_{m+1}$ and $d_m$
   (`generalizedHammingWeight_reducedSymmCode_succ`, `generalizedHammingWeight_symmCode_succ`,
   `generalizedHammingWeight_reducedSymmCode_self`, `generalizedHammingWeight_symmCode_self`), and
   the trivial case $m = |F| - 1$ (`reducedSymmCode_card_sub_one_eq_top`,
   `generalizedHammingWeight_symmCode_card_sub_one`).

## Main declarations

* `Papers.arxiv_2201_01930.evalDistinguished`, `Papers.arxiv_2201_01930.symmCode`,
  `Papers.arxiv_2201_01930.hammingWeight_evalDistinguished`: evaluation map on distinguished
  points and the symmetric evaluation code $\mathcal{C}_m$.
* `Papers.arxiv_2201_01930.subcodeSupport_symmCode`,
  `Papers.arxiv_2201_01930.evalDistinguished_injective`,
  `Papers.arxiv_2201_01930.symmCodeEquiv`, `Papers.arxiv_2201_01930.finrank_symmCode`,
  `Papers.arxiv_2201_01930.hammingMinDist_symmCode`,
  `Papers.arxiv_2201_01930.relMinDist_symmCode_eq_reedMullerCode`: parameters $[n, k, d]$ and
  relative minimum distance of $\mathcal{C}_m$.
* `Papers.arxiv_2201_01930.hammingWeight_eq_minDist_iff_isTypeIPoly`,
  `Papers.arxiv_2201_01930.card_minWeightCodewords_symmCode`,
  `Papers.arxiv_2201_01930.span_minWeightCodewords_symmCode`: minimum-weight codewords of
  $\mathcal{C}_m$, their count $|F|(|F| - 1)$, and generation of $\mathcal{C}_m$.
* `Papers.arxiv_2201_01930.OrbitPoint`, `Papers.arxiv_2201_01930.orbitOfDistinguished`,
  `Papers.arxiv_2201_01930.evalReduced`, `Papers.arxiv_2201_01930.reducedSymmCode`,
  `Papers.arxiv_2201_01930.finrank_reducedSymmCode`,
  `Papers.arxiv_2201_01930.hammingMinDist_reducedSymmCode`,
  `Papers.arxiv_2201_01930.rate_symmCode_lt_rate_reducedSymmCode`: reduced orbit code
  $\mathcal{C}'_m$, its parameters, and its improved rate.
* `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_eq_factorial_mul`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_reducedSymmCode_le`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_le`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_reducedSymmCode_succ`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_succ`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_reducedSymmCode_self`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_self`: generalized Hamming weight
  bounds and top two weights of $\mathcal{C}'_m$ and $\mathcal{C}_m$.
* `Papers.arxiv_2201_01930.reducedSymmCode_card_sub_one_eq_top`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_card_sub_one`: specialization to
  $m = |F| - 1$.

## Source correspondence

* `main.tex`, Section 3 (, lines 447–498) and Section 4
  (lines 503–565):
  - Definition 3.1 (lines 450–454): `evalDistinguished`, `symmCode`,
    `hammingWeight_evalDistinguished`.
  - Proposition 3.2 (, lines 458–476) and Section 6 (line 715):
    `subcodeSupport_symmCode`, `evalDistinguished_injective`, `symmCodeEquiv`, `finrank_symmCode`,
    `le_hammingWeight_of_mem_symmCode`, `hammingMinDist_symmCode`,
    `hammingWeight_eq_minDist_iff_isTypeIPoly`, `card_minWeightCodewords_symmCode`,
    `span_minWeightCodewords_symmCode`.
  - Remark 3.3 (, lines 479–481) and Section 1 rate comparison (line 169):
    `relMinDist_symmCode_eq`, `relMinDist_reducedSymmCode_eq`,
    `relMinDist_symmCode_eq_reedMullerCode`, `relMinDist_reducedSymmCode_eq_reedMullerCode`,
    `rate_symmCode_le_rate_reducedSymmCode`, `rate_symmCode_lt_rate_reducedSymmCode`.
  - Reduced code $\mathcal{C}'_m$ and Proposition 3.4 (, lines 483–497):
    `OrbitPoint`, `card_orbitPoint`, `orbitOfDistinguished`, `card_filter_orbitOfDistinguished_eq`,
    `evalReduced`, `reducedSymmCode`,
    `hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced`,
    `subcodeSupport_reducedSymmCode`, `evalReduced_injective`, `reducedSymmCodeEquiv`,
    `finrank_reducedSymmCode`, `hammingMinDist_reducedSymmCode`.
  - Definition 4.1 (lines 506–516): `TauCeti.subcodeSupport`, `TauCeti.generalizedHammingWeight`.
  - Proposition 4.2 (, lines 522–534), Remark 4.3 (, lines 536–538),
    and Corollary 4.4 (, lines 540–542):
    `generalizedHammingWeight_symmCode_eq_factorial_mul`,
    `generalizedHammingWeight_reducedSymmCode_le`, `generalizedHammingWeight_symmCode_le`.
  - Proposition 4.5 (, lines 545–562):
    `generalizedHammingWeight_reducedSymmCode_succ`, `generalizedHammingWeight_symmCode_succ`,
    `generalizedHammingWeight_reducedSymmCode_self`, `generalizedHammingWeight_symmCode_self`.
  - Case $m = q - 1$ (lines 563–564, 717): `reducedSymmCode_card_sub_one_eq_top`,
    `generalizedHammingWeight_symmCode_card_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_01930

/-! ### 1. Evaluation map and symmetric polynomial code $\mathcal{C}_m$ -/

/-- The space $\Sigma_m$ of elementary symmetric linear combinations is finite-dimensional over any
field $F$. -/
instance instFiniteDimensionalSigmaSubspace (F : Type*) [Field F] (m : ℕ) :
    FiniteDimensional F (sigmaSubspace F m) := Module.Finite.of_basis (esymmBasis F m)

/-- The $F$-linear evaluation map $\mathrm{ev} : \Sigma_m \to (\mathbb{A}_D(F)^m \to F)$ sending a
symmetric polynomial $f \in \Sigma_m$ to its values at all distinguished points
$P \in \mathbb{A}_D(F)^m$. -/
noncomputable def evalDistinguished (F : Type*) [Field F] (m : ℕ) :
    sigmaSubspace F m →ₗ[F] (DistinguishedPoint F m → F) where
  toFun f P := MvPolynomial.eval P.val f.1
  map_add' f g := by ext P; simp
  map_smul' c f := by ext P; simp [MvPolynomial.smul_eq_C_mul]

@[simp, grind =]
theorem evalDistinguished_apply {F : Type*} [Field F] {m : ℕ}
    (f : sigmaSubspace F m) (P : DistinguishedPoint F m) :
    evalDistinguished F m f P = MvPolynomial.eval P.val f.1 := rfl

/-- The linear evaluation code $\mathcal{C}_m \subseteq (\mathbb{A}_D(F)^m \to F)$ defined as the
image of $\Sigma_m$ under the distinguished-point evaluation map `evalDistinguished`. -/
noncomputable def symmCode (F : Type*) [Field F] (m : ℕ) :
    TauCeti.LinearCode F (DistinguishedPoint F m) := LinearMap.range (evalDistinguished F m)

/-- Definitional unfolding of `symmCode` as the range of `evalDistinguished`. -/
theorem symmCode_def (F : Type*) [Field F] (m : ℕ) :
    symmCode F m = LinearMap.range (evalDistinguished F m) := rfl

/-- Classical `Fintype` instance on `symmCode F m` over a finite field $F$. -/
noncomputable instance instFintypeSymmCode (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype (symmCode F m) := by classical infer_instance

@[simp, grind =]
theorem mem_symmCode {F : Type*} [Field F] {m : ℕ} {c : DistinguishedPoint F m → F} :
    c ∈ symmCode F m ↔ ∃ f : sigmaSubspace F m, evalDistinguished F m f = c := LinearMap.mem_range

private theorem card_filter_evalDistinguished_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (f : sigmaSubspace F m) :
    (Finset.univ.filter (fun P : DistinguishedPoint F m ↦ evalDistinguished F m f P = 0)).card =
      (fieldDistinguishedZeros f.1).card := by
  have hmap :
      (Finset.univ.filter (fun P : DistinguishedPoint F m ↦ evalDistinguished F m f P = 0)).map
        ⟨DistinguishedPoint.val, DistinguishedPoint.val_injective⟩ =
        fieldDistinguishedZeros f.1 := by
    ext x; rw [Finset.mem_map, mem_fieldDistinguishedZeros]
    refine ⟨fun ⟨P, hP, hPx⟩ ↦ ?_, fun ⟨hxInj, hx0⟩ ↦ ?_⟩
    · rw [Finset.mem_filter] at hP; exact hPx ▸ ⟨P.injective, hP.2⟩
    · exact ⟨⟨x, hxInj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩, rfl⟩
  rw [← Finset.card_map ⟨DistinguishedPoint.val, DistinguishedPoint.val_injective⟩, hmap]

/-- The Hamming weight of the codeword $\mathrm{ev}(f) \in \mathcal{C}_m$ equals
$\mathcal{P}(|F|, m) - |Z_{F, D}(f)|$. -/
theorem hammingWeight_evalDistinguished {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (f : sigmaSubspace F m) :
    hammingNorm (evalDistinguished F m f) =
      arrangements (Fintype.card F) m - (fieldDistinguishedZeros f.1).card := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (DistinguishedPoint F m)))
    (fun P : DistinguishedPoint F m ↦ evalDistinguished F m f P = 0)
  rw [Finset.card_univ, card_distinguishedPoint, card_filter_evalDistinguished_eq_zero] at hsum
  change (fieldDistinguishedZeros f.1).card + hammingNorm (evalDistinguished F m f) =
    arrangements (Fintype.card F) m at hsum; omega

/-! ### 2. Properties of $\mathcal{C}_m$: dimension, minimum distance, and generators -/

/-- Combinatorial identity $\mathcal{P}(q, m) - m \mathcal{P}(q - 1, m - 1) =
(q - m) \mathcal{P}(q - 1, m - 1)$ for $1 \le m \le q$. -/
theorem arrangements_sub_mul_arrangements_sub_one {q m : ℕ} (hm : 1 ≤ m) (hq : m ≤ q) :
    arrangements q m - m * arrangements (q - 1) (m - 1) = (q - m) * arrangements (q - 1) (m - 1) :=
  by rw [← mul_arrangements_sub_one (hm.trans hq) hm, ← Nat.sub_mul]

/-- The constant polynomial $1 = \sigma_m^0 \in \Sigma_m$ evaluates to $1$ at every distinguished
point. -/
theorem evalDistinguished_esymmBasis_zero {F : Type*} [Field F] {m : ℕ}
    (P : DistinguishedPoint F m) :
    evalDistinguished F m (esymmBasis F m 0) P = 1 := by simp [evalDistinguished_apply]

/-- The code $\mathcal{C}_m$ is nondegenerate: its coordinate support is the entire evaluation set
$\mathbb{A}_D(F)^m$. -/
theorem subcodeSupport_symmCode (F : Type*) [Field F] (m : ℕ) :
    TauCeti.subcodeSupport (symmCode F m) = Set.univ := by
  ext P; simp only [TauCeti.mem_subcodeSupport, Set.mem_univ, iff_true]
  exact ⟨evalDistinguished F m (esymmBasis F m 0),
    mem_symmCode.mpr ⟨esymmBasis F m 0, rfl⟩, by simp⟩

/-- When $1 \le m < |F|$, the evaluation map `evalDistinguished F m` is injective. -/
theorem evalDistinguished_injective {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) : Function.Injective (evalDistinguished F m) := by
  classical
  rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0
  have hf_val : f.1 ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
  have hwt : hammingNorm (evalDistinguished F m f) = 0 := by simp [hf]
  rw [hammingWeight_evalDistinguished] at hwt
  have hle := card_fieldDistinguishedZeros_le hm hq.le f.2 hf_val
  have hid := mul_arrangements_sub_one (hm.trans hq.le) hm
  have hpos : 0 < arrangements (Fintype.card F - 1) (m - 1) := arrangements_pos (by omega)
  have hlt : m * arrangements (Fintype.card F - 1) (m - 1) < arrangements (Fintype.card F) m := by
    rw [← hid]; exact Nat.mul_lt_mul_of_pos_right hq hpos
  omega

/-- Linear equivalence $\Sigma_m \simeq_F \mathcal{C}_m$ induced by `evalDistinguished` when
$1 \le m < |F|$. -/
noncomputable def symmCodeEquiv {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) : sigmaSubspace F m ≃ₗ[F] symmCode F m :=
  LinearEquiv.ofInjective (evalDistinguished F m) (evalDistinguished_injective hm hq)

@[simp, grind =]
theorem coe_symmCodeEquiv_apply {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) (f : sigmaSubspace F m) :
    (symmCodeEquiv hm hq f : DistinguishedPoint F m → F) = evalDistinguished F m f := rfl

/-- When $1 \le m < |F|$, the dimension of $\mathcal{C}_m$ over $F$ is $m + 1$. -/
theorem finrank_symmCode {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) : Module.finrank F (symmCode F m) = m + 1 := by
  rw [← (symmCodeEquiv hm hq).finrank_eq, finrank_sigmaSubspace]

/-- When $1 \le m < |F|$, the code $\mathcal{C}_m$ is nonzero. -/
theorem symmCode_ne_bot {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) : symmCode F m ≠ ⊥ := by
  intro hbot; have hfin := finrank_symmCode hm hq; rw [hbot, finrank_bot] at hfin; omega

/-- For $c \neq 0$, the factored Type I polynomial $c \prod_{i=1}^m (x_i - b)$ is nonzero. -/
theorem factoredTypeIPoly_ne_zero {k : Type*} [CommRing k] [Nontrivial k] {c : k} (hc : c ≠ 0)
    (b : k) (m : ℕ) : factoredTypeIPoly c b m ≠ 0 := by
  rw [factoredTypeIPoly_eq_sigmaPoly, ne_eq, sigmaPoly_eq_zero_iff]
  intro h; have hlast := congr_fun h (Fin.last m); simp [hc] at hlast

/-- Every nonzero codeword $c \in \mathcal{C}_m$ ($1 \le m < |F|$) has Hamming weight at least
$(|F| - m) \mathcal{P}(|F| - 1, m - 1)$. -/
theorem le_hammingWeight_of_mem_symmCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) {c : DistinguishedPoint F m → F}
    (hc : c ∈ symmCode F m) (hc0 : c ≠ 0) :
    (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1) ≤ hammingNorm c := by
  rcases mem_symmCode.mp hc with ⟨f, rfl⟩
  have hf_val : f.1 ≠ 0 := fun h0 ↦ hc0 ((Subtype.ext h0 : f = 0) ▸ map_zero _)
  rw [hammingWeight_evalDistinguished, ← arrangements_sub_mul_arrangements_sub_one hm hq.le]
  exact Nat.sub_le_sub_left (card_fieldDistinguishedZeros_le hm hq.le f.2 hf_val) _

/-- For $1 \le m < |F|$ and a nonzero $f \in \Sigma_m$, the codeword $\mathrm{ev}(f) \in
\mathcal{C}_m$ has Hamming weight $(|F| - m) \mathcal{P}(|F| - 1, m - 1)$ if and only if $f$ is a
nonconstant Type I polynomial (`IsTypeIPoly f.1`). -/
theorem hammingWeight_eq_minDist_iff_isTypeIPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) (f : sigmaSubspace F m) (hf0 : f ≠ 0) :
    hammingNorm (evalDistinguished F m f) =
      (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1) ↔ IsTypeIPoly f.1 := by
  have hf_val : f.1 ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
  rw [hammingWeight_evalDistinguished, ← arrangements_sub_mul_arrangements_sub_one hm hq.le,
    ← card_fieldDistinguishedZeros_eq_iff hm hq f.2 hf_val]
  have hle1 := card_fieldDistinguishedZeros_le hm hq.le f.2 hf_val
  have hle2 : m * arrangements (Fintype.card F - 1) (m - 1) ≤ arrangements (Fintype.card F) m := by
    rw [← mul_arrangements_sub_one (hm.trans hq.le) hm]; exact Nat.mul_le_mul_right _ hq.le
  omega

/-- When $1 \le m < |F|$, the minimum Hamming distance of $\mathcal{C}_m$ is
$(|F| - m) \mathcal{P}(|F| - 1, m - 1)$. -/
theorem hammingMinDist_symmCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    (symmCode F m : Set (DistinguishedPoint F m → F)).hammingMinDist =
      (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1) := by
  let f₀ : sigmaSubspace F m := ⟨factoredTypeIPoly 1 0 m, factoredTypeIPoly_mem_sigmaSubspace 1 0 m⟩
  have hf₀ : f₀ ≠ 0 := fun h ↦
    factoredTypeIPoly_ne_zero one_ne_zero (0 : F) m (congrArg Subtype.val h)
  have hc₀_mem : evalDistinguished F m f₀ ∈ symmCode F m := mem_symmCode.mpr ⟨f₀, rfl⟩
  have hc₀_ne : evalDistinguished F m f₀ ≠ 0 :=
    (map_ne_zero_iff (evalDistinguished F m) (evalDistinguished_injective hm hq)).mpr hf₀
  have hc₀_wt : hammingNorm (evalDistinguished F m f₀) =
      (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1) :=
    (hammingWeight_eq_minDist_iff_isTypeIPoly hm hq f₀ hf₀).mpr ⟨1, one_ne_zero, 0, rfl⟩
  apply le_antisymm
  · exact (Set.hammingMinDist_le_hammingNorm (symmCode F m).zero_mem hc₀_mem hc₀_ne).trans_eq hc₀_wt
  · have hadd : (symmCode F m).toAddSubgroup ≠ ⊥ := fun h ↦
      symmCode_ne_bot hm hq (Submodule.toAddSubgroup_injective (by simpa using h))
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hadd]
    exact fun _ hc hc0 ↦ le_hammingWeight_of_mem_symmCode hm hq hc hc0

private theorem factoredTypeIPoly_inj_of_ne_zero {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    {c₁ c₂ b₁ b₂ : F} (hc₁ : c₁ ≠ 0)
    (hEq : factoredTypeIPoly c₁ b₁ m = factoredTypeIPoly c₂ b₂ m) : c₁ = c₂ ∧ b₁ = b₂ := by
  rw [factoredTypeIPoly_eq_sigmaPoly, factoredTypeIPoly_eq_sigmaPoly] at hEq
  have hinj := sigmaPoly_injective F m hEq
  have hlast := congr_fun hinj (Fin.last m)
  simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at hlast
  have hprev := congr_fun hinj ⟨m - 1, by omega⟩
  have hsub : m - (m - 1) = 1 := by omega
  simp only [hsub, pow_one, ← hlast] at hprev
  exact ⟨hlast, neg_inj.mp (mul_left_cancel₀ hc₁ hprev)⟩

/-- When $1 \le m < |F|$, the number of minimum-weight codewords in $\mathcal{C}_m$ is
$|F|(|F| - 1)$. -/
theorem card_minWeightCodewords_symmCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    (Finset.univ.filter (fun c : symmCode F m ↦
      hammingNorm c.1 =
        (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1))).card =
      Fintype.card F * (Fintype.card F - 1) := by
  classical
  let S : Finset (F × F) := (Finset.univ : Finset F) ×ˢ ((Finset.univ : Finset F).erase 0)
  let φ : F × F → symmCode F m := fun p ↦
    symmCodeEquiv hm hq ⟨factoredTypeIPoly p.2 p.1 m, factoredTypeIPoly_mem_sigmaSubspace p.2 p.1 m⟩
  have himg : Finset.univ.filter (fun c : symmCode F m ↦
      hammingNorm c.1 = (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1)) =
      S.image φ := by
    ext c
    simp only [Finset.mem_filter_univ, Finset.mem_image, S,
      Finset.mem_product, Finset.mem_univ, Finset.mem_erase, ne_eq, true_and, and_true]
    constructor
    · intro hwt
      let f : sigmaSubspace F m := (symmCodeEquiv hm hq).symm c
      have hfc : symmCodeEquiv hm hq f = c := (symmCodeEquiv hm hq).apply_symm_apply c
      have hf_eval : evalDistinguished F m f = c.1 := by
        rw [← coe_symmCodeEquiv_apply hm hq f, hfc]
      have hf0 : f ≠ 0 := by
        intro h0
        have hpos : 0 < (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1) :=
          Nat.mul_pos (by omega) (arrangements_pos (by omega))
        rw [← hf_eval, h0, map_zero, hammingNorm_zero] at hwt; omega
      rw [← hf_eval, hammingWeight_eq_minDist_iff_isTypeIPoly hm hq f hf0] at hwt
      rcases hwt with ⟨a, ha0, b, hfac⟩
      refine ⟨(b, a), ha0, ?_⟩
      rw [← hfc]; exact congrArg (symmCodeEquiv hm hq) (Subtype.ext hfac.symm)
    · rintro ⟨⟨b, a⟩, ha0, rfl⟩
      dsimp only [φ]; rw [coe_symmCodeEquiv_apply]
      let f : sigmaSubspace F m :=
        ⟨factoredTypeIPoly a b m, factoredTypeIPoly_mem_sigmaSubspace a b m⟩
      have hf0 : f ≠ 0 := fun h ↦ factoredTypeIPoly_ne_zero ha0 b m (congrArg Subtype.val h)
      exact (hammingWeight_eq_minDist_iff_isTypeIPoly hm hq f hf0).mpr ⟨a, ha0, b, rfl⟩
  rw [himg, Finset.card_image_of_injOn]
  · simp [S, Finset.card_product]
  · rintro ⟨b₁, a₁⟩ hp₁ ⟨b₂, a₂⟩ _ hEq
    simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_erase] at hp₁
    have hpoly : factoredTypeIPoly a₁ b₁ m = factoredTypeIPoly a₂ b₂ m :=
      congrArg Subtype.val ((symmCodeEquiv hm hq).injective hEq)
    rcases factoredTypeIPoly_inj_of_ne_zero hm hp₁.2.1 hpoly with ⟨rfl, rfl⟩; rfl

private theorem sum_mul_pow_mul_prod_sub_eq_zero {F : Type*} [CommRing F] {r : ℕ}
    {g u : Fin r → F} (hsum : ∀ k : ℕ, k < r → ∑ j : Fin r, g j * u j ^ k = 0)
    (s : Finset (Fin r)) :
    ∀ k : ℕ, s.card + k < r → ∑ j : Fin r, g j * u j ^ k * (∏ l ∈ s, (u j - u l)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k hk; simpa using hsum k (by simpa using hk)
  | @insert a s ha ih =>
    intro k hk; rw [Finset.card_insert_of_notMem ha] at hk
    have hsplit : (∑ j : Fin r, g j * u j ^ k * (∏ l ∈ insert a s, (u j - u l))) =
        (∑ j : Fin r, g j * u j ^ (k + 1) * (∏ l ∈ s, (u j - u l))) -
          u a * ∑ j : Fin r, g j * u j ^ k * (∏ l ∈ s, (u j - u l)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_insert ha]; ring
    rw [hsplit, ih (k + 1) (by omega), ih k (by omega), mul_zero, sub_zero]

private theorem eq_zero_of_sum_mul_pow_eq_zero {F : Type*} [Field F] {r : ℕ}
    {g u : Fin r → F} (hu : Function.Injective u)
    (hsum : ∀ k : ℕ, k < r → ∑ j : Fin r, g j * u j ^ k = 0) : g = 0 := by
  classical
  ext j₀
  have hcard : (Finset.univ.erase j₀).card + 0 < r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt j₀.pos Nat.one_pos
  have hzero := sum_mul_pow_mul_prod_sub_eq_zero hsum (Finset.univ.erase j₀) 0 hcard
  rw [Finset.sum_eq_single j₀] at hzero
  · simp only [pow_zero, mul_one, mul_eq_zero] at hzero
    rcases hzero with hgj₀ | hprod
    · exact hgj₀
    · rcases Finset.prod_eq_zero_iff.mp hprod with ⟨l, hl, hsub⟩
      exact ((Finset.mem_erase.mp hl).1 (hu (sub_eq_zero.mp hsub)).symm).elim
  · intro j _ hne
    have hprod0 : ∏ l ∈ Finset.univ.erase j₀, (u j - u l) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩) (sub_self (u j))
    simp [hprod0]
  · exact fun hnotmem ↦ (hnotmem (Finset.mem_univ j₀)).elim

/-- For $r \le m + 1$ and pairwise distinct roots $b : \mathrm{Fin}\ r \to F$, the factored Type I
polynomials $\prod_{i=1}^m (x_i - b_j) \in \Sigma_m$ ($j : \mathrm{Fin}\ r$) are linearly
independent over $F$. -/
theorem linearIndependent_factoredTypeIPoly {F : Type*} [Field F] {m r : ℕ} (hrm : r ≤ m + 1)
    {b : Fin r → F} (hb : Function.Injective b) :
    LinearIndependent F (fun j : Fin r ↦
      (⟨factoredTypeIPoly 1 (b j) m,
        factoredTypeIPoly_mem_sigmaSubspace 1 (b j) m⟩ : sigmaSubspace F m)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hg_val : ∑ j : Fin r, g j • factoredTypeIPoly 1 (b j) m = 0 := by
    simpa using congrArg Subtype.val hg
  have hcoeff : ∀ i : Fin (m + 1), ∑ j : Fin r, g j * (-b j) ^ (m - i.val) = 0 := fun i ↦ by
    have hpoly : (∑ j : Fin r, g j • factoredTypeIPoly 1 (b j) m) =
        sigmaPoly (fun l : Fin (m + 1) ↦ ∑ j : Fin r, g j * (-b j) ^ (m - l.val)) := by
      simp only [factoredTypeIPoly_eq_sigmaPoly, one_mul]
      simp_rw [← sigmaPoly_smul, sigmaPoly_def]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [Finset.sum_mul]
    rw [hpoly, sigmaPoly_eq_zero_iff] at hg_val; exact congr_fun hg_val i
  have hpow : ∀ k : ℕ, k < r → ∑ j : Fin r, g j * (-b j) ^ k = 0 := fun k hk ↦ by
    have hlt : m - k < m + 1 := by omega
    have hsub : m - (m - k) = k := by omega
    simpa [hsub] using hcoeff ⟨m - k, hlt⟩
  exact congr_fun (eq_zero_of_sum_mul_pow_eq_zero (neg_injective.comp hb) hpow)

/-- When $1 \le m < |F|$, the code $\mathcal{C}_m$ is generated (spanned over $F$) by its
minimum-weight codewords. -/
theorem span_minWeightCodewords_symmCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    Submodule.span F
      {c : DistinguishedPoint F m → F |
        c ∈ symmCode F m ∧
          hammingNorm c = (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1)} =
      symmCode F m := by
  let M : Set (DistinguishedPoint F m → F) :=
    {c : DistinguishedPoint F m → F |
      c ∈ symmCode F m ∧
        hammingNorm c = (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1)}
  have hle : Submodule.span F M ≤ symmCode F m := Submodule.span_le.mpr fun _ hc ↦ hc.1
  let b : Fin (m + 1) → F := fun j ↦ (Fintype.equivFin F).symm (Fin.castLE hq j)
  have hb : Function.Injective b :=
    (Fintype.equivFin F).symm.injective.comp (Fin.castLE_injective hq)
  let v : Fin (m + 1) → sigmaSubspace F m := fun j ↦
    ⟨factoredTypeIPoly 1 (b j) m, factoredTypeIPoly_mem_sigmaSubspace 1 (b j) m⟩
  let w : Fin (m + 1) → DistinguishedPoint F m → F := fun j ↦ evalDistinguished F m (v j)
  have hw_li : LinearIndependent F w :=
    (linearIndependent_factoredTypeIPoly le_rfl hb).map' (evalDistinguished F m)
      (LinearMap.ker_eq_bot.mpr (evalDistinguished_injective hm hq))
  have hw_mem : Set.range w ⊆ M := by
    rintro _ ⟨j, rfl⟩
    have hv0 : v j ≠ 0 := fun h ↦
      factoredTypeIPoly_ne_zero one_ne_zero (b j) m (congrArg Subtype.val h)
    exact ⟨mem_symmCode.mpr ⟨v j, rfl⟩,
      (hammingWeight_eq_minDist_iff_isTypeIPoly hm hq (v j) hv0).mpr ⟨1, one_ne_zero, b j, rfl⟩⟩
  have hfin_le : m + 1 ≤ Module.finrank F (Submodule.span F M) := by
    rw [← Fintype.card_fin (m + 1), ← finrank_span_eq_card hw_li]
    exact Submodule.finrank_mono (Submodule.span_mono hw_mem)
  exact Submodule.eq_of_le_of_finrank_le hle (by rwa [finrank_symmCode hm hq])

/-! ### 3. Reduced orbit code $\mathcal{C}'_m$ and Proposition 3.4 -/

/-- The set $R_D$ of $S_m$-orbits of distinguished points in $\mathbb{A}_D(F)^m$, represented by
$m$-element subsets of $F$. -/
abbrev OrbitPoint (F : Type*) (m : ℕ) : Type _ := {s : Finset F // s.card = m}

/-- The number of $S_m$-orbits of distinguished points over a finite field $F$ is
$\binom{|F|}{m}$. -/
theorem card_orbitPoint (F : Type*) [Fintype F] (m : ℕ) :
    Fintype.card (OrbitPoint F m) = (Fintype.card F).choose m := by
  rw [Fintype.card_of_subtype ((Finset.univ : Finset F).powersetCard m)]
  · rw [Finset.card_powersetCard, Finset.card_univ]
  · intro s; simp [Finset.mem_powersetCard]

/-- The projection $\mathbb{A}_D(F)^m \to R_D$ mapping a distinguished point
$P = (x_1, \dots, x_m)$ to its coordinate set $\{x_1, \dots, x_m\}$. -/
def orbitOfDistinguished {F : Type*} [DecidableEq F] {m : ℕ} (P : DistinguishedPoint F m) :
    OrbitPoint F m :=
  ⟨Finset.univ.image P.val, by rw [Finset.card_image_of_injective _ P.injective, Finset.card_fin]⟩

@[simp, grind =]
theorem coe_orbitOfDistinguished {F : Type*} [DecidableEq F] {m : ℕ}
    (P : DistinguishedPoint F m) :
    (orbitOfDistinguished P : Finset F) = Finset.univ.image P.val := rfl

/-- A distinguished point $P$ projects to the orbit $Q \in R_D$ if and only if $P$ belongs to
`gridDistinguishedPoints Q.1 m`. -/
theorem orbitOfDistinguished_eq_iff {F : Type*} [DecidableEq F] {m : ℕ}
    (P : DistinguishedPoint F m) (Q : OrbitPoint F m) :
    orbitOfDistinguished P = Q ↔ P.val ∈ gridDistinguishedPoints Q.1 m := by
  rw [Subtype.ext_iff, coe_orbitOfDistinguished, mem_gridDistinguishedPoints]
  refine ⟨fun h ↦ ⟨fun i ↦ h ▸ Finset.mem_image_of_mem P.val (Finset.mem_univ i), P.injective⟩,
    fun ⟨hmem, _⟩ ↦ Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ hmem i)
      (by rw [Q.2, Finset.card_image_of_injective _ P.injective, Finset.card_fin])⟩

/-- Every fiber of `orbitOfDistinguished` over an orbit point $Q \in R_D$ has cardinality $m!$. -/
theorem card_filter_orbitOfDistinguished_eq {F : Type*} [Fintype F] [DecidableEq F] {m : ℕ}
    (Q : OrbitPoint F m) :
    (Finset.univ.filter (fun P : DistinguishedPoint F m ↦ orbitOfDistinguished P = Q)).card =
      m.factorial := by
  have hmap :
      (Finset.univ.filter (fun P : DistinguishedPoint F m ↦ orbitOfDistinguished P = Q)).map
        ⟨DistinguishedPoint.val, DistinguishedPoint.val_injective⟩ =
        gridDistinguishedPoints Q.1 m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, orbitOfDistinguished_eq_iff]
    exact ⟨fun ⟨P, hP, hPx⟩ ↦ hPx ▸ hP,
      fun hx ↦ ⟨⟨x, (mem_gridDistinguishedPoints.mp hx).2⟩, hx, rfl⟩⟩
  rw [← Finset.card_map ⟨DistinguishedPoint.val, DistinguishedPoint.val_injective⟩, hmap,
    card_gridDistinguishedPoints, Q.2, arrangements_self]

/-- For every subset $S \subseteq R_D$, the preimage under `orbitOfDistinguished` has cardinality
$m!\, |S|$. -/
theorem ncard_preimage_orbitOfDistinguished {F : Type*} [Finite F] [DecidableEq F] {m : ℕ}
    (S : Set (OrbitPoint F m)) :
    (orbitOfDistinguished ⁻¹' S).ncard = m.factorial * S.ncard := by
  let _ := Fintype.ofFinite F; classical
  let T : Finset (OrbitPoint F m) := S.toFinset
  let fiber (Q : OrbitPoint F m) : Finset (DistinguishedPoint F m) :=
    Finset.univ.filter (fun P : DistinguishedPoint F m ↦ orbitOfDistinguished P = Q)
  have hpre : (orbitOfDistinguished ⁻¹' S).toFinset = T.biUnion fiber := by ext P; simp [T, fiber]
  have hdisj : (T : Set (OrbitPoint F m)).PairwiseDisjoint fiber := fun Q₁ _ Q₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro P hP₁ hP₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
    exact hne (hP₁.symm.trans hP₂)
  rw [Set.ncard_eq_toFinset_card' (orbitOfDistinguished ⁻¹' S),
    Set.ncard_eq_toFinset_card' S, hpre, Finset.card_biUnion hdisj]
  have hsum : ∑ Q ∈ T, (fiber Q).card = ∑ _Q ∈ T, m.factorial :=
    Finset.sum_congr rfl fun Q _ ↦ card_filter_orbitOfDistinguished_eq Q
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- For every orbit $Q \in R_D$, the set `gridDistinguishedPoints Q.1 m` of ordered tuples
representing $Q$ is nonempty. -/
theorem gridDistinguishedPoints_orbitPoint_nonempty {F : Type*} [DecidableEq F] {m : ℕ}
    (Q : OrbitPoint F m) : (gridDistinguishedPoints Q.1 m).Nonempty := by
  rw [← Finset.card_pos, card_gridDistinguishedPoints, Q.2, arrangements_self]
  exact Nat.factorial_pos m

/-- Chosen representative distinguished point in an orbit $Q \in R_D$. -/
noncomputable def orbitRep {F : Type*} [DecidableEq F] {m : ℕ} (Q : OrbitPoint F m) :
    DistinguishedPoint F m :=
  ⟨(gridDistinguishedPoints_orbitPoint_nonempty Q).choose,
    (mem_gridDistinguishedPoints.mp
      (gridDistinguishedPoints_orbitPoint_nonempty Q).choose_spec).2⟩

@[simp, grind =]
theorem orbitOfDistinguished_orbitRep {F : Type*} [DecidableEq F] {m : ℕ} (Q : OrbitPoint F m) :
    orbitOfDistinguished (orbitRep Q) = Q :=
  (orbitOfDistinguished_eq_iff (orbitRep Q) Q).mpr
    (gridDistinguishedPoints_orbitPoint_nonempty Q).choose_spec

/-- Two distinguished points lie in the same orbit under `orbitOfDistinguished` if and only if
they differ by a coordinate permutation in $S_m$. -/
theorem exists_perm_of_orbitOfDistinguished_eq {F : Type*} [DecidableEq F] {m : ℕ}
    {P₁ P₂ : DistinguishedPoint F m} (h : orbitOfDistinguished P₁ = orbitOfDistinguished P₂) :
    ∃ σ : Equiv.Perm (Fin m), P₁.val ∘ σ = P₂.val := by
  have himg : ∀ i : Fin m, ∃ j : Fin m, P₁.val j = P₂.val i := fun i ↦ by
    have hmem : P₂.val i ∈ Finset.univ.image P₁.val := by
      rw [← coe_orbitOfDistinguished, h, coe_orbitOfDistinguished]
      exact Finset.mem_image_of_mem P₂.val (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  choose f hf using himg
  have hfinj : Function.Injective f := fun i₁ i₂ hEq ↦ P₂.injective (by rw [← hf i₁, ← hf i₂, hEq])
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩),
    funext hf⟩

/-- Symmetric polynomials in $\Sigma_m$ take identical values on distinguished points belonging to
the same $S_m$-orbit. -/
theorem evalDistinguished_eq_of_orbitOfDistinguished_eq {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (f : sigmaSubspace F m) {P₁ P₂ : DistinguishedPoint F m}
    (h : orbitOfDistinguished P₁ = orbitOfDistinguished P₂) :
    evalDistinguished F m f P₁ = evalDistinguished F m f P₂ := by
  rcases exists_perm_of_orbitOfDistinguished_eq h with ⟨σ, hσ⟩
  simp only [evalDistinguished_apply, ← hσ, eval_perm_of_mem_sigmaSubspace f.2 σ P₁.val]

/-- The reduced $F$-linear evaluation map $\mathrm{ev} : \Sigma_m \to (R_D \to F)$ evaluating each
symmetric polynomial $f \in \Sigma_m$ on the $S_m$-orbits of distinguished points. -/
noncomputable def evalReduced (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    sigmaSubspace F m →ₗ[F] (OrbitPoint F m → F) where
  toFun f Q := evalDistinguished F m f (orbitRep Q)
  map_add' f g := by ext Q; simp
  map_smul' c f := by ext Q; simp

@[simp, grind =]
theorem evalReduced_apply {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (f : sigmaSubspace F m) (Q : OrbitPoint F m) :
    evalReduced F m f Q = MvPolynomial.eval (orbitRep Q).val f.1 := rfl

/-- Evaluating `evalReduced F m f` at the orbit of a distinguished point $P$ agrees with
`evalDistinguished F m f P`. -/
theorem evalReduced_orbitOfDistinguished {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (f : sigmaSubspace F m) (P : DistinguishedPoint F m) :
    evalReduced F m f (orbitOfDistinguished P) = evalDistinguished F m f P :=
  evalDistinguished_eq_of_orbitOfDistinguished_eq f
    (orbitOfDistinguished_orbitRep (orbitOfDistinguished P))

/-- The reduced linear evaluation code $\mathcal{C}'_m \subseteq (R_D \to F)$ defined as the image
of $\Sigma_m$ under `evalReduced`. -/
noncomputable def reducedSymmCode (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    TauCeti.LinearCode F (OrbitPoint F m) := LinearMap.range (evalReduced F m)

/-- Definitional unfolding of `reducedSymmCode` as the range of `evalReduced`. -/
theorem reducedSymmCode_def (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    reducedSymmCode F m = LinearMap.range (evalReduced F m) := rfl

@[simp, grind =]
theorem mem_reducedSymmCode {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {c : OrbitPoint F m → F} :
    c ∈ reducedSymmCode F m ↔ ∃ f : sigmaSubspace F m, evalReduced F m f = c := LinearMap.mem_range

/-- Pullback linear map $(R_D \to F) \to (\mathbb{A}_D(F)^m \to F)$ along `orbitOfDistinguished`. -/
def pullbackOrbit (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    (OrbitPoint F m → F) →ₗ[F] (DistinguishedPoint F m → F) where
  toFun g P := g (orbitOfDistinguished P)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem pullbackOrbit_apply {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (g : OrbitPoint F m → F) (P : DistinguishedPoint F m) :
    pullbackOrbit F m g P = g (orbitOfDistinguished P) := rfl

/-- The pullback linear map `pullbackOrbit F m` is injective because `orbitOfDistinguished` has
section `orbitRep`. -/
theorem pullbackOrbit_injective (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    Function.Injective (pullbackOrbit F m) := fun _ _ h ↦
  funext fun Q ↦ by simpa [pullbackOrbit_apply] using congr_fun h (orbitRep Q)

@[simp, grind =]
theorem pullbackOrbit_comp_evalReduced (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    (pullbackOrbit F m).comp (evalReduced F m) = evalDistinguished F m := by
  ext f P; rw [LinearMap.comp_apply, pullbackOrbit_apply, evalReduced_orbitOfDistinguished]

/-- The full symmetric evaluation code $\mathcal{C}_m$ is the image of $\mathcal{C}'_m$ under
`pullbackOrbit F m`. -/
theorem symmCode_eq_map_pullbackOrbit (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    symmCode F m = (reducedSymmCode F m).map (pullbackOrbit F m) := by
  rw [symmCode_def, reducedSymmCode_def, ← LinearMap.range_comp, pullbackOrbit_comp_evalReduced]

/-- Pulling back a word $g : R_D \to F$ along `orbitOfDistinguished` multiplies its Hamming weight
by $m!$. -/
theorem hammingWeight_pullbackOrbit {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (g : OrbitPoint F m → F) :
    hammingNorm (pullbackOrbit F m g) = m.factorial * hammingNorm g := by
  rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support]
  exact ncard_preimage_orbitOfDistinguished (Function.support g)

/-- For every $f \in \Sigma_m$, the Hamming weight of $\mathrm{ev}(f) \in \mathcal{C}_m$ equals
$m!$ times the Hamming weight of its reduced evaluation in $\mathcal{C}'_m$. -/
theorem hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {m : ℕ} (f : sigmaSubspace F m) :
    hammingNorm (evalDistinguished F m f) = m.factorial * hammingNorm (evalReduced F m f) := by
  rw [← pullbackOrbit_comp_evalReduced F m, LinearMap.comp_apply, hammingWeight_pullbackOrbit]

/-- The reduced code $\mathcal{C}'_m$ is nondegenerate: its coordinate support is $R_D$. -/
theorem subcodeSupport_reducedSymmCode (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    TauCeti.subcodeSupport (reducedSymmCode F m) = Set.univ := by
  ext Q; simp only [TauCeti.mem_subcodeSupport, Set.mem_univ, iff_true]
  exact ⟨evalReduced F m (esymmBasis F m 0),
    mem_reducedSymmCode.mpr ⟨esymmBasis F m 0, rfl⟩, by simp⟩

/-- When $1 \le m < |F|$, the reduced evaluation map `evalReduced F m` is injective. -/
theorem evalReduced_injective {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) : Function.Injective (evalReduced F m) := fun _ _ h ↦
  evalDistinguished_injective hm hq
    (by rw [← pullbackOrbit_comp_evalReduced F m, LinearMap.comp_apply, LinearMap.comp_apply, h])

/-- Linear equivalence $\Sigma_m \simeq_F \mathcal{C}'_m$ induced by `evalReduced` when
$1 \le m < |F|$. -/
noncomputable def reducedSymmCodeEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) : sigmaSubspace F m ≃ₗ[F] reducedSymmCode F m :=
  LinearEquiv.ofInjective (evalReduced F m) (evalReduced_injective hm hq)

@[simp, grind =]
theorem coe_reducedSymmCodeEquiv_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) (f : sigmaSubspace F m) :
    (reducedSymmCodeEquiv hm hq f : OrbitPoint F m → F) = evalReduced F m f := rfl

/-- When $1 \le m < |F|$, the dimension of $\mathcal{C}'_m$ over $F$ is $m + 1$. -/
theorem finrank_reducedSymmCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) : Module.finrank F (reducedSymmCode F m) = m + 1 := by
  rw [← (reducedSymmCodeEquiv hm hq).finrank_eq, finrank_sigmaSubspace]

/-- When $1 \le m < |F|$, the reduced code $\mathcal{C}'_m$ is nonzero. -/
theorem reducedSymmCode_ne_bot {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) : reducedSymmCode F m ≠ ⊥ := by
  intro hbot; have hfin := finrank_reducedSymmCode hm hq; rw [hbot, finrank_bot] at hfin; omega

/-- When $1 \le m < |F|$, the minimum Hamming distance of $\mathcal{C}'_m$ is
$\binom{|F|}{m} - \binom{|F| - 1}{m - 1}$. -/
theorem hammingMinDist_reducedSymmCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    (reducedSymmCode F m : Set (OrbitPoint F m → F)).hammingMinDist =
      (Fintype.card F).choose m - (Fintype.card F - 1).choose (m - 1) := by
  have hident : m.factorial * ((Fintype.card F).choose m - (Fintype.card F - 1).choose (m - 1)) =
      (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsub := arrangements_sub_mul_arrangements_sub_one (q := Fintype.card F) hm hq.le
    rw [Nat.mul_sub, mul_comm m'.succ.factorial, ← arrangements_eq_choose_mul_factorial,
      Nat.add_sub_cancel, Nat.factorial_succ, mul_assoc,
      mul_comm m'.factorial, ← arrangements_eq_choose_mul_factorial]
    simpa only [Nat.add_sub_cancel] using hsub
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m); rw [hident]
  let f₀ : sigmaSubspace F m := ⟨factoredTypeIPoly 1 0 m, factoredTypeIPoly_mem_sigmaSubspace 1 0 m⟩
  have hf₀ : f₀ ≠ 0 := fun h ↦
    factoredTypeIPoly_ne_zero one_ne_zero (0 : F) m (congrArg Subtype.val h)
  have hc₀_mem : evalReduced F m f₀ ∈ reducedSymmCode F m := mem_reducedSymmCode.mpr ⟨f₀, rfl⟩
  have hc₀_ne : evalReduced F m f₀ ≠ 0 :=
    (map_ne_zero_iff (evalReduced F m) (evalReduced_injective hm hq)).mpr hf₀
  have hc₀_wt : m.factorial * hammingNorm (evalReduced F m f₀) =
      (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1) := by
    rw [← hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced]
    exact (hammingWeight_eq_minDist_iff_isTypeIPoly hm hq f₀ hf₀).mpr ⟨1, one_ne_zero, 0, rfl⟩
  apply le_antisymm
  · exact (Nat.mul_le_mul_left _
      (Set.hammingMinDist_le_hammingNorm (reducedSymmCode F m).zero_mem hc₀_mem hc₀_ne)).trans_eq
      hc₀_wt
  · have hadd : (reducedSymmCode F m).toAddSubgroup ≠ ⊥ := fun h ↦
      reducedSymmCode_ne_bot hm hq (Submodule.toAddSubgroup_injective (by simpa using h))
    obtain ⟨c, hc, hc0, hdist⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := (reducedSymmCode F m).toAddSubgroup) hadd
    rcases mem_reducedSymmCode.mp hc with ⟨f, rfl⟩
    have hf_ne : evalDistinguished F m f ≠ 0 := by
      rw [← pullbackOrbit_comp_evalReduced F m, LinearMap.comp_apply]
      exact (map_ne_zero_iff (pullbackOrbit F m) (pullbackOrbit_injective F m)).mpr hc0
    rw [← Submodule.coe_toAddSubgroup, ← hdist,
      ← hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced]
    exact le_hammingWeight_of_mem_symmCode hm hq (mem_symmCode.mpr ⟨f, rfl⟩) hf_ne

/-- Relative minimum distance of $\mathcal{C}_m$: when $1 \le m < |F|$,
$d_{\min}(\mathcal{C}_m) / |\mathbb{A}_D(F)^m| = (|F| - m) / |F|$. -/
theorem relMinDist_symmCode_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    ((symmCode F m : Set (DistinguishedPoint F m → F)).hammingMinDist : ℚ) /
        (Fintype.card (DistinguishedPoint F m) : ℚ) =
      ((Fintype.card F - m : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  rw [hammingMinDist_symmCode hm hq, card_distinguishedPoint,
    ← mul_arrangements_sub_one (hm.trans hq.le) hm]
  have harr : (0 : ℚ) < arrangements (Fintype.card F - 1) (m - 1) :=
    Nat.cast_pos.mpr (arrangements_pos (by omega))
  have hqpos : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr (by omega)
  push_cast
  field_simp

/-- Relative minimum distance of $\mathcal{C}'_m$: when $1 \le m < |F|$,
$d_{\min}(\mathcal{C}'_m) / |R_D| = (|F| - m) / |F|$. -/
theorem relMinDist_reducedSymmCode_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    ((reducedSymmCode F m : Set (OrbitPoint F m → F)).hammingMinDist : ℚ) /
        (Fintype.card (OrbitPoint F m) : ℚ) =
      ((Fintype.card F - m : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  rw [hammingMinDist_reducedSymmCode hm hq, card_orbitPoint]
  have hident : m.factorial * ((Fintype.card F).choose m - (Fintype.card F - 1).choose (m - 1)) =
      (Fintype.card F - m) * arrangements (Fintype.card F - 1) (m - 1) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsub := arrangements_sub_mul_arrangements_sub_one (q := Fintype.card F) hm hq.le
    rw [Nat.mul_sub, mul_comm m'.succ.factorial, ← arrangements_eq_choose_mul_factorial,
      Nat.add_sub_cancel, Nat.factorial_succ, mul_assoc,
      mul_comm m'.factorial, ← arrangements_eq_choose_mul_factorial]
    simpa only [Nat.add_sub_cancel] using hsub
  have hden : m.factorial * (Fintype.card F).choose m = arrangements (Fintype.card F) m := by
    rw [mul_comm, ← arrangements_eq_choose_mul_factorial]
  have hnum_q : (m.factorial : ℚ) *
      (((Fintype.card F).choose m - (Fintype.card F - 1).choose (m - 1) : ℕ) : ℚ) =
      ((Fintype.card F - m : ℕ) : ℚ) * (arrangements (Fintype.card F - 1) (m - 1) : ℚ) := by
    exact_mod_cast hident
  have hden_q : (m.factorial : ℚ) * ((Fintype.card F).choose m : ℚ) =
      (Fintype.card F : ℚ) * (arrangements (Fintype.card F - 1) (m - 1) : ℚ) := by
    have h := hden.trans (mul_arrangements_sub_one (hm.trans hq.le) hm).symm
    exact_mod_cast h
  have hfac : (0 : ℚ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have harr : (0 : ℚ) < arrangements (Fintype.card F - 1) (m - 1) :=
    Nat.cast_pos.mpr (arrangements_pos (by omega))
  have hqpos : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr (by omega)
  have hchoose : (0 : ℚ) < (Fintype.card F).choose m := Nat.cast_pos.mpr (Nat.choose_pos hq.le)
  calc
    (((Fintype.card F).choose m - (Fintype.card F - 1).choose (m - 1) : ℕ) : ℚ) /
        ((Fintype.card F).choose m : ℚ)
      = ((m.factorial : ℚ) *
          (((Fintype.card F).choose m - (Fintype.card F - 1).choose (m - 1) : ℕ) : ℚ)) /
          ((m.factorial : ℚ) * ((Fintype.card F).choose m : ℚ)) := by
        field_simp
    _ = (((Fintype.card F - m : ℕ) : ℚ) * (arrangements (Fintype.card F - 1) (m - 1) : ℚ)) /
          ((Fintype.card F : ℚ) * (arrangements (Fintype.card F - 1) (m - 1) : ℚ)) := by
        rw [hnum_q, hden_q]
    _ = ((Fintype.card F - m : ℕ) : ℚ) / (Fintype.card F : ℚ) := by field_simp

private theorem relMinDist_reedMullerCode_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m s : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) (hs : 1 ≤ s) :
    ((TauCeti.reedMullerCode F (m : ℤ) s : Set ((Fin s → F) → F)).hammingMinDist : ℚ) /
        (Fintype.card (Fin s → F) : ℚ) =
      ((Fintype.card F - m : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hrm : m ≤ (s' + 1) * (Fintype.card F - 1) :=
    (by omega : m ≤ Fintype.card F - 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos s'))
  rw [CodingTheory.ReedMuller.hammingMinDist_reedMullerCode F hrm]
  have hdiv : (s' + 1) * (Fintype.card F - 1) - m =
      s' * (Fintype.card F - 1) + (Fintype.card F - 1 - m) := by
    rw [Nat.succ_mul]
    omega
  rw [CodingTheory.ReedMuller.qaryRMMinDist_eq_of_divMod (by omega) hdiv, Fintype.card_fun,
    Fintype.card_fin]
  have hadd : Fintype.card F - 1 - m + 1 = Fintype.card F - m := by omega
  rw [hadd, pow_succ]
  have hqpos : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr (by omega)
  have hpowpos : (0 : ℚ) < (Fintype.card F : ℚ) ^ s' := pow_pos hqpos s'
  push_cast
  field_simp

/-- For $1 \le m < |F|$ and every number of variables $s \ge 1$, the relative minimum distance of
$\mathcal{C}_m$ equals the relative minimum distance of the generalized $q$-ary Reed–Muller code
$\mathcal{R}_q(m, s)$ of order $m$. -/
theorem relMinDist_symmCode_eq_reedMullerCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m s : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) (hs : 1 ≤ s) :
    ((symmCode F m : Set (DistinguishedPoint F m → F)).hammingMinDist : ℚ) /
        (Fintype.card (DistinguishedPoint F m) : ℚ) =
      ((TauCeti.reedMullerCode F (m : ℤ) s : Set ((Fin s → F) → F)).hammingMinDist : ℚ) /
        (Fintype.card (Fin s → F) : ℚ) :=
  (relMinDist_symmCode_eq hm hq).trans (relMinDist_reedMullerCode_eq hm hq hs).symm

/-- For $1 \le m < |F|$ and $s \ge 1$, the reduced symmetric evaluation code $\mathcal{C}'_m$ also
has the same relative minimum distance as the generalized Reed–Muller code $\mathcal{R}_q(m, s)$. -/
theorem relMinDist_reducedSymmCode_eq_reedMullerCode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m s : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) (hs : 1 ≤ s) :
    ((reducedSymmCode F m : Set (OrbitPoint F m → F)).hammingMinDist : ℚ) /
        (Fintype.card (OrbitPoint F m) : ℚ) =
      ((TauCeti.reedMullerCode F (m : ℤ) s : Set ((Fin s → F) → F)).hammingMinDist : ℚ) /
        (Fintype.card (Fin s → F) : ℚ) :=
  (relMinDist_reducedSymmCode_eq hm hq).trans (relMinDist_reedMullerCode_eq hm hq hs).symm

/-- Rate comparison: the reduced code $\mathcal{C}'_m$ has at least the information rate of
$\mathcal{C}_m$ for all $1 \le m < |F|$ (since both have dimension $m + 1$ and
$|\mathbb{A}_D(F)^m| = m!\, |R_D|$). -/
theorem rate_symmCode_le_rate_reducedSymmCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    (Module.finrank F (symmCode F m) : ℚ) / (Fintype.card (DistinguishedPoint F m) : ℚ) ≤
      (Module.finrank F (reducedSymmCode F m) : ℚ) / (Fintype.card (OrbitPoint F m) : ℚ) := by
  rw [finrank_symmCode hm hq, finrank_reducedSymmCode hm hq, card_distinguishedPoint,
    card_orbitPoint, arrangements_eq_choose_mul_factorial, mul_comm ((Fintype.card F).choose m)]
  have hchoose : 0 < (Fintype.card F).choose m := Nat.choose_pos hq.le
  have hfac : 1 ≤ m.factorial := Nat.factorial_pos m
  have hden : (0 : ℚ) < (Fintype.card F).choose m := Nat.cast_pos.mpr hchoose
  have hfac_q : (1 : ℚ) ≤ m.factorial := by exact_mod_cast hfac
  push_cast
  have hle : ((Fintype.card F).choose m : ℚ) ≤
      (m.factorial : ℚ) * ((Fintype.card F).choose m : ℚ) :=
    le_mul_of_one_le_left hden.le hfac_q
  exact div_le_div_of_nonneg_left (by positivity) hden hle

/-- Strict rate improvement: for $2 \le m < |F|$, the reduced code $\mathcal{C}'_m$ has strictly
better rate than $\mathcal{C}_m$. -/
theorem rate_symmCode_lt_rate_reducedSymmCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) (hq : m < Fintype.card F) :
    (Module.finrank F (symmCode F m) : ℚ) / (Fintype.card (DistinguishedPoint F m) : ℚ) <
      (Module.finrank F (reducedSymmCode F m) : ℚ) / (Fintype.card (OrbitPoint F m) : ℚ) := by
  have hm1 : 1 ≤ m := by omega
  rw [finrank_symmCode hm1 hq, finrank_reducedSymmCode hm1 hq, card_distinguishedPoint,
    card_orbitPoint, arrangements_eq_choose_mul_factorial, mul_comm ((Fintype.card F).choose m)]
  have hchoose : 0 < (Fintype.card F).choose m := Nat.choose_pos hq.le
  have hfac : 1 < m.factorial := by
    have : 2 ≤ m.factorial := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      calc
        2 = 2 * 1 := by ring
        _ ≤ (k + 2) * (k + 1).factorial :=
          Nat.mul_le_mul (by omega) (Nat.factorial_pos _)
        _ = (k + 2).factorial := by rw [← Nat.factorial_succ]
    omega
  have hden : (0 : ℚ) < (Fintype.card F).choose m := Nat.cast_pos.mpr hchoose
  have hfac_q : (1 : ℚ) < m.factorial := by exact_mod_cast hfac
  push_cast
  have hlt : ((Fintype.card F).choose m : ℚ) <
      (m.factorial : ℚ) * ((Fintype.card F).choose m : ℚ) :=
    lt_mul_of_one_lt_left hden hfac_q
  exact div_lt_div_of_pos_left (by positivity) hden hlt

/-! ### 4. Generalized Hamming weights of $\mathcal{C}_m$ and $\mathcal{C}'_m$ -/

private theorem finrank_map_eq_of_injective {F M N : Type*} [Field F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    {f : M →ₗ[F] N} (hf : Function.Injective f) (D : Submodule F M) :
    Module.finrank F (D.map f) = Module.finrank F D :=
  (Submodule.equivMapOfInjective f hf D).finrank_eq.symm

private theorem subcodeSupport_map_pullbackOrbit {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (D : TauCeti.LinearCode F (OrbitPoint F m)) :
    TauCeti.subcodeSupport (D.map (pullbackOrbit F m)) =
      orbitOfDistinguished ⁻¹' (TauCeti.subcodeSupport D) := by
  ext P; simp [TauCeti.mem_subcodeSupport]

private theorem ncard_subcodeSupport_map_pullbackOrbit {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {m : ℕ} (D : TauCeti.LinearCode F (OrbitPoint F m)) :
    (TauCeti.subcodeSupport (D.map (pullbackOrbit F m))).ncard =
      m.factorial * (TauCeti.subcodeSupport D).ncard := by
  rw [subcodeSupport_map_pullbackOrbit, ncard_preimage_orbitOfDistinguished]

/-- For all $m, r \ge 0$, the $r$-th generalized Hamming weight of $\mathcal{C}_m$ equals $m!$ times
the $r$-th generalized Hamming weight of $\mathcal{C}'_m$. -/
theorem generalizedHammingWeight_symmCode_eq_factorial_mul {F : Type*} [Field F] [Finite F]
    [DecidableEq F] (m r : ℕ) :
    TauCeti.generalizedHammingWeight (symmCode F m) r =
      m.factorial * TauCeti.generalizedHammingWeight (reducedSymmCode F m) r := by
  have hfin_eq : Module.finrank F (symmCode F m) = Module.finrank F (reducedSymmCode F m) := by
    rw [symmCode_eq_map_pullbackOrbit]
    exact finrank_map_eq_of_injective (pullbackOrbit_injective F m) _
  by_cases hr : r ≤ Module.finrank F (reducedSymmCode F m)
  · have hr_symm : r ≤ Module.finrank F (symmCode F m) := hfin_eq ▸ hr
    apply le_antisymm
    · obtain ⟨D', hD', hdim', hsupp'⟩ :=
        TauCeti.exists_subcode_ncard_subcodeSupport_eq (reducedSymmCode F m) hr
      let D := D'.map (pullbackOrbit F m)
      have hDC : D ≤ symmCode F m := symmCode_eq_map_pullbackOrbit F m ▸ Submodule.map_mono hD'
      have hdim : Module.finrank F D = r := by
        rw [finrank_map_eq_of_injective (pullbackOrbit_injective F m), hdim']
      exact (TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hDC hdim).trans_eq
        (by rw [ncard_subcodeSupport_map_pullbackOrbit, hsupp'])
    · rw [TauCeti.le_generalizedHammingWeight_iff hr_symm]; intro D hDC hdim
      let D' := D.comap (pullbackOrbit F m)
      have hmap : D'.map (pullbackOrbit F m) = D := by
        rw [Submodule.map_comap_eq, inf_eq_right]
        refine hDC.trans ?_; rw [symmCode_eq_map_pullbackOrbit]
        rintro _ ⟨x, _, rfl⟩; exact LinearMap.mem_range_self _ x
      have hD' : D' ≤ reducedSymmCode F m := fun g hg ↦ by
        have hmem : pullbackOrbit F m g ∈ (reducedSymmCode F m).map (pullbackOrbit F m) := by
          rw [← symmCode_eq_map_pullbackOrbit]; exact hDC hg
        rcases Submodule.mem_map.mp hmem with ⟨g', hg', hEq⟩
        exact (pullbackOrbit_injective F m hEq) ▸ hg'
      have hdim' : Module.finrank F D' = r := by
        rw [← finrank_map_eq_of_injective (pullbackOrbit_injective F m) D', hmap, hdim]
      rw [← hmap, ncard_subcodeSupport_map_pullbackOrbit]
      exact Nat.mul_le_mul_left _
        (TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hD' hdim')
  · have hempty1 : {w : ℕ | ∃ D : TauCeti.LinearCode F (DistinguishedPoint F m),
        D ≤ symmCode F m ∧ Module.finrank F D = r ∧
          (TauCeti.subcodeSupport D).ncard = w} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro D hDC hdim _; have hle := Submodule.finrank_mono hDC; omega
    have hempty2 : {w : ℕ | ∃ D' : TauCeti.LinearCode F (OrbitPoint F m),
        D' ≤ reducedSymmCode F m ∧ Module.finrank F D' = r ∧
          (TauCeti.subcodeSupport D').ncard = w} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro D' hD' hdim _; have hle := Submodule.finrank_mono hD'; omega
    rw [TauCeti.generalizedHammingWeight_def, TauCeti.generalizedHammingWeight_def,
      hempty1, hempty2, Nat.sInf_empty, mul_zero]

/-- Evaluating the factored Type I polynomial $\prod_{i=1}^m (x_i - b) \in \Sigma_m$ at an orbit
$Q \in R_D$ gives $0$ if and only if $b \in Q.1$. -/
theorem evalReduced_factoredTypeIPoly_one_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (b : F) (Q : OrbitPoint F m) :
    evalReduced F m ⟨factoredTypeIPoly 1 b m, factoredTypeIPoly_mem_sigmaSubspace 1 b m⟩ Q = 0 ↔
      b ∈ Q.1 := by
  have hrep : Finset.univ.image (orbitRep Q).val = Q.1 :=
    congrArg Subtype.val (orbitOfDistinguished_orbitRep Q)
  rw [evalReduced_apply, eval_factoredTypeIPoly, one_mul, Finset.prod_eq_zero_iff, ← hrep]
  simp [sub_eq_zero]

private theorem card_filter_orbitPoint_subset {F : Type*} [Fintype F] [DecidableEq F]
    {m : ℕ} (B : Finset F) (hBm : B.card ≤ m) :
    (Finset.univ.filter (fun Q : OrbitPoint F m ↦ B ⊆ Q.1)).card =
      (Fintype.card F - B.card).choose (m - B.card) := by
  let P := ((Finset.univ : Finset F) \ B).powersetCard (m - B.card)
  let φ : OrbitPoint F m → Finset F := fun Q ↦ Q.1 \ B
  have himg : (Finset.univ.filter (fun Q : OrbitPoint F m ↦ B ⊆ Q.1)).image φ = P := by
    ext T
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, P,
      Finset.mem_powersetCard, Finset.subset_sdiff]
    constructor
    · rintro ⟨Q, hBQ, rfl⟩
      refine ⟨⟨Finset.subset_univ _, Finset.sdiff_disjoint⟩, ?_⟩
      rw [Finset.card_sdiff_of_subset hBQ, Q.2]
    · rintro ⟨⟨_, hdisj⟩, hTcard⟩
      have hcard : (B ∪ T).card = m := by
        rw [Finset.card_union_of_disjoint hdisj.symm, hTcard, Nat.add_sub_of_le hBm]
      exact ⟨⟨B ∪ T, hcard⟩, Finset.subset_union_left, Finset.union_sdiff_cancel_left hdisj.symm⟩
  rw [← Finset.card_image_of_injOn (f := φ), himg, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
  intro Q₁ hQ₁ Q₂ hQ₂ hEq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hQ₁ hQ₂
  ext a; have hunion : B ∪ (Q₁.1 \ B) = B ∪ (Q₂.1 \ B) := congrArg (B ∪ ·) hEq
  rw [Finset.union_sdiff_of_subset hQ₁, Finset.union_sdiff_of_subset hQ₂] at hunion; rw [hunion]

/-- For $1 \le r < m + 1 \le |F|$, the $r$-th generalized Hamming weight of the reduced code
$\mathcal{C}'_m$ satisfies $d_r(\mathcal{C}'_m) \le \binom{|F|}{m} - \binom{|F| - r}{m - r}$. -/
theorem generalizedHammingWeight_reducedSymmCode_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m + 1) (hmq : m + 1 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F m) r ≤
      (Fintype.card F).choose m - (Fintype.card F - r).choose (m - r) := by
  have hm : 1 ≤ m := Nat.le_of_lt_succ (lt_of_le_of_lt hr1 hrm)
  have hrq : r ≤ Fintype.card F := hrm.le.trans hmq
  let b : Fin r → F := fun j ↦ (Fintype.equivFin F).symm (Fin.castLE hrq j)
  have hb : Function.Injective b :=
    (Fintype.equivFin F).symm.injective.comp (Fin.castLE_injective hrq)
  let B : Finset F := Finset.univ.image b
  have hBcard : B.card = r := by rw [Finset.card_image_of_injective _ hb, Finset.card_fin]
  have hBm : B.card ≤ m := by omega
  let v : Fin r → sigmaSubspace F m := fun j ↦
    ⟨factoredTypeIPoly 1 (b j) m, factoredTypeIPoly_mem_sigmaSubspace 1 (b j) m⟩
  let c : Fin r → OrbitPoint F m → F := fun j ↦ evalReduced F m (v j)
  have hc_li : LinearIndependent F c :=
    (linearIndependent_factoredTypeIPoly hrm.le hb).map' (evalReduced F m)
      (LinearMap.ker_eq_bot.mpr (evalReduced_injective hm hmq))
  let D : TauCeti.LinearCode F (OrbitPoint F m) := Submodule.span F (Set.range c)
  have hDC : D ≤ reducedSymmCode F m :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact mem_reducedSymmCode.mpr ⟨v j, rfl⟩)
  have hDdim : Module.finrank F D = r := by rw [finrank_span_eq_card hc_li, Fintype.card_fin]
  have hsupp_sub : TauCeti.subcodeSupport D ⊆ {Q : OrbitPoint F m | ¬ B ⊆ Q.1} := by
    rw [TauCeti.subcodeSupport_subset_iff]; intro w hw Q hQ
    simp only [Set.mem_ofPred_eq, not_not] at hQ
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      exact (evalReduced_factoredTypeIPoly_one_eq_zero_iff (b j) Q).mpr
        (hQ (Finset.mem_image_of_mem b (Finset.mem_univ j)))
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  have hncard : ({Q : OrbitPoint F m | ¬ B ⊆ Q.1} : Set (OrbitPoint F m)).ncard =
      (Fintype.card F).choose m - (Fintype.card F - r).choose (m - r) := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (OrbitPoint F m))) (fun Q : OrbitPoint F m ↦ B ⊆ Q.1)
    rw [Finset.card_univ, card_orbitPoint, card_filter_orbitPoint_subset B hBm, hBcard] at hsum
    rw [Set.ncard_eq_toFinset_card']
    have hto : ({Q : OrbitPoint F m | ¬ B ⊆ Q.1} : Set (OrbitPoint F m)).toFinset =
        Finset.univ.filter (fun Q : OrbitPoint F m ↦ ¬ B ⊆ Q.1) := by ext Q; simp
    rw [hto]; omega
  exact (TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hDC hDdim).trans
    ((Set.ncard_le_ncard hsupp_sub).trans_eq hncard)

/-- For $1 \le r < m + 1 \le |F|$, the $r$-th generalized Hamming weight of $\mathcal{C}_m$
satisfies $d_r(\mathcal{C}_m) \le \mathcal{P}(|F|, m) - m!\, \binom{|F| - r}{m - r}$. -/
theorem generalizedHammingWeight_symmCode_le {F : Type*} [Field F] [Fintype F]
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m + 1) (hmq : m + 1 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F m) r ≤
      arrangements (Fintype.card F) m - m.factorial * (Fintype.card F - r).choose (m - r) := by
  classical
  rw [generalizedHammingWeight_symmCode_eq_factorial_mul, arrangements_eq_choose_mul_factorial,
    mul_comm ((Fintype.card F).choose m), ← Nat.mul_sub]
  exact Nat.mul_le_mul_left _ (generalizedHammingWeight_reducedSymmCode_le hr1 hrm hmq)

/-- When $1 \le m < |F|$, the top generalized Hamming weight $d_{m+1}(\mathcal{C}'_m)$ equals
$\binom{|F|}{m}$. -/
theorem generalizedHammingWeight_reducedSymmCode_succ {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F m) (m + 1) =
      (Fintype.card F).choose m := by
  rw [← finrank_reducedSymmCode hm hq,
    (TauCeti.generalizedHammingWeight_finrank_eq_card_iff (reducedSymmCode F m)).mpr
      (subcodeSupport_reducedSymmCode F m), card_orbitPoint]

/-- When $1 \le m < |F|$, the top generalized Hamming weight $d_{m+1}(\mathcal{C}_m)$ equals
$m!\, \binom{|F|}{m}$. -/
theorem generalizedHammingWeight_symmCode_succ {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F m) (m + 1) =
      m.factorial * (Fintype.card F).choose m := by
  classical
  rw [generalizedHammingWeight_symmCode_eq_factorial_mul,
    generalizedHammingWeight_reducedSymmCode_succ hm hq]

/-- Evaluation functional $\mathrm{ev}_Q : \Sigma_m \to_F F$ at an orbit point $Q \in R_D$. -/
noncomputable def orbitEvalLinearMap (F : Type*) [Field F] [DecidableEq F] {m : ℕ}
    (Q : OrbitPoint F m) : sigmaSubspace F m →ₗ[F] F :=
  (LinearMap.proj Q).comp (evalReduced F m)

@[simp, grind =]
theorem orbitEvalLinearMap_apply {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (Q : OrbitPoint F m) (f : sigmaSubspace F m) :
    orbitEvalLinearMap F Q f = evalReduced F m f Q := rfl

theorem orbitEvalLinearMap_esymmBasis_zero {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (Q : OrbitPoint F m) :
    orbitEvalLinearMap F Q (esymmBasis F m 0) = 1 := by simp [orbitEvalLinearMap_apply]

/-- For every orbit point $Q \in R_D$, the kernel of `orbitEvalLinearMap F Q` in $\Sigma_m$ is a
hyperplane of dimension $m$. -/
theorem finrank_ker_orbitEvalLinearMap {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (Q : OrbitPoint F m) : Module.finrank F (LinearMap.ker (orbitEvalLinearMap F Q)) = m := by
  have hrn := (orbitEvalLinearMap F Q).finrank_range_add_finrank_ker
  have htop : LinearMap.range (orbitEvalLinearMap F Q) = ⊤ :=
    eq_top_iff.mpr fun a _ ↦ ⟨a • esymmBasis F m 0, by simp⟩
  rw [htop, finrank_top, Module.finrank_self, finrank_sigmaSubspace] at hrn; omega

/-- Two orbit points $Q_1, Q_2 \in R_D$ whose evaluation functionals have the same kernel in
$\Sigma_m$ are equal. -/
theorem eq_of_ker_orbitEvalLinearMap_eq {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {Q₁ Q₂ : OrbitPoint F m}
    (hker : LinearMap.ker (orbitEvalLinearMap F Q₁) = LinearMap.ker (orbitEvalLinearMap F Q₂)) :
    Q₁ = Q₂ := by
  have heval_eq : ∀ f : sigmaSubspace F m,
      orbitEvalLinearMap F Q₁ f = orbitEvalLinearMap F Q₂ f := fun f ↦ by
    have hmem₁ : f - (orbitEvalLinearMap F Q₁ f) • esymmBasis F m 0 ∈
        LinearMap.ker (orbitEvalLinearMap F Q₁) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, orbitEvalLinearMap_esymmBasis_zero,
        smul_eq_mul, mul_one, sub_self]
    have hmem₂ : f - (orbitEvalLinearMap F Q₁ f) • esymmBasis F m 0 ∈
        LinearMap.ker (orbitEvalLinearMap F Q₂) := hker ▸ hmem₁
    rw [LinearMap.mem_ker, map_sub, map_smul, orbitEvalLinearMap_esymmBasis_zero,
      smul_eq_mul, mul_one, sub_eq_zero] at hmem₂
    exact hmem₂.symm
  ext b
  rw [← evalReduced_factoredTypeIPoly_one_eq_zero_iff b Q₁,
    ← evalReduced_factoredTypeIPoly_one_eq_zero_iff b Q₂]
  have hb := heval_eq ⟨factoredTypeIPoly 1 b m, factoredTypeIPoly_mem_sigmaSubspace 1 b m⟩
  simp only [orbitEvalLinearMap_apply] at hb; rw [hb]

/-- When $1 \le m < |F|$, the $m$-th generalized Hamming weight $d_m(\mathcal{C}'_m)$ equals
$\binom{|F|}{m} - 1$. -/
theorem generalizedHammingWeight_reducedSymmCode_self {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F m) m =
      (Fintype.card F).choose m - 1 := by
  apply le_antisymm
  · simpa only [Nat.sub_self, Nat.choose_zero_right] using
      generalizedHammingWeight_reducedSymmCode_le hm (Nat.lt_succ_self m) hq
  · have hrm : m ≤ Module.finrank F (reducedSymmCode F m) := by
      rw [finrank_reducedSymmCode hm hq]; exact Nat.le_succ m
    rw [TauCeti.le_generalizedHammingWeight_iff hrm]; intro D hDC hdim
    let V : Submodule F (sigmaSubspace F m) := D.comap (evalReduced F m)
    have hmap : V.map (evalReduced F m) = D := by
      rw [Submodule.map_comap_eq, inf_eq_right]; exact hDC
    have hVdim : Module.finrank F V = m := by
      rw [← finrank_map_eq_of_injective (evalReduced_injective hm hq) V, hmap, hdim]
    have hsub : (TauCeti.subcodeSupport D)ᶜ.Subsingleton := by
      intro Q₁ hQ₁ Q₂ hQ₂
      rw [Set.mem_compl_iff, TauCeti.mem_subcodeSupport] at hQ₁ hQ₂
      have hle₁ : V ≤ LinearMap.ker (orbitEvalLinearMap F Q₁) := fun f hf ↦ by
        rw [LinearMap.mem_ker, orbitEvalLinearMap_apply]
        by_contra hne; exact hQ₁ ⟨evalReduced F m f, hf, hne⟩
      have hle₂ : V ≤ LinearMap.ker (orbitEvalLinearMap F Q₂) := fun f hf ↦ by
        rw [LinearMap.mem_ker, orbitEvalLinearMap_apply]
        by_contra hne; exact hQ₂ ⟨evalReduced F m f, hf, hne⟩
      have hEq₁ : V = LinearMap.ker (orbitEvalLinearMap F Q₁) :=
        Submodule.eq_of_le_of_finrank_eq hle₁
          (hVdim.trans (finrank_ker_orbitEvalLinearMap Q₁).symm)
      have hEq₂ : V = LinearMap.ker (orbitEvalLinearMap F Q₂) :=
        Submodule.eq_of_le_of_finrank_eq hle₂
          (hVdim.trans (finrank_ker_orbitEvalLinearMap Q₂).symm)
      exact eq_of_ker_orbitEvalLinearMap_eq (hEq₁.symm.trans hEq₂)
    have hcompl_le : (TauCeti.subcodeSupport D)ᶜ.ncard ≤ 1 := by
      classical
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_le_one.mpr fun Q₁ hQ₁ Q₂ hQ₂ ↦ ?_
      rw [Set.mem_toFinset] at hQ₁ hQ₂; exact hsub hQ₁ hQ₂
    have hsum := Set.ncard_add_ncard_compl (TauCeti.subcodeSupport D)
    rw [Nat.card_eq_fintype_card, card_orbitPoint] at hsum; omega

/-- When $1 \le m < |F|$, the $m$-th generalized Hamming weight $d_m(\mathcal{C}_m)$ equals
$m!\, \left(\binom{|F|}{m} - 1\right)$. -/
theorem generalizedHammingWeight_symmCode_self {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F m) m =
      m.factorial * ((Fintype.card F).choose m - 1) := by
  classical
  rw [generalizedHammingWeight_symmCode_eq_factorial_mul,
    generalizedHammingWeight_reducedSymmCode_self hm hq]

/-- When $2 \le |F|$ and $m = |F| - 1$, the reduced code $\mathcal{C}'_{|F|-1}$ fills the entire
ambient space $R_D \to F$. -/
theorem reducedSymmCode_card_sub_one_eq_top {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 2 ≤ Fintype.card F) : reducedSymmCode F (Fintype.card F - 1) = ⊤ := by
  have hm : 1 ≤ Fintype.card F - 1 := by omega
  have hlt : Fintype.card F - 1 < Fintype.card F := by omega
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_reducedSymmCode hm hlt, Module.finrank_fintype_fun_eq_card, card_orbitPoint]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ Fintype.card F)
  rw [hn, Nat.add_sub_cancel, Nat.choose_succ_self_right]

/-- When $2 \le |F|$ and $m = |F| - 1$, every generalized Hamming weight $d_r(\mathcal{C}_{|F|-1})$
($1 \le r \le |F|$) is given by $(|F| - 1)!\, r$. -/
theorem generalizedHammingWeight_symmCode_card_sub_one {F : Type*} [Field F] [Fintype F]
    (hq : 2 ≤ Fintype.card F) {r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F (Fintype.card F - 1)) r =
      (Fintype.card F - 1).factorial * r := by
  classical
  have hm : 1 ≤ Fintype.card F - 1 := by omega
  have hlt : Fintype.card F - 1 < Fintype.card F := by omega
  have hcard : Fintype.card (OrbitPoint F (Fintype.card F - 1)) = Fintype.card F := by
    rw [card_orbitPoint]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ Fintype.card F)
    rw [hn, Nat.add_sub_cancel, Nat.choose_succ_self_right]
  have hne : Nonempty (OrbitPoint F (Fintype.card F - 1)) := Fintype.card_pos_iff.mp (by omega)
  have htop_mds : TauCeti.IsMDS (⊤ : TauCeti.LinearCode F (OrbitPoint F (Fintype.card F - 1))) :=
    TauCeti.isMDS_top
  have hfin_top :
      Module.finrank F (⊤ : TauCeti.LinearCode F (OrbitPoint F (Fintype.card F - 1))) =
        Fintype.card F := by rw [finrank_top, Module.finrank_fintype_fun_eq_card, hcard]
  have hr_top :
      r ≤ Module.finrank F (⊤ : TauCeti.LinearCode F (OrbitPoint F (Fintype.card F - 1))) :=
    hfin_top.symm ▸ hrq
  have hghw_top := TauCeti.generalizedHammingWeight_eq_of_isMDS htop_mds hr1 hr_top
  rw [hcard, hfin_top, Nat.sub_self, zero_add] at hghw_top
  rw [generalizedHammingWeight_symmCode_eq_factorial_mul,
    reducedSymmCode_card_sub_one_eq_top hq, hghw_top]

end Papers.arxiv_2201_01930
