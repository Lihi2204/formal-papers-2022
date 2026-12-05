module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mrinmoy Datta, Trygve Johnsen, "Codes from symmetric
polynomials", arXiv:2201.01930 (v1), https://arxiv.org/abs/2201.01930. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.GeneralizedHammingWeight.ProjectiveColumns
public import Papers.arxiv_2201_01930.SymmetricCodes

/-!
# The Trivariate Symmetric Evaluation Code ($m = 3$): General Parameters and Setup

This module formalizes the first part of Section 6 (, lines 713–755 and
787–790) of Mrinmoy Datta and Trygve Johnsen, *Codes from symmetric polynomials*
(`arXiv:2201.01930v1`) — with the projective line intersection proof of $d_2 = 42$ and the
$\binom{5}{2} = 10$ four-zero planes formalized in `Papers.arxiv_2201_01930.TrivariateExample`:

1. General parameters and known generalized Hamming weights of the trivariate symmetric evaluation
   codes $\mathcal{C}_3$ and $\mathcal{C}'_3$ for $|F| \ge 4$:
   $d_1(\mathcal{C}_3) = 6\binom{|F|}{3} - 6\binom{|F| - 1}{2}$,
   $d_3(\mathcal{C}_3) = 6\binom{|F|}{3} - 6$, and $d_4(\mathcal{C}_3) = 6\binom{|F|}{3}$,
   the minimum-weight codeword count $|F|(|F| - 1)$ in $\mathcal{C}_3$ and $\mathcal{C}'_m$,
   and the special case $|F| = 4$ where $d_r(\mathcal{C}_3) = 6r$ for $1 \le r \le 4$.
2. Lemma 6.2 and Remark 4.3: proved via
   `PaperLib.InformationTheory.GeneralizedHammingWeight.ProjectiveColumns` for any linear code
   $C \le (\iota \to F)$ (`CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_commonZeros`,
   `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_colMem`,
   `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_projectivization`, and
   `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_evalSubspace_multisetOfCols`),
   and specialized to $\mathcal{C}'_m$ and $r$-dimensional subspaces $W \le \Sigma_m$.
3. Example 6.1 setup over $\mathbb{F}_5 = \mathrm{ZMod}\ 5$:
   - the 10 lexicographically ordered orbit representatives $P_1, \dots, P_{10}$ in
     $(\mathbb{F}_5)^3$ (`f5OrbitPointTuple`, `f5OrbitPoint`, `f5OrbitPoint_bijective`,
     `f5OrbitEquiv`);
   - the $4 \times 10$ generator matrix $M$ (`f5GeneratorMatrix`, `f5GeneratorMatrix_eq`);
   - plane intersection counts: each factored Type I polynomial $\prod_{i=1}^3 (x_i - b)$ vanishes
     on $6$ orbit points (`card_orbitZeros_factoredTypeIPoly_f5`), no nonzero polynomial in
     $\Sigma_3(\mathbb{F}_5)$ vanishes on $5$ orbit points
     (`not_exists_card_orbitZeros_eq_five_f5`), and $\mathcal{C}'_3(\mathbb{F}_5)$ has $20$
     codewords of minimal weight $4$ and $40$ codewords of subminimal weight $6$
     (`card_minWeightCodewords_reducedSymmCode_f5`,
     `card_subminWeightCodewords_reducedSymmCode_f5`, `card_subminWeightCodewords_symmCode_f5`).

## Main declarations

* `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_three_one`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_three_three`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_three_four`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_symmCode_three_of_card_four`: known
  generalized Hamming weights of $\mathcal{C}_3$ and the case $q = 4$.
* `Papers.arxiv_2201_01930.card_minWeightCodewords_reducedSymmCode`,
  `Papers.arxiv_2201_01930.card_minWeightCodewords_symmCode_three`: exact count $q(q - 1)$ of
  minimum-weight codewords in $\mathcal{C}'_m$ and $\mathcal{C}_3$.
* `Papers.arxiv_2201_01930.ncard_subcodeSupport_map_evalReduced`,
  `Papers.arxiv_2201_01930.generalizedHammingWeight_reducedSymmCode_eq_choose_sub_sSup`:
  orbit zero-set characterization of generalized Hamming weights for $\mathcal{C}'_m$.
* `Papers.arxiv_2201_01930.f5OrbitPointTuple`, `Papers.arxiv_2201_01930.f5OrbitPoint`,
  `Papers.arxiv_2201_01930.f5OrbitPoint_bijective`, `Papers.arxiv_2201_01930.f5OrbitEquiv`:
  the 10 lexicographically ordered orbit representatives of $S_3$ in $\mathbb{A}_D(\mathbb{F}_5)^3$.
* `Papers.arxiv_2201_01930.f5GeneratorMatrix`, `Papers.arxiv_2201_01930.f5GeneratorMatrix_eq`:
  the $4 \times 10$ generator matrix $M$ of $\mathcal{C}'_3(\mathbb{F}_5)$.
* `Papers.arxiv_2201_01930.card_orbitZeros_factoredTypeIPoly_f5`,
  `Papers.arxiv_2201_01930.not_exists_card_orbitZeros_eq_five_f5`,
  `Papers.arxiv_2201_01930.card_minWeightCodewords_reducedSymmCode_f5`,
  `Papers.arxiv_2201_01930.card_subminWeightCodewords_reducedSymmCode_f5`,
  `Papers.arxiv_2201_01930.card_subminWeightCodewords_symmCode_f5`: hyperplane zero counts and
  minimal/subminimal codeword counts for $q = 5, m = 3$.

## Source correspondence

* `main.tex`, Section 6 (, lines 713–790):
  - Known GHWs $d_1, d_3, d_4$ and minimum-weight codeword count for $m = 3$ (lines 714–715):
    `generalizedHammingWeight_symmCode_three_one`,
    `generalizedHammingWeight_symmCode_three_three`,
    `generalizedHammingWeight_symmCode_three_four`,
    `card_minWeightCodewords_symmCode_three`,
    `card_minWeightCodewords_reducedSymmCode`.
  - Special case $q = 4, m = 3$ (line 717): `generalizedHammingWeight_symmCode_three_of_card_four`.
  - Lemma 6.2 (, lines 748–752) and Remark 4.3 (, lines 536–538):
    `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_commonZeros`,
    `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_colMem`,
    `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_projectivization`,
    `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_evalSubspace_multisetOfCols`
    (`PaperLib/InformationTheory/GeneralizedHammingWeight/ProjectiveColumns.lean`),
    `ncard_subcodeSupport_map_evalReduced`,
    `generalizedHammingWeight_reducedSymmCode_eq_choose_sub_sSup`.
  - Example 6.1 setup and codeword counts (lines 730–763, 788–790):
    `f5OrbitPointTuple`, `f5OrbitPoint`, `f5OrbitPoint_bijective`, `f5OrbitEquiv`,
    `f5GeneratorMatrix`, `f5GeneratorMatrix_eq`, `card_orbitZeros_factoredTypeIPoly_f5`,
    `not_exists_card_orbitZeros_eq_five_f5`, `card_minWeightCodewords_reducedSymmCode_f5`,
    `card_subminWeightCodewords_reducedSymmCode_f5`, `card_subminWeightCodewords_symmCode_f5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_01930

/-! ### 1. General $m = 3$ known parameters and generalized Hamming weights -/

/-- When $4 \le |F|$, the first generalized Hamming weight of the reduced trivariate code
$\mathcal{C}'_3$ is $\binom{|F|}{3} - \binom{|F| - 1}{2}$. -/
theorem generalizedHammingWeight_reducedSymmCode_three_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 4 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F 3) 1 =
      (Fintype.card F).choose 3 - (Fintype.card F - 1).choose 2 := by
  have hm : 1 ≤ 3 := by decide
  have hlt : 3 < Fintype.card F := hq
  rw [TauCeti.generalizedHammingWeight_one_eq_hammingMinDist (reducedSymmCode_ne_bot hm hlt),
    hammingMinDist_reducedSymmCode hm hlt]

/-- When $4 \le |F|$, the first generalized Hamming weight of the trivariate symmetric code
$\mathcal{C}_3$ is $6\binom{|F|}{3} - 6\binom{|F| - 1}{2}$. -/
theorem generalizedHammingWeight_symmCode_three_one {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F 3) 1 =
      6 * (Fintype.card F).choose 3 - 6 * (Fintype.card F - 1).choose 2 := by
  classical
  rw [generalizedHammingWeight_symmCode_eq_factorial_mul,
    generalizedHammingWeight_reducedSymmCode_three_one hq, Nat.mul_sub]
  rfl

/-- When $4 \le |F|$, the third generalized Hamming weight of the reduced trivariate code
$\mathcal{C}'_3$ is $\binom{|F|}{3} - 1$. -/
theorem generalizedHammingWeight_reducedSymmCode_three_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 4 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F 3) 3 =
      (Fintype.card F).choose 3 - 1 :=
  generalizedHammingWeight_reducedSymmCode_self (by decide) hq

/-- When $4 \le |F|$, the third generalized Hamming weight of the trivariate symmetric code
$\mathcal{C}_3$ is $6\binom{|F|}{3} - 6$. -/
theorem generalizedHammingWeight_symmCode_three_three {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F 3) 3 =
      6 * (Fintype.card F).choose 3 - 6 := by
  rw [generalizedHammingWeight_symmCode_self (by decide) hq, Nat.mul_sub]
  rfl

/-- When $4 \le |F|$, the fourth generalized Hamming weight of the reduced trivariate code
$\mathcal{C}'_3$ is $\binom{|F|}{3}$. -/
theorem generalizedHammingWeight_reducedSymmCode_three_four {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 4 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F 3) 4 =
      (Fintype.card F).choose 3 :=
  generalizedHammingWeight_reducedSymmCode_succ (by decide) hq

/-- When $4 \le |F|$, the fourth generalized Hamming weight of the trivariate symmetric code
$\mathcal{C}_3$ is $6\binom{|F|}{3}$. -/
theorem generalizedHammingWeight_symmCode_three_four {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F 3) 4 =
      6 * (Fintype.card F).choose 3 :=
  generalizedHammingWeight_symmCode_succ (by decide) hq

private theorem factorial_mul_choose_sub_choose {q m : ℕ} (hm : 1 ≤ m) (hq : m ≤ q) :
    m.factorial * (q.choose m - (q - 1).choose (m - 1)) =
      (q - m) * arrangements (q - 1) (m - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsub := arrangements_sub_mul_arrangements_sub_one hm hq
  rw [Nat.mul_sub, mul_comm m'.succ.factorial, ← arrangements_eq_choose_mul_factorial,
    Nat.add_sub_cancel, Nat.factorial_succ, mul_assoc,
    mul_comm m'.factorial, ← arrangements_eq_choose_mul_factorial]
  simpa only [Nat.add_sub_cancel] using hsub

/-- For $1 \le m < |F|$ and a nonzero $f \in \Sigma_m$, the reduced codeword
$\mathrm{evalReduced}\ F\ m\ f \in \mathcal{C}'_m$ has minimum Hamming weight
$\binom{|F|}{m} - \binom{|F| - 1}{m - 1}$ if and only if $f$ is a nonconstant Type I polynomial. -/
theorem hammingWeight_evalReduced_eq_minDist_iff_isTypeIPoly {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) (f : sigmaSubspace F m)
    (hf0 : f ≠ 0) :
    hammingNorm (evalReduced F m f) =
      (Fintype.card F).choose m - (Fintype.card F - 1).choose (m - 1) ↔ IsTypeIPoly f.1 := by
  rw [← hammingWeight_eq_minDist_iff_isTypeIPoly hm hq f hf0,
    hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced,
    ← factorial_mul_choose_sub_choose hm hq.le]
  exact ⟨fun h ↦ congrArg (m.factorial * ·) h,
    fun h ↦ Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) h⟩

/-- Classical `Fintype` instance on `reducedSymmCode F m` over a finite field $F$. -/
noncomputable instance instFintypeReducedSymmCode (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) : Fintype (reducedSymmCode F m) := by
  classical
  infer_instance

/-- When $1 \le m < |F|$, the number of minimum-weight codewords in the reduced code
$\mathcal{C}'_m$ is $|F|(|F| - 1)$. -/
theorem card_minWeightCodewords_reducedSymmCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F) :
    (Finset.univ.filter (fun c : reducedSymmCode F m ↦
      hammingNorm c.1 =
        (Fintype.card F).choose m - (Fintype.card F - 1).choose (m - 1))).card =
      Fintype.card F * (Fintype.card F - 1) := by
  let e : reducedSymmCode F m ≃ symmCode F m :=
    (reducedSymmCodeEquiv hm hq).symm.toEquiv.trans (symmCodeEquiv hm hq).toEquiv
  rw [← card_minWeightCodewords_symmCode hm hq]
  refine Finset.card_bij (fun c _ ↦ e c) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter_univ] at hc ⊢
    let f : sigmaSubspace F m := (reducedSymmCodeEquiv hm hq).symm c
    have hfc : evalReduced F m f = c.1 := by
      change (reducedSymmCodeEquiv hm hq f).1 = c.1
      rw [LinearEquiv.apply_symm_apply]
    have hec : (e c).1 = evalDistinguished F m f := rfl
    rw [hec, hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced, hfc, hc]
    exact factorial_mul_choose_sub_choose hm hq.le
  · intro c₁ _ c₂ _ hEq
    exact e.injective hEq
  · intro c hc
    refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
    rw [Finset.mem_filter_univ] at hc ⊢
    let f : sigmaSubspace F m := (symmCodeEquiv hm hq).symm c
    have hfc : evalDistinguished F m f = c.1 := by
      change (symmCodeEquiv hm hq f).1 = c.1
      rw [LinearEquiv.apply_symm_apply]
    have hec : (e.symm c).1 = evalReduced F m f := rfl
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
    rw [hec, ← hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced, hfc, hc,
      factorial_mul_choose_sub_choose hm hq.le]

/-- When $4 \le |F|$, the number of minimum-weight codewords in the trivariate code
$\mathcal{C}_3$ is $|F|(|F| - 1)$. -/
theorem card_minWeightCodewords_symmCode_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 4 ≤ Fintype.card F) :
    (Finset.univ.filter (fun c : symmCode F 3 ↦
      hammingNorm c.1 =
        6 * (Fintype.card F).choose 3 - 6 * (Fintype.card F - 1).choose 2)).card =
      Fintype.card F * (Fintype.card F - 1) := by
  have hm : 1 ≤ 3 := by decide
  have hlt : 3 < Fintype.card F := hq
  have hid : 6 * (Fintype.card F).choose 3 - 6 * (Fintype.card F - 1).choose 2 =
      (Fintype.card F - 3) * arrangements (Fintype.card F - 1) 2 := by
    rw [← Nat.mul_sub]
    exact factorial_mul_choose_sub_choose hm hlt.le
  simpa only [hid] using card_minWeightCodewords_symmCode hm hlt

/-- When $|F| = 4$ and $1 \le r \le 4$, the $r$-th generalized Hamming weight of $\mathcal{C}_3$
is $6r$. -/
theorem generalizedHammingWeight_symmCode_three_of_card_four {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 4) {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    TauCeti.generalizedHammingWeight (symmCode F 3) r = 6 * r := by
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hrq : r ≤ Fintype.card F := hq ▸ hr4
  have hghw := generalizedHammingWeight_symmCode_card_sub_one hq2 hr1 hrq
  rw [hq] at hghw
  exact hghw

/-! ### 2. Lemma 6.2 and Remark 4.3: generalized Hamming weights via common zero coordinates -/

private theorem compl_subcodeSupport {R ι : Type*} [Semiring R] (D : TauCeti.LinearCode R ι) :
    (TauCeti.subcodeSupport D)ᶜ = {j : ι | ∀ c ∈ D, c j = 0} := by
  ext j
  simp [TauCeti.mem_subcodeSupport]

private theorem ncard_subcodeSupport_add_ncard_commonZeros {R ι : Type*} [Semiring R] [Fintype ι]
    (D : TauCeti.LinearCode R ι) :
    (TauCeti.subcodeSupport D).ncard + ({j : ι | ∀ c ∈ D, c j = 0} : Set ι).ncard =
      Fintype.card ι := by
  rw [← compl_subcodeSupport, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]

private theorem ncard_subcodeSupport_eq_card_sub_ncard_commonZeros {R ι : Type*} [Semiring R]
    [Fintype ι] (D : TauCeti.LinearCode R ι) :
    (TauCeti.subcodeSupport D).ncard =
      Fintype.card ι - ({j : ι | ∀ c ∈ D, c j = 0} : Set ι).ncard := by
  have h := ncard_subcodeSupport_add_ncard_commonZeros D
  omega

/-- For any subspace $W \le \Sigma_m$, the coordinate support of its image in $\mathcal{C}'_m$
has cardinality $\binom{|F|}{m} - |\{Q \in R_D \mid \forall f \in W,\ \mathrm{ev}(f)(Q) = 0\}|$. -/
theorem ncard_subcodeSupport_map_evalReduced {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (W : Submodule F (sigmaSubspace F m)) :
    (TauCeti.subcodeSupport (W.map (evalReduced F m))).ncard =
      (Fintype.card F).choose m -
        ({Q : OrbitPoint F m | ∀ f ∈ W, evalReduced F m f Q = 0} :
          Set (OrbitPoint F m)).ncard := by
  rw [ncard_subcodeSupport_eq_card_sub_ncard_commonZeros, card_orbitPoint]
  congr 2
  ext Q
  simp only [Set.mem_ofPred_eq, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Orbit zero-set characterization of generalized Hamming weights for $\mathcal{C}'_m$: when
$1 \le m < |F|$ and $r \le m + 1$, the $r$-th generalized Hamming weight $d_r(\mathcal{C}'_m)$
equals $\binom{|F|}{m}$ minus the maximum number of common orbit zeros in $R_D$ of an
$r$-dimensional subspace $W \le \Sigma_m$. -/
theorem generalizedHammingWeight_reducedSymmCode_eq_choose_sub_sSup {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {m r : ℕ} (hm : 1 ≤ m) (hq : m < Fintype.card F)
    (hr : r ≤ m + 1) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F m) r =
      (Fintype.card F).choose m -
        sSup {k : ℕ | ∃ W : Submodule F (sigmaSubspace F m),
          Module.finrank F W = r ∧
            ({Q : OrbitPoint F m | ∀ f ∈ W, evalReduced F m f Q = 0} :
              Set (OrbitPoint F m)).ncard = k} := by
  have hr_code : r ≤ Module.finrank F (reducedSymmCode F m) := by
    rwa [finrank_reducedSymmCode hm hq]
  rw [CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_commonZeros
    (reducedSymmCode F m) hr_code, card_orbitPoint]
  congr 2
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hDC, hdim, rfl⟩
    let W : Submodule F (sigmaSubspace F m) := D.comap (evalReduced F m)
    have hmap : W.map (evalReduced F m) = D := by
      rw [Submodule.map_comap_eq, inf_eq_right]
      exact hDC
    have hWdim : Module.finrank F W = r := by
      rw [(Submodule.equivMapOfInjective (evalReduced F m)
        (evalReduced_injective hm hq) W).finrank_eq, hmap, hdim]
    refine ⟨W, hWdim, ?_⟩
    congr 1
    ext Q
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h c hc ↦ ?_, fun h f hf ↦ h (evalReduced F m f) hf⟩
    rw [← hmap] at hc
    rcases Submodule.mem_map.mp hc with ⟨f, hf, rfl⟩
    exact h f hf
  · rintro ⟨W, hWdim, rfl⟩
    let D : TauCeti.LinearCode F (OrbitPoint F m) := W.map (evalReduced F m)
    have hDC : D ≤ reducedSymmCode F m := by
      rintro _ ⟨f, _, rfl⟩
      exact mem_reducedSymmCode.mpr ⟨f, rfl⟩
    have hdim : Module.finrank F D = r := by
      rw [← (Submodule.equivMapOfInjective (evalReduced F m)
        (evalReduced_injective hm hq) W).finrank_eq, hWdim]
    refine ⟨D, hDC, hdim, ?_⟩
    congr 1
    ext Q
    simp only [D, Set.mem_ofPred_eq, Submodule.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]

/-! ### 3. Example 6.1: Trivariate symmetric code over $\mathbb{F}_5$ ($m = 3, q = 5$) -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The 10 lexicographically ordered distinguished-point representatives
$P_1, \dots, P_{10} \in \mathbb{A}_D(\mathbb{F}_5)^3$ of the $S_3$-orbits in $(\mathbb{F}_5)^3$. -/
def f5OrbitPointTuple : Fin 10 → Fin 3 → ZMod 5 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 2, 3], ![0, 2, 4],
    ![0, 3, 4], ![1, 2, 3], ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]]

/-- Definitional unfolding of `f5OrbitPointTuple`. -/
theorem f5OrbitPointTuple_def :
    f5OrbitPointTuple =
      ![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 2, 3], ![0, 2, 4],
        ![0, 3, 4], ![1, 2, 3], ![1, 2, 4], ![1, 3, 4], ![2, 3, 4]] :=
  rfl

/-- Each representative tuple `f5OrbitPointTuple j` ($j : \mathrm{Fin}\ 10$) has pairwise distinct
coordinates. -/
theorem f5OrbitPointTuple_injective (j : Fin 10) :
    Function.Injective (f5OrbitPointTuple j) := by
  revert j
  decide

/-- The 10 orbit points $P_1, \dots, P_{10} \in \mathrm{OrbitPoint}\ (\mathrm{ZMod}\ 5)\ 3$
ordered lexicographically. -/
def f5OrbitPoint (j : Fin 10) : OrbitPoint (ZMod 5) 3 :=
  orbitOfDistinguished ⟨f5OrbitPointTuple j, f5OrbitPointTuple_injective j⟩

/-- Definitional unfolding of `f5OrbitPoint`. -/
theorem f5OrbitPoint_def (j : Fin 10) :
    f5OrbitPoint j =
      orbitOfDistinguished ⟨f5OrbitPointTuple j, f5OrbitPointTuple_injective j⟩ :=
  rfl

theorem evalReduced_f5OrbitPoint (f : sigmaSubspace (ZMod 5) 3) (j : Fin 10) :
    evalReduced (ZMod 5) 3 f (f5OrbitPoint j) =
      MvPolynomial.eval (f5OrbitPointTuple j) f.1 :=
  evalReduced_orbitOfDistinguished f ⟨f5OrbitPointTuple j, f5OrbitPointTuple_injective j⟩

/-- The enumeration `f5OrbitPoint : Fin 10 → OrbitPoint (ZMod 5) 3` is injective. -/
theorem f5OrbitPoint_injective : Function.Injective f5OrbitPoint := by
  intro j₁ j₂ h
  have hval : (f5OrbitPoint j₁).1 = (f5OrbitPoint j₂).1 := congrArg Subtype.val h
  revert j₁ j₂ hval
  decide

/-- The enumeration `f5OrbitPoint : Fin 10 → OrbitPoint (ZMod 5) 3` is bijective. -/
theorem f5OrbitPoint_bijective : Function.Bijective f5OrbitPoint := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨f5OrbitPoint_injective, ?_⟩
  rw [card_orbitPoint]
  rfl

/-- Equivalence `Fin 10 ≃ OrbitPoint (ZMod 5) 3` induced by `f5OrbitPoint`. -/
noncomputable def f5OrbitEquiv : Fin 10 ≃ OrbitPoint (ZMod 5) 3 :=
  Equiv.ofBijective f5OrbitPoint f5OrbitPoint_bijective

@[simp, grind =]
theorem f5OrbitEquiv_apply (j : Fin 10) :
    f5OrbitEquiv j = f5OrbitPoint j :=
  rfl

/-- The $4 \times 10$ generator matrix $M = (m_{i, j})$ of $\mathcal{C}'_3(\mathbb{F}_5)$ with
entries $m_{i, j} = \sigma_3^i(P_j)$. -/
noncomputable def f5GeneratorMatrix : Matrix (Fin 4) (Fin 10) (ZMod 5) :=
  Matrix.of fun (i : Fin 4) (j : Fin 10) ↦
    evalReduced (ZMod 5) 3 (esymmBasis (ZMod 5) 3 i) (f5OrbitPoint j)

/-- Definitional unfolding of `f5GeneratorMatrix`. -/
theorem f5GeneratorMatrix_def :
    f5GeneratorMatrix =
      Matrix.of fun (i : Fin 4) (j : Fin 10) ↦
        evalReduced (ZMod 5) 3 (esymmBasis (ZMod 5) 3 i) (f5OrbitPoint j) :=
  rfl

@[simp, grind =]
theorem f5GeneratorMatrix_apply (i : Fin 4) (j : Fin 10) :
    f5GeneratorMatrix i j =
      evalReduced (ZMod 5) 3 (esymmBasis (ZMod 5) 3 i) (f5OrbitPoint j) :=
  rfl

/-- Explicit $4 \times 10$ evaluation matrix representing `f5GeneratorMatrix`. -/
def f5ExplicitMatrix : Matrix (Fin 4) (Fin 10) (ZMod 5) :=
  Matrix.of
    ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      ![3, 4, 0, 0, 1, 2, 1, 2, 3, 4],
      ![2, 3, 4, 1, 3, 2, 1, 4, 4, 1],
      ![0, 0, 0, 0, 0, 0, 1, 3, 2, 4]]

private theorem eval_sigmaPoly_fin_one {k : Type*} [CommSemiring k] (a : Fin 2 → k)
    (x : Fin 1 → k) :
    MvPolynomial.eval x (sigmaPoly (m := 1) a) = a 0 + a 1 * x 0 := by
  rw [sigmaPoly_def, map_sum, Fin.sum_univ_two]
  simp

private theorem eval_sigmaPoly_fin_two {k : Type*} [CommSemiring k] (a : Fin 3 → k)
    (x : Fin 2 → k) :
    MvPolynomial.eval x (sigmaPoly (m := 2) a) =
      a 0 + a 1 * (x 0 + x 1) + a 2 * (x 0 * x 1) := by
  have hx : x = Fin.snoc (α := fun _ ↦ k) ![x 0] (x 1) := by
    ext i
    fin_cases i <;> rfl
  nth_rw 1 [hx]
  rw [eval_snoc_sigmaPoly, sigmaFirstPart_def, sigmaSecondPart_def,
    eval_sigmaPoly_fin_one, eval_sigmaPoly_fin_one]
  change (a 0 + a 1 * x 0) + x 1 * (a 1 + a 2 * x 0) =
    a 0 + a 1 * (x 0 + x 1) + a 2 * (x 0 * x 1)
  ring

/-- Explicit evaluation formula for a trivariate symmetric polynomial
$f = \mathrm{sigmaPoly}\ a \in \Sigma_3$ at $x : \mathrm{Fin}\ 3 \to k$. -/
theorem eval_sigmaPoly_fin_three {k : Type*} [CommSemiring k] (a : Fin 4 → k)
    (x : Fin 3 → k) :
    MvPolynomial.eval x (sigmaPoly (m := 3) a) =
      a 0 + a 1 * (x 0 + x 1 + x 2) +
        a 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
        a 3 * (x 0 * x 1 * x 2) := by
  have hx : x = Fin.snoc (α := fun _ ↦ k) ![x 0, x 1] (x 2) := by
    ext i
    fin_cases i <;> rfl
  nth_rw 1 [hx]
  rw [eval_snoc_sigmaPoly, sigmaFirstPart_def, sigmaSecondPart_def,
    eval_sigmaPoly_fin_two, eval_sigmaPoly_fin_two]
  change (a 0 + a 1 * (x 0 + x 1) + a 2 * (x 0 * x 1)) +
    x 2 * (a 1 + a 2 * (x 0 + x 1) + a 3 * (x 0 * x 1)) =
    a 0 + a 1 * (x 0 + x 1 + x 2) +
      a 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
      a 3 * (x 0 * x 1 * x 2)
  ring

private theorem eval_esymm_fin_three {k : Type*} [CommSemiring k] (i : Fin 4) (x : Fin 3 → k) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin 3) k i.val) =
      ![1, x 0 + x 1 + x 2, x 0 * x 1 + x 0 * x 2 + x 1 * x 2, x 0 * x 1 * x 2] i := by
  fin_cases i
  · have h := eval_sigmaPoly_fin_three ![(1 : k), 0, 0, 0] x
    rw [sigmaPoly_def, Fin.sum_univ_four] at h
    simpa only [Fin.zero_eta, Fin.isValue, Fin.val_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      map_one, map_zero, one_mul, zero_mul, add_zero, zero_add] using h
  · have h := eval_sigmaPoly_fin_three ![(0 : k), 1, 0, 0] x
    rw [sigmaPoly_def, Fin.sum_univ_four] at h
    simpa only [Fin.mk_one, Fin.isValue, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      map_one, map_zero, one_mul, zero_mul, add_zero, zero_add] using h
  · have h := eval_sigmaPoly_fin_three ![(0 : k), 0, 1, 0] x
    rw [sigmaPoly_def, Fin.sum_univ_four] at h
    simpa only [Fin.reduceFinMk, Fin.isValue, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_one, map_zero, one_mul, zero_mul, add_zero, zero_add] using h
  · have h := eval_sigmaPoly_fin_three ![(0 : k), 0, 0, 1] x
    rw [sigmaPoly_def, Fin.sum_univ_four] at h
    simpa only [Fin.reduceFinMk, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, map_one, map_zero, one_mul, zero_mul, add_zero,
      zero_add] using h

/-- The generator matrix `f5GeneratorMatrix` equals the explicit $4 \times 10$ evaluation matrix. -/
theorem f5GeneratorMatrix_eq :
    f5GeneratorMatrix =
      Matrix.of
        ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
          ![3, 4, 0, 0, 1, 2, 1, 2, 3, 4],
          ![2, 3, 4, 1, 3, 2, 1, 4, 4, 1],
          ![0, 0, 0, 0, 0, 0, 1, 3, 2, 4]] := by
  ext i j
  rw [f5GeneratorMatrix_apply, evalReduced_f5OrbitPoint, coe_esymmBasis, eval_esymm_fin_three]
  fin_cases i <;> fin_cases j <;> rfl

/-- Computable evaluation of a coefficient vector $a : \mathrm{Fin}\ 4 \to \mathrm{ZMod}\ 5$ at
the $j$-th column of `f5ExplicitMatrix`. -/
def f5EvalCoeff (a : Fin 4 → ZMod 5) (j : Fin 10) : ZMod 5 :=
  a 0 * f5ExplicitMatrix 0 j + a 1 * f5ExplicitMatrix 1 j +
    a 2 * f5ExplicitMatrix 2 j + a 3 * f5ExplicitMatrix 3 j

theorem f5EvalCoeff_eq_sum (a : Fin 4 → ZMod 5) (j : Fin 10) :
    f5EvalCoeff a j = ∑ i : Fin 4, a i * f5ExplicitMatrix i j := by
  rw [Fin.sum_univ_four]
  rfl

/-- Number of column points $P_j$ ($j : \mathrm{Fin}\ 10$) at which the polynomial with
coefficients $a : \mathrm{Fin}\ 4 \to \mathrm{ZMod}\ 5$ vanishes. -/
def f5ZeroCount (a : Fin 4 → ZMod 5) : ℕ :=
  (Finset.univ.filter (fun j : Fin 10 ↦ f5EvalCoeff a j = 0)).card

/-- Evaluating `sigmaPoly a` at the $j$-th orbit point `f5OrbitPoint j` agrees with
`f5EvalCoeff a j`. -/
theorem evalReduced_sigmaPoly_f5OrbitPoint (a : Fin 4 → ZMod 5) (j : Fin 10) :
    evalReduced (ZMod 5) 3 ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩ (f5OrbitPoint j) =
      f5EvalCoeff a j := by
  have hmat : ∀ i : Fin 4,
      MvPolynomial.eval (f5OrbitPointTuple j) (esymmBasis (ZMod 5) 3 i).1 =
        f5ExplicitMatrix i j := fun i ↦ by
    rw [← evalReduced_f5OrbitPoint, ← f5GeneratorMatrix_apply, f5GeneratorMatrix_eq]
    rfl
  rw [evalReduced_f5OrbitPoint, f5EvalCoeff_eq_sum]
  dsimp only
  rw [sigmaPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, ← coe_esymmBasis, hmat i]

/-- For every coefficient tuple $a : \mathrm{Fin}\ 4 \to \mathrm{ZMod}\ 5$, the number of orbit
points $Q \in \mathrm{OrbitPoint}\ (\mathrm{ZMod}\ 5)\ 3$ where `sigmaPoly a` vanishes equals
`f5ZeroCount a`. -/
theorem card_orbitZeros_sigmaPoly_eq_f5ZeroCount (a : Fin 4 → ZMod 5) :
    (Finset.univ.filter (fun Q : OrbitPoint (ZMod 5) 3 ↦
      evalReduced (ZMod 5) 3 ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩ Q = 0)).card =
      f5ZeroCount a := by
  rw [f5ZeroCount]
  refine Finset.card_bij (fun Q _ ↦ f5OrbitEquiv.symm Q) ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_filter_univ] at hQ ⊢
    rw [← evalReduced_sigmaPoly_f5OrbitPoint, ← f5OrbitEquiv_apply,
      f5OrbitEquiv.apply_symm_apply, hQ]
  · intro Q₁ _ Q₂ _ hEq
    exact f5OrbitEquiv.symm.injective hEq
  · intro j hj
    refine ⟨f5OrbitEquiv j, ?_, f5OrbitEquiv.symm_apply_apply j⟩
    rw [Finset.mem_filter_univ] at hj ⊢
    rwa [f5OrbitEquiv_apply, evalReduced_sigmaPoly_f5OrbitPoint]

/-- The Hamming weight of `evalReduced (ZMod 5) 3 ⟨sigmaPoly a, ...⟩` in
$\mathcal{C}'_3(\mathbb{F}_5)$ equals $10 - \mathrm{f5ZeroCount}\ a$. -/
theorem hammingWeight_evalReduced_sigmaPoly_f5 (a : Fin 4 → ZMod 5) :
    hammingNorm (evalReduced (ZMod 5) 3 ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩) =
      10 - f5ZeroCount a := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (OrbitPoint (ZMod 5) 3)))
    (fun Q : OrbitPoint (ZMod 5) 3 ↦
      evalReduced (ZMod 5) 3 ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩ Q = 0)
  rw [Finset.card_univ, card_orbitPoint, card_orbitZeros_sigmaPoly_eq_f5ZeroCount] at hsum
  change f5ZeroCount a +
    hammingNorm (evalReduced (ZMod 5) 3 ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩) =
    (Fintype.card (ZMod 5)).choose 3 at hsum
  have hcard : (Fintype.card (ZMod 5)).choose 3 = 10 := rfl
  omega

/-- Each of the 5 factored Type I polynomials $\prod_{i=1}^3 (x_i - b)$ ($b \in \mathbb{F}_5$)
vanishes on exactly $6$ of the $10$ orbit points in $\mathrm{OrbitPoint}\ (\mathrm{ZMod}\ 5)\ 3$. -/
theorem card_orbitZeros_factoredTypeIPoly_f5 (b : ZMod 5) :
    (Finset.univ.filter (fun Q : OrbitPoint (ZMod 5) 3 ↦
      evalReduced (ZMod 5) 3
        ⟨factoredTypeIPoly 1 b 3, factoredTypeIPoly_mem_sigmaSubspace 1 b 3⟩ Q = 0)).card = 6 := by
  have hfac : (⟨factoredTypeIPoly 1 b 3, factoredTypeIPoly_mem_sigmaSubspace 1 b 3⟩ :
      sigmaSubspace (ZMod 5) 3) =
      ⟨sigmaPoly (fun i : Fin 4 ↦ 1 * (-b) ^ (3 - i.val)),
        sigmaPoly_mem_sigmaSubspace _⟩ :=
    Subtype.ext (factoredTypeIPoly_eq_sigmaPoly 1 b 3)
  rw [hfac, card_orbitZeros_sigmaPoly_eq_f5ZeroCount]
  clear hfac
  revert b
  decide

private theorem f5ZeroCount_ne_five_aux :
    ∀ a₀ : ZMod 5, ∀ a₁ : ZMod 5, ∀ a₂ : ZMod 5, ∀ a₃ : ZMod 5,
      f5ZeroCount ![a₀, a₁, a₂, a₃] ≠ 5 := by
  decide

/-- No polynomial $f \in \Sigma_3(\mathbb{F}_5)$ vanishes on exactly $5$ of the $10$ orbit points
in $\mathrm{OrbitPoint}\ (\mathrm{ZMod}\ 5)\ 3$, showing that the secondary distinguished-zero upper
bound is not attained for $m = 3, q = 5$. -/
theorem not_exists_card_orbitZeros_eq_five_f5 :
    ¬ ∃ f : sigmaSubspace (ZMod 5) 3,
      (Finset.univ.filter (fun Q : OrbitPoint (ZMod 5) 3 ↦
        evalReduced (ZMod 5) 3 f Q = 0)).card = 5 := by
  rintro ⟨f, hf5⟩
  rcases mem_sigmaSubspace_iff.mp f.2 with ⟨a, ha⟩
  have hfeq : f = ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩ := Subtype.ext ha
  rw [hfeq, card_orbitZeros_sigmaPoly_eq_f5ZeroCount] at hf5
  have ha_eq : a = ![a 0, a 1, a 2, a 3] := by
    ext i
    fin_cases i <;> rfl
  rw [ha_eq] at hf5
  exact f5ZeroCount_ne_five_aux (a 0) (a 1) (a 2) (a 3) hf5

/-- Equivalently, no polynomial $f \in \Sigma_3(\mathbb{F}_5)$ has exactly $30$ distinguished zeros
in $\mathbb{A}_D(\mathbb{F}_5)^3$. -/
theorem not_exists_card_fieldDistinguishedZeros_eq_thirty_f5 :
    ¬ ∃ f ∈ sigmaSubspace (ZMod 5) 3, (fieldDistinguishedZeros f).card = 30 := by
  rintro ⟨f, hf, h30⟩
  apply not_exists_card_orbitZeros_eq_five_f5
  refine ⟨⟨f, hf⟩, ?_⟩
  rcases mem_sigmaSubspace_iff.mp hf with ⟨a, rfl⟩
  rw [card_orbitZeros_sigmaPoly_eq_f5ZeroCount]
  have hwt := hammingWeight_evalDistinguished (F := ZMod 5) (m := 3)
    ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩
  dsimp only at hwt
  rw [hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced,
    hammingWeight_evalReduced_sigmaPoly_f5, h30] at hwt
  have harr : arrangements (Fintype.card (ZMod 5)) 3 = 60 := rfl
  have hfac : (3 : ℕ).factorial = 6 := rfl
  have hle : f5ZeroCount a ≤ 10 := by
    simpa [f5ZeroCount] using Finset.card_le_univ (Finset.univ.filter fun j : Fin 10 ↦
      f5EvalCoeff a j = 0)
  change 6 * (10 - f5ZeroCount a) = 60 - 30 at hwt
  omega

/-- Equivalently, the code $\mathcal{C}_3(\mathbb{F}_5)$ has no codewords of Hamming weight $30$. -/
theorem card_weight_thirty_symmCode_f5 :
    (Finset.univ.filter (fun c : symmCode (ZMod 5) 3 ↦ hammingNorm c.1 = 30)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ h30
  rcases mem_symmCode.mp c.2 with ⟨f, hfc⟩
  apply not_exists_card_fieldDistinguishedZeros_eq_thirty_f5
  refine ⟨f.1, f.2, ?_⟩
  have hwt := hammingWeight_evalDistinguished f
  have harr : arrangements (Fintype.card (ZMod 5)) 3 = 60 := rfl
  have hle : (fieldDistinguishedZeros f.1).card ≤ 60 := by
    rw [← harr]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [card_gridDistinguishedPoints, Finset.card_univ])
  rw [hfc, h30, harr] at hwt
  omega

private def coeffTupleEquiv (F : Type*) : (((F × F) × F) × F) ≃ (Fin 4 → F) where
  toFun p := ![p.1.1.1, p.1.1.2, p.1.2, p.2]
  invFun a := (((a 0, a 1), a 2), a 3)
  left_inv _ := rfl
  right_inv a := by
    ext i
    fin_cases i <;> rfl

private noncomputable def sigmaPolyEquiv (F : Type*) [Field F] (m : ℕ) :
    (Fin (m + 1) → F) ≃ sigmaSubspace F m :=
  Equiv.ofBijective (fun a ↦ ⟨sigmaPoly a, sigmaPoly_mem_sigmaSubspace a⟩)
    ⟨fun _ _ h ↦ sigmaPoly_injective F m (congrArg Subtype.val h),
     fun f ↦ by
       rcases mem_sigmaSubspace_iff.mp f.2 with ⟨a, ha⟩
       exact ⟨a, Subtype.ext ha.symm⟩⟩

private theorem card_filter_prod_univ {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ b : β, (Finset.univ.filter (fun a : α ↦ P (a, b))).card := by
  classical
  rw [← Finset.univ_product_univ, Finset.product_eq_biUnion_right, Finset.filter_biUnion,
    Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.filter_image]
    exact Finset.card_image_of_injective _ (Prod.mk_left_injective b)
  · intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter, Finset.mem_image] at hx₁ hx₂
    rcases hx₁.1 with ⟨a₁, _, rfl⟩
    rcases hx₂.1 with ⟨a₂, _, hEq⟩
    exact hne (congrArg Prod.snd hEq).symm

private theorem card_filter_reducedSymmCode_three_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 3 < Fintype.card F) (P : (OrbitPoint F 3 → F) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun c : reducedSymmCode F 3 ↦ P c.1)).card =
      ∑ a₃ : F, ∑ a₂ : F, ∑ a₁ : F,
        (Finset.univ.filter (fun a₀ : F ↦
          P (evalReduced F 3 ⟨sigmaPoly ![a₀, a₁, a₂, a₃],
            sigmaPoly_mem_sigmaSubspace _⟩))).card := by
  have hm : (1 : ℕ) ≤ 3 := by decide
  let e : (((F × F) × F) × F) ≃ reducedSymmCode F 3 :=
    (coeffTupleEquiv F).trans
      ((sigmaPolyEquiv F 3).trans (reducedSymmCodeEquiv hm hq).toEquiv)
  have hbij :
      (Finset.univ.filter (fun c : reducedSymmCode F 3 ↦ P c.1)).card =
        (Finset.univ.filter (fun p : ((F × F) × F) × F ↦
          P (evalReduced F 3 ⟨sigmaPoly ![p.1.1.1, p.1.1.2, p.1.2, p.2],
            sigmaPoly_mem_sigmaSubspace _⟩))).card := by
    refine Finset.card_bij (fun c _ ↦ e.symm c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter_univ] at hc ⊢
      have he : evalReduced F 3 ⟨sigmaPoly ![(e.symm c).1.1.1, (e.symm c).1.1.2,
          (e.symm c).1.2, (e.symm c).2], sigmaPoly_mem_sigmaSubspace _⟩ = c.1 :=
        congrArg Subtype.val (e.apply_symm_apply c)
      rwa [he]
    · intro c₁ _ c₂ _ hEq
      exact e.symm.injective hEq
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      rw [Finset.mem_filter_univ] at hp ⊢
      exact hp
  rw [hbij, card_filter_prod_univ]
  refine Finset.sum_congr rfl fun a₃ _ ↦ ?_
  rw [card_filter_prod_univ]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [card_filter_prod_univ]

private theorem card_filter_reducedSymmCode_hammingNorm_f5 (w : ℕ) :
    (Finset.univ.filter (fun c : reducedSymmCode (ZMod 5) 3 ↦ hammingNorm c.1 = w)).card =
      ∑ a₃ : ZMod 5, ∑ a₂ : ZMod 5, ∑ a₁ : ZMod 5,
        (Finset.univ.filter (fun a₀ : ZMod 5 ↦
          10 - f5ZeroCount ![a₀, a₁, a₂, a₃] = w)).card := by
  rw [card_filter_reducedSymmCode_three_eq (F := ZMod 5) (by decide)
    (fun c ↦ hammingNorm c = w)]
  simp only [hammingWeight_evalReduced_sigmaPoly_f5]

/-- The reduced trivariate code $\mathcal{C}'_3(\mathbb{F}_5)$ has exactly $20$ codewords of
minimal Hamming weight $4$. -/
theorem card_minWeightCodewords_reducedSymmCode_f5 :
    (Finset.univ.filter (fun c : reducedSymmCode (ZMod 5) 3 ↦ hammingNorm c.1 = 4)).card = 20 := by
  rw [card_filter_reducedSymmCode_hammingNorm_f5]
  decide

/-- The reduced trivariate code $\mathcal{C}'_3(\mathbb{F}_5)$ has exactly
$40 = (5 - 1)\binom{5}{2}$ codewords of subminimal Hamming weight $6$. -/
theorem card_subminWeightCodewords_reducedSymmCode_f5 :
    (Finset.univ.filter (fun c : reducedSymmCode (ZMod 5) 3 ↦ hammingNorm c.1 = 6)).card = 40 := by
  rw [card_filter_reducedSymmCode_hammingNorm_f5]
  decide

/-- The trivariate symmetric code $\mathcal{C}_3(\mathbb{F}_5)$ has exactly $20$ codewords of
minimal Hamming weight $24$. -/
theorem card_minWeightCodewords_symmCode_f5 :
    (Finset.univ.filter (fun c : symmCode (ZMod 5) 3 ↦ hammingNorm c.1 = 24)).card = 20 :=
  card_minWeightCodewords_symmCode_three (F := ZMod 5) (by decide)

/-- The trivariate symmetric code $\mathcal{C}_3(\mathbb{F}_5)$ has exactly $40$ codewords of
subminimal Hamming weight $36$. -/
theorem card_subminWeightCodewords_symmCode_f5 :
    (Finset.univ.filter (fun c : symmCode (ZMod 5) 3 ↦ hammingNorm c.1 = 36)).card = 40 := by
  have hm : (1 : ℕ) ≤ 3 := by decide
  have hq : 3 < Fintype.card (ZMod 5) := by decide
  let e : reducedSymmCode (ZMod 5) 3 ≃ symmCode (ZMod 5) 3 :=
    (reducedSymmCodeEquiv hm hq).symm.toEquiv.trans (symmCodeEquiv hm hq).toEquiv
  rw [← card_subminWeightCodewords_reducedSymmCode_f5]
  refine Finset.card_bij (fun c _ ↦ e.symm c) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter_univ] at hc ⊢
    let f : sigmaSubspace (ZMod 5) 3 := (symmCodeEquiv hm hq).symm c
    have hfc : evalDistinguished (ZMod 5) 3 f = c.1 := by
      change (symmCodeEquiv hm hq f).1 = c.1
      rw [LinearEquiv.apply_symm_apply]
    have hec : (e.symm c).1 = evalReduced (ZMod 5) 3 f := rfl
    have hscale := hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced f
    rw [hfc, hc, ← hec] at hscale
    change 36 = 6 * hammingNorm (e.symm c).1 at hscale
    omega
  · intro c₁ _ c₂ _ hEq
    exact e.symm.injective hEq
  · intro c hc
    refine ⟨e c, ?_, e.symm_apply_apply c⟩
    rw [Finset.mem_filter_univ] at hc ⊢
    let f : sigmaSubspace (ZMod 5) 3 := (reducedSymmCodeEquiv hm hq).symm c
    have hfc : evalReduced (ZMod 5) 3 f = c.1 := by
      change (reducedSymmCodeEquiv hm hq f).1 = c.1
      rw [LinearEquiv.apply_symm_apply]
    have hec : (e c).1 = evalDistinguished (ZMod 5) 3 f := rfl
    rw [hec, hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced, hfc, hc]
    rfl

end Papers.arxiv_2201_01930
