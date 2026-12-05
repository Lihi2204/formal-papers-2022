module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hader A. Elgendy, "On the irreducible
   representations of the Jordan triple system of $p \times q$ matrices", arXiv:2202.02517,
   https://arxiv.org/abs/2202.02517, DOI: https://doi.org/10.24330/ieja.1226320. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2202_02517.MatrixIso

/-!
# The Center of the Universal Associative Envelope

Determination of the center $\mathfrak{C}(\mathcal{U}(\mathcal{J}_{\mathbb{F}}))$ of the
universal associative envelope $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ for $p, q > 1$ over a field
$F$ with $2$ invertible (in particular, characteristic $0$): the center has dimension $1$, is
isomorphic to $F$, and is spanned by the unique nonzero central idempotent
$$e = (1 - q) G_{0,0}^2 G_{0,j}^2 + (1 - p) G_{0,0}^2 G_{t,0}^2 +
  \sum_{i \neq 0} G_{i,0}^2 + \sum_{s} G_{0,s}^2$$
for any $t \in \mathrm{Fin}\,p \setminus \{0\}$ and $j \in \mathrm{Fin}\,q \setminus \{0\}$.
Also includes a disproof showing that the printed formula in the source lemma statement (which
omits one factor of $G_{0,0}$ in the first term) is not central over any field of characteristic
$0$ when $p, q > 1$.

## Main declarations

- `Papers.arxiv_2202_02517.centerBasisElem`: the explicit central idempotent $e$ in terms of
  generators $G_{i,j}$ (matching the proof line of the source lemma).
- `Papers.arxiv_2202_02517.centerBasisElem_eq_envelopeOne`: identity $e = \sum_a A_{a,a}$ for
  any $t \neq 0$ and $j \neq 0$.
- `Papers.arxiv_2202_02517.mem_center_iff_exists_smul_envelopeOne`: characterization of the
  center `NonUnitalSubalgebra.center F (UniversalEnvelope F p q)` as $F \cdot e$.
- `Papers.arxiv_2202_02517.unique_nonzero_central_idempotent`: $e$ is the unique nonzero
  idempotent in the center.
- `Papers.arxiv_2202_02517.centerLinearEquiv`, `Papers.arxiv_2202_02517.centerBasis`,
  `Papers.arxiv_2202_02517.finrank_center`: $\mathfrak{C}(\mathcal{U}(\mathcal{J}_{\mathbb{F}}))
  \simeq_F F$, explicit $1$-element basis $\{e\}$, and $\dim_F \mathfrak{C} = 1$.
- `Papers.arxiv_2202_02517.printedCenterElem`,
  `Papers.arxiv_2202_02517.printedCenterElem_not_mem_center`,
  `Papers.arxiv_2202_02517.printedCenterElem_not_mem_center_rat_2_3`: counterexample showing
  that the printed statement with $(1 - q) G_{0,0} G_{0,j} G_{0,j}$ is not central.

## Source correspondence

- `Jpqxx2New.tex` (`arXiv:2202.02517`):
  - Lemma 3.4 — `centerBasisElem`, `centerBasisElem_eq_envelopeOne`,
    `mem_center_iff_exists_smul_envelopeOne`, `unique_nonzero_central_idempotent`,
    `centerLinearEquiv`, `centerBasis`, `finrank_center`.

## Formalization Notes

- Lemma 3.4 (, `Jpqxx2New.tex:464`) prints the leading term of $e$ as
  $(1 - q) G_{1,1} G_{1,j} G_{1,j}$ with only one $G_{1,1}$ factor, whereas the proof on
  `Jpqxx2New.tex:472` correctly derives $(1 - q) G_{1,1} G_{1,1} G_{1,j} G_{1,j}$. The printed
  expression is not central (`printedCenterElem_not_mem_center`,
  `printedCenterElem_not_mem_center_rat_2_3`); `centerBasisElem` formalizes the corrected formula.
-/

public section

namespace Papers.arxiv_2202_02517

open Matrix

section CenterFormula

variable (F : Type*) [CommRing F] {p q : ℕ}

/-- The explicit central basis element
$e = (1 - q) G_{0,0}^2 G_{0,j}^2 + (1 - p) G_{0,0}^2 G_{t,0}^2 +
\sum_{i \neq 0} G_{i,0}^2 + \sum_{s} G_{0,s}^2$ in $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
noncomputable def centerBasisElem [NeZero p] [NeZero q] (t : Fin p) (j : Fin q) :
    UniversalEnvelope F p q :=
  (1 - (q : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) +
    (1 - (p : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) +
    (∑ i ∈ Finset.univ.erase (0 : Fin p), gen F p q i 0 * gen F p q i 0) +
    (∑ s : Fin q, gen F p q 0 s * gen F p q 0 s)

/-- Definitional unfolding of `centerBasisElem`. -/
theorem centerBasisElem_def [NeZero p] [NeZero q] (t : Fin p) (j : Fin q) :
    centerBasisElem F t j =
      (1 - (q : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) +
        (1 - (p : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) +
        (∑ i ∈ Finset.univ.erase (0 : Fin p), gen F p q i 0 * gen F p q i 0) +
        (∑ s : Fin q, gen F p q 0 s * gen F p q 0 s) := by rfl

/-- Cubic-leading-term variant of `centerBasisElem` with only a single $G_{0,0}$ factor in the
leading term $(1 - q) G_{0,0} G_{0,j}^2$. -/
noncomputable def printedCenterElem [NeZero p] [NeZero q] (t : Fin p) (j : Fin q) :
    UniversalEnvelope F p q :=
  (1 - (q : F)) • (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) +
    (1 - (p : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) +
    (∑ i ∈ Finset.univ.erase (0 : Fin p), gen F p q i 0 * gen F p q i 0) +
    (∑ s : Fin q, gen F p q 0 s * gen F p q 0 s)

/-- Definitional unfolding of `printedCenterElem`. -/
theorem printedCenterElem_def [NeZero p] [NeZero q] (t : Fin p) (j : Fin q) :
    printedCenterElem F t j =
      (1 - (q : F)) • (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) +
        (1 - (p : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) +
        (∑ i ∈ Finset.univ.erase (0 : Fin p), gen F p q i 0 * gen F p q i 0) +
        (∑ s : Fin q, gen F p q 0 s * gen F p q 0 s) := by rfl

end CenterFormula

section CenterProofs

variable {F : Type*} [CommRing F] [Invertible (2 : F)] {p q : ℕ}

private theorem one_lt_of_ne_zero' {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) : 1 < n := by
  have hval : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  omega

/-- For any $t \neq 0$ and $j \neq 0$, `centerBasisElem F t j` equals the multiplicative identity
`envelopeOne F hp hq` $= \sum_a A_{a,a}$. -/
theorem centerBasisElem_eq_envelopeOne [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {t : Fin p} (ht : t ≠ 0) {j : Fin q} (hj : j ≠ 0) :
    centerBasisElem F t j = envelopeOne F hp hq := by
  rw [centerBasisElem_def, envelopeOne_def, Fin.sum_univ_add]
  have hp_sum : ∑ i : Fin p, matUnit F hp hq (Fin.castAdd q i) (Fin.castAdd q i) =
      gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j +
        (1 - (p : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) +
        ∑ i ∈ Finset.univ.erase (0 : Fin p), gen F p q i 0 * gen F p q i 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin p)), matUnit_zero_zero hp hq hj]
    have herase :
        ∑ i ∈ Finset.univ.erase (0 : Fin p),
            matUnit F hp hq (Fin.castAdd q i) (Fin.castAdd q i) =
          (1 - (p : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) +
            ∑ i ∈ Finset.univ.erase (0 : Fin p), gen F p q i 0 * gen F p q i 0 := by
      have hcongr :
          ∑ i ∈ Finset.univ.erase (0 : Fin p),
              matUnit F hp hq (Fin.castAdd q i) (Fin.castAdd q i) =
            ∑ i ∈ Finset.univ.erase (0 : Fin p),
              (-(gen F p q 0 0 * gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) +
                gen F p q i 0 * gen F p q i 0) :=
        Finset.sum_congr rfl fun i hi ↦
          matUnit_castAdd_diag hp hq (Finset.ne_of_mem_erase hi) ht
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_neg,
        ← Nat.cast_smul_eq_nsmul F]
      have hcast : -((p - 1 : ℕ) : F) = 1 - (p : F) := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        ring
      rw [← neg_smul, hcast]
    rw [herase, add_assoc]
  have hq_sum : ∑ s : Fin q, matUnit F hp hq (Fin.natAdd p s) (Fin.natAdd p s) =
      (-(q : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) +
        ∑ s : Fin q, gen F p q 0 s * gen F p q 0 s := by
    have hcongr :
        ∑ s : Fin q, matUnit F hp hq (Fin.natAdd p s) (Fin.natAdd p s) =
          ∑ s : Fin q,
            (-(gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) +
              gen F p q 0 s * gen F p q 0 s) :=
      Finset.sum_congr rfl fun s _ ↦ matUnit_natAdd_diag hp hq s hj
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_neg, ← Nat.cast_smul_eq_nsmul F, ← neg_smul]
  rw [hp_sum, hq_sum]
  have hcomb :
      gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j +
        (-(q : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) =
      (1 - (q : F)) • (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) := by
    rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]
  rw [← hcomb]
  abel

/-- An element of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ belongs to the center
`NonUnitalSubalgebra.center F (UniversalEnvelope F p q)` if and only if it is an $F$-scalar
multiple of `envelopeOne F hp hq`. -/
theorem mem_center_iff_exists_smul_envelopeOne (hp : 1 < p) (hq : 1 < q)
    (u : UniversalEnvelope F p q) :
    u ∈ NonUnitalSubalgebra.center F (UniversalEnvelope F p q) ↔
      ∃ c : F, u = c • envelopeOne F hp hq := by
  rw [NonUnitalSubalgebra.mem_center_iff]
  constructor
  · intro hu
    have hmat : toMatrixHom F p q u ∈ Set.center (Matrix (Fin (p + q)) (Fin (p + q)) F) := by
      rw [Semigroup.mem_center_iff]
      intro M
      have hcomm := congrArg (toMatrixHom F p q) (hu (fromMatrixHom F hp hq M))
      simpa only [map_mul, toMatrixHom_fromMatrixHom] using hcomm
    rw [Matrix.center_eq_range] at hmat
    rcases hmat with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    calc
      u = fromMatrixHom F hp hq (toMatrixHom F p q u) :=
            (fromMatrixHom_toMatrixHom F hp hq u).symm
      _ = fromMatrixHom F hp hq (c • (1 : Matrix (Fin (p + q)) (Fin (p + q)) F)) := by
            rw [← hc]
            congr 1
            ext r s
            by_cases hrs : r = s <;> simp [Matrix.scalar_apply, hrs]
      _ = c • envelopeOne F hp hq := by
            rw [map_smul, ← toMatrixHom_envelopeOne F hp hq, fromMatrixHom_toMatrixHom]
  · rintro ⟨c, rfl⟩ y
    rw [mul_smul_comm, smul_mul_assoc, envelopeOne_mul, mul_envelopeOne]

/-- `centerBasisElem F t j` lies in the center of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
theorem centerBasisElem_mem_center [NeZero p] [NeZero q] {t : Fin p} (ht : t ≠ 0) {j : Fin q}
    (hj : j ≠ 0) :
    centerBasisElem F t j ∈ NonUnitalSubalgebra.center F (UniversalEnvelope F p q) := by
  have hp : 1 < p := one_lt_of_ne_zero' ht
  have hq : 1 < q := one_lt_of_ne_zero' hj
  rw [centerBasisElem_eq_envelopeOne hp hq ht hj, mem_center_iff_exists_smul_envelopeOne hp hq]
  exact ⟨1, (one_smul F _).symm⟩

/-- `centerBasisElem F t j` is idempotent: $e^2 = e$. -/
theorem centerBasisElem_mul_self [NeZero p] [NeZero q] {t : Fin p} (ht : t ≠ 0) {j : Fin q}
    (hj : j ≠ 0) :
    centerBasisElem F t j * centerBasisElem F t j = centerBasisElem F t j := by
  have hp : 1 < p := one_lt_of_ne_zero' ht
  have hq : 1 < q := one_lt_of_ne_zero' hj
  rw [centerBasisElem_eq_envelopeOne hp hq ht hj, envelopeOne_mul]

/-- `centerBasisElem F t j` is nonzero whenever $F$ is nontrivial. -/
theorem centerBasisElem_ne_zero [Nontrivial F] [NeZero p] [NeZero q] {t : Fin p} (ht : t ≠ 0)
    {j : Fin q} (hj : j ≠ 0) :
    centerBasisElem F t j ≠ 0 := by
  have hp : 1 < p := one_lt_of_ne_zero' ht
  have hq : 1 < q := one_lt_of_ne_zero' hj
  intro h0
  have h1 := congrArg (toMatrixHom F p q) h0
  rw [centerBasisElem_eq_envelopeOne hp hq ht hj, toMatrixHom_envelopeOne, map_zero] at h1
  have h00 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at h00

/-- Over any integral domain (in particular, any field) $F$ with $2$ invertible,
`centerBasisElem F t j` is the unique nonzero idempotent in the center of
$\mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
theorem unique_nonzero_central_idempotent [IsDomain F] [NeZero p] [NeZero q]
    {t : Fin p} (ht : t ≠ 0) {j : Fin q} (hj : j ≠ 0)
    {u : UniversalEnvelope F p q}
    (hmem : u ∈ NonUnitalSubalgebra.center F (UniversalEnvelope F p q))
    (hidem : u * u = u) (hne : u ≠ 0) :
    u = centerBasisElem F t j := by
  have hp : 1 < p := one_lt_of_ne_zero' ht
  have hq : 1 < q := one_lt_of_ne_zero' hj
  rw [centerBasisElem_eq_envelopeOne hp hq ht hj]
  rcases (mem_center_iff_exists_smul_envelopeOne hp hq u).mp hmem with ⟨c, rfl⟩
  have hsq : (c * c) • envelopeOne F hp hq = c • envelopeOne F hp hq := by
    rw [smul_mul_assoc, mul_smul_comm, envelopeOne_mul, smul_smul] at hidem
    exact hidem
  have hmat := congrArg (fun x ↦ (toMatrixHom F p q x) ⟨0, by omega⟩ ⟨0, by omega⟩) hsq
  simp only [map_smul, toMatrixHom_envelopeOne, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hmat
  have hc0 : c ≠ 0 := by
    intro h
    apply hne
    rw [h, zero_smul]
  have hc1 : c = 1 := by
    have hfac : c * (c - 1) = 0 := by rw [mul_sub, mul_one, sub_eq_zero]; exact hmat
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hc0
    · exact sub_eq_zero.mp h
  rw [hc1, one_smul]

end CenterProofs

section CenterStructure

/-- Explicit $F$-linear isomorphism between the center of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$
and the base ring $F$ sending $c \mapsto c \cdot e$. -/
noncomputable def centerLinearEquiv (F : Type*) [CommRing F] [Invertible (2 : F)] {p q : ℕ}
    (hp : 1 < p) (hq : 1 < q) :
    F ≃ₗ[F] NonUnitalSubalgebra.center F (UniversalEnvelope F p q) :=
  LinearEquiv.ofBijective
    { toFun := fun c ↦ ⟨c • envelopeOne F hp hq,
        (mem_center_iff_exists_smul_envelopeOne hp hq _).mpr ⟨c, rfl⟩⟩
      map_add' := fun c d ↦ Subtype.ext (add_smul c d _)
      map_smul' := fun r c ↦ Subtype.ext (mul_smul r c _) }
    ⟨by
        intro c d hcd
        have hval := congrArg (fun x ↦ (toMatrixHom F p q x.1) ⟨0, by omega⟩ ⟨0, by omega⟩) hcd
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, toMatrixHom_envelopeOne,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hval,
      by
        rintro ⟨u, hu⟩
        rcases (mem_center_iff_exists_smul_envelopeOne hp hq u).mp hu with ⟨c, rfl⟩
        exact ⟨c, rfl⟩⟩

/-- Explicit one-element $F$-basis of the center of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$
given by `centerBasisElem F t j`. -/
noncomputable def centerBasis (F : Type*) [CommRing F] [Invertible (2 : F)] {p q : ℕ}
    [NeZero p] [NeZero q] {t : Fin p} (ht : t ≠ 0) {j : Fin q} (hj : j ≠ 0) :
    Module.Basis Unit F (NonUnitalSubalgebra.center F (UniversalEnvelope F p q)) :=
  (Module.Basis.singleton Unit F).map
    (centerLinearEquiv F (one_lt_of_ne_zero' ht) (one_lt_of_ne_zero' hj))

/-- The sole basis vector of `centerBasis` is `centerBasisElem F t j`. -/
@[simp]
theorem centerBasis_apply {F : Type*} [CommRing F] [Invertible (2 : F)] {p q : ℕ}
    [NeZero p] [NeZero q] {t : Fin p} (ht : t ≠ 0) {j : Fin q} (hj : j ≠ 0) :
    (centerBasis F ht hj () : UniversalEnvelope F p q) = centerBasisElem F t j := by
  have hp : 1 < p := one_lt_of_ne_zero' ht
  have hq : 1 < q := one_lt_of_ne_zero' hj
  rw [centerBasisElem_eq_envelopeOne hp hq ht hj]
  simp only [centerBasis, Module.Basis.map_apply, Module.Basis.singleton_apply]
  change (1 : F) • envelopeOne F hp hq = envelopeOne F hp hq
  rw [one_smul]

/-- The center $\mathfrak{C}(\mathcal{U}(\mathcal{J}_{\mathbb{F}}))$ has dimension $1$ over any
field $F$ in which $2$ is invertible (in particular, any field of characteristic $0$) when
$p, q > 1$. -/
theorem finrank_center (F : Type*) [Field F] [Invertible (2 : F)] {p q : ℕ}
    (hp : 1 < p) (hq : 1 < q) :
    Module.finrank F (NonUnitalSubalgebra.center F (UniversalEnvelope F p q)) = 1 := by
  rw [← (centerLinearEquiv F hp hq).finrank_eq, Module.finrank_self]

end CenterStructure

section PrintedFormulaCounterexample

private theorem castAdd_ne_natAdd' {p q : ℕ} (i : Fin p) (j : Fin q) :
    Fin.castAdd q i ≠ Fin.natAdd p j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem toMatrixHom_gen_sq_ne {F : Type*} [CommRing F] {p q : ℕ}
    (i : Fin p) (j : Fin q) {r s : Fin (p + q)} (hrs : r ≠ s) :
    toMatrixHom F p q (gen F p q i j * gen F p q i j) r s = 0 := by
  rw [map_mul, toMatrixHom_gen, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [Matrix.add_apply, Matrix.single_apply]
  by_cases h1 : Fin.castAdd q i = r ∧ Fin.natAdd p j = k
  · rcases h1 with ⟨rfl, rfl⟩
    simp [castAdd_ne_natAdd' i j, (castAdd_ne_natAdd' i j).symm, hrs]
  · by_cases h2 : Fin.natAdd p j = r ∧ Fin.castAdd q i = k
    · rcases h2 with ⟨rfl, rfl⟩
      simp [castAdd_ne_natAdd' i j, (castAdd_ne_natAdd' i j).symm, hrs]
    · simp [h1, h2]

private theorem toMatrixHom_gen_sq_offdiag {F : Type*} [CommRing F] {p q : ℕ}
    (i : Fin p) (j : Fin q) (a : Fin q) (b : Fin p) :
    toMatrixHom F p q (gen F p q i j * gen F p q i j) (Fin.natAdd p a) (Fin.castAdd q b) = 0 :=
  toMatrixHom_gen_sq_ne i j (castAdd_ne_natAdd' b a).symm

private theorem toMatrixHom_gen_sq_mul_sq_offdiag {F : Type*} [CommRing F] {p q : ℕ}
    (i₁ i₂ : Fin p) (j₁ j₂ : Fin q) (a : Fin q) (b : Fin p) :
    toMatrixHom F p q (gen F p q i₁ j₁ * gen F p q i₁ j₁ *
        gen F p q i₂ j₂ * gen F p q i₂ j₂) (Fin.natAdd p a) (Fin.castAdd q b) = 0 := by
  rw [mul_assoc (gen F p q i₁ j₁ * gen F p q i₁ j₁), map_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : Fin.natAdd p a = k
  · subst hk
    rw [toMatrixHom_gen_sq_ne i₂ j₂ (castAdd_ne_natAdd' b a).symm, mul_zero]
  · rw [toMatrixHom_gen_sq_ne i₁ j₁ hk, zero_mul]

private theorem toMatrixHom_00_mul_0j_sq_entry {F : Type*} [CommRing F] {p q : ℕ}
    [NeZero p] [NeZero q] (j : Fin q) :
    toMatrixHom F p q (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j)
      (Fin.natAdd p 0) (Fin.castAdd q 0) = 1 := by
  rw [mul_assoc, map_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.castAdd q 0)]
  · have hleft : toMatrixHom F p q (gen F p q 0 0) (Fin.natAdd p 0) (Fin.castAdd q 0) = 1 := by
      rw [toMatrixHom_gen]
      simp [castAdd_ne_natAdd']
    have hright :
        toMatrixHom F p q (gen F p q 0 j * gen F p q 0 j) (Fin.castAdd q 0) (Fin.castAdd q 0) =
          1 := by
      rw [map_mul, toMatrixHom_gen, Matrix.mul_apply]
      rw [Finset.sum_eq_single (Fin.natAdd p j)]
      · simp [castAdd_ne_natAdd', (castAdd_ne_natAdd' _ _).symm]
      · intro k _ hk
        simp [Ne.symm hk, (castAdd_ne_natAdd' _ _).symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hleft, hright, mul_one]
  · intro k _ hk
    have hleft0 : toMatrixHom F p q (gen F p q 0 0) (Fin.natAdd p 0) k = 0 := by
      rw [toMatrixHom_gen]
      simp [castAdd_ne_natAdd', Ne.symm hk]
    rw [hleft0, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Non-centrality counterexample**: over any field $F$ of characteristic $0$, for any
$p, q > 1$, $t \in \mathrm{Fin}\,p \setminus \{0\}$, and $j \in \mathrm{Fin}\,q \setminus \{0\}$,
the expression `printedCenterElem F t j` (with only one factor of $G_{0,0}$ in the leading term)
does not lie in the center of $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$. -/
theorem printedCenterElem_not_mem_center (F : Type*) [Field F] [CharZero F] {p q : ℕ}
    [NeZero p] [NeZero q] {t : Fin p} (ht : t ≠ 0) {j : Fin q} (hj : j ≠ 0) :
    printedCenterElem F t j ∉ NonUnitalSubalgebra.center F (UniversalEnvelope F p q) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  have hp : 1 < p := one_lt_of_ne_zero' ht
  have hq : 1 < q := one_lt_of_ne_zero' hj
  intro hmem
  rcases (mem_center_iff_exists_smul_envelopeOne hp hq _).mp hmem with ⟨c, hc⟩
  have hentry := congrArg
    (fun x ↦ (toMatrixHom F p q x) (Fin.natAdd p 0) (Fin.castAdd q 0)) hc
  have hrhs : toMatrixHom F p q (c • envelopeOne F hp hq) (Fin.natAdd p 0) (Fin.castAdd q 0) = 0 :=
    by
      rw [map_smul, toMatrixHom_envelopeOne, Matrix.smul_apply, Matrix.one_apply_ne
        (castAdd_ne_natAdd' (0 : Fin p) (0 : Fin q)).symm, smul_zero]
  have hlhs : toMatrixHom F p q (printedCenterElem F t j) (Fin.natAdd p 0) (Fin.castAdd q 0) =
      1 - (q : F) := by
    rw [printedCenterElem_def, map_add, map_add, map_add, map_smul, map_smul, map_sum, map_sum]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      toMatrixHom_00_mul_0j_sq_entry j, toMatrixHom_gen_sq_mul_sq_offdiag,
      toMatrixHom_gen_sq_offdiag, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hlhs, hrhs] at hentry
  have hq1 : (q : F) = 1 := (sub_eq_zero.mp hentry).symm
  have hq1_nat : q = 1 := by exact_mod_cast hq1
  omega

/-- Concrete intended-domain counterexample and repaired-center witness over $\mathbb{Q}$ with
$p = 2, q = 3$ ($p \neq q$, $p, q > 1$, $\mathrm{char}(\mathbb{Q}) = 0$). -/
theorem printedCenterElem_not_mem_center_rat_2_3 :
    printedCenterElem ℚ (1 : Fin 2) (1 : Fin 3) ∉
        NonUnitalSubalgebra.center ℚ (UniversalEnvelope ℚ 2 3) ∧
      centerBasisElem ℚ (1 : Fin 2) (1 : Fin 3) ∈
        NonUnitalSubalgebra.center ℚ (UniversalEnvelope ℚ 2 3) ∧
      Module.finrank ℚ (NonUnitalSubalgebra.center ℚ (UniversalEnvelope ℚ 2 3)) = 1 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  exact ⟨printedCenterElem_not_mem_center ℚ (by decide) (by decide),
    centerBasisElem_mem_center (by decide) (by decide),
    finrank_center ℚ (by decide) (by decide)⟩

end PrintedFormulaCounterexample

end Papers.arxiv_2202_02517
