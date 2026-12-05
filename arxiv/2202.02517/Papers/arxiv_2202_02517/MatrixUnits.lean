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

public import Papers.arxiv_2202_02517.Identities

/-!
# Matrix Units in the Universal Associative Envelope

Construction of the $(p+q) \times (p+q)$ matrix unit family
$A_{a,b} \in \mathcal{U}(\mathcal{J}_{\mathbb{F}})$ ($p, q > 1$) from the generators $G_{i,j}$,
explicit formulas for all eight block cases (including independence of auxiliary indices), proof of
the matrix unit multiplication table $A_{a,b} A_{c,d} = \delta_{b,c} A_{a,d}$, and the generator
decomposition $G_{i,j} = A_{i, p+j} + A_{p+j, i}$.

## Main declarations

- `Papers.arxiv_2202_02517.matUnit`: the matrix unit family
  $A_{a,b} \in \mathcal{U}(\mathcal{J}_{\mathbb{F}})$ for $a, b \in \mathrm{Fin}(p + q)$.
- `Papers.arxiv_2202_02517.matUnit_castAdd_castAdd_of_ne`,
  `Papers.arxiv_2202_02517.matUnit_zero_natAdd_zero`,
  `Papers.arxiv_2202_02517.matUnit_castAdd_natAdd_of_ne`,
  `Papers.arxiv_2202_02517.matUnit_natAdd_castAdd`,
  `Papers.arxiv_2202_02517.matUnit_natAdd_natAdd_of_ne`,
  `Papers.arxiv_2202_02517.matUnit_zero_zero`,
  `Papers.arxiv_2202_02517.matUnit_castAdd_diag`,
  `Papers.arxiv_2202_02517.matUnit_natAdd_diag`: explicit formulas for every block of $A_{a,b}$.
- `Papers.arxiv_2202_02517.matUnit_mul`: full multiplication table
  $A_{a,b} A_{c,d} = \delta_{b,c} A_{a,d}$.
- `Papers.arxiv_2202_02517.gen_eq_matUnit_add`: generator recovery
  $G_{i,j} = A_{i, p+j} + A_{p+j, i}$.

## Source correspondence

- `Jpqxx2New.tex` (`arXiv:2202.02517`):
  - Theorem 3.1, proof (matrix unit definitions, equations `\eqref{p1}`, `\eqref{z}`,
    `\eqref{pr1}`, `\eqref{ss1}`, `\eqref{o2}`, `\eqref{pro2}`, multiplication table, and generator
    decomposition) — `matUnit`, `matUnit_mul`, `gen_eq_matUnit_add`, and the eight block formulas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_02517

section Definition

private def idx0 {n : ℕ} (hn : 1 < n) : Fin n := ⟨0, by omega⟩

private def idx1 {n : ℕ} (hn : 1 < n) : Fin n := ⟨1, hn⟩

private theorem idx1_ne_idx0 {n : ℕ} (hn : 1 < n) : idx1 hn ≠ idx0 hn := by
  intro h
  exact absurd (congrArg Fin.val h) (by simp [idx1, idx0])

private theorem idx0_eq_zero {n : ℕ} [NeZero n] (hn : 1 < n) : idx0 hn = 0 :=
  Fin.ext rfl

private noncomputable def matUnitSum (F : Type*) [CommRing F] {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    Fin p ⊕ Fin q → Fin p ⊕ Fin q → UniversalEnvelope F p q
  | Sum.inl i, Sum.inl k =>
      if i ≠ k then gen F p q i (idx0 hq) * gen F p q k (idx0 hq)
      else if i = idx0 hp then
        gen F p q (idx0 hp) (idx0 hq) * gen F p q (idx0 hp) (idx0 hq) *
          gen F p q (idx0 hp) (idx1 hq) * gen F p q (idx0 hp) (idx1 hq)
      else
        -(gen F p q (idx0 hp) (idx0 hq) * gen F p q (idx0 hp) (idx0 hq) *
          gen F p q (idx1 hp) (idx0 hq) * gen F p q (idx1 hp) (idx0 hq)) +
          gen F p q i (idx0 hq) * gen F p q i (idx0 hq)
  | Sum.inl i, Sum.inr j =>
      if i = idx0 hp ∧ j = idx0 hq then
        gen F p q (idx0 hp) (idx1 hq) * gen F p q (idx0 hp) (idx1 hq) *
          gen F p q (idx0 hp) (idx0 hq)
      else
        gen F p q i (idx0 hq) * gen F p q (idx0 hp) (idx0 hq) * gen F p q (idx0 hp) j
  | Sum.inr j, Sum.inl k =>
      -(if k = idx0 hp ∧ j = idx0 hq then
          gen F p q (idx0 hp) (idx1 hq) * gen F p q (idx0 hp) (idx1 hq) *
            gen F p q (idx0 hp) (idx0 hq)
        else
          gen F p q k (idx0 hq) * gen F p q (idx0 hp) (idx0 hq) * gen F p q (idx0 hp) j) +
        gen F p q k j
  | Sum.inr j, Sum.inr l =>
      if j ≠ l then gen F p q (idx0 hp) j * gen F p q (idx0 hp) l
      else
        -(gen F p q (idx0 hp) (idx0 hq) * gen F p q (idx0 hp) (idx0 hq) *
          gen F p q (idx0 hp) (idx1 hq) * gen F p q (idx0 hp) (idx1 hq)) +
          gen F p q (idx0 hp) j * gen F p q (idx0 hp) j

/-- The matrix unit $A_{a,b} \in \mathcal{U}(\mathcal{J}_{\mathbb{F}})$ for
$a, b \in \mathrm{Fin}(p + q)$ and $p, q > 1$. -/
noncomputable def matUnit (F : Type*) [CommRing F] {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (a b : Fin (p + q)) : UniversalEnvelope F p q :=
  matUnitSum F hp hq (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)

variable {F : Type*} [CommRing F] {p q : ℕ}

private theorem matUnitSum_inr_inl (hp : 1 < p) (hq : 1 < q) (j : Fin q) (k : Fin p) :
    matUnitSum F hp hq (Sum.inr j) (Sum.inl k) =
      -matUnitSum F hp hq (Sum.inl k) (Sum.inr j) + gen F p q k j := rfl

private theorem matUnitSum_inl0_inl0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) :
    matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) =
      gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by
  simp [matUnitSum, idx0_eq_zero]

private theorem matUnitSum_inl0_inl [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) {i : Fin p}
    (hi : i ≠ 0) :
    matUnitSum F hp hq (Sum.inl 0) (Sum.inl i) = gen F p q 0 0 * gen F p q i 0 := by
  simp [matUnitSum, idx0_eq_zero, Ne.symm hi]

private theorem matUnitSum_inl_inl0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) {i : Fin p}
    (hi : i ≠ 0) :
    matUnitSum F hp hq (Sum.inl i) (Sum.inl 0) = gen F p q i 0 * gen F p q 0 0 := by
  simp [matUnitSum, idx0_eq_zero, hi]

private theorem matUnitSum_inl0_inr0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) :
    matUnitSum F hp hq (Sum.inl 0) (Sum.inr 0) =
      gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 0 := by
  simp [matUnitSum, idx0_eq_zero]

private theorem matUnitSum_inl0_inr [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) {j : Fin q}
    (hj : j ≠ 0) :
    matUnitSum F hp hq (Sum.inl 0) (Sum.inr j) =
      gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j := by
  simp [matUnitSum, idx0_eq_zero, hj]

/-- Off-diagonal upper-left block formula: $A_{i, k} = G_{i, 0} G_{k, 0}$ for $i \neq k$. -/
theorem matUnit_castAdd_castAdd_of_ne [NeZero q] (hp : 1 < p) (hq : 1 < q) {i k : Fin p}
    (hik : i ≠ k) :
    matUnit F hp hq (Fin.castAdd q i) (Fin.castAdd q k) = gen F p q i 0 * gen F p q k 0 := by
  rw [matUnit]
  simp [← finSumFinEquiv_apply_left, matUnitSum, idx0_eq_zero, hik]

/-- Upper-right block formula away from $(0, p)$:
$A_{i, p+j} = G_{i, 0} G_{0, 0} G_{0, j}$ for $(i, j) \neq (0, 0)$. -/
theorem matUnit_castAdd_natAdd_of_ne [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {i : Fin p} {j : Fin q} (hij : ¬(i = 0 ∧ j = 0)) :
    matUnit F hp hq (Fin.castAdd q i) (Fin.natAdd p j) =
      gen F p q i 0 * gen F p q 0 0 * gen F p q 0 j := by
  rw [matUnit]
  simp [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, matUnitSum, idx0_eq_zero, hij]

/-- Lower-left block formula: $A_{p+j, k} = -A_{k, p+j} + G_{k, j}$. -/
theorem matUnit_natAdd_castAdd (hp : 1 < p) (hq : 1 < q) (j : Fin q) (k : Fin p) :
    matUnit F hp hq (Fin.natAdd p j) (Fin.castAdd q k) =
      -matUnit F hp hq (Fin.castAdd q k) (Fin.natAdd p j) + gen F p q k j := by
  rw [matUnit, matUnit]
  simp only [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply,
    matUnitSum_inr_inl]

/-- Off-diagonal lower-right block formula: $A_{p+j, p+\ell} = G_{0, j} G_{0, \ell}$ for
$j \neq \ell$. -/
theorem matUnit_natAdd_natAdd_of_ne [NeZero p] (hp : 1 < p) (hq : 1 < q) {j l : Fin q}
    (hjl : j ≠ l) :
    matUnit F hp hq (Fin.natAdd p j) (Fin.natAdd p l) = gen F p q 0 j * gen F p q 0 l := by
  rw [matUnit]
  simp [← finSumFinEquiv_apply_right, matUnitSum, idx0_eq_zero, hjl]

/-- Decomposition of every generator $G_{i,j}$ as a sum of two symmetric matrix units:
$G_{i,j} = A_{i, p+j} + A_{p+j, i}$. -/
theorem gen_eq_matUnit_add (hp : 1 < p) (hq : 1 < q) (i : Fin p) (j : Fin q) :
    gen F p q i j =
      matUnit F hp hq (Fin.castAdd q i) (Fin.natAdd p j) +
        matUnit F hp hq (Fin.natAdd p j) (Fin.castAdd q i) := by
  rw [matUnit_natAdd_castAdd, add_neg_cancel_left]

private theorem matUnitSum_inr0_inl0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) :
    matUnitSum F hp hq (Sum.inr 0) (Sum.inl 0) =
      gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by
  rw [matUnitSum_inr_inl, matUnitSum_inl0_inr0]
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  have h := gen_triple_rel_ite F p q 0 0 0 (idx1 hq) (idx1 hq) 0
  simp only [Ne.symm hj1, and_self, false_and, ↓reduceIte, add_zero] at h
  exact (eq_neg_add_of_add_eq h).symm

end Definition

section MultiplicationTable

variable {F : Type*} [CommRing F] [Invertible (2 : F)] {p q : ℕ}

private theorem matUnitSum_0_mul_00 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {a : Fin p ⊕ Fin q} (ha : a ≠ Sum.inl 0) :
    matUnitSum F hp hq (Sum.inl 0) a * matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) = 0 := by
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  rw [matUnitSum_inl0_inl0 hp hq]
  rcases a with i | j
  · have hi : i ≠ 0 := fun h ↦ ha (congrArg Sum.inl h)
    rw [matUnitSum_inl0_inl hp hq hi]
    calc
      gen F p q 0 0 * gen F p q i 0 *
          (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq))
        = (gen F p q 0 0 * gen F p q i 0 * gen F p q 0 0) *
            (gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)) := by
            simp only [mul_assoc]
      _ = 0 := by rw [gen_col0_triple_eq_zero hq (Ne.symm hi) hi, zero_mul]
  · by_cases hj : j = 0
    · subst hj
      rw [matUnitSum_inl0_inr0 hp hq]
      calc
        gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 0 *
            (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq))
          = gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) *
              (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 0) *
              gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by simp only [mul_assoc]
        _ = gen F p q 0 (idx1 hq) * (gen F p q 0 (idx1 hq) * gen F p q 0 0 *
              gen F p q 0 (idx1 hq)) * gen F p q 0 (idx1 hq) := by
              rw [gen_cube]; simp only [mul_assoc]
        _ = 0 := by rw [gen_row0_triple_eq_zero hp hj1 (Ne.symm hj1), mul_zero, zero_mul]
    · rw [matUnitSum_inl0_inr hp hq hj]
      calc
        gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j *
            (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq))
          = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 0) *
              (gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)) := by
              simp only [mul_assoc]
        _ = 0 := by rw [gen_row0_triple_eq_zero hp (Ne.symm hj) hj, mul_zero, zero_mul]

private theorem matUnitSum_00_mul_0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {a : Fin p ⊕ Fin q} (ha : a ≠ Sum.inl 0) :
    matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) a =
      matUnitSum F hp hq (Sum.inl 0) a := by
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  rw [matUnitSum_inl0_inl0 hp hq]
  rcases a with i | j
  · have hi : i ≠ 0 := fun h ↦ ha (congrArg Sum.inl h)
    rw [matUnitSum_inl0_inl hp hq hi]
    simpa only [mul_assoc] using gen_00_sq_mul_row0_sq_mul_00_mul_col0 (F := F) hi hj1
  · by_cases hj : j = 0
    · subst hj
      rw [matUnitSum_inl0_inr0 hp hq]
      calc
        gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) *
            (gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 0)
          = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) *
              (gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)) *
              gen F p q 0 0 := by simp only [mul_assoc]
        _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) *
              gen F p q 0 0 := by rw [gen_cube]
        _ = gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 0 :=
              gen_00_sq_mul_row0_sq_mul_00 hp hj1
    · rw [matUnitSum_inl0_inr hp hq hj]
      calc
        gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) *
            (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j)
          = gen F p q 0 0 * gen F p q 0 0 *
              (gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 0 * gen F p q 0 0 *
                gen F p q 0 j) := by simp only [mul_assoc]
        _ = gen F p q 0 0 * gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j) := by
              rw [gen_row0_sq_mul_00_sq_mul_row0 hp hj1 hj]
        _ = (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 0) * gen F p q 0 0 * gen F p q 0 j := by
              simp only [mul_assoc]
        _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j := by rw [gen_cube]

private theorem matUnitSum_00_mul_to0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {a : Fin p ⊕ Fin q} (ha : a ≠ Sum.inl 0) :
    matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) * matUnitSum F hp hq a (Sum.inl 0) = 0 := by
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  rcases a with i | j
  · have hi : i ≠ 0 := fun h ↦ ha (congrArg Sum.inl h)
    rw [matUnitSum_inl0_inl0 hp hq, matUnitSum_inl_inl0 hp hq hi]
    calc
      gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) *
          (gen F p q i 0 * gen F p q 0 0)
        = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) *
            (gen F p q 0 (idx1 hq) * gen F p q i 0) * gen F p q 0 0 := by simp only [mul_assoc]
      _ = 0 := by rw [gen_mul_eq_zero (Ne.symm hi) hj1, mul_zero, zero_mul]
  · rw [matUnitSum_inr_inl, mul_add, mul_neg, matUnitSum_00_mul_0 hp hq (by simp),
      matUnitSum_inl0_inl0 hp hq]
    by_cases hj : j = 0
    · subst hj
      rw [matUnitSum_inl0_inr0 hp hq, gen_00_sq_mul_row0_sq_mul_00 hp hj1, neg_add_cancel]
    · rw [matUnitSum_inl0_inr hp hq hj]
      have h7 : gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) *
          gen F p q 0 j = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j := by
        calc
          gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) *
              gen F p q 0 j
            = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) *
                gen F p q 0 j) := by simp only [mul_assoc]
          _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 j) := by
                rw [gen_00_mul_row0_sq_mul_row0 hp hj1 hj]
          _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j := (mul_assoc _ _ _).symm
      rw [h7, neg_add_cancel]

private theorem matUnitSum_to0_mul_00 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {a : Fin p ⊕ Fin q} (ha : a ≠ Sum.inl 0) :
    matUnitSum F hp hq a (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) =
      matUnitSum F hp hq a (Sum.inl 0) := by
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  rcases a with i | j
  · have hi : i ≠ 0 := fun h ↦ ha (congrArg Sum.inl h)
    rw [matUnitSum_inl_inl0 hp hq hi, matUnitSum_inl0_inl0 hp hq]
    calc
      gen F p q i 0 * gen F p q 0 0 *
          (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq))
        = gen F p q i 0 * (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 0) *
            gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by simp only [mul_assoc]
      _ = gen F p q i 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by
            rw [gen_cube]
      _ = gen F p q i 0 * gen F p q 0 0 := gen_col0_mul_00_mul_row0_sq hi hj1
  · rw [matUnitSum_inr_inl, add_mul, neg_mul, matUnitSum_0_mul_00 hp hq (by simp), neg_zero,
      zero_add, matUnitSum_inl0_inl0 hp hq]
    by_cases hj : j = 0
    · subst hj
      rw [matUnitSum_inl0_inr0 hp hq]
      have hcube : gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) *
          gen F p q 0 (idx1 hq)) =
          gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by
        calc
          gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) *
              gen F p q 0 (idx1 hq))
            = (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 0) * gen F p q 0 (idx1 hq) *
                gen F p q 0 (idx1 hq) := by simp only [mul_assoc]
          _ = gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by rw [gen_cube]
      rw [hcube, ← matUnitSum_inr0_inl0 hp hq, matUnitSum_inr_inl, matUnitSum_inl0_inr0 hp hq]
    · rw [matUnitSum_inl0_inr hp hq hj]
      calc
        gen F p q 0 j * (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) *
            gen F p q 0 (idx1 hq))
          = gen F p q 0 j * gen F p q 0 0 *
              (gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)) := by
              simp only [mul_assoc]
        _ = gen F p q 0 j * gen F p q 0 0 *
              (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) := by
              rw [gen_00_mul_row0_sq_indep hp hj1 hj]
        _ = (gen F p q 0 j * gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j) *
              gen F p q 0 j := by simp only [mul_assoc]
        _ = (-(gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) +
              gen F p q 0 j * gen F p q 0 j) * gen F p q 0 j := by
              rw [gen_row0_mul_00_sq_mul_row0 hp hj hj]; simp only [↓reduceIte]
        _ = -(gen F p q 0 0 * gen F p q 0 0 * (gen F p q 0 j * gen F p q 0 j * gen F p q 0 j)) +
              gen F p q 0 j * gen F p q 0 j * gen F p q 0 j := by
              simp only [add_mul, neg_mul, mul_assoc]
        _ = -(gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j) + gen F p q 0 j := by rw [gen_cube]

private theorem matUnitSum_0_mul_0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {a b : Fin p ⊕ Fin q} (ha : a ≠ Sum.inl 0) (hb : b ≠ Sum.inl 0) :
    matUnitSum F hp hq (Sum.inl 0) a * matUnitSum F hp hq (Sum.inl 0) b = 0 := by
  calc
    matUnitSum F hp hq (Sum.inl 0) a * matUnitSum F hp hq (Sum.inl 0) b
      = matUnitSum F hp hq (Sum.inl 0) a *
          (matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) b) := by
          rw [matUnitSum_00_mul_0 hp hq hb]
    _ = (matUnitSum F hp hq (Sum.inl 0) a * matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0)) *
          matUnitSum F hp hq (Sum.inl 0) b := (mul_assoc _ _ _).symm
    _ = 0 := by rw [matUnitSum_0_mul_00 hp hq ha, zero_mul]

private theorem matUnitSum_to0_mul_to0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {a b : Fin p ⊕ Fin q} (ha : a ≠ Sum.inl 0) (hb : b ≠ Sum.inl 0) :
    matUnitSum F hp hq a (Sum.inl 0) * matUnitSum F hp hq b (Sum.inl 0) = 0 := by
  calc
    matUnitSum F hp hq a (Sum.inl 0) * matUnitSum F hp hq b (Sum.inl 0)
      = (matUnitSum F hp hq a (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0)) *
          matUnitSum F hp hq b (Sum.inl 0) := by rw [matUnitSum_to0_mul_00 hp hq ha]
    _ = matUnitSum F hp hq a (Sum.inl 0) *
          (matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) * matUnitSum F hp hq b (Sum.inl 0)) :=
          mul_assoc _ _ _
    _ = 0 := by rw [matUnitSum_00_mul_to0 hp hq hb, mul_zero]

private theorem matUnitSum_0_mul_to0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {a b : Fin p ⊕ Fin q} (ha : a ≠ Sum.inl 0) (hb : b ≠ Sum.inl 0) :
    matUnitSum F hp hq (Sum.inl 0) a * matUnitSum F hp hq b (Sum.inl 0) =
      if a = b then matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) else 0 := by
  have hi1 : idx1 hp ≠ 0 := by rw [← idx0_eq_zero hp]; exact idx1_ne_idx0 hp
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  rcases b with k | l
  · have hk : k ≠ 0 := fun h ↦ hb (congrArg Sum.inl h)
    rw [matUnitSum_inl_inl0 hp hq hk]
    rcases a with i | j
    · have hi : i ≠ 0 := fun h ↦ ha (congrArg Sum.inl h)
      rw [matUnitSum_inl0_inl hp hq hi]
      split_ifs with hik
      · have hik' : i = k := Sum.inl.inj hik
        subst hik'
        rw [matUnitSum_inl0_inl0 hp hq]
        calc
          gen F p q 0 0 * gen F p q i 0 * (gen F p q i 0 * gen F p q 0 0)
            = gen F p q 0 0 * (gen F p q i 0 * gen F p q i 0 * gen F p q 0 0) := by
                simp only [mul_assoc]
          _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)) := by
                rw [gen_col0_sq_mul_00 hi hj1]
          _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by
                simp only [mul_assoc]
      · have hik' : i ≠ k := fun h ↦ hik (congrArg Sum.inl h)
        calc
          gen F p q 0 0 * gen F p q i 0 * (gen F p q k 0 * gen F p q 0 0)
            = gen F p q 0 0 * (gen F p q i 0 * gen F p q k 0 * gen F p q 0 0) := by
                simp only [mul_assoc]
          _ = 0 := by rw [gen_col0_triple_eq_zero hq hik' hk, mul_zero]
    · simp only [reduceCtorEq, ↓reduceIte]
      by_cases hj : j = 0
      · subst hj
        rw [matUnitSum_inl0_inr0 hp hq]
        calc
          gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 0 *
              (gen F p q k 0 * gen F p q 0 0)
            = gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) *
                (gen F p q 0 0 * gen F p q k 0 * gen F p q 0 0) := by simp only [mul_assoc]
          _ = 0 := by rw [gen_col0_triple_eq_zero hq (Ne.symm hk) hk, mul_zero]
      · rw [matUnitSum_inl0_inr hp hq hj]
        calc
          gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * (gen F p q k 0 * gen F p q 0 0)
            = gen F p q 0 0 * gen F p q 0 0 * (gen F p q 0 j * gen F p q k 0) *
                gen F p q 0 0 := by simp only [mul_assoc]
          _ = 0 := by rw [gen_mul_eq_zero (Ne.symm hk) hj, mul_zero, zero_mul]
  · rw [matUnitSum_inr_inl, mul_add, mul_neg, matUnitSum_0_mul_0 hp hq ha (by simp), neg_zero,
      zero_add]
    rcases a with i | j
    · have hi : i ≠ 0 := fun h ↦ ha (congrArg Sum.inl h)
      simp only [reduceCtorEq, ↓reduceIte]
      rw [matUnitSum_inl0_inl hp hq hi]
      by_cases hl : l = 0
      · subst hl
        exact gen_col0_triple_eq_zero hq (Ne.symm hi) hi
      · rw [mul_assoc, gen_mul_eq_zero hi (Ne.symm hl), mul_zero]
    · by_cases hj : j = 0
      · subst hj
        rw [matUnitSum_inl0_inr0 hp hq]
        by_cases hl : l = 0
        · subst hl
          simp only [↓reduceIte, matUnitSum_inl0_inl0 hp hq]
          calc
            gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 0 * gen F p q 0 0
              = (gen F p q 0 0 * gen F p q (idx1 hp) 0 * gen F p q (idx1 hp) 0) *
                  gen F p q 0 0 := by rw [← gen_00_mul_col0_sq hi1 hj1]
            _ = gen F p q 0 0 * (gen F p q (idx1 hp) 0 * gen F p q (idx1 hp) 0 *
                  gen F p q 0 0) := by simp only [mul_assoc]
            _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 (idx1 hq) *
                  gen F p q 0 (idx1 hq)) := by rw [gen_col0_sq_mul_00 hi1 hj1]
            _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by
                  simp only [mul_assoc]
        · have hne : (Sum.inr (0 : Fin q) : Fin p ⊕ Fin q) ≠ Sum.inr l :=
            fun h ↦ hl (Sum.inr.inj h).symm
          simp only [hne, ↓reduceIte]
          calc
            gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 0 * gen F p q 0 l
              = gen F p q 0 (idx1 hq) * (gen F p q 0 (idx1 hq) * gen F p q 0 0 *
                  gen F p q 0 l) := by simp only [mul_assoc]
            _ = 0 := by rw [gen_row0_triple_eq_zero hp hj1 (Ne.symm hl), mul_zero]
      · rw [matUnitSum_inl0_inr hp hq hj]
        split_ifs with hjl
        · have hjl' : j = l := Sum.inr.inj hjl
          subst hjl'
          rw [matUnitSum_inl0_inl0 hp hq]
          calc
            gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j
              = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) := by
                  simp only [mul_assoc]
            _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 (idx1 hq) *
                  gen F p q 0 (idx1 hq)) := by rw [gen_00_mul_row0_sq_indep hp hj hj1]
            _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) := by
                  simp only [mul_assoc]
        · have hjl' : j ≠ l := fun h ↦ hjl (congrArg Sum.inr h)
          calc
            gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 l
              = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 l) := by
                  simp only [mul_assoc]
            _ = 0 := by rw [gen_row0_triple_eq_zero hp (Ne.symm hj) hjl', mul_zero]

private theorem matUnitSum_to0_mul_0 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    {a b : Fin p ⊕ Fin q} (ha : a ≠ Sum.inl 0) (hb : b ≠ Sum.inl 0) :
    matUnitSum F hp hq a (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) b =
      matUnitSum F hp hq a b := by
  have hi1 : idx1 hp ≠ 0 := by rw [← idx0_eq_zero hp]; exact idx1_ne_idx0 hp
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  rcases a with i | j
  · have hi : i ≠ 0 := fun h ↦ ha (congrArg Sum.inl h)
    rw [matUnitSum_inl_inl0 hp hq hi]
    rcases b with k | l
    · have hk : k ≠ 0 := fun h ↦ hb (congrArg Sum.inl h)
      rw [matUnitSum_inl0_inl hp hq hk]
      have h2 := gen_col0_mul_00_sq_mul_col0 (F := F) hq hi hk
      simp only [← mul_assoc] at h2 ⊢
      rw [h2]
      by_cases hik : i = k
      · subst hik
        simp only [matUnitSum, idx0_eq_zero, ne_eq, not_true_eq_false, ↓reduceIte, hi]
        have hindep :
            gen F p q 0 0 * gen F p q 0 0 * gen F p q i 0 * gen F p q i 0 =
              gen F p q 0 0 * gen F p q 0 0 * gen F p q (idx1 hp) 0 * gen F p q (idx1 hp) 0 := by
          calc
            gen F p q 0 0 * gen F p q 0 0 * gen F p q i 0 * gen F p q i 0
              = gen F p q 0 0 * (gen F p q 0 0 * gen F p q i 0 * gen F p q i 0) := by
                  simp only [mul_assoc]
            _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q (idx1 hp) 0 *
                  gen F p q (idx1 hp) 0) := by rw [gen_00_mul_col0_sq_indep hq hi hi1]
            _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q (idx1 hp) 0 *
                  gen F p q (idx1 hp) 0 := by simp only [mul_assoc]
        rw [hindep]
      · simp [matUnitSum, idx0_eq_zero, hik]
    · by_cases hl : l = 0
      · subst hl
        rw [matUnitSum_inl0_inr0 hp hq]
        simp only [matUnitSum, idx0_eq_zero, hi, false_and, ↓reduceIte]
        calc
          gen F p q i 0 * gen F p q 0 0 *
              (gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq) * gen F p q 0 0)
            = (gen F p q i 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)) *
                gen F p q 0 0 := by simp only [mul_assoc]
          _ = gen F p q i 0 * gen F p q 0 0 * gen F p q 0 0 := by
                rw [gen_col0_mul_00_mul_row0_sq hi hj1]
      · rw [matUnitSum_inl0_inr hp hq hl]
        simp only [matUnitSum, idx0_eq_zero, hi, false_and, ↓reduceIte]
        calc
          gen F p q i 0 * gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l)
            = gen F p q i 0 * (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 0) *
                gen F p q 0 l := by simp only [mul_assoc]
          _ = gen F p q i 0 * gen F p q 0 0 * gen F p q 0 l := by rw [gen_cube]
  · rw [matUnitSum_inr_inl, add_mul, neg_mul, matUnitSum_0_mul_0 hp hq (by simp) hb, neg_zero,
      zero_add]
    rcases b with k | l
    · have hk : k ≠ 0 := fun h ↦ hb (congrArg Sum.inl h)
      rw [matUnitSum_inl0_inl hp hq hk, matUnitSum_inr_inl]
      simp only [matUnitSum, idx0_eq_zero, hk, false_and, ↓reduceIte]
      have hrel := gen_triple_rel_ite F p q 0 0 k j 0 0
      rw [← mul_assoc]
      by_cases hj : j = 0
      · subst hj
        simp only [Ne.symm hk, and_self, and_false, ↓reduceIte, zero_add] at hrel
        exact eq_neg_add_of_add_eq (by rwa [add_comm] at hrel)
      · simp only [hj, Ne.symm hk, and_self, ↓reduceIte, zero_add] at hrel
        exact eq_neg_add_of_add_eq (by rwa [add_comm] at hrel)
    · by_cases hl : l = 0
      · subst hl
        rw [matUnitSum_inl0_inr0 hp hq]
        have h3 := gen_row0_mul_row0_sq_mul_00 (F := F) hp j hj1
        simp only [← mul_assoc] at h3 ⊢
        rw [h3]
        by_cases hj : j = 0
        · subst hj
          simp [matUnitSum, idx0_eq_zero]
        · simp [matUnitSum, idx0_eq_zero, hj]
      · rw [matUnitSum_inl0_inr hp hq hl]
        by_cases hj : j = 0
        · subst hj
          simp only [matUnitSum, idx0_eq_zero, Ne.symm hl, ne_eq, not_false_eq_true, ↓reduceIte]
          calc
            gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l)
              = (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 0) * gen F p q 0 l := by
                  simp only [mul_assoc]
            _ = gen F p q 0 0 * gen F p q 0 l := by rw [gen_cube]
        · have h1 := gen_row0_mul_00_sq_mul_row0 (F := F) hp hj hl
          simp only [← mul_assoc] at h1 ⊢
          rw [h1]
          by_cases hjl : j = l
          · subst hjl
            simp only [matUnitSum, idx0_eq_zero, ne_eq, not_true_eq_false, ↓reduceIte]
            have hindep :
                gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j =
                  gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) *
                    gen F p q 0 (idx1 hq) := by
              calc
                gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j
                  = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) := by
                      simp only [mul_assoc]
                _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 (idx1 hq) *
                      gen F p q 0 (idx1 hq)) := by rw [gen_00_mul_row0_sq_indep hp hj hj1]
                _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) *
                      gen F p q 0 (idx1 hq) := by simp only [mul_assoc]
            rw [hindep]
          · simp [matUnitSum, idx0_eq_zero, hjl]

private theorem matUnitSum_00_mul_00 [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) :
    matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) =
      matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) := by
  let a : Fin p ⊕ Fin q := Sum.inr 0
  have ha : a ≠ Sum.inl 0 := by simp [a]
  calc
    matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0)
      = matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) *
          (matUnitSum F hp hq (Sum.inl 0) a * matUnitSum F hp hq a (Sum.inl 0)) := by
          rw [matUnitSum_0_mul_to0 hp hq ha ha]; simp
    _ = (matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) a) *
          matUnitSum F hp hq a (Sum.inl 0) := (mul_assoc _ _ _).symm
    _ = matUnitSum F hp hq (Sum.inl 0) a * matUnitSum F hp hq a (Sum.inl 0) := by
          rw [matUnitSum_00_mul_0 hp hq ha]
    _ = matUnitSum F hp hq (Sum.inl 0) (Sum.inl 0) := by
          rw [matUnitSum_0_mul_to0 hp hq ha ha]; simp

private theorem matUnitSum_mul [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q)
    (a b c d : Fin p ⊕ Fin q) :
    matUnitSum F hp hq a b * matUnitSum F hp hq c d =
      if b = c then matUnitSum F hp hq a d else 0 := by
  by_cases ha : a = Sum.inl 0 <;> by_cases hb : b = Sum.inl 0 <;>
    by_cases hc : c = Sum.inl 0 <;> by_cases hd : d = Sum.inl 0
  · subst ha hb hc hd; simp [matUnitSum_00_mul_00 hp hq]
  · subst ha hb hc; simp [matUnitSum_00_mul_0 hp hq hd]
  · subst ha hb hd; simp [Ne.symm hc, matUnitSum_00_mul_to0 hp hq hc]
  · subst ha hb
    simp only [Ne.symm hc, ↓reduceIte]
    rw [← matUnitSum_to0_mul_0 hp hq hc hd, ← mul_assoc, matUnitSum_00_mul_to0 hp hq hc, zero_mul]
  · subst ha hc hd; simp [hb, matUnitSum_0_mul_00 hp hq hb]
  · subst ha hc; simp [hb, matUnitSum_0_mul_0 hp hq hb hd]
  · subst ha hd; exact matUnitSum_0_mul_to0 hp hq hb hc
  · subst ha
    rw [← matUnitSum_to0_mul_0 hp hq hc hd, ← mul_assoc, matUnitSum_0_mul_to0 hp hq hb hc]
    split_ifs with hbc
    · exact matUnitSum_00_mul_0 hp hq hd
    · exact zero_mul _
  · subst hb hc hd; simp [matUnitSum_to0_mul_00 hp hq ha]
  · subst hb hc; simp [matUnitSum_to0_mul_0 hp hq ha hd]
  · subst hb hd; simp [Ne.symm hc, matUnitSum_to0_mul_to0 hp hq ha hc]
  · subst hb
    simp only [Ne.symm hc, ↓reduceIte]
    rw [← matUnitSum_to0_mul_0 hp hq hc hd, ← mul_assoc, matUnitSum_to0_mul_to0 hp hq ha hc,
      zero_mul]
  · subst hc hd
    simp only [hb, ↓reduceIte]
    rw [← matUnitSum_to0_mul_0 hp hq ha hb, mul_assoc, matUnitSum_0_mul_00 hp hq hb, mul_zero]
  · subst hc
    simp only [hb, ↓reduceIte]
    rw [← matUnitSum_to0_mul_0 hp hq ha hb, mul_assoc, matUnitSum_0_mul_0 hp hq hb hd, mul_zero]
  · subst hd
    rw [← matUnitSum_to0_mul_0 hp hq ha hb, mul_assoc, matUnitSum_0_mul_to0 hp hq hb hc]
    split_ifs with hbc
    · exact matUnitSum_to0_mul_00 hp hq ha
    · exact mul_zero _
  · rw [← matUnitSum_to0_mul_0 hp hq ha hb, ← matUnitSum_to0_mul_0 hp hq hc hd]
    calc
      matUnitSum F hp hq a (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) b *
          (matUnitSum F hp hq c (Sum.inl 0) * matUnitSum F hp hq (Sum.inl 0) d)
        = matUnitSum F hp hq a (Sum.inl 0) *
            (matUnitSum F hp hq (Sum.inl 0) b * matUnitSum F hp hq c (Sum.inl 0)) *
            matUnitSum F hp hq (Sum.inl 0) d := by simp only [mul_assoc]
      _ = if b = c then matUnitSum F hp hq a d else 0 := by
            rw [matUnitSum_0_mul_to0 hp hq hb hc]
            split_ifs with hbc
            · rw [matUnitSum_to0_mul_00 hp hq ha, matUnitSum_to0_mul_0 hp hq ha hd]
            · rw [mul_zero, zero_mul]

/-- Matrix unit multiplication table in $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$:
$A_{a,b} A_{c,d} = \delta_{b,c} A_{a,d}$. -/
theorem matUnit_mul (hp : 1 < p) (hq : 1 < q) (a b c d : Fin (p + q)) :
    matUnit F hp hq a b * matUnit F hp hq c d =
      if b = c then matUnit F hp hq a d else 0 := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  rw [matUnit, matUnit, matUnit, matUnitSum_mul hp hq]
  simp only [Equiv.apply_eq_iff_eq]

/-- Formula for $A_{0, p}$ with any auxiliary column index $j \neq 0$:
$A_{0, p} = G_{0, j} G_{0, j} G_{0, 0}$. -/
theorem matUnit_zero_natAdd_zero [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) {j : Fin q}
    (hj : j ≠ 0) :
    matUnit F hp hq (Fin.castAdd q 0) (Fin.natAdd p 0) =
      gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 := by
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  rw [matUnit]
  simp only [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply,
    matUnitSum_inl0_inr0 hp hq]
  exact gen_row0_sq_mul_00_indep hp hj1 hj

/-- Formula for the diagonal matrix unit $A_{0,0}$ with any auxiliary column index $j \neq 0$:
$A_{0,0} = G_{0,0} G_{0,0} G_{0,j} G_{0,j}$. -/
theorem matUnit_zero_zero [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) {j : Fin q}
    (hj : j ≠ 0) :
    matUnit F hp hq (Fin.castAdd q 0) (Fin.castAdd q 0) =
      gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j := by
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  rw [matUnit]
  simp only [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply, matUnitSum_inl0_inl0 hp hq]
  calc
    gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)
      = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)) := by
          simp only [mul_assoc]
    _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) := by
          rw [gen_00_mul_row0_sq_indep hp hj1 hj]
    _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j := by
          simp only [mul_assoc]

/-- Formula for the diagonal matrix unit $A_{i,i}$ ($i \in \Omega_1 \setminus \{0\}$) with any
auxiliary row index $t \neq 0$:
$A_{i,i} = -G_{0,0} G_{0,0} G_{t,0} G_{t,0} + G_{i,0} G_{i,0}$. -/
theorem matUnit_castAdd_diag [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) {i t : Fin p}
    (hi : i ≠ 0) (ht : t ≠ 0) :
    matUnit F hp hq (Fin.castAdd q i) (Fin.castAdd q i) =
      -(gen F p q 0 0 * gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) +
        gen F p q i 0 * gen F p q i 0 := by
  have hi1 : idx1 hp ≠ 0 := by rw [← idx0_eq_zero hp]; exact idx1_ne_idx0 hp
  rw [matUnit]
  simp only [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply, matUnitSum, idx0_eq_zero, ne_eq,
    not_true_eq_false, ↓reduceIte, hi]
  congr 2
  calc
    gen F p q 0 0 * gen F p q 0 0 * gen F p q (idx1 hp) 0 * gen F p q (idx1 hp) 0
      = gen F p q 0 0 * (gen F p q 0 0 * gen F p q (idx1 hp) 0 * gen F p q (idx1 hp) 0) := by
          simp only [mul_assoc]
    _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) := by
          rw [gen_00_mul_col0_sq_indep hq hi1 ht]
    _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q t 0 * gen F p q t 0 := by
          simp only [mul_assoc]

/-- Formula for the diagonal matrix unit $A_{p+s, p+s}$ ($s \in \Omega_2$) with any auxiliary
column index $j \neq 0$:
$A_{p+s, p+s} = -G_{0,0} G_{0,0} G_{0,j} G_{0,j} + G_{0,s} G_{0,s}$. -/
theorem matUnit_natAdd_diag [NeZero p] [NeZero q] (hp : 1 < p) (hq : 1 < q) (s : Fin q)
    {j : Fin q} (hj : j ≠ 0) :
    matUnit F hp hq (Fin.natAdd p s) (Fin.natAdd p s) =
      -(gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) +
        gen F p q 0 s * gen F p q 0 s := by
  have hj1 : idx1 hq ≠ 0 := by rw [← idx0_eq_zero hq]; exact idx1_ne_idx0 hq
  rw [matUnit]
  simp only [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, matUnitSum, idx0_eq_zero, ne_eq,
    not_true_eq_false, ↓reduceIte]
  congr 2
  calc
    gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)
      = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 (idx1 hq) * gen F p q 0 (idx1 hq)) := by
          simp only [mul_assoc]
    _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) := by
          rw [gen_00_mul_row0_sq_indep hp hj1 hj]
    _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j := by
          simp only [mul_assoc]

end MultiplicationTable

end Papers.arxiv_2202_02517
