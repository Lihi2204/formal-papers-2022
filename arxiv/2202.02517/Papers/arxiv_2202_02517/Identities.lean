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

public import Papers.arxiv_2202_02517.Defs

/-!
# Identities in the Universal Associative Envelope

Algebraic identities satisfied by the generators $G_{i,j}$ of the universal associative envelope
$\mathcal{U}(\mathcal{J}_{\mathbb{F}})$ of the rectangular matrix Jordan triple system
$M_{p \times q}(F)$ over a commutative ring $F$ in which $2$ is invertible (in particular, over
any field of characteristic $0$).

## Main declarations

- `Papers.arxiv_2202_02517.gen_cube`, `Papers.arxiv_2202_02517.gen_mul_eq_zero`,
  `Papers.arxiv_2202_02517.gen_mul_same_row`, `Papers.arxiv_2202_02517.gen_mul_same_col`,
  `Papers.arxiv_2202_02517.gen_row0_triple_eq_zero`,
  `Papers.arxiv_2202_02517.gen_col0_triple_eq_zero`,
  `Papers.arxiv_2202_02517.gen_00_mul_col0_sq`, `Papers.arxiv_2202_02517.gen_col0_sq_mul_00`:
  the eight primary generator identities of the envelope.
- `Papers.arxiv_2202_02517.gen_00_mul_col0_sq_indep`,
  `Papers.arxiv_2202_02517.gen_col0_sq_mul_00_indep`,
  `Papers.arxiv_2202_02517.gen_row0_sq_mul_00_indep`,
  `Papers.arxiv_2202_02517.gen_00_mul_row0_sq_indep`:
  index-independence of the cubic products in the first row and column.
- `Papers.arxiv_2202_02517.gen_row0_mul_00_sq_mul_row0`,
  `Papers.arxiv_2202_02517.gen_col0_mul_00_sq_mul_col0`,
  `Papers.arxiv_2202_02517.gen_row0_mul_row0_sq_mul_00`,
  `Papers.arxiv_2202_02517.gen_00_sq_mul_row0_sq_mul_00`,
  `Papers.arxiv_2202_02517.gen_row0_sq_mul_00_sq_mul_row0`,
  `Papers.arxiv_2202_02517.gen_00_sq_mul_row0_sq_mul_00_mul_col0`,
  `Papers.arxiv_2202_02517.gen_00_mul_row0_sq_mul_row0`,
  `Papers.arxiv_2202_02517.gen_col0_mul_00_mul_row0_sq`:
  the eight derived higher-degree identities used to construct matrix units.

## Source correspondence

- `Jpqxx2New.tex` (`arXiv:2202.02517`):
  - Lemma 2.4, items `(I)`–`(VIII)` (–) — `gen_cube`,
    `gen_mul_eq_zero`, `gen_mul_same_row`, `gen_mul_same_col`, `gen_row0_triple_eq_zero`,
    `gen_col0_triple_eq_zero`, `gen_00_mul_col0_sq`, `gen_col0_sq_mul_00`.
  - Remark 2.5 — `gen_00_mul_col0_sq_indep`, `gen_col0_sq_mul_00_indep`,
    `gen_row0_sq_mul_00_indep`, `gen_00_mul_row0_sq_indep`.
  - Corollary 2.6, items `(I)`–`(VIII)` (–, )
    — `gen_row0_mul_00_sq_mul_row0`, `gen_col0_mul_00_sq_mul_col0`,
    `gen_row0_mul_row0_sq_mul_00`, `gen_00_sq_mul_row0_sq_mul_00`,
    `gen_row0_sq_mul_00_sq_mul_row0`, `gen_00_sq_mul_row0_sq_mul_00_mul_col0`,
    `gen_00_mul_row0_sq_mul_row0`, `gen_col0_mul_00_mul_row0_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_02517

section BasicIdentities

variable {F : Type*} [CommRing F] [Invertible (2 : F)] {p q : ℕ}

private theorem eq_of_add_self_eq {a b : UniversalEnvelope F p q} (h : a + a = b + b) : a = b := by
  have h2 : (2 : F) • a = (2 : F) • b := by
    rwa [two_smul, two_smul]
  calc
    a = (1 : F) • a := (one_smul F a).symm
    _ = (⅟(2 : F) * 2) • a := by rw [invOf_mul_self]
    _ = ⅟(2 : F) • ((2 : F) • a) := mul_smul _ _ _
    _ = ⅟(2 : F) • ((2 : F) • b) := by rw [h2]
    _ = (⅟(2 : F) * 2) • b := (mul_smul _ _ _).symm
    _ = (1 : F) • b := by rw [invOf_mul_self]
    _ = b := one_smul F b

private theorem eq_zero_of_add_self_eq_zero {a : UniversalEnvelope F p q} (h : a + a = 0) :
    a = 0 :=
  eq_of_add_self_eq (by simpa only [add_zero] using h)

private theorem one_lt_of_ne_zero {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) : 1 < n := by
  have hval : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  omega

/-- Every generator $G_{i,j}$ is a tripotent in $\mathcal{U}(\mathcal{J}_{\mathbb{F}})$:
$G_{i,j} G_{i,j} G_{i,j} = G_{i,j}$. -/
theorem gen_cube (i : Fin p) (j : Fin q) :
    gen F p q i j * gen F p q i j * gen F p q i j = gen F p q i j := by
  have h := gen_triple_rel_ite F p q i i i j j j
  simp only [and_self, ↓reduceIte] at h
  exact eq_of_add_self_eq h

/-- Generators with both distinct row and distinct column indices multiply to zero:
$G_{i,j} G_{k,\ell} = 0$ for $i \neq k$ and $j \neq \ell$. -/
theorem gen_mul_eq_zero {i k : Fin p} {j l : Fin q} (hik : i ≠ k) (hjl : j ≠ l) :
    gen F p q i j * gen F p q k l = 0 := by
  have hanticomm :
      gen F p q i j * gen F p q i j * gen F p q k l =
        -(gen F p q k l * gen F p q i j * gen F p q i j) := by
    have h := gen_triple_rel_ite F p q i i k j j l
    simp only [hik, Ne.symm hjl, and_false, false_and, ↓reduceIte, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hmid : gen F p q i j * gen F p q k l * gen F p q i j = 0 := by
    have h := gen_triple_rel_ite F p q i k i j l j
    simp only [hjl, Ne.symm hik, and_false, ↓reduceIte, add_zero] at h
    exact eq_zero_of_add_self_eq_zero h
  calc
    gen F p q i j * gen F p q k l
      = gen F p q i j * gen F p q i j * gen F p q i j * gen F p q k l := by rw [gen_cube]
    _ = gen F p q i j * (gen F p q i j * gen F p q i j * gen F p q k l) := by simp only [mul_assoc]
    _ = gen F p q i j * -(gen F p q k l * gen F p q i j * gen F p q i j) := by rw [hanticomm]
    _ = -(gen F p q i j * gen F p q k l * gen F p q i j * gen F p q i j) := by
          simp only [mul_neg, mul_assoc]
    _ = 0 := by rw [hmid, zero_mul, neg_zero]

/-- Same-row products with distinct columns are independent of the row index:
$G_{i,j} G_{i,\ell} = G_{0,j} G_{0,\ell}$ for $j \neq \ell$. -/
theorem gen_mul_same_row [NeZero p] (i : Fin p) {j l : Fin q} (hjl : j ≠ l) :
    gen F p q i j * gen F p q i l = gen F p q 0 j * gen F p q 0 l := by
  by_cases hi : i = 0
  · subst hi; rfl
  · have h0il : gen F p q 0 j * gen F p q i l = 0 := gen_mul_eq_zero (Ne.symm hi) hjl
    have hrel1 :
        gen F p q i j * gen F p q 0 j * gen F p q 0 j +
          gen F p q 0 j * gen F p q 0 j * gen F p q i j = gen F p q i j := by
      have h := gen_triple_rel_ite F p q i 0 0 j j j
      simp only [Ne.symm hi, and_self, and_false, ↓reduceIte, add_zero] at h
      exact h
    have hq1 :
        gen F p q 0 j * gen F p q 0 j * gen F p q i j * gen F p q i l =
          gen F p q i j * gen F p q i l := by
      have h := congrArg (· * gen F p q i l) hrel1
      simp only [add_mul, mul_assoc, h0il, mul_zero, zero_add] at h
      simpa only [mul_assoc] using h
    have hrel2 :
        gen F p q 0 j * gen F p q i j * gen F p q i l =
          -(gen F p q i l * gen F p q i j * gen F p q 0 j) + gen F p q 0 l := by
      have h := gen_triple_rel_ite F p q 0 i i j j l
      simp only [Ne.symm hjl, and_self, false_and, ↓reduceIte, add_zero] at h
      exact eq_neg_add_of_add_eq (by rwa [add_comm] at h)
    calc
      gen F p q i j * gen F p q i l
        = gen F p q 0 j * gen F p q 0 j * gen F p q i j * gen F p q i l := hq1.symm
      _ = gen F p q 0 j * (gen F p q 0 j * gen F p q i j * gen F p q i l) := by
            simp only [mul_assoc]
      _ = gen F p q 0 j * (-(gen F p q i l * gen F p q i j * gen F p q 0 j) + gen F p q 0 l) := by
            rw [hrel2]
      _ = -(gen F p q 0 j * gen F p q i l * gen F p q i j * gen F p q 0 j) +
            gen F p q 0 j * gen F p q 0 l := by
            simp only [mul_add, mul_neg, mul_assoc]
      _ = gen F p q 0 j * gen F p q 0 l := by rw [h0il, zero_mul, zero_mul, neg_zero, zero_add]

/-- Same-column products with distinct rows are independent of the column index:
$G_{i,j} G_{k,j} = G_{i,0} G_{k,0}$ for $i \neq k$. -/
theorem gen_mul_same_col [NeZero q] {i k : Fin p} (hik : i ≠ k) (j : Fin q) :
    gen F p q i j * gen F p q k j = gen F p q i 0 * gen F p q k 0 := by
  by_cases hj : j = 0
  · subst hj; rfl
  · have hi0kj : gen F p q i 0 * gen F p q k j = 0 := gen_mul_eq_zero hik (Ne.symm hj)
    have hrel1 :
        gen F p q i j * gen F p q i 0 * gen F p q i 0 +
          gen F p q i 0 * gen F p q i 0 * gen F p q i j = gen F p q i j := by
      have h := gen_triple_rel_ite F p q i i i j 0 0
      simp only [hj, and_self, false_and, ↓reduceIte, zero_add] at h
      exact h
    have hq2 :
        gen F p q i 0 * gen F p q i 0 * gen F p q i j * gen F p q k j =
          gen F p q i j * gen F p q k j := by
      have h := congrArg (· * gen F p q k j) hrel1
      simp only [add_mul, mul_assoc, hi0kj, mul_zero, zero_add] at h
      simpa only [mul_assoc] using h
    have hrel2 :
        gen F p q i 0 * gen F p q i j * gen F p q k j =
          -(gen F p q k j * gen F p q i j * gen F p q i 0) + gen F p q k 0 := by
      have h := gen_triple_rel_ite F p q i i k 0 j j
      simp only [Ne.symm hj, hik, and_self, ↓reduceIte, zero_add] at h
      exact eq_neg_add_of_add_eq (by rwa [add_comm] at h)
    calc
      gen F p q i j * gen F p q k j
        = gen F p q i 0 * gen F p q i 0 * gen F p q i j * gen F p q k j := hq2.symm
      _ = gen F p q i 0 * (gen F p q i 0 * gen F p q i j * gen F p q k j) := by
            simp only [mul_assoc]
      _ = gen F p q i 0 * (-(gen F p q k j * gen F p q i j * gen F p q i 0) + gen F p q k 0) := by
            rw [hrel2]
      _ = -(gen F p q i 0 * gen F p q k j * gen F p q i j * gen F p q i 0) +
            gen F p q i 0 * gen F p q k 0 := by
            simp only [mul_add, mul_neg, mul_assoc]
      _ = gen F p q i 0 * gen F p q k 0 := by rw [hi0kj, zero_mul, zero_mul, neg_zero, zero_add]

/-- Triple products in the first row with adjacent distinct columns vanish when $p > 1$:
$G_{0,j} G_{0,\ell} G_{0,s} = 0$ for $j \neq \ell$ and $\ell \neq s$. -/
theorem gen_row0_triple_eq_zero [NeZero p] (hp : 1 < p) {j l s : Fin q}
    (hjl : j ≠ l) (hls : l ≠ s) :
    gen F p q 0 j * gen F p q 0 l * gen F p q 0 s = 0 := by
  let i : Fin p := ⟨1, hp⟩
  have hi : i ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i])
  calc
    gen F p q 0 j * gen F p q 0 l * gen F p q 0 s
      = gen F p q i j * gen F p q i l * gen F p q 0 s := by rw [gen_mul_same_row i hjl]
    _ = gen F p q i j * (gen F p q i l * gen F p q 0 s) := mul_assoc _ _ _
    _ = 0 := by rw [gen_mul_eq_zero hi hls, mul_zero]

/-- Triple products in the first column with adjacent distinct rows vanish when $q > 1$:
$G_{i,0} G_{k,0} G_{t,0} = 0$ for $i \neq k$ and $k \neq t$. -/
theorem gen_col0_triple_eq_zero [NeZero q] (hq : 1 < q) {i k t : Fin p}
    (hik : i ≠ k) (hkt : k ≠ t) :
    gen F p q i 0 * gen F p q k 0 * gen F p q t 0 = 0 := by
  let j : Fin q := ⟨1, hq⟩
  have hj : j ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [j])
  calc
    gen F p q i 0 * gen F p q k 0 * gen F p q t 0
      = gen F p q i j * gen F p q k j * gen F p q t 0 := by rw [gen_mul_same_col hik j]
    _ = gen F p q i j * (gen F p q k j * gen F p q t 0) := mul_assoc _ _ _
    _ = 0 := by rw [gen_mul_eq_zero hkt hj, mul_zero]

/-- Cross-exchange identity between the first row and first column:
$G_{0,0} G_{i,0} G_{i,0} = G_{0,j} G_{0,j} G_{0,0}$ for $i \neq 0$ and $j \neq 0$. -/
theorem gen_00_mul_col0_sq [NeZero p] [NeZero q] {i : Fin p} {j : Fin q}
    (hi : i ≠ 0) (hj : j ≠ 0) :
    gen F p q 0 0 * gen F p q i 0 * gen F p q i 0 =
      gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 := by
  calc
    gen F p q 0 0 * gen F p q i 0 * gen F p q i 0
      = gen F p q 0 j * gen F p q i j * gen F p q i 0 := by rw [gen_mul_same_col (Ne.symm hi) j]
    _ = gen F p q 0 j * (gen F p q i j * gen F p q i 0) := mul_assoc _ _ _
    _ = gen F p q 0 j * (gen F p q 0 j * gen F p q 0 0) := by rw [gen_mul_same_row i hj]
    _ = gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 := (mul_assoc _ _ _).symm

/-- Reversed cross-exchange identity between the first column and first row:
$G_{i,0} G_{i,0} G_{0,0} = G_{0,0} G_{0,j} G_{0,j}$ for $i \neq 0$ and $j \neq 0$. -/
theorem gen_col0_sq_mul_00 [NeZero p] [NeZero q] {i : Fin p} {j : Fin q}
    (hi : i ≠ 0) (hj : j ≠ 0) :
    gen F p q i 0 * gen F p q i 0 * gen F p q 0 0 =
      gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j := by
  have hq3 :
      gen F p q i 0 * gen F p q i 0 * gen F p q 0 0 =
        -(gen F p q 0 0 * gen F p q i 0 * gen F p q i 0) + gen F p q 0 0 := by
    have h := gen_triple_rel_ite F p q i i 0 0 0 0
    simp only [hi, and_self, and_false, ↓reduceIte, zero_add] at h
    exact eq_neg_add_of_add_eq (by rwa [add_comm] at h)
  have hrelj :
      gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 +
        gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j = gen F p q 0 0 := by
    have h := gen_triple_rel_ite F p q 0 0 0 j j 0
    simp only [Ne.symm hj, and_self, false_and, ↓reduceIte, add_zero] at h
    exact h
  calc
    gen F p q i 0 * gen F p q i 0 * gen F p q 0 0
      = -(gen F p q 0 0 * gen F p q i 0 * gen F p q i 0) + gen F p q 0 0 := hq3
    _ = -(gen F p q 0 j * gen F p q 0 j * gen F p q 0 0) + gen F p q 0 0 := by
          rw [gen_00_mul_col0_sq hi hj]
    _ = gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j :=
          (eq_neg_add_of_add_eq hrelj).symm

end BasicIdentities

section IndependenceAndDerived

variable {F : Type*} [CommRing F] [Invertible (2 : F)] {p q : ℕ}

/-- The product $G_{0,0} G_{i,0} G_{i,0}$ does not depend on $i \neq 0$ when $q > 1$. -/
theorem gen_00_mul_col0_sq_indep [NeZero p] [NeZero q] (hq : 1 < q) {i k : Fin p}
    (hi : i ≠ 0) (hk : k ≠ 0) :
    gen F p q 0 0 * gen F p q i 0 * gen F p q i 0 =
      gen F p q 0 0 * gen F p q k 0 * gen F p q k 0 := by
  let j : Fin q := ⟨1, hq⟩
  have hj : j ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [j])
  rw [gen_00_mul_col0_sq hi hj, gen_00_mul_col0_sq hk hj]

/-- The product $G_{i,0} G_{i,0} G_{0,0}$ does not depend on $i \neq 0$ when $q > 1$. -/
theorem gen_col0_sq_mul_00_indep [NeZero p] [NeZero q] (hq : 1 < q) {i k : Fin p}
    (hi : i ≠ 0) (hk : k ≠ 0) :
    gen F p q i 0 * gen F p q i 0 * gen F p q 0 0 =
      gen F p q k 0 * gen F p q k 0 * gen F p q 0 0 := by
  let j : Fin q := ⟨1, hq⟩
  have hj : j ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [j])
  rw [gen_col0_sq_mul_00 hi hj, gen_col0_sq_mul_00 hk hj]

/-- The product $G_{0,j} G_{0,j} G_{0,0}$ does not depend on $j \neq 0$ when $p > 1$. -/
theorem gen_row0_sq_mul_00_indep [NeZero p] [NeZero q] (hp : 1 < p) {j l : Fin q}
    (hj : j ≠ 0) (hl : l ≠ 0) :
    gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 =
      gen F p q 0 l * gen F p q 0 l * gen F p q 0 0 := by
  let i : Fin p := ⟨1, hp⟩
  have hi : i ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i])
  rw [← gen_00_mul_col0_sq hi hj, gen_00_mul_col0_sq hi hl]

/-- The product $G_{0,0} G_{0,j} G_{0,j}$ does not depend on $j \neq 0$ when $p > 1$. -/
theorem gen_00_mul_row0_sq_indep [NeZero p] [NeZero q] (hp : 1 < p) {j l : Fin q}
    (hj : j ≠ 0) (hl : l ≠ 0) :
    gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j =
      gen F p q 0 0 * gen F p q 0 l * gen F p q 0 l := by
  let i : Fin p := ⟨1, hp⟩
  have hi : i ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i])
  rw [← gen_col0_sq_mul_00 hi hj, gen_col0_sq_mul_00 hi hl]

/-- First-row quartic reduction identity:
$G_{0,\ell} G_{0,0} G_{0,0} G_{0,j} = -\delta_{\ell, j} G_{0,0} G_{0,0} G_{0,j} G_{0,j} +
G_{0,\ell} G_{0,j}$ for $\ell, j \neq 0$ and $p > 1$. -/
theorem gen_row0_mul_00_sq_mul_row0 [NeZero p] [NeZero q] (hp : 1 < p) {l j : Fin q}
    (hl : l ≠ 0) (hj : j ≠ 0) :
    gen F p q 0 l * gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j =
      (if l = j then -(gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) else 0) +
        gen F p q 0 l * gen F p q 0 j := by
  have hrel :
      gen F p q 0 l * gen F p q 0 0 * gen F p q 0 0 =
        -(gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l) + gen F p q 0 l := by
    have h := gen_triple_rel_ite F p q 0 0 0 l 0 0
    simp only [hl, and_self, false_and, ↓reduceIte, zero_add] at h
    exact eq_neg_add_of_add_eq (by rwa [add_comm] at h)
  rw [hrel, add_mul, neg_mul]
  congr 1
  split_ifs with hlj
  · subst hlj; rfl
  · rw [show gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l * gen F p q 0 j =
        gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 l * gen F p q 0 j) by simp only [mul_assoc]]
    rw [gen_row0_triple_eq_zero hp (Ne.symm hl) hlj, mul_zero, neg_zero]

/-- First-column quartic reduction identity:
$G_{i,0} G_{0,0} G_{0,0} G_{k,0} = -\delta_{i,k} G_{0,0} G_{0,0} G_{i,0} G_{i,0} +
G_{i,0} G_{k,0}$ for $i, k \neq 0$ and $q > 1$. -/
theorem gen_col0_mul_00_sq_mul_col0 [NeZero p] [NeZero q] (hq : 1 < q) {i k : Fin p}
    (hi : i ≠ 0) (hk : k ≠ 0) :
    gen F p q i 0 * gen F p q 0 0 * gen F p q 0 0 * gen F p q k 0 =
      (if i = k then -(gen F p q 0 0 * gen F p q 0 0 * gen F p q i 0 * gen F p q i 0) else 0) +
        gen F p q i 0 * gen F p q k 0 := by
  have hrel :
      gen F p q i 0 * gen F p q 0 0 * gen F p q 0 0 =
        -(gen F p q 0 0 * gen F p q 0 0 * gen F p q i 0) + gen F p q i 0 := by
    have h := gen_triple_rel_ite F p q i 0 0 0 0 0
    simp only [Ne.symm hi, and_self, and_false, ↓reduceIte, add_zero] at h
    exact eq_neg_add_of_add_eq (by rwa [add_comm] at h)
  rw [hrel, add_mul, neg_mul]
  congr 1
  split_ifs with hik
  · subst hik; rfl
  · rw [show gen F p q 0 0 * gen F p q 0 0 * gen F p q i 0 * gen F p q k 0 =
        gen F p q 0 0 * (gen F p q 0 0 * gen F p q i 0 * gen F p q k 0) by simp only [mul_assoc]]
    rw [gen_col0_triple_eq_zero hq (Ne.symm hi) hik, mul_zero, neg_zero]

/-- First-row quartic right-absorption identity:
$G_{0,j} G_{0,\ell} G_{0,\ell} G_{0,0} = -\delta_{j,0} G_{0,0} G_{0,0} G_{0,\ell} G_{0,\ell} +
G_{0,j} G_{0,0}$ for $\ell \neq 0$ and $p > 1$. -/
theorem gen_row0_mul_row0_sq_mul_00 [NeZero p] [NeZero q] (hp : 1 < p) (j : Fin q) {l : Fin q}
    (hl : l ≠ 0) :
    gen F p q 0 j * gen F p q 0 l * gen F p q 0 l * gen F p q 0 0 =
      (if j = 0 then -(gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l * gen F p q 0 l) else 0) +
        gen F p q 0 j * gen F p q 0 0 := by
  have hrel :
      gen F p q 0 l * gen F p q 0 l * gen F p q 0 0 =
        -(gen F p q 0 0 * gen F p q 0 l * gen F p q 0 l) + gen F p q 0 0 := by
    have h := gen_triple_rel_ite F p q 0 0 0 l l 0
    simp only [Ne.symm hl, and_self, false_and, ↓reduceIte, add_zero] at h
    exact eq_neg_add_of_add_eq (by rwa [add_comm] at h)
  calc
    gen F p q 0 j * gen F p q 0 l * gen F p q 0 l * gen F p q 0 0
      = gen F p q 0 j * (gen F p q 0 l * gen F p q 0 l * gen F p q 0 0) := by
          simp only [mul_assoc]
    _ = gen F p q 0 j * (-(gen F p q 0 0 * gen F p q 0 l * gen F p q 0 l) + gen F p q 0 0) := by
          rw [hrel]
    _ = -(gen F p q 0 j * gen F p q 0 0 * gen F p q 0 l * gen F p q 0 l) +
          gen F p q 0 j * gen F p q 0 0 := by
          simp only [mul_add, mul_neg, mul_assoc]
    _ = (if j = 0 then -(gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l * gen F p q 0 l) else 0) +
          gen F p q 0 j * gen F p q 0 0 := by
          congr 1
          split_ifs with hj0
          · subst hj0; rfl
          · rw [gen_row0_triple_eq_zero hp hj0 (Ne.symm hl), zero_mul, neg_zero]

/-- Quintic left-absorption identity:
$G_{0,0} G_{0,0} G_{0,j} G_{0,j} G_{0,0} = G_{0,j} G_{0,j} G_{0,0}$ for $j \neq 0$ and $p > 1$. -/
theorem gen_00_sq_mul_row0_sq_mul_00 [NeZero p] [NeZero q] (hp : 1 < p) {j : Fin q} (hj : j ≠ 0) :
    gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 =
      gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 := by
  let t : Fin p := ⟨1, hp⟩
  have ht : t ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [t])
  calc
    gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j * gen F p q 0 0
      = gen F p q 0 0 * gen F p q 0 0 * (gen F p q 0 j * gen F p q 0 j * gen F p q 0 0) := by
          simp only [mul_assoc]
    _ = gen F p q 0 0 * gen F p q 0 0 * (gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) := by
          rw [gen_00_mul_col0_sq ht hj]
    _ = (gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 0) * gen F p q t 0 * gen F p q t 0 := by
          simp only [mul_assoc]
    _ = gen F p q 0 0 * gen F p q t 0 * gen F p q t 0 := by rw [gen_cube]
    _ = gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 := gen_00_mul_col0_sq ht hj

/-- Quintic row-absorption identity:
$G_{0,j} G_{0,j} G_{0,0} G_{0,0} G_{0,\ell} = G_{0,0} G_{0,0} G_{0,\ell}$ for $j, \ell \neq 0$
and $p > 1$. -/
theorem gen_row0_sq_mul_00_sq_mul_row0 [NeZero p] [NeZero q] (hp : 1 < p) {j l : Fin q}
    (hj : j ≠ 0) (hl : l ≠ 0) :
    gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l =
      gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l := by
  let t : Fin p := ⟨1, hp⟩
  have ht : t ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [t])
  calc
    gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l
      = (gen F p q 0 j * gen F p q 0 j * gen F p q 0 0) * gen F p q 0 0 * gen F p q 0 l := rfl
    _ = (gen F p q 0 0 * gen F p q t 0 * gen F p q t 0) * gen F p q 0 0 * gen F p q 0 l := by
          rw [← gen_00_mul_col0_sq ht hj]
    _ = gen F p q 0 0 * (gen F p q t 0 * gen F p q t 0 * gen F p q 0 0) * gen F p q 0 l := by
          simp only [mul_assoc]
    _ = gen F p q 0 0 * (gen F p q 0 0 * gen F p q 0 l * gen F p q 0 l) * gen F p q 0 l := by
          rw [gen_col0_sq_mul_00 ht hl]
    _ = gen F p q 0 0 * gen F p q 0 0 * (gen F p q 0 l * gen F p q 0 l * gen F p q 0 l) := by
          simp only [mul_assoc]
    _ = gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 l := by rw [gen_cube]

/-- Sextic column-absorption identity:
$G_{0,0} G_{0,0} G_{0,j} G_{0,j} G_{0,0} G_{i,0} = G_{0,0} G_{i,0}$ for $i, j \neq 0$. -/
theorem gen_00_sq_mul_row0_sq_mul_00_mul_col0 [NeZero p] [NeZero q] {i : Fin p} {j : Fin q}
    (hi : i ≠ 0) (hj : j ≠ 0) :
    gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 *
      gen F p q i 0 = gen F p q 0 0 * gen F p q i 0 := by
  have hp : 1 < p := one_lt_of_ne_zero hi
  calc
    gen F p q 0 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j * gen F p q 0 0 * gen F p q i 0
      = (gen F p q 0 j * gen F p q 0 j * gen F p q 0 0) * gen F p q i 0 := by
          rw [gen_00_sq_mul_row0_sq_mul_00 hp hj]
    _ = (gen F p q 0 0 * gen F p q i 0 * gen F p q i 0) * gen F p q i 0 := by
          rw [← gen_00_mul_col0_sq hi hj]
    _ = gen F p q 0 0 * (gen F p q i 0 * gen F p q i 0 * gen F p q i 0) := by
          simp only [mul_assoc]
    _ = gen F p q 0 0 * gen F p q i 0 := by rw [gen_cube]

/-- Quartic first-row absorption identity:
$G_{0,0} G_{0,j} G_{0,j} G_{0,\ell} = G_{0,0} G_{0,\ell}$ for $j, \ell \neq 0$ and $p > 1$. -/
theorem gen_00_mul_row0_sq_mul_row0 [NeZero p] [NeZero q] (hp : 1 < p) {j l : Fin q}
    (hj : j ≠ 0) (hl : l ≠ 0) :
    gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j * gen F p q 0 l =
      gen F p q 0 0 * gen F p q 0 l := by
  calc
    gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j * gen F p q 0 l
      = gen F p q 0 0 * gen F p q 0 l * gen F p q 0 l * gen F p q 0 l := by
          rw [gen_00_mul_row0_sq_indep hp hj hl]
    _ = gen F p q 0 0 * (gen F p q 0 l * gen F p q 0 l * gen F p q 0 l) := by
          simp only [mul_assoc]
    _ = gen F p q 0 0 * gen F p q 0 l := by rw [gen_cube]

/-- Quartic first-column absorption identity:
$G_{i,0} G_{0,0} G_{0,j} G_{0,j} = G_{i,0} G_{0,0}$ for $i, j \neq 0$. -/
theorem gen_col0_mul_00_mul_row0_sq [NeZero p] [NeZero q] {i : Fin p} {j : Fin q}
    (hi : i ≠ 0) (hj : j ≠ 0) :
    gen F p q i 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j =
      gen F p q i 0 * gen F p q 0 0 := by
  calc
    gen F p q i 0 * gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j
      = gen F p q i 0 * (gen F p q 0 0 * gen F p q 0 j * gen F p q 0 j) := by
          simp only [mul_assoc]
    _ = gen F p q i 0 * (gen F p q i 0 * gen F p q i 0 * gen F p q 0 0) := by
          rw [← gen_col0_sq_mul_00 hi hj]
    _ = (gen F p q i 0 * gen F p q i 0 * gen F p q i 0) * gen F p q 0 0 := by
          simp only [mul_assoc]
    _ = gen F p q i 0 * gen F p q 0 0 := by rw [gen_cube]

end IndependenceAndDerived

end Papers.arxiv_2202_02517
