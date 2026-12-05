module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04295.Defs

/-!
# Unnormalized Icosahedron and Dodecahedron Dot-Product Spectra (Lemmas 5.1 & 6.1)

Develops 3-dimensional Euclidean symmetry tools (`cycR`, `flipVec`), golden-ratio identities,
the unnormalized configurations `icosahedronRawSet` ($A$, $12$ points) and `dodecahedronRawSet`
($B$, $20$ points), special vertex subsets $A_1, A_2$, and Borodachov Lemmas 5.1 (`psi`) and 6.1
(`dodecahedrn`) characterizing non-negative vectors in $\mathbb{R}^3$ with maximal coordinate `1`
that attain at most four distinct dot products with $A$ or $B$.

## Source correspondence

* `main.tex` (`arXiv:2210.04295v1`):
  - `main.tex:567-595`: Lemma 5.1 (`psi`).
  - `main.tex:630-655`: Lemma 6.1 (`dodecahedrn`).
-/

public section

noncomputable section

open Finset Quadrature
open scoped RealInnerProductSpace

namespace Papers.arxiv_2210_04295

/-! ### 1. Euclidean 3-Space Helpers, Golden Ratio Identities, and Symmetries -/

/-- Three-dimensional Euclidean vector `(a, b, c)` in `EuclideanSpace ℝ (Fin 3)`. -/
def euclid3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

/-- Definitional unfolding of `euclid3`. -/
theorem euclid3_def (a b c : ℝ) : euclid3 a b c = WithLp.toLp 2 ![a, b, c] := by rfl

@[simp] theorem euclid3_zero (a b c : ℝ) : euclid3 a b c 0 = a := by rfl
@[simp] theorem euclid3_one (a b c : ℝ) : euclid3 a b c 1 = b := by rfl
@[simp] theorem euclid3_two (a b c : ℝ) : euclid3 a b c 2 = c := by rfl

/-- Sign function mapping `true` to `-1` and `false` to `1`. -/
def icoSgn : Bool → ℝ | true => -1 | false => 1

/-- Definitional unfolding of `icoSgn`. -/
theorem icoSgn_def (b : Bool) : icoSgn b = if b then (-1 : ℝ) else 1 := by cases b <;> rfl

@[simp] theorem icoSgn_true : icoSgn true = -1 := by rfl

@[simp] theorem icoSgn_false : icoSgn false = 1 := by rfl

theorem icoSgn_sq (b : Bool) : icoSgn b ^ 2 = 1 := by cases b <;> norm_num [icoSgn]

theorem icoSgn_xor (a b : Bool) : icoSgn (xor a b) = icoSgn a * icoSgn b := by
  cases a <;> cases b <;> norm_num [icoSgn]

theorem icoSgn_decide_mul_abs (r : ℝ) : icoSgn (decide (r < 0)) * |r| = r := by
  by_cases h : r < 0 <;> simp [h, icoSgn, abs_of_neg, abs_of_nonneg (not_lt.mp h)]

theorem abs_icoSgn (b : Bool) : |icoSgn b| = 1 := by cases b <;> norm_num [icoSgn]

theorem abs_icoSgn_mul (b : Bool) {x : ℝ} (hx : 0 ≤ x) : |icoSgn b * x| = x := by
  cases b <;> simp [icoSgn, abs_of_nonneg hx]

theorem icoSgn_eq_ite (b : Bool) : (if b then (-1 : ℝ) else 1) = icoSgn b := by cases b <;> rfl

theorem fin3_eq (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

theorem fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

theorem icosahedronRawVec_eq_euclid3 (k : Fin 3) (a b : Bool) :
    icosahedronRawVec k a b = match k with
      | 0 => euclid3 0 (icoSgn a) (icoSgn b * phi)
      | 1 => euclid3 (icoSgn a) (icoSgn b * phi) 0
      | 2 => euclid3 (icoSgn b * phi) 0 (icoSgn a) := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    simp only [icosahedronRawVec_eq, icoSgn_eq_ite, euclid3_def]

theorem dodecahedronRawVec_inl_eq_euclid3 (a b c : Bool) :
    dodecahedronRawVec (.inl (a, b, c)) = euclid3 (icoSgn a) (icoSgn b) (icoSgn c) := by
  simp only [dodecahedronRawVec_inl, icoSgn_eq_ite, euclid3_def]

theorem dodecahedronRawVec_inr_eq_euclid3 (k : Fin 3) (a b : Bool) :
    dodecahedronRawVec (.inr (k, a, b)) = match k with
      | 0 => euclid3 0 (icoSgn a * phi) (icoSgn b / phi)
      | 1 => euclid3 (icoSgn a * phi) (icoSgn b / phi) 0
      | 2 => euclid3 (icoSgn b / phi) 0 (icoSgn a * phi) := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    simp only [dodecahedronRawVec_inr, icoSgn_eq_ite, euclid3_def]

theorem euclid3_eq_coords (v : EuclideanSpace ℝ (Fin 3)) : v = euclid3 (v 0) (v 1) (v 2) := by
  ext i; fin_cases i <;> rfl

theorem euclid3_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    euclid3 a₁ b₁ c₁ = euclid3 a₂ b₂ c₂ := by subst ha hb hc; rfl

theorem smul_euclid3 (r a b c : ℝ) : r • euclid3 a b c = euclid3 (r * a) (r * b) (r * c) := by
  ext i; fin_cases i <;> rfl

theorem inner_euclid3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪euclid3 a₁ b₁ c₁, euclid3 a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, euclid3_zero, euclid3_one,
    euclid3_two]; ring

theorem inner_euclid3_icosahedronRawVec (a b c : ℝ) (k : Fin 3) (x y : Bool) :
    ⟪euclid3 a b c, icosahedronRawVec k x y⟫ = match k with
      | 0 => icoSgn x * b + icoSgn y * phi * c
      | 1 => icoSgn x * a + icoSgn y * phi * b
      | 2 => icoSgn y * phi * a + icoSgn x * c := by
  rcases fin3_eq k with rfl | rfl | rfl <;> (rw [icosahedronRawVec_eq_euclid3, inner_euclid3]; ring)

theorem inner_euclid3_dodecahedronRawVec_inl (a b c : ℝ) (x y z : Bool) :
    ⟪euclid3 a b c, dodecahedronRawVec (.inl (x, y, z))⟫ =
      icoSgn x * a + icoSgn y * b + icoSgn z * c := by
  rw [dodecahedronRawVec_inl_eq_euclid3, inner_euclid3]; ring

theorem inner_euclid3_dodecahedronRawVec_inr (a b c : ℝ) (k : Fin 3) (x y : Bool) :
    ⟪euclid3 a b c, dodecahedronRawVec (.inr (k, x, y))⟫ = match k with
      | 0 => icoSgn x * phi * b + icoSgn y / phi * c
      | 1 => icoSgn x * phi * a + icoSgn y / phi * b
      | 2 => icoSgn y / phi * a + icoSgn x * phi * c := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    (rw [dodecahedronRawVec_inr_eq_euclid3, inner_euclid3]; ring)

theorem inv_phi_eq : 1 / phi = phi - 1 := by
  rw [one_div, Real.inv_goldenRatio]; linarith [Real.one_sub_goldenConj]

theorem inv_phi_sq_eq : 1 / phi ^ 2 = 1 - 1 / phi := by
  rw [← one_div_pow, inv_phi_eq]; nlinarith [Real.goldenRatio_sq]

theorem phi_mul_inv_phi : phi * (1 / phi) = 1 :=
  mul_one_div_cancel Real.goldenRatio_ne_zero

theorem phi_mul_inv_phi_sq : phi * (1 / phi ^ 2) = 1 / phi := by
  rw [← one_div_pow, sq, ← mul_assoc, phi_mul_inv_phi, one_mul]

theorem phi_add_inv_phi : phi + 1 / phi = Real.sqrt 5 := by
  rw [inv_phi_eq]; change (1 + Real.sqrt 5) / 2 + ((1 + Real.sqrt 5) / 2 - 1) = Real.sqrt 5; ring

theorem phi_sub_inv_phi : phi - 1 / phi = 1 := by rw [inv_phi_eq]; ring

theorem phi_sq_add_inv_phi_sq : phi ^ 2 + (1 / phi) ^ 2 = 3 := by
  rw [inv_phi_eq]; nlinarith [Real.goldenRatio_sq]

theorem phi_sq_sub_inv_phi_sq : phi ^ 2 - (1 / phi) ^ 2 = Real.sqrt 5 := by
  rw [sq_sub_sq, phi_add_inv_phi, phi_sub_inv_phi, mul_one]

theorem inv_sqrt_five_eq_phi_div : phi / (phi + 2) = 1 / Real.sqrt 5 := by
  have hpos : 0 < phi := Real.goldenRatio_pos; have hpos2 : 0 < phi + 2 := by linarith
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : (phi * Real.sqrt 5) ^ 2 = (phi + 2) ^ 2 := by
    rw [mul_pow, h5]; nlinarith [Real.goldenRatio_sq]
  rw [div_eq_div_iff hpos2.ne' (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  nlinarith [mul_pos hpos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))]

theorem sqrt3_mul_sqrt_phi2 :
    Real.sqrt 3 * Real.sqrt (phi + 2) = Real.sqrt (3 * phi + 6) := by
  rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring

theorem phi_add_one_lt_sqrt : phi + 1 < Real.sqrt (3 * phi + 6) := by
  refine Real.lt_sqrt_of_sq_lt ?_; linarith [Real.goldenRatio_sq]

/-- Cyclic coordinate shift `(v 1, v 2, v 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
def cycR (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  euclid3 (v 1) (v 2) (v 0)

theorem cycR_euclid3 (a b c : ℝ) : cycR (euclid3 a b c) = euclid3 b c a := by
  ext i; fin_cases i <;> rfl

theorem cycR_smul (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : cycR (r • v) = r • cycR v := by
  rw [euclid3_eq_coords v, smul_euclid3, cycR_euclid3, cycR_euclid3, smul_euclid3]

theorem cycR_injective : Function.Injective cycR := fun u v h ↦ by
  ext i; rcases fin3_eq i with rfl | rfl | rfl
  exacts [congrArg (· 2) h, congrArg (· 0) h, congrArg (· 1) h]

theorem inner_cycR (u v : EuclideanSpace ℝ (Fin 3)) : ⟪cycR u, cycR v⟫ = ⟪u, v⟫ := by
  rw [euclid3_eq_coords u, euclid3_eq_coords v, cycR_euclid3, cycR_euclid3, inner_euclid3,
    inner_euclid3]; ring

theorem cycR_icosahedronRawVec (k : Fin 3) (a b : Bool) :
    cycR (icosahedronRawVec k a b) = icosahedronRawVec (k + 1) a b := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    (rw [icosahedronRawVec_eq_euclid3, cycR_euclid3, icosahedronRawVec_eq_euclid3]; rfl)

theorem cycR_dodecahedronRawVec_inl (a b c : Bool) :
    cycR (dodecahedronRawVec (.inl (a, b, c))) = dodecahedronRawVec (.inl (b, c, a)) := by
  rw [dodecahedronRawVec_inl_eq_euclid3, cycR_euclid3, dodecahedronRawVec_inl_eq_euclid3]

theorem cycR_dodecahedronRawVec_inr (k : Fin 3) (a b : Bool) :
    cycR (dodecahedronRawVec (.inr (k, a, b))) = dodecahedronRawVec (.inr (k + 1, a, b)) := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    (rw [dodecahedronRawVec_inr_eq_euclid3, cycR_euclid3, dodecahedronRawVec_inr_eq_euclid3]; rfl)

/-- Coordinate sign-flip reflection on `EuclideanSpace ℝ (Fin 3)`. -/
def flipVec (s : Fin 3 → Bool) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  euclid3 (icoSgn (s 0) * v 0) (icoSgn (s 1) * v 1) (icoSgn (s 2) * v 2)

theorem flipVec_euclid3 (s : Fin 3 → Bool) (a b c : ℝ) :
    flipVec s (euclid3 a b c) =
      euclid3 (icoSgn (s 0) * a) (icoSgn (s 1) * b) (icoSgn (s 2) * c) := by
  rw [flipVec, euclid3_zero, euclid3_one, euclid3_two]

theorem flipVec_invol (s : Fin 3 → Bool) (v : EuclideanSpace ℝ (Fin 3)) :
    flipVec s (flipVec s v) = v := by
  have hs (b : Bool) (x : ℝ) : icoSgn b * (icoSgn b * x) = x := by
    rw [← mul_assoc, ← sq, icoSgn_sq, one_mul]
  rw [euclid3_eq_coords v, flipVec_euclid3, flipVec_euclid3]; exact euclid3_inj (hs _ _) (hs _ _)
    (hs _ _)

theorem flipVec_smul (s : Fin 3 → Bool) (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    flipVec s (r • v) = r • flipVec s v := by
  rw [euclid3_eq_coords v, smul_euclid3, flipVec_euclid3, flipVec_euclid3, smul_euclid3]
  exact euclid3_inj (by ring) (by ring) (by ring)

theorem inner_flipVec_iso (s : Fin 3 → Bool) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪flipVec s u, flipVec s v⟫ = ⟪u, v⟫ := by
  have hs (b : Bool) (x y : ℝ) : (icoSgn b * x) * (icoSgn b * y) = x * y := by
    cases b <;> (dsimp only [icoSgn]; ring)
  rw [euclid3_eq_coords u, euclid3_eq_coords v, flipVec_euclid3, flipVec_euclid3, inner_euclid3,
    inner_euclid3, hs, hs, hs]

/-- Index-level action of sign-flips `s` on icosahedron parameters. -/
def flipIcoIdx (s : Fin 3 → Bool) : Fin 3 × Bool × Bool → Fin 3 × Bool × Bool
  | (0, a, b) => (0, xor a (s 1), xor b (s 2))
  | (1, a, b) => (1, xor a (s 0), xor b (s 1))
  | (2, a, b) => (2, xor a (s 2), xor b (s 0))

@[simp] theorem flipIcoIdx_zero (s : Fin 3 → Bool) (a b : Bool) :
    flipIcoIdx s (0, a, b) = (0, xor a (s 1), xor b (s 2)) := by rfl

@[simp] theorem flipIcoIdx_one (s : Fin 3 → Bool) (a b : Bool) :
    flipIcoIdx s (1, a, b) = (1, xor a (s 0), xor b (s 1)) := by rfl

@[simp] theorem flipIcoIdx_two (s : Fin 3 → Bool) (a b : Bool) :
    flipIcoIdx s (2, a, b) = (2, xor a (s 2), xor b (s 0)) := by rfl

theorem flipIcoIdx_invol (s : Fin 3 → Bool) (p : Fin 3 × Bool × Bool) :
    flipIcoIdx s (flipIcoIdx s p) = p := by
  rcases p with ⟨k, a, b⟩
  rcases fin3_eq k with rfl | rfl | rfl <;> simp

theorem flipVec_icosahedronRawVec (s : Fin 3 → Bool) (p : Fin 3 × Bool × Bool) :
    flipVec s (icosahedronRawVec p.1 p.2.1 p.2.2) =
      icosahedronRawVec (flipIcoIdx s p).1 (flipIcoIdx s p).2.1 (flipIcoIdx s p).2.2 := by
  rcases p with ⟨k, a, b⟩
  rcases fin3_eq k with rfl | rfl | rfl <;>
    (dsimp only [flipIcoIdx]
     rw [icosahedronRawVec_eq_euclid3, flipVec_euclid3, icosahedronRawVec_eq_euclid3,
       icoSgn_xor, icoSgn_xor]
     exact euclid3_inj (by ring) (by ring) (by ring))

/-- Index-level action of sign-flips `s` on dodecahedron parameters. -/
def flipDodIdx (s : Fin 3 → Bool) :
    (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool) →
      (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)
  | .inl (a, b, c) => .inl (xor a (s 0), xor b (s 1), xor c (s 2))
  | .inr (0, a, b) => .inr (0, xor a (s 1), xor b (s 2))
  | .inr (1, a, b) => .inr (1, xor a (s 0), xor b (s 1))
  | .inr (2, a, b) => .inr (2, xor a (s 2), xor b (s 0))

@[simp] theorem flipDodIdx_inl (s : Fin 3 → Bool) (a b c : Bool) :
    flipDodIdx s (.inl (a, b, c)) = .inl (xor a (s 0), xor b (s 1), xor c (s 2)) := by rfl

@[simp] theorem flipDodIdx_inr_zero (s : Fin 3 → Bool) (a b : Bool) :
    flipDodIdx s (.inr (0, a, b)) = .inr (0, xor a (s 1), xor b (s 2)) := by rfl

@[simp] theorem flipDodIdx_inr_one (s : Fin 3 → Bool) (a b : Bool) :
    flipDodIdx s (.inr (1, a, b)) = .inr (1, xor a (s 0), xor b (s 1)) := by rfl

@[simp] theorem flipDodIdx_inr_two (s : Fin 3 → Bool) (a b : Bool) :
    flipDodIdx s (.inr (2, a, b)) = .inr (2, xor a (s 2), xor b (s 0)) := by rfl

theorem flipDodIdx_invol (s : Fin 3 → Bool)
    (p : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) :
    flipDodIdx s (flipDodIdx s p) = p := by
  rcases p with ⟨a, b, c⟩ | ⟨k, a, b⟩
  · simp
  · rcases fin3_eq k with rfl | rfl | rfl <;> simp

theorem flipVec_dodecahedronRawVec (s : Fin 3 → Bool)
    (p : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) :
    flipVec s (dodecahedronRawVec p) = dodecahedronRawVec (flipDodIdx s p) := by
  rcases p with ⟨a, b, c⟩ | ⟨k, a, b⟩
  · rw [dodecahedronRawVec_inl_eq_euclid3, flipVec_euclid3, flipDodIdx,
      dodecahedronRawVec_inl_eq_euclid3, icoSgn_xor, icoSgn_xor, icoSgn_xor]
    exact euclid3_inj (by ring) (by ring) (by ring)
  · rcases fin3_eq k with rfl | rfl | rfl <;>
      (dsimp only [flipDodIdx]
       rw [dodecahedronRawVec_inr_eq_euclid3, flipVec_euclid3, dodecahedronRawVec_inr_eq_euclid3,
         icoSgn_xor, icoSgn_xor]
       exact euclid3_inj (by ring) (by ring) (by ring))

private lemma card_four_lt {a b c d : ℝ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    ({a, b, c, d} : Finset ℝ).card = 4 := by
  rw [card_insert_of_notMem (by simp [h1.ne, (h1.trans h2).ne, (h1.trans (h2.trans h3)).ne]),
    card_insert_of_notMem (by simp [h2.ne, (h2.trans h3).ne]),
    card_insert_of_notMem (by simp [h3.ne]), card_singleton]

private lemma subset_four (S : Finset ℝ) {a b c d : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) : ({a, b, c, d} : Finset ℝ) ⊆ S :=
  fun _ hy ↦ by
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption

private lemma eq_of_card_le_four (S : Finset ℝ) {a b c d : ℝ} (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    4 ≤ S.card ∧ (S.card ≤ 4 → S = {a, b, c, d}) :=
  ⟨card_four_lt h1 h2 h3 ▸ card_le_card (subset_four S ha hb hc hd), fun hle ↦
    (eq_of_subset_of_card_le (subset_four S ha hb hc hd)
      (hle.trans (card_four_lt h1 h2 h3).ge)).symm⟩

private lemma not_card_le_four_of_five (S : Finset ℝ) {a b c d e : ℝ}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) : ¬ S.card ≤ 4 := by
  have hc5 : ({a, b, c, d, e} : Finset ℝ).card = 5 := by
    rw [card_insert_of_notMem (by simp [h1.ne, (h1.trans h2).ne, (h1.trans (h2.trans h3)).ne,
      (h1.trans (h2.trans (h3.trans h4))).ne]), card_four_lt h2 h3 h4]
  have := hc5 ▸ card_le_card (insert_subset_iff.mpr ⟨ha, subset_four S hb hc hd he⟩); omega

/-! ### 2. Raw Sets, Special Sets, and Lemmas 5.1 & 6.1 -/

/-- Unnormalized $12$-point icosahedron vector set $A$ in $\mathbb{R}^3$. -/
def icosahedronRawSet : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Finset.univ.image fun p : Fin 3 × Bool × Bool ↦ icosahedronRawVec p.1 p.2.1 p.2.2

/-- Definitional unfolding of `icosahedronRawSet`. -/
theorem icosahedronRawSet_def : icosahedronRawSet =
    Finset.univ.image fun p : Fin 3 × Bool × Bool ↦ icosahedronRawVec p.1 p.2.1 p.2.2 := by rfl

/-- Unnormalized $20$-point dodecahedron vector set $B$ in $\mathbb{R}^3$. -/
def dodecahedronRawSet : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image dodecahedronRawVec

/-- Definitional unfolding of `dodecahedronRawSet`. -/
theorem dodecahedronRawSet_def :
    dodecahedronRawSet = Finset.univ.image dodecahedronRawVec := by rfl

/-- Cardinality of the unnormalized icosahedron set $A$ is $12$. -/
@[simp]
theorem card_icosahedronRawSet : icosahedronRawSet.card = 12 := by
  rw [icosahedronRawSet_def, card_image_of_injective]
  · simp
  · intro p q hpq
    have hpt : icosahedronPoint p = icosahedronPoint q := by
      ext1; simp only [icosahedronPoint_coe, hpq]
    exact icosahedronPoint_injective hpt

/-- Cardinality of the unnormalized dodecahedron set $B$ is $20$. -/
@[simp]
theorem card_dodecahedronRawSet : dodecahedronRawSet.card = 20 := by
  rw [dodecahedronRawSet_def, card_image_of_injective]
  · simp
  · intro p q hpq
    have hpt : dodecahedronPoint p = dodecahedronPoint q := by
      ext1; simp only [dodecahedronPoint_coe, hpq]
    exact dodecahedronPoint_injective hpt

/-- Special 3-element set
$A_1 = \{(0, 1/\varphi, 1), (1/\varphi, 1, 0), (1, 0, 1/\varphi)\}$. -/
def icosaSpecialA1 : Finset (EuclideanSpace ℝ (Fin 3)) :=
  {euclid3 0 (1 / phi) 1, euclid3 (1 / phi) 1 0, euclid3 1 0 (1 / phi)}

/-- Definitional unfolding of `icosaSpecialA1`. -/
theorem icosaSpecialA1_def : icosaSpecialA1 =
    {euclid3 0 (1 / phi) 1, euclid3 (1 / phi) 1 0, euclid3 1 0 (1 / phi)} := by rfl

@[simp] theorem mem_icosaSpecialA1_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ icosaSpecialA1 ↔
      x = euclid3 0 (1 / phi) 1 ∨ x = euclid3 (1 / phi) 1 0 ∨ x = euclid3 1 0 (1 / phi) := by
  simp only [icosaSpecialA1_def, mem_insert, mem_singleton]

/-- Special 3-element set
$A_2 = \{(0, 1, 1/\varphi^2), (1/\varphi^2, 0, 1), (1, 1/\varphi^2, 0)\}$. -/
def icosaSpecialA2 : Finset (EuclideanSpace ℝ (Fin 3)) :=
  {euclid3 0 1 (1 / phi ^ 2), euclid3 (1 / phi ^ 2) 0 1, euclid3 1 (1 / phi ^ 2) 0}

/-- Definitional unfolding of `icosaSpecialA2`. -/
theorem icosaSpecialA2_def : icosaSpecialA2 =
    {euclid3 0 1 (1 / phi ^ 2), euclid3 (1 / phi ^ 2) 0 1, euclid3 1 (1 / phi ^ 2) 0} := by rfl

@[simp] theorem mem_icosaSpecialA2_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ icosaSpecialA2 ↔
      x = euclid3 0 1 (1 / phi ^ 2) ∨ x = euclid3 (1 / phi ^ 2) 0 1 ∨
        x = euclid3 1 (1 / phi ^ 2) 0 := by
  simp only [icosaSpecialA2_def, mem_insert, mem_singleton]

private lemma cycR_mem_A1_iff (x : EuclideanSpace ℝ (Fin 3)) :
    cycR x ∈ icosaSpecialA1 ↔ x ∈ icosaSpecialA1 := by
  simp only [mem_icosaSpecialA1_iff]
  rw [← cycR_euclid3 1 0 (1 / phi), cycR_injective.eq_iff, ← cycR_euclid3 0 (1 / phi) 1,
    cycR_injective.eq_iff, ← cycR_euclid3 (1 / phi) 1 0, cycR_injective.eq_iff]; tauto

private lemma cycR_mem_A2_iff (x : EuclideanSpace ℝ (Fin 3)) :
    cycR x ∈ icosaSpecialA2 ↔ x ∈ icosaSpecialA2 := by
  simp only [mem_icosaSpecialA2_iff]
  rw [← cycR_euclid3 (1 / phi ^ 2) 0 1, cycR_injective.eq_iff, ← cycR_euclid3 0 1 (1 / phi ^ 2),
    cycR_injective.eq_iff, ← cycR_euclid3 1 (1 / phi ^ 2) 0, cycR_injective.eq_iff]; tauto

private lemma image_cycR_eq {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ y ∈ S, cycR y ∈ S) : S.image cycR = S :=
  eq_of_subset_of_card_le (image_subset_iff.mpr h) (card_image_of_injective S cycR_injective).ge

private lemma image_invol_eq {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hinv : ∀ y, T (T y) = y) (h : ∀ y ∈ S, T y ∈ S) : S.image T = S :=
  Subset.antisymm (image_subset_iff.mpr h) fun y hy ↦ mem_image.mpr ⟨T y, h y hy, hinv y⟩

theorem icosaRaw_image_cycR : icosahedronRawSet.image cycR = icosahedronRawSet :=
  image_cycR_eq fun _ hy ↦ by
    rcases mem_image.mp hy with ⟨⟨k, a, b⟩, -, rfl⟩
    exact mem_image.mpr ⟨(k + 1, a, b), mem_univ _, (cycR_icosahedronRawVec k a b).symm⟩

theorem dodecaRaw_image_cycR : dodecahedronRawSet.image cycR = dodecahedronRawSet :=
  image_cycR_eq fun _ hy ↦ by
    rcases mem_image.mp hy with ⟨⟨a, b, c⟩ | ⟨k, a, b⟩, -, rfl⟩
    · exact mem_image.mpr ⟨.inl (b, c, a), mem_univ _, (cycR_dodecahedronRawVec_inl a b c).symm⟩
    · exact mem_image.mpr ⟨.inr (k + 1, a, b), mem_univ _,
        (cycR_dodecahedronRawVec_inr k a b).symm⟩

theorem icosaRaw_image_flip (s : Fin 3 → Bool) :
    icosahedronRawSet.image (flipVec s) = icosahedronRawSet :=
  image_invol_eq (flipVec_invol s) fun _ hy ↦ by
    rcases mem_image.mp hy with ⟨p, -, rfl⟩
    exact mem_image.mpr ⟨flipIcoIdx s p, mem_univ _, (flipVec_icosahedronRawVec s p).symm⟩

theorem dodecaRaw_image_flip (s : Fin 3 → Bool) :
    dodecahedronRawSet.image (flipVec s) = dodecahedronRawSet :=
  image_invol_eq (flipVec_invol s) fun _ hy ↦ by
    rcases mem_image.mp hy with ⟨p, -, rfl⟩
    exact mem_image.mpr ⟨flipDodIdx s p, mem_univ _, (flipVec_dodecahedronRawVec s p).symm⟩

theorem dot_iso_eq {S : Finset (EuclideanSpace ℝ (Fin 3))}
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : S.image T = S) (hT : ∀ u v, ⟪T u, T v⟫ = ⟪u, v⟫) (x : EuclideanSpace ℝ (Fin 3)) :
    S.image (fun y ↦ ⟪T x, y⟫) = S.image (fun y ↦ ⟪x, y⟫) := by
  conv_lhs => rw [← hS, image_image]
  exact image_congr fun y _ ↦ hT x y

private lemma iM (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) (b₁ b₂ : Bool) (t : ℝ)
    (ht : ⟪x, icosahedronRawVec k b₁ b₂⟫ = t) : t ∈ icosahedronRawSet.image (fun y ↦ ⟪x, y⟫) :=
  ht ▸ mem_image_of_mem _ (mem_image_of_mem _ (mem_univ (k, b₁, b₂)))

private lemma iM1 {b c : ℝ} (k : Fin 3) (x y : Bool) (t : ℝ)
    (h : (match k with
      | 0 => icoSgn x * b + icoSgn y * phi * c
      | 1 => icoSgn x * 1 + icoSgn y * phi * b
      | 2 => icoSgn y * phi * 1 + icoSgn x * c) = t) :
    t ∈ icosahedronRawSet.image fun v ↦ ⟪euclid3 1 b c, v⟫ :=
  iM _ k x y t ((inner_euclid3_icosahedronRawVec 1 b c k x y).trans h)

private lemma dM (x : EuclideanSpace ℝ (Fin 3))
    (p : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) (t : ℝ)
    (ht : ⟪x, dodecahedronRawVec p⟫ = t) : t ∈ dodecahedronRawSet.image (fun y ↦ ⟪x, y⟫) :=
  ht ▸ mem_image_of_mem _ (mem_image_of_mem _ (mem_univ p))

private lemma dMl {b c : ℝ} (x y z : Bool) (t : ℝ)
    (h : icoSgn x * 1 + icoSgn y * b + icoSgn z * c = t) :
    t ∈ dodecahedronRawSet.image fun v ↦ ⟪euclid3 1 b c, v⟫ :=
  dM _ (.inl (x, y, z)) t ((inner_euclid3_dodecahedronRawVec_inl 1 b c x y z).trans h)

private lemma dMr {b c : ℝ} (k : Fin 3) (x y : Bool) (t : ℝ)
    (h : (match k with
      | 0 => icoSgn x * phi * b + icoSgn y / phi * c
      | 1 => icoSgn x * phi * 1 + icoSgn y / phi * b
      | 2 => icoSgn y / phi * 1 + icoSgn x * phi * c) = t) :
    t ∈ dodecahedronRawSet.image fun v ↦ ⟪euclid3 1 b c, v⟫ :=
  dM _ (.inr (k, x, y)) t ((inner_euclid3_dodecahedronRawVec_inr 1 b c k x y).trans h)

private lemma mem_ico_four_eq (x : EuclideanSpace ℝ (Fin 3)) {a b c d : ℝ}
    (ha : a ∈ icosahedronRawSet.image fun y ↦ ⟪x, y⟫)
    (hb : b ∈ icosahedronRawSet.image fun y ↦ ⟪x, y⟫)
    (hc : c ∈ icosahedronRawSet.image fun y ↦ ⟪x, y⟫)
    (hd : d ∈ icosahedronRawSet.image fun y ↦ ⟪x, y⟫)
    (hall : ∀ k b₁ b₂, ⟪x, icosahedronRawVec k b₁ b₂⟫ ∈ ({a, b, c, d} : Finset ℝ)) :
    icosahedronRawSet.image (fun y ↦ ⟪x, y⟫) = {a, b, c, d} := by
  refine Subset.antisymm (fun t ht ↦ ?_) (subset_four _ ha hb hc hd)
  rcases mem_image.mp ht with ⟨_, hy, rfl⟩; rcases mem_image.mp hy with ⟨⟨k, a, b⟩, -, rfl⟩
  exact hall k a b

private lemma ico_A1_cyc {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (hc : S.image cycR = S) {T : Finset ℝ}
    (hb : S.image (fun y ↦ ⟪euclid3 1 0 (1 / phi), y⟫) = T) :
    ∀ ⦃x⦄, x ∈ icosaSpecialA1 → S.image (fun y ↦ ⟪x, y⟫) = T := by
  have hcyc := dot_iso_eq hc inner_cycR; rintro x hx
  rcases (mem_icosaSpecialA1_iff x).mp hx with rfl | rfl | rfl
  · rwa [← hcyc, cycR_euclid3, ← hcyc, cycR_euclid3]
  · rwa [← hcyc, cycR_euclid3]
  · exact hb

private lemma reduce_max_one_cyc (P : EuclideanSpace ℝ (Fin 3) → Prop)
    (hcyc : ∀ v, P (cycR v) ↔ P v)
    (hbase : ∀ b c : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → P (euclid3 1 b c))
    {x : EuclideanSpace ℝ (Fin 3)} (hx0 : ∀ i, 0 ≤ x i)
    (hmax : max (x 0) (max (x 1) (x 2)) = 1) : P x := by
  have h0 : x 0 ≤ 1 := hmax ▸ le_max_left _ _
  have h1 : x 1 ≤ 1 := hmax ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h2 : x 2 ≤ 1 := hmax ▸ (le_max_right _ _).trans (le_max_right _ _)
  rcases max_choice (x 0) (max (x 1) (x 2)) with c0 | c12
  · rw [c0] at hmax; exact (hmax ▸ euclid3_eq_coords x) ▸ hbase _ _ (hx0 1) h1 (hx0 2) h2
  · rcases max_choice (x 1) (x 2) with c1 | c2
    · rw [c12, c1] at hmax; rw [← hcyc x]
      exact (show cycR x = euclid3 1 (x 2) (x 0) by simp only [cycR, hmax]) ▸
        hbase _ _ (hx0 2) h2 (hx0 0) h0
    · rw [c12, c2] at hmax; rw [← hcyc x, ← hcyc (cycR x)]
      exact (show cycR (cycR x) = euclid3 1 (x 0) (x 1) by simp only [cycR, hmax]; rfl) ▸
        hbase _ _ (hx0 0) h0 (hx0 1) h1

/-- Dot-product set of a point in $A_1$ with the unnormalized icosahedron $A$. -/
theorem icosahedronRawSet_dotProducts_of_mem_A1 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ icosaSpecialA1) :
    icosahedronRawSet.image (fun y ↦ ⟪x, y⟫) = {-Real.sqrt 5, -1, 1, Real.sqrt 5} := by
  refine ico_A1_cyc icosaRaw_image_cycR ?_ hx
  have hp := phi_add_inv_phi; have hm := phi_sub_inv_phi; have hmul := phi_mul_inv_phi
  refine mem_ico_four_eq _
    (iM1 2 true true _ (by dsimp only [icoSgn]; linarith))
    (iM1 1 true false _ (by dsimp only [icoSgn]; ring))
    (iM1 1 false false _ (by dsimp only [icoSgn]; ring))
    (iM1 2 false false _ (by dsimp only [icoSgn]; linarith)) fun k b₁ b₂ ↦ ?_
  rcases fin3_eq k with rfl | rfl | rfl
  · have h0 : ⟪euclid3 1 0 (1 / phi), icosahedronRawVec 0 b₁ b₂⟫ = icoSgn b₂ := by
      rw [icosahedronRawVec_eq_euclid3, inner_euclid3]
      linear_combination icoSgn b₂ * hmul
    rw [h0]; cases b₂ <;> simp [icoSgn]
  · have h1 : ⟪euclid3 1 0 (1 / phi), icosahedronRawVec 1 b₁ b₂⟫ = icoSgn b₁ := by
      rw [icosahedronRawVec_eq_euclid3, inner_euclid3]; ring
    rw [h1]; cases b₁ <;> simp [icoSgn]
  · have h2 : ⟪euclid3 1 0 (1 / phi), icosahedronRawVec 2 b₁ b₂⟫ =
        icoSgn b₂ * phi + icoSgn b₁ * (1 / phi) := by
      rw [icosahedronRawVec_eq_euclid3, inner_euclid3]; ring
    rw [h2]; cases b₁ <;> cases b₂ <;> simp only [icoSgn, mem_insert, mem_singleton]
    · right; right; right; linarith
    · right; left; linarith
    · right; right; left; linarith
    · left; linarith

/-- Dot-product set of a point in $A_2$ with the unnormalized icosahedron $A$. -/
theorem icosahedronRawSet_dotProducts_of_mem_A2 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ icosaSpecialA2) :
    icosahedronRawSet.image (fun y ↦ ⟪x, y⟫) =
      {-1 - 1 / phi, -(1 - 1 / phi), 1 - 1 / phi, 1 + 1 / phi} := by
  have hcyc := dot_iso_eq icosaRaw_image_cycR inner_cycR
  suffices hbase : icosahedronRawSet.image (fun y ↦ ⟪euclid3 1 (1 / phi ^ 2) 0, y⟫) =
      {-1 - 1 / phi, -(1 - 1 / phi), 1 - 1 / phi, 1 + 1 / phi} by
    rcases (mem_icosaSpecialA2_iff x).mp hx with rfl | rfl | rfl
    · rwa [← hcyc, cycR_euclid3]
    · rwa [← hcyc, cycR_euclid3, ← hcyc, cycR_euclid3]
    · exact hbase
  have h1 : phi = 1 + 1 / phi := by linarith [phi_sub_inv_phi]
  have h2 := inv_phi_sq_eq; have h3 := phi_mul_inv_phi_sq
  refine mem_ico_four_eq _
    (iM1 1 true true _ (by dsimp only [icoSgn]; linarith))
    (iM1 0 true false _ (by dsimp only [icoSgn]; linarith))
    (iM1 0 false false _ (by dsimp only [icoSgn]; linarith))
    (iM1 1 false false _ (by dsimp only [icoSgn]; linarith)) fun k b₁ b₂ ↦ ?_
  rcases fin3_eq k with rfl | rfl | rfl
  · have hk0 : ⟪euclid3 1 (1 / phi ^ 2) 0, icosahedronRawVec 0 b₁ b₂⟫ =
        icoSgn b₁ * (1 / phi ^ 2) := by
      rw [icosahedronRawVec_eq_euclid3, inner_euclid3]; ring
    rw [hk0]; cases b₁ <;> simp only [icoSgn, mem_insert, mem_singleton]
    · right; right; left; linarith
    · right; left; linarith
  · have hk1 : ⟪euclid3 1 (1 / phi ^ 2) 0, icosahedronRawVec 1 b₁ b₂⟫ =
        icoSgn b₁ + icoSgn b₂ * (1 / phi) := by
      rw [icosahedronRawVec_eq_euclid3, inner_euclid3]
      linear_combination icoSgn b₂ * h3
    rw [hk1]; cases b₁ <;> cases b₂ <;> simp only [icoSgn, mem_insert, mem_singleton]
    · right; right; right; linarith
    · right; right; left; linarith
    · right; left; linarith
    · left; linarith
  · have hk2 : ⟪euclid3 1 (1 / phi ^ 2) 0, icosahedronRawVec 2 b₁ b₂⟫ = icoSgn b₂ * phi := by
      rw [icosahedronRawVec_eq_euclid3, inner_euclid3]; ring
    rw [hk2]; cases b₂ <;> simp only [icoSgn, mem_insert, mem_singleton]
    · right; right; right; linarith
    · left; linarith

/-- Dot-product set of $(1, 1, 1)$ with the unnormalized icosahedron $A$. -/
theorem icosahedronRawSet_dotProducts_one :
    icosahedronRawSet.image (fun y ↦ ⟪euclid3 1 1 1, y⟫) =
      {-1 - phi, -(phi - 1), phi - 1, 1 + phi} := by
  refine mem_ico_four_eq _
    (iM1 0 true true _ (by dsimp only [icoSgn]; ring))
    (iM1 0 false true _ (by dsimp only [icoSgn]; ring))
    (iM1 0 true false _ (by dsimp only [icoSgn]; ring))
    (iM1 0 false false _ (by dsimp only [icoSgn]; ring)) fun k b₁ b₂ ↦ ?_
  rw [show ⟪euclid3 1 1 1, icosahedronRawVec k b₁ b₂⟫ = icoSgn b₁ + icoSgn b₂ * phi by
    rcases fin3_eq k with rfl | rfl | rfl <;> (rw [inner_euclid3_icosahedronRawVec]; ring)]
  cases b₁ <;> cases b₂ <;> simp only [icoSgn, mem_insert, mem_singleton]
  · right; right; right; ring
  · right; left; ring
  · right; right; left; ring
  · left; ring

private lemma icosaRaw_nonneg_base (b c : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    4 ≤ (icosahedronRawSet.image fun y ↦ ⟪euclid3 1 b c, y⟫).card ∧
      ((icosahedronRawSet.image fun y ↦ ⟪euclid3 1 b c, y⟫).card = 4 ↔
        euclid3 1 b c ∈ icosaSpecialA1 ∪ icosaSpecialA2 ∪ {euclid3 1 1 1}) := by
  set S := icosahedronRawSet.image fun y ↦ ⟪euclid3 1 b c, y⟫
  have hp : 1 < phi := Real.one_lt_goldenRatio
  have hmain : 4 ≤ S.card ∧ (S.card ≤ 4 →
      euclid3 1 b c ∈ icosaSpecialA1 ∪ icosaSpecialA2 ∪ {euclid3 1 1 1}) := by
    rcases eq_or_lt_of_le hc0 with rfl | hc_pos
    · have m_np : -phi ∈ S := iM1 2 false true _ (by dsimp only [icoSgn]; ring)
      have m_p : phi ∈ S := iM1 2 false false _ (by dsimp only [icoSgn]; ring)
      rcases eq_or_lt_of_le hb0 with rfl | hb_pos
      · have h5 := not_card_le_four_of_five S (by linarith) (by norm_num) (by norm_num) hp m_np
          (iM1 1 true false (-1) (by simp [icoSgn])) (iM1 0 false false 0 (by simp [icoSgn]))
          (iM1 1 false false 1 (by simp [icoSgn])) m_p
        exact ⟨by omega, fun hle ↦ (h5 hle).elim⟩
      · have hm := eq_of_card_le_four S (by linarith) (by linarith) (by linarith) m_np
          (iM1 0 true false (-b) (by dsimp only [icoSgn]; ring))
          (iM1 0 false false b (by dsimp only [icoSgn]; ring)) m_p
        refine ⟨hm.1, fun hle ↦ ?_⟩
        have hmem : 1 + b * phi ∈ S := iM1 1 false false _ (by dsimp only [icoSgn]; ring)
        rw [hm.2 hle] at hmem; simp only [mem_insert, mem_singleton] at hmem
        have h_eq : 1 + b * phi = phi := by rcases hmem with h | h | h | h <;> nlinarith
        have hsq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
        rw [eq_div_of_mul_eq (pow_ne_zero 2 Real.goldenRatio_ne_zero)
          (by nlinarith : b * phi ^ 2 = 1)]; simp
    · have hm4 := eq_of_card_le_four S (by linarith) (by linarith) (by linarith)
        (iM1 2 true true (-phi - c) (by dsimp only [icoSgn]; ring))
        (iM1 2 false true (-phi + c) (by dsimp only [icoSgn]; ring))
        (iM1 2 true false (phi - c) (by dsimp only [icoSgn]; ring))
        (iM1 2 false false (phi + c) (by dsimp only [icoSgn]; ring))
      refine ⟨hm4.1, fun hle ↦ ?_⟩
      rcases eq_or_lt_of_le hc1 with rfl | hc_lt
      · rcases lt_or_eq_of_le hb1 with hb_lt | rfl
        · exact (not_card_le_four_of_five S (by linarith) (by linarith) (by linarith) (by linarith)
            (iM1 2 true true (-phi - 1) (by dsimp only [icoSgn]; ring))
            (iM1 2 false true (-phi + 1) (by dsimp only [icoSgn]; ring))
            (iM1 2 true false (phi - 1) (by dsimp only [icoSgn]; ring))
            (iM1 0 false false (b + phi) (by dsimp only [icoSgn]; ring))
            (iM1 2 false false (phi + 1) (by dsimp only [icoSgn]; ring)) hle).elim
        · simp
      · have hm1 : 1 - b * phi ∈ S := iM1 1 false true _ (by dsimp only [icoSgn]; ring)
        have hm2 : 1 + b * phi ∈ S := iM1 1 false false _ (by dsimp only [icoSgn]; ring)
        rw [hm4.2 hle] at hm1 hm2; simp only [mem_insert, mem_singleton] at hm1 hm2
        have hb_z : b = 0 := by
          by_contra hb_ne; have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_ne)
          have : 1 - b * phi = phi - c := by rcases hm1 with h | h | h | h <;> nlinarith
          have : 1 + b * phi = phi + c := by rcases hm2 with h | h | h | h <;> nlinarith
          linarith
        rw [hb_z, zero_mul, add_zero] at hm2
        have hc_eq : c = 1 / phi := by
          rw [inv_phi_eq]; rcases hm2 with h | h | h | h <;> linarith
        rw [hb_z, hc_eq]; simp
  refine ⟨hmain.1, ⟨fun h ↦ hmain.2 h.le, fun hx ↦ ?_⟩⟩
  simp only [mem_union, mem_singleton] at hx; dsimp only [S]
  rcases hx with (hx | hx) | hx
  · rw [icosahedronRawSet_dotProducts_of_mem_A1 hx]
    have hs5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact card_four_lt (by linarith) (by norm_num) hs5
  · rw [icosahedronRawSet_dotProducts_of_mem_A2 hx]
    have hlt1 : 1 / phi < 1 := by rw [inv_phi_eq]; linarith [Real.goldenRatio_lt_two]
    have hpos : 0 < 1 / phi := by rw [inv_phi_eq]; linarith
    exact card_four_lt (by linarith) (by linarith) (by linarith)
  · rw [hx, icosahedronRawSet_dotProducts_one]
    exact card_four_lt (by linarith) (by linarith) (by linarith)

/-- **Lemma 5.1** (`\label{psi}`): any non-negative vector in $\mathbb{R}^3$ with maximal
coordinate `1` forms at least four distinct dot products with the unnormalized icosahedron $A$,
with equality iff $x \in A_1 \cup A_2 \cup \{(1, 1, 1)\}$. -/
theorem icosahedron_nonneg_dot_products {x : EuclideanSpace ℝ (Fin 3)} (hx0 : ∀ i, 0 ≤ x i)
    (hmax : max (x 0) (max (x 1) (x 2)) = 1) :
    4 ≤ (icosahedronRawSet.image fun y ↦ ⟪x, y⟫).card ∧
      ((icosahedronRawSet.image fun y ↦ ⟪x, y⟫).card = 4 ↔
        x ∈ icosaSpecialA1 ∪ icosaSpecialA2 ∪ {euclid3 1 1 1}) := by
  refine reduce_max_one_cyc (fun v ↦
      4 ≤ (icosahedronRawSet.image fun y ↦ ⟪v, y⟫).card ∧
        ((icosahedronRawSet.image fun y ↦ ⟪v, y⟫).card = 4 ↔
          v ∈ icosaSpecialA1 ∪ icosaSpecialA2 ∪ {euclid3 1 1 1}))
    (fun v ↦ ?_) icosaRaw_nonneg_base hx0 hmax
  rw [dot_iso_eq icosaRaw_image_cycR inner_cycR, mem_union, mem_union, mem_singleton, mem_union,
    mem_union, mem_singleton, cycR_mem_A1_iff, cycR_mem_A2_iff,
    show cycR v = euclid3 1 1 1 ↔ v = euclid3 1 1 1 from
      ⟨fun h ↦ cycR_injective (h.trans (cycR_euclid3 1 1 1).symm),
       fun h ↦ h ▸ cycR_euclid3 1 1 1⟩]

/-- Dot-product set of a point in $A_1$ with the unnormalized dodecahedron $B$. -/
theorem dodecahedronRawSet_dotProducts_of_mem_A1 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ icosaSpecialA1) :
    dodecahedronRawSet.image (fun y ↦ ⟪x, y⟫) = {-phi, -1 / phi ^ 2, 1 / phi ^ 2, phi} := by
  refine ico_A1_cyc dodecaRaw_image_cycR ?_ hx
  have h1 : 1 + 1 / phi = phi := by linarith [phi_sub_inv_phi]
  have h2 : 1 - 1 / phi = 1 / phi ^ 2 := inv_phi_sq_eq.symm
  have h3 : (1 / phi) * (1 / phi) = 1 / phi ^ 2 := by rw [one_div_mul_one_div, sq]
  have h4 := phi_mul_inv_phi
  refine Subset.antisymm (fun t ht ↦ ?_) (subset_four _
    (dMr 1 true false (-phi) (by dsimp only [icoSgn]; ring))
    (dMl true false false (-1 / phi ^ 2) (by dsimp only [icoSgn]; rw [neg_div]; linarith))
    (dMl false false true (1 / phi ^ 2) (by dsimp only [icoSgn]; linarith))
    (dMr 1 false false phi (by dsimp only [icoSgn]; ring)))
  rcases mem_image.mp ht with ⟨_, hy, rfl⟩
  rcases mem_image.mp hy with ⟨⟨b₁, b₂, b₃⟩ | ⟨k, b₁, b₂⟩, -, rfl⟩
  · have hinl : ⟪euclid3 1 0 (1 / phi), dodecahedronRawVec (.inl (b₁, b₂, b₃))⟫ =
        icoSgn b₁ + icoSgn b₃ * (1 / phi) := by
      rw [dodecahedronRawVec_inl_eq_euclid3, inner_euclid3]; ring
    rw [hinl]; cases b₁ <;> cases b₃ <;> simp only [icoSgn, mem_insert, mem_singleton]
    · right; right; right; linarith
    · right; right; left; linarith
    · right; left; rw [neg_div]; linarith
    · left; linarith
  · rcases fin3_eq k with rfl | rfl | rfl
    · have hk0 : ⟪euclid3 1 0 (1 / phi), dodecahedronRawVec (.inr (0, b₁, b₂))⟫ =
          icoSgn b₂ * (1 / phi ^ 2) := by
        rw [dodecahedronRawVec_inr_eq_euclid3, inner_euclid3]
        linear_combination icoSgn b₂ * h3
      rw [hk0]; cases b₂ <;> simp only [icoSgn, mem_insert, mem_singleton]
      · right; right; left; linarith
      · right; left; rw [neg_div]; linarith
    · have hk1 : ⟪euclid3 1 0 (1 / phi), dodecahedronRawVec (.inr (1, b₁, b₂))⟫ =
          icoSgn b₁ * phi := by
        rw [dodecahedronRawVec_inr_eq_euclid3, inner_euclid3]; ring
      rw [hk1]; cases b₁ <;> simp only [icoSgn, mem_insert, mem_singleton]
      · right; right; right; linarith
      · left; linarith
    · have hk2 : ⟪euclid3 1 0 (1 / phi), dodecahedronRawVec (.inr (2, b₁, b₂))⟫ =
          icoSgn b₂ * (1 / phi) + icoSgn b₁ := by
        rw [dodecahedronRawVec_inr_eq_euclid3, inner_euclid3]
        linear_combination icoSgn b₁ * h4
      rw [hk2]; cases b₁ <;> cases b₂ <;> simp only [icoSgn, mem_insert, mem_singleton]
      · right; right; right; linarith
      · right; right; left; linarith
      · right; left; rw [neg_div]; linarith
      · left; linarith

private lemma dodecaRaw_nonneg_base (b c : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    4 ≤ (dodecahedronRawSet.image fun y ↦ ⟪euclid3 1 b c, y⟫).card ∧
      ((dodecahedronRawSet.image fun y ↦ ⟪euclid3 1 b c, y⟫).card = 4 ↔
        euclid3 1 b c ∈ icosaSpecialA1) := by
  set S := dodecahedronRawSet.image fun y ↦ ⟪euclid3 1 b c, y⟫
  have hp : 1 < phi := Real.one_lt_goldenRatio; have hp_pos : 0 < phi := Real.goldenRatio_pos
  have hlt2 : phi < 2 := Real.goldenRatio_lt_two
  have hinv_lt : 1 / phi < 1 := by rw [inv_phi_eq]; linarith
  have hmain : 4 ≤ S.card ∧ (S.card ≤ 4 → euclid3 1 b c ∈ icosaSpecialA1) := by
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · have mp : phi ∈ S := dMr 1 false false _ (by dsimp only [icoSgn]; ring)
      have mnp : -phi ∈ S := dMr 1 true false _ (by dsimp only [icoSgn]; ring)
      rcases eq_or_lt_of_le hc0 with rfl | hc_pos
      · have hinv_pos : 0 < 1 / phi := by rw [inv_phi_eq]; linarith
        have h5 := not_card_le_four_of_five S (by linarith) (by linarith) (by linarith)
          (by linarith) mnp (dMl true false true (-1) (by dsimp only [icoSgn]; ring))
          (dMr 2 false true (-(1 / phi)) (by dsimp only [icoSgn]; ring))
          (dMr 2 false false (1 / phi) (by dsimp only [icoSgn]; ring))
          (dMl false false false 1 (by dsimp only [icoSgn]; ring))
        exact ⟨by omega, fun hle ↦ (h5 hle).elim⟩
      · rcases eq_or_lt_of_le hc1 with rfl | hc_lt
        · have h5 := not_card_le_four_of_five S (by linarith) (by linarith) (by linarith)
            (by linarith) (dMl true false true (-2) (by dsimp only [icoSgn]; ring)) mnp
            (dMl false false true 0 (by dsimp only [icoSgn]; ring)) mp
            (dMl false false false 2 (by dsimp only [icoSgn]; ring))
          exact ⟨by omega, fun hle ↦ (h5 hle).elim⟩
        · have hm := eq_of_card_le_four S (by linarith) (by linarith) (by linarith)
            (dMl true false true (-1 - c) (by dsimp only [icoSgn]; ring))
            (dMl true false false (-1 + c) (by dsimp only [icoSgn]; ring))
            (dMl false false true (1 - c) (by dsimp only [icoSgn]; ring))
            (dMl false false false (1 + c) (by dsimp only [icoSgn]; ring))
          refine ⟨hm.1, fun hle ↦ ?_⟩
          rw [hm.2 hle] at mp; simp only [mem_insert, mem_singleton] at mp
          have hceq : c = 1 / phi := by rw [inv_phi_eq]; rcases mp with h | h | h | h <;> linarith
          rw [hceq]; simp
    · suffices hnot : ¬ S.card ≤ 4 from ⟨by omega, fun hle ↦ (hnot hle).elim⟩
      intro hle
      have hb_div_pos : 0 < b / phi := div_pos hb_pos hp_pos
      have hb_div_lt : b / phi < phi := by
        rw [div_lt_iff₀ hp_pos]; nlinarith [Real.goldenRatio_sq]
      have hS := (eq_of_card_le_four S (by linarith) (by linarith) (by linarith)
        (dMr 1 true true (-phi - b / phi) (by dsimp only [icoSgn]; ring))
        (dMr 1 true false (-phi + b / phi) (by dsimp only [icoSgn]; ring))
        (dMr 1 false true (phi - b / phi) (by dsimp only [icoSgn]; ring))
        (dMr 1 false false (phi + b / phi) (by dsimp only [icoSgn]; ring))).2 hle
      have hm : 1 / phi - c * phi ∈ S := dMr 2 true false _ (by dsimp only [icoSgn]; ring)
      rw [hS] at hm; simp only [mem_insert, mem_singleton] at hm
      have h_eq : -phi + b / phi = 1 / phi - c * phi := by
        have h1 : c * phi ≤ phi := mul_le_of_le_one_left hp_pos.le hc1
        have h2 : b / phi ≤ 1 / phi := div_le_div_of_nonneg_right hb1 hp_pos.le
        have h3 := inv_phi_eq; have h4 : 0 ≤ c * phi := mul_nonneg hc0 hp_pos.le
        rcases hm with h | h | h | h <;> first | exact h.symm | (exfalso; linarith)
      have h01 : 0 ≤ (1 - b) / phi := div_nonneg (by linarith) hp_pos.le
      have h02 : 0 ≤ (1 - c) * phi := mul_nonneg (by linarith) hp_pos.le
      have hsum : (1 - b) / phi + (1 - c) * phi = 0 := by
        rw [sub_div]; linarith [phi_sub_inv_phi]
      have hb1' : b = 1 := by have h := div_mul_cancel₀ (1 - b) hp_pos.ne'; nlinarith
      have hc1' : c = 1 := by nlinarith
      subst hb1' hc1'
      have hs5_gt : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hs5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact not_card_le_four_of_five S (by linarith) (by linarith) (by norm_num) (by linarith)
        (dMl true true true (-3) (by dsimp only [icoSgn]; ring))
        (dMr 0 true true (-Real.sqrt 5)
          (by dsimp only [icoSgn]; rw [neg_div]; linarith [phi_add_inv_phi]))
        (dMl true false true (-1) (by dsimp only [icoSgn]; ring))
        (dMl false true false 1 (by dsimp only [icoSgn]; ring))
        (dMr 0 false false (Real.sqrt 5) (by dsimp only [icoSgn]; linarith [phi_add_inv_phi])) hle
  refine ⟨hmain.1, ⟨fun h ↦ hmain.2 h.le, fun hx ↦ ?_⟩⟩
  dsimp only [S]; rw [dodecahedronRawSet_dotProducts_of_mem_A1 hx]
  have hinv2_pos : 0 < 1 / phi ^ 2 := by rw [inv_phi_sq_eq, inv_phi_eq]; linarith
  have hinv2_lt : 1 / phi ^ 2 < phi := by rw [inv_phi_sq_eq, inv_phi_eq]; linarith
  rw [show -1 / phi ^ 2 = -(1 / phi ^ 2) by rw [neg_div]]
  exact card_four_lt (by linarith) (by linarith) (by linarith)

/-- **Lemma 6.1** (`\label{dodecahedrn}`): any non-negative vector in $\mathbb{R}^3$ with maximal
coordinate `1` forms at least four distinct dot products with the unnormalized dodecahedron $B$,
with equality iff $x \in A_1$. -/
theorem dodecahedron_nonneg_dot_products {x : EuclideanSpace ℝ (Fin 3)} (hx0 : ∀ i, 0 ≤ x i)
    (hmax : max (x 0) (max (x 1) (x 2)) = 1) :
    4 ≤ (dodecahedronRawSet.image fun y ↦ ⟪x, y⟫).card ∧
      ((dodecahedronRawSet.image fun y ↦ ⟪x, y⟫).card = 4 ↔ x ∈ icosaSpecialA1) := by
  refine reduce_max_one_cyc (fun v ↦
      4 ≤ (dodecahedronRawSet.image fun y ↦ ⟪v, y⟫).card ∧
        ((dodecahedronRawSet.image fun y ↦ ⟪v, y⟫).card = 4 ↔ v ∈ icosaSpecialA1))
    (fun v ↦ ?_) dodecaRaw_nonneg_base hx0 hmax
  rw [dot_iso_eq dodecaRaw_image_cycR inner_cycR, cycR_mem_A1_iff]

end Papers.arxiv_2210_04295
