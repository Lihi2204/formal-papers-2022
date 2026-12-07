module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2201_00582.TwoStateSpectral
public import Papers.arxiv_2201_00582.CombinatorialMGF

/-!
# Two-State Markov Chain Model: Graph-Combinatorial Decomposition

Formalizes the finite-time graph-combinatorial decomposition of the two-state Markov chain
moment generating function into cycles `Z_{2,n}^{Cycles}(s)` and open paths `Z_{2,n}^{Paths}(s)`,
including the exact binomial walk counts, the `1 × 1` deleted Laplacian minor `det(L_0) = t_{12}`
from the general multigraph theory, and equivalence with `twoStateSpectralMGF`.

## Main declarations

* `Papers.arxiv_2201_00582.twoStateCyclesMGF`: explicit cycle contribution
  `Z_{2,n}^{\mathrm{Cycles}}(s)`.
* `Papers.arxiv_2201_00582.twoStatePathsMGF`: explicit path contribution
  `Z_{2,n}^{\mathrm{Paths}}(s)`.
* `Papers.arxiv_2201_00582.twoStatePathsMGF_eq_div`: `(p q e^s)^{t_{12}} / q` form for `q ≠ 0`.
* `Papers.arxiv_2201_00582.twoState_det_inLaplacian`: evaluation of the `(0, 0)`-deleted
  incoming Laplacian determinant `det(L_0) = T 0 1` on `Fin 2`.
* `Papers.arxiv_2201_00582.twoStateCyclesMGF_eq_sum_cycles`,
  `Papers.arxiv_2201_00582.twoStatePathsMGF_eq_sum_paths`,
  `Papers.arxiv_2201_00582.twoStateCyclesMGF_add_twoStatePathsMGF_eq_trajMGF`,
  `Papers.arxiv_2201_00582.twoStateCyclesMGF_add_twoStatePathsMGF_eq_spectral`: exact
  agreement of the cycle + path sum with `trajMGF` and `twoStateSpectralMGF`.

## Source correspondence

* `arXiv:2201.00582v2` (`Main_Combinatorial.tex`), Section 4.2: `eq:2StateCycles`,
  `eq:2StatePaths`, and line 501.
-/

namespace Papers.arxiv_2201_00582

open Finset Matrix Real

@[expose] public section

section CombinatorialApproach

/-- Graph-combinatorial cycle contribution `Z_{2,n}^{\mathrm{Cycles}}(s)` to the finite-time
moment generating function, summing over trajectories starting and ending at `0`. -/
noncomputable def twoStateCyclesMGF (p q s : ℝ) (n : ℕ) : ℝ :=
  (1 - p) ^ n +
    ∑ t₁₁ ∈ Finset.range (n + 1), ∑ t₁₂ ∈ Finset.Icc 1 n, ∑ t₂₂ ∈ Finset.range (n + 1),
      if t₁₁ + 2 * t₁₂ + t₂₂ = n then
        (p * q * Real.exp s) ^ t₁₂ * (1 - p) ^ t₁₁ * (1 - q) ^ t₂₂ *
          (Nat.choose (t₁₁ + t₁₂) t₁₁ : ℝ) * (Nat.choose (t₂₂ + t₁₂ - 1) t₂₂ : ℝ)
      else 0

theorem twoStateCyclesMGF_def (p q s : ℝ) (n : ℕ) :
    twoStateCyclesMGF p q s n =
      (1 - p) ^ n +
        ∑ t₁₁ ∈ Finset.range (n + 1), ∑ t₁₂ ∈ Finset.Icc 1 n, ∑ t₂₂ ∈ Finset.range (n + 1),
          if t₁₁ + 2 * t₁₂ + t₂₂ = n then
            (p * q * Real.exp s) ^ t₁₂ * (1 - p) ^ t₁₁ * (1 - q) ^ t₂₂ *
              (Nat.choose (t₁₁ + t₁₂) t₁₁ : ℝ) * (Nat.choose (t₂₂ + t₁₂ - 1) t₂₂ : ℝ)
          else 0 :=
  rfl

/-- Graph-combinatorial path contribution `Z_{2,n}^{\mathrm{Paths}}(s)` to the finite-time
moment generating function, summing over trajectories starting at `0` and ending at `1`. -/
noncomputable def twoStatePathsMGF (p q s : ℝ) (n : ℕ) : ℝ :=
  ∑ t₁₁ ∈ Finset.range (n + 1), ∑ t₁₂ ∈ Finset.Icc 1 n, ∑ t₂₂ ∈ Finset.range (n + 1),
    if t₁₁ + 2 * t₁₂ + t₂₂ - 1 = n then
      p * Real.exp s * (p * q * Real.exp s) ^ (t₁₂ - 1) * (1 - p) ^ t₁₁ * (1 - q) ^ t₂₂ *
        (Nat.choose (t₁₁ + t₁₂ - 1) t₁₁ : ℝ) * (Nat.choose (t₂₂ + t₁₂ - 1) t₂₂ : ℝ)
    else 0

theorem twoStatePathsMGF_def (p q s : ℝ) (n : ℕ) :
    twoStatePathsMGF p q s n =
      ∑ t₁₁ ∈ Finset.range (n + 1), ∑ t₁₂ ∈ Finset.Icc 1 n, ∑ t₂₂ ∈ Finset.range (n + 1),
        if t₁₁ + 2 * t₁₂ + t₂₂ - 1 = n then
          p * Real.exp s * (p * q * Real.exp s) ^ (t₁₂ - 1) * (1 - p) ^ t₁₁ * (1 - q) ^ t₂₂ *
            (Nat.choose (t₁₁ + t₁₂ - 1) t₁₁ : ℝ) * (Nat.choose (t₂₂ + t₁₂ - 1) t₂₂ : ℝ)
        else 0 :=
  rfl

/-- For `q ≠ 0`, `twoStatePathsMGF p q s n` equals the `(p q e^s)^{t₁₂} / q` sum over
edge-count configurations. -/
theorem twoStatePathsMGF_eq_div {p q : ℝ} (hq : q ≠ 0) (s : ℝ) (n : ℕ) :
    twoStatePathsMGF p q s n =
      ∑ t₁₁ ∈ Finset.range (n + 1), ∑ t₁₂ ∈ Finset.Icc 1 n, ∑ t₂₂ ∈ Finset.range (n + 1),
        if t₁₁ + 2 * t₁₂ + t₂₂ - 1 = n then
          ((p * q * Real.exp s) ^ t₁₂ / q) * (1 - p) ^ t₁₁ * (1 - q) ^ t₂₂ *
            (Nat.choose (t₁₁ + t₁₂ - 1) t₁₁ : ℝ) * (Nat.choose (t₂₂ + t₁₂ - 1) t₂₂ : ℝ)
        else 0 := by
  rw [twoStatePathsMGF_def]
  refine Finset.sum_congr rfl fun t₁₁ _ ↦ Finset.sum_congr rfl fun t₁₂ ht₁₂ ↦
    Finset.sum_congr rfl fun t₂₂ _ ↦ ?_
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp ht₁₂).1
    simp only [Nat.add_sub_cancel_left]
    rw [show (p * q * Real.exp s) ^ (1 + m) / q = p * Real.exp s * (p * q * Real.exp s) ^ m by
      rw [pow_add, pow_one]; field_simp [hq]]
  · rfl

/-- On `Fin 2`, the `(0, 0)`-deleted principal minor of `countMultigraph T`'s incoming Laplacian
equals `T 0 1`. -/
theorem twoState_det_inLaplacian (T : Matrix (Fin 2) (Fin 2) ℕ) :
    (((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1) (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)).det =
      (T 0 1 : ℤ) := by
  let heqv : {v : Fin 2 // v ≠ 0} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨1, one_ne_zero⟩
      left_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> [exact absurd rfl hv; rfl]
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_submatrix_equiv_self heqv.symm]
  have h11 : (Matrix.submatrix ((Matrix.submatrix
        ((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ)))
        (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1) (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)))
      heqv.symm heqv.symm) () () = (T 0 1 : ℤ) := by
    simp only [Matrix.submatrix_apply]
    dsimp [heqv]
    rw [countMultigraph_inLaplacianMatrix_apply]
    simp only [↓reduceIte, Fin.sum_univ_two]
    ring
  rw [Matrix.det_unique, h11]

private lemma jumpCount_snoc {n : ℕ} (X' : Fin (n + 1) → Fin 2) (y i j : Fin 2) :
    jumpCount (Fin.snoc X' y) i j =
      jumpCount X' i j + (if X' (Fin.last n) = i ∧ y = j then 1 else 0) := by
  simp only [jumpCount_apply, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have h1 : @Fin.snoc (n + 1) (fun _ ↦ Fin 2) X' y ℓ.castSucc.castSucc = X' ℓ.castSucc :=
      @Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2) y X' ℓ.castSucc
    have h2 : @Fin.snoc (n + 1) (fun _ ↦ Fin 2) X' y ℓ.castSucc.succ = X' ℓ.succ := by
      rw [← Fin.castSucc_succ]
      exact @Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2) y X' ℓ.succ
    rw [h1, h2]
  · have hl : @Fin.snoc (n + 1) (fun _ ↦ Fin 2) X' y (Fin.last n).castSucc = X' (Fin.last n) :=
      @Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2) y X' (Fin.last n)
    have hr : @Fin.snoc (n + 1) (fun _ ↦ Fin 2) X' y (Fin.last n).succ = y := by
      rw [Fin.succ_last]
      exact @Fin.snoc_last (n + 1) (fun _ ↦ Fin 2) y X'
    rw [hl, hr]

private def twoStateEndpointCard (n : ℕ) (endSt : Fin 2) (a k b : ℕ) : ℕ :=
  (Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦
    X 0 = 0 ∧ X (Fin.last n) = endSt ∧
    jumpCount X 0 0 = a ∧ jumpCount X 0 1 = k ∧ jumpCount X 1 1 = b).card

private lemma twoStateEndpointCard_succ_split (n : ℕ) (endSt : Fin 2) (a k b : ℕ) :
    twoStateEndpointCard (n + 1) endSt a k b =
      (Finset.univ.filter fun X' : Fin (n + 1) → Fin 2 ↦
        X' 0 = 0 ∧ X' (Fin.last n) = 0 ∧
        jumpCount (Fin.snoc X' endSt) 0 0 = a ∧
        jumpCount (Fin.snoc X' endSt) 0 1 = k ∧
        jumpCount (Fin.snoc X' endSt) 1 1 = b).card +
      (Finset.univ.filter fun X' : Fin (n + 1) → Fin 2 ↦
        X' 0 = 0 ∧ X' (Fin.last n) = 1 ∧
        jumpCount (Fin.snoc X' endSt) 0 0 = a ∧
        jumpCount (Fin.snoc X' endSt) 0 1 = k ∧
        jumpCount (Fin.snoc X' endSt) 1 1 = b).card := by
  let S := Finset.univ.filter fun X' : Fin (n + 1) → Fin 2 ↦
    X' 0 = 0 ∧ jumpCount (Fin.snoc X' endSt) 0 0 = a ∧
    jumpCount (Fin.snoc X' endSt) 0 1 = k ∧ jumpCount (Fin.snoc X' endSt) 1 1 = b
  have hbij : twoStateEndpointCard (n + 1) endSt a k b = S.card := by
    rw [twoStateEndpointCard]
    refine Finset.card_nbij (fun X i ↦ X i.castSucc) (fun X hX ↦ ?_)
      (fun X₁ hX₁ X₂ hX₂ h ↦ ?_) (fun X' hX' ↦ ?_)
    · rcases Finset.mem_filter.mp hX with ⟨-, h0, hlast, ha, hk, hb⟩
      have hsnoc : @Fin.snoc (n + 1) (fun _ ↦ Fin 2)
          (fun i : Fin (n + 1) ↦ X i.castSucc) endSt = X := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact ((@Fin.snoc_last (n + 1) (fun _ ↦ Fin 2) _ _).trans hlast.symm) ▸ rfl
        · exact (@Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2) _ _ j) ▸ rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, ?_⟩
      rw [hsnoc]; exact ⟨ha, hk, hb⟩
    · rcases Finset.mem_filter.mp hX₁ with ⟨-, _, hlast₁, _⟩
      rcases Finset.mem_filter.mp hX₂ with ⟨-, _, hlast₂, _⟩
      refine funext fun i ↦ Fin.lastCases (hlast₁.trans hlast₂.symm) (fun j ↦ congrFun h j) i
    · refine ⟨@Fin.snoc (n + 1) (fun _ ↦ Fin 2) X' endSt, ?_,
        funext fun i ↦ @Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2) endSt X' i⟩
      rcases Finset.mem_filter.mp hX' with ⟨-, h0, ha, hk, hb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (@Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2) endSt X' 0).trans h0,
        @Fin.snoc_last (n + 1) (fun _ ↦ Fin 2) endSt X', ha, hk, hb⟩
  have hsplit : S = S.filter (fun X' ↦ X' (Fin.last n) = 0) ∪
      S.filter (fun X' ↦ X' (Fin.last n) = 1) := by
    ext X'
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hX'
      have h2 : X' (Fin.last n) = 0 ∨ X' (Fin.last n) = 1 := by
        generalize X' (Fin.last n) = u
        fin_cases u <;> simp
      rcases h2 with h | h
      · exact Or.inl ⟨hX', h⟩
      · exact Or.inr ⟨hX', h⟩
    · rintro (⟨hX', _⟩ | ⟨hX', _⟩) <;> exact hX'
  have hdisj : Disjoint (S.filter fun X' ↦ X' (Fin.last n) = 0)
      (S.filter fun X' ↦ X' (Fin.last n) = 1) := by
    refine Finset.disjoint_left.mpr fun X' h1 h2 ↦ ?_
    simp only [Finset.mem_filter] at h1 h2
    exact zero_ne_one (h1.2.symm.trans h2.2)
  rw [hbij, hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · congr 1; ext X'; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  · congr 1; ext X'; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma twoStateCard_succ_zero (n a k b : ℕ) :
    twoStateEndpointCard (n + 1) 0 a k b =
      (if 0 < a then twoStateEndpointCard n 0 (a - 1) k b else 0) +
        twoStateEndpointCard n 1 a k b := by
  rw [twoStateEndpointCard_succ_split]
  congr 1
  · by_cases ha : 0 < a
    · simp only [ha, ↓reduceIte, twoStateEndpointCard]
      refine congrArg Finset.card (Finset.filter_congr fun X' _ ↦ ?_)
      have hj (hlast : X' (Fin.last n) = 0) :
          jumpCount (Fin.snoc X' 0) 0 0 = jumpCount X' 0 0 + 1 ∧
          jumpCount (Fin.snoc X' 0) 0 1 = jumpCount X' 0 1 ∧
          jumpCount (Fin.snoc X' 0) 1 1 = jumpCount X' 1 1 := by
        refine ⟨?_, ?_, ?_⟩
        · rw [jumpCount_snoc, hlast]; simp
        · rw [jumpCount_snoc, hlast]; simp
        · rw [jumpCount_snoc, hlast]; simp
      exact ⟨fun ⟨h0, hlast, h00, h01, h11⟩ ↦ let ⟨e0, e1, e2⟩ := hj hlast;
          ⟨h0, hlast, by omega, by omega, by omega⟩,
        fun ⟨h0, hlast, h00, h01, h11⟩ ↦ let ⟨e0, e1, e2⟩ := hj hlast;
          ⟨h0, hlast, by omega, by omega, by omega⟩⟩
    · simp only [ha, ↓reduceIte]
      refine Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun X' _ ⟨_, hlast, h00, _⟩ ↦ ?_)
      rw [jumpCount_snoc, hlast] at h00; simp at h00; omega
  · simp only [twoStateEndpointCard]
    refine congrArg Finset.card (Finset.filter_congr fun X' _ ↦ ?_)
    have hj (hlast : X' (Fin.last n) = 1) :
        jumpCount (Fin.snoc X' 0) 0 0 = jumpCount X' 0 0 ∧
        jumpCount (Fin.snoc X' 0) 0 1 = jumpCount X' 0 1 ∧
        jumpCount (Fin.snoc X' 0) 1 1 = jumpCount X' 1 1 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [jumpCount_snoc, hlast]; simp
      · rw [jumpCount_snoc, hlast]; simp
      · rw [jumpCount_snoc, hlast]; simp
    exact ⟨fun ⟨h0, hlast, h00, h01, h11⟩ ↦ let ⟨e0, e1, e2⟩ := hj hlast;
        ⟨h0, hlast, by omega, by omega, by omega⟩,
      fun ⟨h0, hlast, h00, h01, h11⟩ ↦ let ⟨e0, e1, e2⟩ := hj hlast;
        ⟨h0, hlast, by omega, by omega, by omega⟩⟩

private lemma twoStateCard_succ_one (n a k b : ℕ) :
    twoStateEndpointCard (n + 1) 1 a k b =
      (if 0 < k then twoStateEndpointCard n 0 a (k - 1) b else 0) +
        (if 0 < b then twoStateEndpointCard n 1 a k (b - 1) else 0) := by
  rw [twoStateEndpointCard_succ_split]
  congr 1
  · by_cases hk : 0 < k
    · simp only [hk, ↓reduceIte, twoStateEndpointCard]
      refine congrArg Finset.card (Finset.filter_congr fun X' _ ↦ ?_)
      have hj (hlast : X' (Fin.last n) = 0) :
          jumpCount (Fin.snoc X' 1) 0 0 = jumpCount X' 0 0 ∧
          jumpCount (Fin.snoc X' 1) 0 1 = jumpCount X' 0 1 + 1 ∧
          jumpCount (Fin.snoc X' 1) 1 1 = jumpCount X' 1 1 := by
        refine ⟨?_, ?_, ?_⟩
        · rw [jumpCount_snoc, hlast]; simp
        · rw [jumpCount_snoc, hlast]; simp
        · rw [jumpCount_snoc, hlast]; simp
      exact ⟨fun ⟨h0, hlast, h00, h01, h11⟩ ↦ let ⟨e0, e1, e2⟩ := hj hlast;
          ⟨h0, hlast, by omega, by omega, by omega⟩,
        fun ⟨h0, hlast, h00, h01, h11⟩ ↦ let ⟨e0, e1, e2⟩ := hj hlast;
          ⟨h0, hlast, by omega, by omega, by omega⟩⟩
    · simp only [hk, ↓reduceIte]
      refine Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun X' _ ⟨_, hlast, _, h01, _⟩ ↦ ?_)
      rw [jumpCount_snoc, hlast] at h01; simp at h01; omega
  · by_cases hb : 0 < b
    · simp only [hb, ↓reduceIte, twoStateEndpointCard]
      refine congrArg Finset.card (Finset.filter_congr fun X' _ ↦ ?_)
      have hj (hlast : X' (Fin.last n) = 1) :
          jumpCount (Fin.snoc X' 1) 0 0 = jumpCount X' 0 0 ∧
          jumpCount (Fin.snoc X' 1) 0 1 = jumpCount X' 0 1 ∧
          jumpCount (Fin.snoc X' 1) 1 1 = jumpCount X' 1 1 + 1 := by
        refine ⟨?_, ?_, ?_⟩
        · rw [jumpCount_snoc, hlast]; simp
        · rw [jumpCount_snoc, hlast]; simp
        · rw [jumpCount_snoc, hlast]; simp
      exact ⟨fun ⟨h0, hlast, h00, h01, h11⟩ ↦ let ⟨e0, e1, e2⟩ := hj hlast;
          ⟨h0, hlast, by omega, by omega, by omega⟩,
        fun ⟨h0, hlast, h00, h01, h11⟩ ↦ let ⟨e0, e1, e2⟩ := hj hlast;
          ⟨h0, hlast, by omega, by omega, by omega⟩⟩
    · simp only [hb, ↓reduceIte]
      refine Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun X' _ ⟨_, hlast, _, _, h11⟩ ↦ ?_)
      rw [jumpCount_snoc, hlast] at h11; simp at h11; omega

private lemma twoStateCard_closed_form (n : ℕ) :
    ∀ a k b : ℕ,
      twoStateEndpointCard n 0 a k b =
        (if a + 2 * k + b = n then
          (if k = 0 then (if b = 0 then 1 else 0)
           else Nat.choose (a + k) a * Nat.choose (b + k - 1) b)
         else 0) ∧
      twoStateEndpointCard n 1 a k b =
        (if 1 ≤ k ∧ a + 2 * k + b - 1 = n then
          Nat.choose (a + k - 1) a * Nat.choose (b + k - 1) b
         else 0) := by
  induction n with
  | zero =>
    intro a k b; constructor
    · simp only [twoStateEndpointCard]
      have hsub :
          (Finset.univ.filter fun X : Fin 1 → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last 0) = 0 ∧
            jumpCount X 0 0 = a ∧ jumpCount X 0 1 = k ∧ jumpCount X 1 1 = b) =
          if a = 0 ∧ k = 0 ∧ b = 0 then {fun _ ↦ 0} else ∅ := by
        ext X
        have hX0 : X = fun _ ↦ X 0 := funext fun x ↦ by fin_cases x; rfl
        split_ifs with h0
        · rcases h0 with ⟨rfl, rfl, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨h0, _⟩ ↦ hX0.trans (congrArg (fun c _ ↦ c) h0),
            fun h ↦ ⟨congrFun h 0, congrFun h 0, by simp [h, jumpCount_apply],
              by simp [h, jumpCount_apply], by simp [h, jumpCount_apply]⟩⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, ha, hk, hb⟩
          simp only [jumpCount_apply, Finset.univ_eq_empty, Finset.filter_empty,
            Finset.card_empty] at ha hk hb
          exact h0 ⟨ha.symm, hk.symm, hb.symm⟩
      rw [hsub]
      by_cases h0 : a = 0 ∧ k = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl, rfl⟩; simp
      · simp only [h0, ↓reduceIte, Finset.card_empty]; split_ifs <;> omega
    · simp only [twoStateEndpointCard]
      have hemp :
          (Finset.univ.filter fun X : Fin 1 → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last 0) = 1 ∧
            jumpCount X 0 0 = a ∧ jumpCount X 0 1 = k ∧ jumpCount X 1 1 = b) = ∅ := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, h1, _⟩; exact zero_ne_one (h0.symm.trans h1)
      rw [hemp, Finset.card_empty]; split_ifs <;> omega
  | succ n ih =>
    intro a k b; constructor
    · rw [twoStateCard_succ_zero]
      by_cases ha : 0 < a
      · have h1 := (ih (a - 1) k b).1
        have h2 := (ih a k b).2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), h1, h2]
        by_cases hk : k = 0
        · subst hk; simp; split_ifs <;> omega
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
          by_cases hsum : a + 2 * k + b = n + 1
          · have h1c : a - 1 + 2 * k + b = n := by omega
            have h2c : 1 ≤ k ∧ a + 2 * k + b - 1 = n := ⟨hk1, by omega⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1c h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2c h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hsum h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
            obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
            rw [show a'.succ - 1 + k'.succ = a' + k' + 1 by omega,
              show a'.succ - 1 = a' by omega,
              show a'.succ + k'.succ - 1 = a' + k' + 1 by omega,
              show a'.succ + k'.succ = (a' + k' + 1) + 1 by omega,
              ← add_mul, Nat.choose_succ_succ (a' + k' + 1) a']
          · have h1c : a - 1 + 2 * k + b ≠ n := by omega
            have h2c : ¬ (1 ≤ k ∧ a + 2 * k + b - 1 = n) := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1c),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2c),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)]
      · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
        subst ha0
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), zero_add, (ih 0 k b).2]
        by_cases hk : k = 0
        · subst hk; have hnot : ¬ (1 ≤ (0 : ℕ) ∧ 0 + 2 * 0 + b - 1 = n) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
          split_ifs <;> omega
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
          by_cases hsum : 0 + 2 * k + b = n + 1
          · have h2c : 1 ≤ k ∧ 0 + 2 * k + b - 1 = n := ⟨hk1, by omega⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2c h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hsum h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Nat.choose_zero_right,
              Nat.choose_zero_right]
          · have h2c : ¬ (1 ≤ k ∧ 0 + 2 * k + b - 1 = n) := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2c),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)]
    · rw [twoStateCard_succ_one]
      by_cases hk : 0 < k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), (ih a (k - 1) b).1]
        by_cases hb : 0 < b
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h), (ih a k (b - 1)).2]
          by_cases hsum : 1 ≤ k ∧ a + 2 * k + b - 1 = n + 1
          · have h1c : a + 2 * (k - 1) + b = n := by omega
            have h2c : 1 ≤ k ∧ a + 2 * k + (b - 1) - 1 = n := ⟨hk, by omega⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1c h),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2c h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
            by_cases hk1 : k = 1
            · subst hk1; simp [show b ≠ 0 from hb.ne']
            · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k - 1 ≠ 0 by omega)
              obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
              have hk' : k = m + 2 := by omega
              subst hk' hb'
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : m + 2 - 1 ≠ 0)),
                show a + (m + 2) - 1 = a + (m + 2 - 1) by omega,
                show b'.succ + (m + 2 - 1) - 1 = b' + m + 1 by omega,
                show b'.succ - 1 + (m + 2) - 1 = b' + m + 1 by omega,
                show b'.succ - 1 = b' by omega,
                show b'.succ + (m + 2) - 1 = (b' + m + 1) + 1 by omega,
                ← mul_add, add_comm ((b' + m + 1).choose b'.succ),
                Nat.choose_succ_succ (b' + m + 1) b']
          · have h1c : a + 2 * (k - 1) + b ≠ n := by omega
            have h2c : ¬ (1 ≤ k ∧ a + 2 * k + (b - 1) - 1 = n) := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1c),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2c),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)]
        · have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb; subst hb0
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb), add_zero]
          by_cases hsum : 1 ≤ k ∧ a + 2 * k + 0 - 1 = n + 1
          · have h1c : a + 2 * (k - 1) + 0 = n := by omega
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1c h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
            by_cases hk1 : k = 1
            · subst hk1; simp
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : k - 1 ≠ 0)),
                show a + (k - 1) = a + k - 1 by omega, Nat.choose_zero_right,
                Nat.choose_zero_right]
          · have h1c : a + 2 * (k - 1) + 0 ≠ n := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1c),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)]
      · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk; subst hk0
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_add,
          ite_eq_right_iff.mpr
            (fun h ↦ absurd h (by omega : ¬ (1 ≤ (0 : ℕ) ∧ a + 2 * 0 + b - 1 = n + 1)))]
        by_cases hb : 0 < b
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h), (ih a 0 (b - 1)).2,
            ite_eq_right_iff.mpr
              (fun h ↦ absurd h (by omega : ¬ (1 ≤ (0 : ℕ) ∧ a + 2 * 0 + (b - 1) - 1 = n)))]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]

private lemma tilted_prod_eq_pow (p q s : ℝ) (n : ℕ) (X : Fin (n + 1) → Fin 2) :
    (∏ ℓ : Fin n, tiltedMatrix (twoStateMatrix p q) (twoStateTilt s) (X ℓ.castSucc) (X ℓ.succ)) =
      (1 - p) ^ (jumpCount X 0 0) * (p * Real.exp s) ^ (jumpCount X 0 1) *
        q ^ (jumpCount X 1 0) * (1 - q) ^ (jumpCount X 1 1) := by
  induction n with
  | zero => simp [jumpCount_apply]
  | succ n ih =>
    let X' : Fin (n + 1) → Fin 2 := fun k ↦ X k.castSucc
    have hsnoc : X = Fin.snoc X' (X (Fin.last (n + 1))) := by
      ext k; refine Fin.lastCases (by simp) (fun i ↦ by simp [X']) k
    have hprod :
        (∏ i : Fin n,
          tiltedMatrix (twoStateMatrix p q) (twoStateTilt s) (X i.castSucc.castSucc)
            (X i.castSucc.succ)) =
        ∏ ℓ : Fin n,
          tiltedMatrix (twoStateMatrix p q) (twoStateTilt s) (X' ℓ.castSucc) (X' ℓ.succ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Fin.castSucc_succ]
    rw [Fin.prod_univ_castSucc, hprod, ih X']
    conv_rhs => rw [hsnoc]
    simp only [jumpCount_snoc, Fin.succ_last]
    generalize hu : X (Fin.last n).castSucc = u
    generalize hv : X (Fin.last (n + 1)) = v
    fin_cases u <;> fin_cases v <;>
      simp [X', hu, tiltedMatrix_apply, twoStateMatrix_apply, twoStateTilt_apply, pow_succ] <;>
      ring

private lemma tilted_pathProb_of_start_zero (p q s : ℝ) {n : ℕ}
    {X : Fin (n + 1) → Fin 2} (hX0 : X 0 = 0) :
    pathProb twoStateInit0 (tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)) X =
      (1 - p) ^ (jumpCount X 0 0) * (p * Real.exp s) ^ (jumpCount X 0 1) *
        q ^ (jumpCount X 1 0) * (1 - q) ^ (jumpCount X 1 1) := by
  rw [pathProb_def, twoStateInit0_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hX0 h), one_mul]
  exact tilted_prod_eq_pow p q s n X

private lemma jumpCount_le_total {n : ℕ} (X : Fin (n + 1) → Fin 2) (i j : Fin 2) :
    jumpCount X i j ≤ n := by
  have hsum := sum_jumpCount X
  simp only [Fin.sum_univ_two] at hsum
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega

private lemma sum_twoStateTraj_by_jumpCount (n : ℕ) (endState : Fin 2)
    (g : (Fin (n + 1) → Fin 2) → ℝ) (w : ℕ → ℕ → ℕ → ℝ)
    (hg : ∀ X : Fin (n + 1) → Fin 2, X 0 = 0 → X (Fin.last n) = endState →
      g X = w (jumpCount X 0 0) (jumpCount X 0 1) (jumpCount X 1 1)) :
    (∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = endState),
      g X) =
    ∑ a ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      (twoStateEndpointCard n endState a k b : ℝ) * w a k b := by
  let B := Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1))
  have hfiber :
      (Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = endState) =
      B.biUnion (fun t : ℕ × ℕ × ℕ ↦
        Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦
          X 0 = 0 ∧ X (Fin.last n) = endState ∧
          jumpCount X 0 0 = t.1 ∧ jumpCount X 0 1 = t.2.1 ∧ jumpCount X 1 1 = t.2.2) := by
    ext X
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, Finset.mem_range]
    exact ⟨fun ⟨h0, hl⟩ ↦ ⟨(jumpCount X 0 0, jumpCount X 0 1, jumpCount X 1 1),
        ⟨Nat.lt_succ_of_le (jumpCount_le_total X 0 0),
         Nat.lt_succ_of_le (jumpCount_le_total X 0 1),
         Nat.lt_succ_of_le (jumpCount_le_total X 1 1)⟩, h0, hl, rfl, rfl, rfl⟩,
      fun ⟨_, _, h0, hl, _⟩ ↦ ⟨h0, hl⟩⟩
  rw [hfiber, Finset.sum_biUnion]
  · simp only [B, Finset.sum_product, twoStateEndpointCard]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    have hconst :
        (∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦
            X 0 = 0 ∧ X (Fin.last n) = endState ∧
            jumpCount X 0 0 = a ∧ jumpCount X 0 1 = k ∧ jumpCount X 1 1 = b), g X) =
        ∑ _X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦
            X 0 = 0 ∧ X (Fin.last n) = endState ∧
            jumpCount X 0 0 = a ∧ jumpCount X 0 1 = k ∧ jumpCount X 1 1 = b), w a k b := by
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      rcases hX with ⟨h0, hlast, ha, hk, hb⟩; rw [hg X h0 hlast, ha, hk, hb]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  · intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun X h1 h2 ↦ hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Prod.ext (h1.2.2.1.symm.trans h2.2.2.1)
      (Prod.ext (h1.2.2.2.1.symm.trans h2.2.2.2.1) (h1.2.2.2.2.symm.trans h2.2.2.2.2))

/-- Exact combinatorial identity equating `twoStateCyclesMGF p q s n` with the sum of path
probabilities over all length-`n` cycles starting and ending at state `0`. -/
theorem twoStateCyclesMGF_eq_sum_cycles (p q s : ℝ) (n : ℕ) :
    twoStateCyclesMGF p q s n =
      ∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 0),
        pathProb twoStateInit0 (tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)) X := by
  rw [sum_twoStateTraj_by_jumpCount n 0 _
    (fun a k b ↦ (p * q * Real.exp s) ^ k * (1 - p) ^ a * (1 - q) ^ b)]
  · have hcard : ∀ a k b : ℕ,
        (twoStateEndpointCard n 0 a k b : ℝ) =
          ((if a + 2 * k + b = n then
              (if k = 0 then (if b = 0 then 1 else 0)
               else Nat.choose (a + k) a * Nat.choose (b + k - 1) b)
             else 0 : ℕ) : ℝ) :=
      fun a k b ↦ congrArg Nat.cast (twoStateCard_closed_form n a k b).1
    simp_rw [hcard]
    rw [twoStateCyclesMGF_def]
    have hsplit_k : ∀ a b : ℕ,
        (∑ k ∈ Finset.range (n + 1),
          ((if a + 2 * k + b = n then
              (if k = 0 then (if b = 0 then 1 else 0)
               else Nat.choose (a + k) a * Nat.choose (b + k - 1) b)
             else 0 : ℕ) : ℝ) *
            ((p * q * Real.exp s) ^ k * (1 - p) ^ a * (1 - q) ^ b)) =
        ((if a + b = n ∧ b = 0 then (1 : ℝ) else 0) * (1 - p) ^ a * (1 - q) ^ b) +
        ∑ k ∈ Finset.Icc 1 n,
          if a + 2 * k + b = n then
            (p * q * Real.exp s) ^ k * (1 - p) ^ a * (1 - q) ^ b *
              (Nat.choose (a + k) a : ℝ) * (Nat.choose (b + k - 1) b : ℝ)
          else 0 := by
      intro a b
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 n)]
      congr 1
      · simp only [mul_zero, add_zero, ↓reduceIte, pow_zero, one_mul]
        by_cases hab : a + b = n <;> by_cases hb : b = 0 <;> simp [hab, hb]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        by_cases hsum : a + 2 * k + b = n
        · simp only [hsum, hk0, ↓reduceIte, Nat.cast_mul]; ring
        · have hl : (if a + 2 * k + b = n then
              (p * q * Real.exp s) ^ k * (1 - p) ^ a * (1 - q) ^ b *
                (Nat.choose (a + k) a : ℝ) * (Nat.choose (b + k - 1) b : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hsum
          have hr : (if a + 2 * k + b = n then
              (if k = 0 then (if b = 0 then 1 else 0)
               else Nat.choose (a + k) a * Nat.choose (b + k - 1) b)
             else 0 : ℕ) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hsum
          rw [hl, hr, Nat.cast_zero, zero_mul]
    have hswap :
        (∑ a ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ((if a + 2 * k + b = n then
              if k = 0 then if b = 0 then 1 else 0 else (a + k).choose a * (b + k - 1).choose b
            else 0 : ℕ) : ℝ) * ((p * q * Real.exp s) ^ k * (1 - p) ^ a * (1 - q) ^ b)) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          ((if a + 2 * k + b = n then
              if k = 0 then if b = 0 then 1 else 0 else (a + k).choose a * (b + k - 1).choose b
            else 0 : ℕ) : ℝ) * ((p * q * Real.exp s) ^ k * (1 - p) ^ a * (1 - q) ^ b) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    simp_rw [hsplit_k, Finset.sum_add_distrib]
    congr 1
    · have hb_sum : ∀ a : ℕ,
          (∑ b ∈ Finset.range (n + 1),
            (if a + b = n ∧ b = 0 then (1 : ℝ) else 0) * (1 - p) ^ a * (1 - q) ^ b) =
          if a = n then (1 - p) ^ n else 0 := by
        intro a
        rw [Finset.sum_eq_single 0]
        · by_cases han : a = n <;> simp [han]
        · intro b _ hb0; simp [hb0]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
      simp_rw [hb_sum]
      rw [Finset.sum_eq_single n]
      · simp
      · intro a _ han; simp [han]
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  · intro X h0 hlast
    have hfc := jumpCount_flow_conservation X 0
    simp only [Fin.sum_univ_two, h0, hlast, ↓reduceIte] at hfc
    have h10 : jumpCount X 1 0 = jumpCount X 0 1 := by omega
    rw [tilted_pathProb_of_start_zero p q s h0, h10, mul_pow, mul_pow]
    ring

/-- Exact combinatorial identity equating `twoStatePathsMGF p q s n` with the sum of path
probabilities over all length-`n` trajectories starting at `0` and ending at `1`. -/
theorem twoStatePathsMGF_eq_sum_paths (p q s : ℝ) (n : ℕ) :
    twoStatePathsMGF p q s n =
      ∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 1),
        pathProb twoStateInit0 (tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)) X := by
  rw [sum_twoStateTraj_by_jumpCount n 1 _
    (fun a k b ↦ p * Real.exp s * (p * q * Real.exp s) ^ (k - 1) * (1 - p) ^ a * (1 - q) ^ b)]
  · have hcard : ∀ a k b : ℕ,
        (twoStateEndpointCard n 1 a k b : ℝ) =
          ((if 1 ≤ k ∧ a + 2 * k + b - 1 = n then
              Nat.choose (a + k - 1) a * Nat.choose (b + k - 1) b
             else 0 : ℕ) : ℝ) :=
      fun a k b ↦ congrArg Nat.cast (twoStateCard_closed_form n a k b).2
    simp_rw [hcard]
    rw [twoStatePathsMGF_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [show (∑ x ∈ Finset.range (n + 1), ∑ x_1 ∈ Finset.range (n + 1),
          ((if 1 ≤ x ∧ a + 2 * x + x_1 - 1 = n then
              (a + x - 1).choose a * (x_1 + x - 1).choose x_1 else 0 : ℕ) : ℝ) *
            (p * Real.exp s * (p * q * Real.exp s) ^ (x - 1) * (1 - p) ^ a * (1 - q) ^ x_1)) =
        ∑ k ∈ insert 0 (Finset.Icc 1 n), ∑ b ∈ Finset.range (n + 1),
          ((if 1 ≤ k ∧ a + 2 * k + b - 1 = n then
              (a + k - 1).choose a * (b + k - 1).choose b else 0 : ℕ) : ℝ) *
            (p * Real.exp s * (p * q * Real.exp s) ^ (k - 1) * (1 - p) ^ a * (1 - q) ^ b) by
      rw [← hrange]]
    rw [Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 n)]
    have h0le : ¬ (1 ≤ (0 : ℕ)) := by omega
    simp only [h0le, false_and, ↓reduceIte, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hsum : a + 2 * k + b - 1 = n
    · simp only [hk1, hsum, and_self, ↓reduceIte, Nat.cast_mul]; ring
    · have hl : (if a + 2 * k + b - 1 = n then
          p * Real.exp s * (p * q * Real.exp s) ^ (k - 1) * (1 - p) ^ a * (1 - q) ^ b *
            (Nat.choose (a + k - 1) a : ℝ) * (Nat.choose (b + k - 1) b : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hsum
      have hr : (if 1 ≤ k ∧ a + 2 * k + b - 1 = n then
          Nat.choose (a + k - 1) a * Nat.choose (b + k - 1) b else 0 : ℕ) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hsum
      rw [hl, hr, Nat.cast_zero, zero_mul]
  · intro X h0 hlast
    have hfc := jumpCount_flow_conservation X 0
    simp only [Fin.sum_univ_two, h0, hlast, ↓reduceIte, one_ne_zero] at hfc
    have hk1 : 1 ≤ jumpCount X 0 1 := by omega
    have h10 : jumpCount X 1 0 = jumpCount X 0 1 - 1 := by omega
    rw [tilted_pathProb_of_start_zero p q s h0, h10]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk1
    rw [hm]
    simp only [Nat.add_sub_cancel_left]
    rw [pow_add, pow_one, mul_pow, mul_pow]
    ring

/-- The sum of the cycle and path moment generating functions equals `trajMGF` for all `n : ℕ`. -/
theorem twoStateCyclesMGF_add_twoStatePathsMGF_eq_trajMGF (p q s : ℝ) (n : ℕ) :
    twoStateCyclesMGF p q s n + twoStatePathsMGF p q s n =
      trajMGF twoStateInit0 (twoStateMatrix p q) (twoStateTilt s) n := by
  rw [twoStateCyclesMGF_eq_sum_cycles, twoStatePathsMGF_eq_sum_paths,
    ← twoState_trajMGF_eq_sum_cycles_add_paths]

/-- Exact equivalence between the graph-combinatorial sum `Z_{2,n}^{\mathrm{Cycles}}(s) +
Z_{2,n}^{\mathrm{Paths}}(s)` and the closed-form spectral formula `twoStateSpectralMGF p q s n`
for all `n : ℕ` whenever `twoStateDiscriminant p q s > 0`. -/
theorem twoStateCyclesMGF_add_twoStatePathsMGF_eq_spectral {p q s : ℝ}
    (hΔ : 0 < twoStateDiscriminant p q s) (n : ℕ) :
    twoStateCyclesMGF p q s n + twoStatePathsMGF p q s n = twoStateSpectralMGF p q s n := by
  rw [twoStateCyclesMGF_add_twoStatePathsMGF_eq_trajMGF, twoState_trajMGF_eq_spectral hΔ]

end CombinatorialApproach

end

end Papers.arxiv_2201_00582
