module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of a Certain Class of Spherical Designs", arXiv:2212.04594,
   https://arxiv.org/abs/2212.04594. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04594.SphereFiveDefs

/-!
# Stiff Configurations on $S^5$: Symmetrized Schläfli $\overline{\omega}_{54}$ and $E_6$ Roots

Formalizes Section 9 (, Lemmas 9.1–9.2 and Theorem 9.3) of Sergiy Borodachov,
*Absolute Minima of Potentials of a Certain Class of Spherical Designs* (`arXiv:2212.04594`):

1. **Spherical $5$-design property of $\overline{\omega}_{72}$**: verification via quadratic and
   quartic inner-product moments and central symmetry that the $72$-point normalized $E_6$ root
   system $\overline{\omega}_{72}$ is a spherical $5$-design on $S^5$.
2. **Lemma 9.1**: the symmetrized Schläfli configuration $\overline{\omega}_{54}$
   is $3$-stiff on $S^5$ with $3$-dual configuration
   $\mathcal{D}_3(\overline{\omega}_{54}) = \overline{\omega}_{72}$.
3. **Lemma 9.2**: the normalized $E_6$ root system $\overline{\omega}_{72}$ is
   $3$-stiff on $S^5$ with $3$-dual configuration
   $\mathcal{D}_3(\overline{\omega}_{72}) = \overline{\omega}_{54}$.
4. **Theorem 9.3**: for every potential function $f$ differentiable up to order $3$
   on $(0, 4)$ with (strictly) convex $f^{(4)}$ on $(0, 4)$, $p_f(\cdot, \overline{\omega}_{54})$
   is minimized on (and strictly uniquely on) $\overline{\omega}_{72}$, and
   $p_f(\cdot, \overline{\omega}_{72})$ is minimized on (and strictly uniquely on)
   $\overline{\omega}_{54}$; every point of each configuration is a universal minimum of the other.

## Main declarations

* `Papers.arxiv_2212_04594.isSphericalDesignSet_e6Roots72`.
* `Papers.arxiv_2212_04594.isStiffConfig_symmSchlafli54`,
  `Papers.arxiv_2212_04594.dualConfig_symmSchlafli54`.
* `Papers.arxiv_2212_04594.isStiffConfig_e6Roots72`,
  `Papers.arxiv_2212_04594.dualConfig_e6Roots72`.
* `Papers.arxiv_2212_04594.sphericalPotential_le_symmSchlafli54`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_e6Roots72_symmSchlafli54`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_symmSchlafli54`,
  `Papers.arxiv_2212_04594.sphericalPotential_le_e6Roots72`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_symmSchlafli54_e6Roots72`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_e6Roots72`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`):
  - Section 9: `isSphericalDesignSet_e6Roots72`.
  - Lemma 9.1: `isStiffConfig_symmSchlafli54`, `dualConfig_symmSchlafli54`.
  - Lemma 9.2: `isStiffConfig_e6Roots72`, `dualConfig_e6Roots72`.
  - Theorem 9.3: `sphericalPotential_le_symmSchlafli54`,
    `eq_minPotential_iff_mem_e6Roots72_symmSchlafli54`, `isUniversalMinimum_symmSchlafli54`,
    `sphericalPotential_le_e6Roots72`, `eq_minPotential_iff_mem_symmSchlafli54_e6Roots72`,
    `isUniversalMinimum_e6Roots72`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset Metric Polynomial Set
open scoped InnerProductSpace

/-! ### 1. Spherical $5$-Design Property of $\overline{\omega}_{72}$ -/

private lemma minusCount_update_parity {n : ℕ} (b : Fin n → Bool) (k : Fin n) :
    Even (minusCount (Function.update b k (!b k))) ↔ ¬ Even (minusCount b) := by
  have hsum : minusCount (Function.update b k (!b k)) + minusCount b =
      1 + 2 * ∑ i ∈ Finset.univ.erase k, if b i then 1 else 0 := by
    have hsplit : ∀ f : Fin n → Bool,
        minusCount f = (if f k then 1 else 0) +
          ∑ i ∈ Finset.univ.erase k, if f i then 1 else 0 :=
      fun f ↦ by rw [minusCount_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have herase : ∑ i ∈ Finset.univ.erase k, (if Function.update b k (!b k) i then 1 else 0) =
        ∑ i ∈ Finset.univ.erase k, if b i then 1 else 0 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsplit (Function.update b k (!b k)), hsplit b, Function.update_self, herase]
    cases b k <;> simp <;> omega
  rw [Nat.even_iff, Nat.even_iff]
  omega

private lemma oddSign6_last_update (b : Fin 5 → Bool) (k : Fin 5) :
    oddSign6 (Function.update b k (!b k)) 5 = !(oddSign6 b 5) := by
  have h1 : oddSign6 (Function.update b k (!b k)) 5 =
      decide (Even (minusCount (Function.update b k (!b k)))) := by
    rw [oddSign6_def]; exact Fin.snoc_last _ _
  have h2 : oddSign6 b 5 = decide (Even (minusCount b)) := by
    rw [oddSign6_def]; exact Fin.snoc_last _ _
  rw [h1, h2]
  by_cases h : Even (minusCount b)
  · have h' : ¬ Even (minusCount (Function.update b k (!b k))) :=
      (minusCount_update_parity b k).not_left.mpr h
    simp [h, h']
  · have h' : Even (minusCount (Function.update b k (!b k))) :=
      (minusCount_update_parity b k).mpr h
    simp [h, h']

private lemma sum_bool_flip_eq_zero {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ b, f (Function.update b k (!b k)) = -f b) :
    ∑ b : Fin n → Bool, f b = 0 := by
  let σ : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun b ↦ Function.update b k (!b k)
      invFun := fun b ↦ Function.update b k (!b k)
      left_inv := fun b ↦ by ext i; by_cases hi : i = k <;> simp [hi]
      right_inv := fun b ↦ by ext i; by_cases hi : i = k <;> simp [hi] }
  have hsum : ∑ b : Fin n → Bool, f b = -(∑ b : Fin n → Bool, f b) := by
    calc ∑ b : Fin n → Bool, f b
        = ∑ b : Fin n → Bool, f (σ b) := (Equiv.sum_comp σ f).symm
      _ = ∑ b : Fin n → Bool, -f b := Finset.sum_congr rfl fun b _ ↦ hf b
      _ = -(∑ b : Fin n → Bool, f b) := Finset.sum_neg_distrib f
  linarith

private lemma sum_lt_fin5_symm (f : Fin 5 → Fin 5 → ℝ) (hsym : ∀ i j, f i j = f j i) :
    2 * ∑ p : {q : Fin 5 × Fin 5 // q.1 < q.2}, f p.1.1 p.1.2 =
      ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, f i j := by
  have h1 : ∑ p : {q : Fin 5 × Fin 5 // q.1 < q.2}, f p.1.1 p.1.2 =
      ∑ q ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun q ↦ q.1 < q.2), f q.1 q.2 :=
    (Finset.sum_subtype (Finset.univ.filter fun q : Fin 5 × Fin 5 ↦ q.1 < q.2)
      (p := fun q : Fin 5 × Fin 5 ↦ q.1 < q.2) (fun q ↦ by simp) (fun q ↦ f q.1 q.2)).symm
  have h2 : ∑ q ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun q ↦ q.2 < q.1), f q.1 q.2 =
      ∑ q ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun q ↦ q.1 < q.2), f q.1 q.2 := by
    refine Finset.sum_nbij Prod.swap (fun q hq ↦ by simpa using hq)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun q hq ↦ ⟨q.swap, by simpa using hq, Prod.swap_swap q⟩)
      (fun q _ ↦ hsym q.1 q.2)
  have hdisj : Disjoint ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun q ↦ q.1 < q.2)
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun q ↦ q.2 < q.1) :=
    Finset.disjoint_filter.mpr fun _ _ hlt hgt ↦ lt_asymm hlt hgt
  have hunion : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun q ↦ q.1 < q.2) ∪
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun q ↦ q.2 < q.1) =
      (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun q ↦ q.1 ≠ q.2 := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hne : ∑ q ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun q ↦ q.1 ≠ q.2), f q.1 q.2 =
      ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, f i j := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [ne_comm]
  calc 2 * ∑ p : {q : Fin 5 × Fin 5 // q.1 < q.2}, f p.1.1 p.1.2
      = ∑ q ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun q ↦ q.1 < q.2), f q.1 q.2 +
          ∑ q ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun q ↦ q.1 < q.2), f q.1 q.2 := by
            rw [h1, two_mul]
    _ = ∑ q ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun q ↦ q.1 < q.2), f q.1 q.2 +
          ∑ q ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun q ↦ q.2 < q.1), f q.1 q.2 := by
            rw [h2]
    _ = ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, f i j := by
            rw [← Finset.sum_union hdisj, hunion, hne]

private lemma sum_bool5_linear_sq (u : Fin 5 → ℝ) :
    ∑ b : Fin 5 → Bool, (∑ i : Fin 5, signReal (b i) * u i) ^ 2 = 32 * ∑ i : Fin 5, u i ^ 2 := by
  have hexp : ∀ b : Fin 5 → Bool, (∑ i : Fin 5, signReal (b i) * u i) ^ 2 =
      ∑ i : Fin 5, ∑ j : Fin 5, (u i * u j) * (signReal (b i) * signReal (b j)) := fun b ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin 5, ∑ b : Fin 5 → Bool, ∑ j : Fin 5,
      (u i * u j) * (signReal (b i) * signReal (b j)) = 32 * u i ^ 2 := fun i ↦ by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp only [← sq, signReal_sq, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    · intro j _ hji
      refine sum_bool_flip_eq_zero j _ fun b ↦ ?_
      rw [Function.update_self, Function.update_of_ne hji.symm, signReal_not]; ring
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum]

private lemma sum_bool5_linear_pow_four (u : Fin 5 → ℝ) :
    ∑ b : Fin 5 → Bool, (∑ i : Fin 5, signReal (b i) * u i) ^ 4 =
      32 * (3 * (∑ i : Fin 5, u i ^ 2) ^ 2 - 2 * ∑ i : Fin 5, u i ^ 4) := by
  have hexp : ∀ b : Fin 5 → Bool, (∑ i : Fin 5, signReal (b i) * u i) ^ 4 =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
        (u i * u j * u l * u m) *
          (signReal (b i) * signReal (b j) * signReal (b l) * signReal (b m)) := fun b ↦ by
    have h4 : (∑ i : Fin 5, signReal (b i) * u i) ^ 4 =
        (∑ i : Fin 5, signReal (b i) * u i) *
          ((∑ j : Fin 5, signReal (b j) * u j) *
            ((∑ l : Fin 5, signReal (b l) * u l) * (∑ m : Fin 5, signReal (b m) * u m))) := by
      ring
    rw [h4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hterm : ∀ i j l m : Fin 5,
      ∑ b : Fin 5 → Bool, (u i * u j * u l * u m) *
        (signReal (b i) * signReal (b j) * signReal (b l) * signReal (b m)) =
      if i = j then (if l = m then 32 * (u i ^ 2 * u l ^ 2) else 0)
      else if (l = i ∧ m = j) ∨ (l = j ∧ m = i) then 32 * (u i ^ 2 * u j ^ 2) else 0 := by
    intro i j l m
    have hconst : ∀ c : ℝ, ∑ _b : Fin 5 → Bool, c = 32 * c := fun c ↦ by
      simp [nsmul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hlm : l = m
      · subst hlm
        simp only [↓reduceIte]
        have h1 : ∀ b : Fin 5 → Bool, (u i * u i * u l * u l) *
            (signReal (b i) * signReal (b i) * signReal (b l) * signReal (b l)) =
            u i ^ 2 * u l ^ 2 := fun b ↦ by
          calc (u i * u i * u l * u l) *
                (signReal (b i) * signReal (b i) * signReal (b l) * signReal (b l))
              = (u i ^ 2 * u l ^ 2) * ((signReal (b i)) ^ 2 * (signReal (b l)) ^ 2) := by ring
            _ = u i ^ 2 * u l ^ 2 := by rw [signReal_sq, signReal_sq]; ring
        simp_rw [h1, hconst]
      · simp only [hlm, ↓reduceIte]
        refine sum_bool_flip_eq_zero l _ fun b ↦ ?_
        have h1 : signReal (Function.update b l (!b l) i) *
            signReal (Function.update b l (!b l) i) = 1 := by
          rw [← sq, signReal_sq]
        have h2 : signReal (b i) * signReal (b i) = 1 := by rw [← sq, signReal_sq]
        rw [Function.update_self, Function.update_of_ne (Ne.symm hlm), signReal_not, h1, h2]
        ring
    · simp only [hij, ↓reduceIte]
      by_cases hpair : (l = i ∧ m = j) ∨ (l = j ∧ m = i)
      · simp only [hpair, ↓reduceIte]
        have h1 : ∀ b : Fin 5 → Bool, (u i * u j * u l * u m) *
            (signReal (b i) * signReal (b j) * signReal (b l) * signReal (b m)) =
            u i ^ 2 * u j ^ 2 := fun b ↦ by
          rcases hpair with ⟨hl, hm⟩ | ⟨hl, hm⟩
          · rw [hl, hm]
            calc (u i * u j * u i * u j) *
                  (signReal (b i) * signReal (b j) * signReal (b i) * signReal (b j))
                = (u i ^ 2 * u j ^ 2) * ((signReal (b i)) ^ 2 * (signReal (b j)) ^ 2) := by ring
              _ = u i ^ 2 * u j ^ 2 := by rw [signReal_sq, signReal_sq]; ring
          · rw [hl, hm]
            calc (u i * u j * u j * u i) *
                  (signReal (b i) * signReal (b j) * signReal (b j) * signReal (b i))
                = (u i ^ 2 * u j ^ 2) * ((signReal (b i)) ^ 2 * (signReal (b j)) ^ 2) := by ring
              _ = u i ^ 2 * u j ^ 2 := by rw [signReal_sq, signReal_sq]; ring
        simp_rw [h1, hconst]
      · simp only [hpair, ↓reduceIte]
        have hodd : (i ≠ l ∧ i ≠ m) ∨ (j ≠ l ∧ j ≠ m) := by
          by_contra h
          push Not at h
          rcases h with ⟨hi, hj⟩
          by_cases hil : i = l
          · have hjm : j = m := by
              by_cases hjl : j = l
              · exact absurd (hil.trans hjl.symm) hij
              · exact hj hjl
            exact hpair (Or.inl ⟨hil.symm, hjm.symm⟩)
          · have him : i = m := hi hil
            have hjl : j = l := by
              by_contra hjl
              exact hij (him.trans (hj hjl).symm)
            exact hpair (Or.inr ⟨hjl.symm, him.symm⟩)
        rcases hodd with ⟨hil, him⟩ | ⟨hjl, hjm⟩
        · refine sum_bool_flip_eq_zero i _ fun b ↦ ?_
          rw [Function.update_self, Function.update_of_ne (Ne.symm hij),
            Function.update_of_ne (Ne.symm hil), Function.update_of_ne (Ne.symm him),
            signReal_not]; ring
        · refine sum_bool_flip_eq_zero j _ fun b ↦ ?_
          rw [Function.update_self, Function.update_of_ne hij,
            Function.update_of_ne (Ne.symm hjl), Function.update_of_ne (Ne.symm hjm),
            signReal_not]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin 5, ∑ b : Fin 5 → Bool, ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      (u i * u j * u l * u m) *
        (signReal (b i) * signReal (b j) * signReal (b l) * signReal (b m)) =
      ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, ∑ b : Fin 5 → Bool,
        (u i * u j * u l * u m) *
          (signReal (b i) * signReal (b j) * signReal (b l) * signReal (b m)) := fun i ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
  simp_rw [h1, hterm]
  have h2 : ∀ i : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      (if i = j then if l = m then 32 * (u i ^ 2 * u l ^ 2) else 0
        else if l = i ∧ m = j ∨ l = j ∧ m = i then 32 * (u i ^ 2 * u j ^ 2) else 0) =
      32 * (u i ^ 2 * ∑ l : Fin 5, u l ^ 2) +
        64 * (u i ^ 2 * ∑ j ∈ Finset.univ.erase i, u j ^ 2) := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∑ l : Fin 5, ∑ m : Fin 5,
        (if i = i then if l = m then 32 * (u i ^ 2 * u l ^ 2) else 0
          else if l = i ∧ m = i ∨ l = i ∧ m = i then 32 * (u i ^ 2 * u i ^ 2) else 0) =
        32 * (u i ^ 2 * ∑ l : Fin 5, u l ^ 2) := by
      simp [Finset.mul_sum]
    have hoff : ∑ j ∈ Finset.univ.erase i, ∑ l : Fin 5, ∑ m : Fin 5,
        (if i = j then if l = m then 32 * (u i ^ 2 * u l ^ 2) else 0
          else if l = i ∧ m = j ∨ l = j ∧ m = i then 32 * (u i ^ 2 * u j ^ 2) else 0) =
        64 * (u i ^ 2 * ∑ j ∈ Finset.univ.erase i, u j ^ 2) := by
      have hj : ∀ j ∈ Finset.univ.erase i,
          ∑ l : Fin 5, ∑ m : Fin 5,
            (if i = j then if l = m then 32 * (u i ^ 2 * u l ^ 2) else 0
              else if l = i ∧ m = j ∨ l = j ∧ m = i then 32 * (u i ^ 2 * u j ^ 2) else 0) =
            64 * (u i ^ 2 * u j ^ 2) := fun j hj ↦ by
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp only [hij, ↓reduceIte]
        have hlm : ∀ l m : Fin 5,
            (if l = i ∧ m = j ∨ l = j ∧ m = i then 32 * (u i ^ 2 * u j ^ 2) else 0) =
              (if l = i then if m = j then 32 * (u i ^ 2 * u j ^ 2) else 0 else 0) +
              (if l = j then if m = i then 32 * (u i ^ 2 * u j ^ 2) else 0 else 0) := fun l m ↦ by
          by_cases hli : l = i
          · subst hli; simp [hij]
          · by_cases hlj : l = j
            · subst hlj; simp [hij.symm]
            · simp [hli, hlj]
        simp_rw [hlm, Finset.sum_add_distrib]
        simp; ring
      rw [Finset.sum_congr rfl hj, Finset.mul_sum, Finset.mul_sum]
    rw [hdiag, hoff]
  simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have herase : ∀ i : Fin 5,
      u i ^ 2 * ∑ j ∈ Finset.univ.erase i, u j ^ 2 =
        u i ^ 2 * (∑ j : Fin 5, u j ^ 2) - u i ^ 4 := fun i ↦ by
    have h := Finset.add_sum_erase Finset.univ (fun j : Fin 5 ↦ u j ^ 2) (Finset.mem_univ i)
    nlinarith [sq (u i)]
  simp_rw [herase, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

private lemma sum_bool5_odd_cross_eq_zero (u : Fin 5 → ℝ) (v : ℝ) :
    (∑ b : Fin 5 → Bool, (∑ i : Fin 5, signReal (b i) * u i) * (signReal (oddSign6 b 5) * v) = 0) ∧
      (∑ b : Fin 5 → Bool, (∑ i : Fin 5, signReal (b i) * u i) ^ 3 *
        (signReal (oddSign6 b 5) * v) = 0) := by
  constructor
  · have hexp : ∀ b : Fin 5 → Bool,
        (∑ i : Fin 5, signReal (b i) * u i) * (signReal (oddSign6 b 5) * v) =
          ∑ i : Fin 5, (u i * v) * (signReal (b i) * signReal (oddSign6 b 5)) := fun b ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let k : Fin 5 := if i = 0 then 1 else 0
    have hki : k ≠ i := by fin_cases i <;> decide
    refine sum_bool_flip_eq_zero k _ fun b ↦ ?_
    rw [Function.update_of_ne hki.symm, oddSign6_last_update, signReal_not]; ring
  · have hexp : ∀ b : Fin 5 → Bool,
        (∑ i : Fin 5, signReal (b i) * u i) ^ 3 * (signReal (oddSign6 b 5) * v) =
          ∑ i : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, (u i * u j * u l * v) *
            (signReal (b i) * signReal (b j) * signReal (b l) * signReal (oddSign6 b 5)) :=
      fun b ↦ by
        have h3 : (∑ i : Fin 5, signReal (b i) * u i) ^ 3 * (signReal (oddSign6 b 5) * v) =
            (∑ i : Fin 5, signReal (b i) * u i) *
              ((∑ j : Fin 5, signReal (b j) * u j) *
                ((∑ l : Fin 5, signReal (b l) * u l) * (signReal (oddSign6 b 5) * v))) := by
          ring
        rw [h3, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : ((Finset.univ : Finset (Fin 5)) \ {i, j, l}).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hsub : ({i, j, l} : Finset (Fin 5)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)
      have hdiff := Finset.le_card_sdiff ({i, j, l} : Finset (Fin 5)) Finset.univ
      simp only [Finset.card_univ, Fintype.card_fin] at hdiff
      omega
    obtain ⟨k, hk⟩ := hne
    have hkn : k ≠ i ∧ k ≠ j ∧ k ≠ l := by
      have := (Finset.mem_sdiff.mp hk).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact this
    refine sum_bool_flip_eq_zero k _ fun b ↦ ?_
    rw [Function.update_of_ne hkn.1.symm, Function.update_of_ne hkn.2.1.symm,
      Function.update_of_ne hkn.2.2.symm, oddSign6_last_update, signReal_not]; ring

private lemma sum_e6Roots72_inner_pow_two_four (x : EuclideanSphere 6) :
    (∑ y ∈ e6Roots72, ⟪(x : EuclideanSpace ℝ (Fin 6)),
        (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 2 = 12) ∧
      (∑ y ∈ e6Roots72, ⟪(x : EuclideanSpace ℝ (Fin 6)),
        (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 4 = 9 / 2) := by
  set X₂ : ℝ := ∑ i : Fin 5, ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2
  set X₄ : ℝ := ∑ i : Fin 5, ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 4
  set z : ℝ := (x : EuclideanSpace ℝ (Fin 6)) 5
  have hnorm : X₂ + z ^ 2 = 1 := sum_sq_fin6 x
  let u : Fin 5 → ℝ := fun i ↦ (x : EuclideanSpace ℝ (Fin 6)) i.castSucc / (2 * Real.sqrt 2)
  set v : ℝ := Real.sqrt 3 * z / (2 * Real.sqrt 2)
  have hu2 : ∑ i : Fin 5, u i ^ 2 = X₂ / 8 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hu4 : ∑ i : Fin 5, u i ^ 4 = X₄ / 64 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, div_pow, mul_pow, show (Real.sqrt 2) ^ 4 = 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num]
    norm_num
  have hv2 : v ^ 2 = 3 / 8 * z ^ 2 := by
    simp only [v, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hv4 : v ^ 4 = 9 / 64 * z ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hv2]; ring
  obtain ⟨hcross1, hcross3⟩ := sum_bool5_odd_cross_eq_zero u v
  have hA2 := sum_bool5_linear_sq u
  have hA4 := sum_bool5_linear_pow_four u
  constructor
  · rw [sum_e6Roots72]
    have hpair : ∑ p : {q : Fin 5 × Fin 5 // q.1 < q.2}, ∑ s₁ : Bool, ∑ s₂ : Bool,
        ⟪(x : EuclideanSpace ℝ (Fin 6)),
          (e6Pair p.1.1 p.1.2 p.2 s₁ s₂ : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 2 = 8 * X₂ := by
      have hinner : ∀ p : {q : Fin 5 × Fin 5 // q.1 < q.2}, ∑ s₁ : Bool, ∑ s₂ : Bool,
          ⟪(x : EuclideanSpace ℝ (Fin 6)),
            (e6Pair p.1.1 p.1.2 p.2 s₁ s₂ : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 2 =
          2 * (((x : EuclideanSpace ℝ (Fin 6)) p.1.1.castSucc) ^ 2 +
            ((x : EuclideanSpace ℝ (Fin 6)) p.1.2.castSucc) ^ 2) := fun p ↦ by
        simp only [inner_e6Pair, Fintype.sum_bool, signReal_def, ↓reduceIte, Bool.false_eq_true,
          div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      simp_rw [hinner]
      have hsym := sum_lt_fin5_symm
        (fun i j ↦ 2 * (((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 +
          ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 2))
        (fun i j ↦ by ring)
      have hrhs : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
          2 * (((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 +
            ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 2) = 16 * X₂ := by
        have hi : ∀ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
            2 * (((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 +
              ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 2) =
            6 * ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 + 2 * X₂ := fun i ↦ by
          have herase := Finset.add_sum_erase Finset.univ
            (fun j : Fin 5 ↦ ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 2) (Finset.mem_univ i)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          norm_num; linarith
        simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; linarith
      linarith
    have hhalf : ∑ b : Fin 5 → Bool,
        ⟪(x : EuclideanSpace ℝ (Fin 6)), (e6Half b : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 2 =
        4 * X₂ + 12 * z ^ 2 := by
      have hexp : ∀ b : Fin 5 → Bool,
          ⟪(x : EuclideanSpace ℝ (Fin 6)), (e6Half b : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 2 =
            (∑ i : Fin 5, signReal (b i) * u i) ^ 2 +
              2 * ((∑ i : Fin 5, signReal (b i) * u i) * (signReal (oddSign6 b 5) * v)) +
              v ^ 2 := fun b ↦ by
        rw [inner_e6Half]
        have hs : (signReal (oddSign6 b 5)) ^ 2 = 1 := signReal_sq _
        nlinarith [sq (signReal (oddSign6 b 5))]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      rw [hA2, hcross1, hu2, hv2]; norm_num; ring
    rw [hpair, hhalf]; linarith
  · rw [sum_e6Roots72]
    have hpair : ∑ p : {q : Fin 5 × Fin 5 // q.1 < q.2}, ∑ s₁ : Bool, ∑ s₂ : Bool,
        ⟪(x : EuclideanSpace ℝ (Fin 6)),
          (e6Pair p.1.1 p.1.2 p.2 s₁ s₂ : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 4 =
        3 * X₂ ^ 2 + X₄ := by
      have hinner : ∀ p : {q : Fin 5 × Fin 5 // q.1 < q.2}, ∑ s₁ : Bool, ∑ s₂ : Bool,
          ⟪(x : EuclideanSpace ℝ (Fin 6)),
            (e6Pair p.1.1 p.1.2 p.2 s₁ s₂ : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 4 =
          ((x : EuclideanSpace ℝ (Fin 6)) p.1.1.castSucc) ^ 4 +
            6 * ((x : EuclideanSpace ℝ (Fin 6)) p.1.1.castSucc) ^ 2 *
              ((x : EuclideanSpace ℝ (Fin 6)) p.1.2.castSucc) ^ 2 +
            ((x : EuclideanSpace ℝ (Fin 6)) p.1.2.castSucc) ^ 4 := fun p ↦ by
        simp only [inner_e6Pair, Fintype.sum_bool, signReal_def, ↓reduceIte, Bool.false_eq_true,
          div_pow, show (Real.sqrt 2) ^ 4 = 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num]
        ring
      simp_rw [hinner]
      have hsym := sum_lt_fin5_symm
        (fun i j ↦ ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 4 +
          6 * ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 *
            ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 2 +
          ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 4)
        (fun i j ↦ by ring)
      have hrhs : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
          (((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 4 +
            6 * ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 *
              ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 2 +
            ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 4) = 6 * X₂ ^ 2 + 2 * X₄ := by
        have hi : ∀ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
            (((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 4 +
              6 * ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 *
                ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 2 +
              ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 4) =
            X₄ + 6 * (((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 * X₂) -
              3 * ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 4 := fun i ↦ by
          have he2 := Finset.add_sum_erase Finset.univ
            (fun j : Fin 5 ↦ ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 2) (Finset.mem_univ i)
          have he4 := Finset.add_sum_erase Finset.univ
            (fun j : Fin 5 ↦ ((x : EuclideanSpace ℝ (Fin 6)) j.castSucc) ^ 4) (Finset.mem_univ i)
          simp_rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          norm_num; nlinarith [sq ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc)]
        simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        change 5 * X₄ + 6 * (X₂ * X₂) - 3 * X₄ = 6 * X₂ ^ 2 + 2 * X₄
        ring
      linarith
    have hhalf : ∑ b : Fin 5 → Bool,
        ⟪(x : EuclideanSpace ℝ (Fin 6)), (e6Half b : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 4 =
        3 / 2 * X₂ ^ 2 - X₄ + 9 * X₂ * z ^ 2 + 9 / 2 * z ^ 4 := by
      have hexp : ∀ b : Fin 5 → Bool,
          ⟪(x : EuclideanSpace ℝ (Fin 6)), (e6Half b : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 4 =
            (∑ i : Fin 5, signReal (b i) * u i) ^ 4 +
              4 * ((∑ i : Fin 5, signReal (b i) * u i) ^ 3 * (signReal (oddSign6 b 5) * v)) +
              6 * v ^ 2 * (∑ i : Fin 5, signReal (b i) * u i) ^ 2 +
              4 * v ^ 2 * ((∑ i : Fin 5, signReal (b i) * u i) * (signReal (oddSign6 b 5) * v)) +
              v ^ 4 := fun b ↦ by
        rw [inner_e6Half]
        set A := ∑ i : Fin 5, signReal (b i) * u i
        set s := signReal (oddSign6 b 5)
        have hs : s ^ 2 = 1 := signReal_sq _
        calc (A + s * v) ^ 4
            = A ^ 4 + 4 * (A ^ 3 * (s * v)) + 6 * v ^ 2 * s ^ 2 * A ^ 2 +
                4 * v ^ 2 * s ^ 2 * (A * (s * v)) + v ^ 4 * (s ^ 2) ^ 2 := by ring
          _ = A ^ 4 + 4 * (A ^ 3 * (s * v)) + 6 * v ^ 2 * A ^ 2 +
                4 * v ^ 2 * (A * (s * v)) + v ^ 4 := by rw [hs]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      rw [hA4, hcross3, hA2, hcross1, hu2, hu4, hv2, hv4]; norm_num; ring
    rw [hpair, hhalf]
    nlinarith [sq (X₂ + z ^ 2)]

/-- The normalized $E_6$ root system $\overline{\omega}_{72}$ is a spherical $5$-design on $S^5$. -/
theorem isSphericalDesignSet_e6Roots72 : IsSphericalDesignSet 5 e6Roots72 := by
  have hne : e6Roots72.Nonempty := ⟨e6Half (fun _ ↦ false), mem_e6Roots72.mpr (Or.inr ⟨_, rfl⟩)⟩
  rw [isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (d := 5) (by omega) hne]
  intro k hk1 hk5
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨0, rfl⟩
      antipodalConfig_e6Roots72
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hterm : ∀ y ∈ e6Roots72,
        (sphericalGegenbauerPoly ℝ (5 + 1) 2).eval
          ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
        ((5 : ℝ) + 1) / 5 *
          ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 2 - 1 / 5 :=
      fun y _ ↦ eval_sphericalGegenbauerPoly_two (d := 5) (by omega) _
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      card_e6Roots72, nsmul_eq_mul, (sum_e6Roots72_inner_pow_two_four x).1]
    norm_num
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨1, rfl⟩
      antipodalConfig_e6Roots72
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hterm : ∀ y ∈ e6Roots72,
        (sphericalGegenbauerPoly ℝ (5 + 1) 4).eval
          ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
        (((5 : ℝ) + 5) * (5 + 3) *
            ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 4 -
          6 * (5 + 3) *
            ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ ^ 2 + 3) /
          (5 * (5 + 2)) :=
      fun y _ ↦ eval_sphericalGegenbauerPoly_four (d := 5) (by omega) _
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      card_e6Roots72, nsmul_eq_mul, (sum_e6Roots72_inner_pow_two_four x).1,
      (sum_e6Roots72_inner_pow_two_four x).2]
    norm_num
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨2, rfl⟩
      antipodalConfig_e6Roots72

/-! ### 2. Lemma 9.1 ($\mathcal{D}_3(\overline{\omega}_{54}) = \overline{\omega}_{72}$) -/

private lemma inner_e6_schlafli27_mem {x y : EuclideanSphere 6}
    (hx : x ∈ e6Roots72) (hy : y ∈ schlafli27) :
    ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ ∈
      ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ) := by
  have htwo : ∀ a b : Bool,
      (signReal a + signReal b) * (Real.sqrt 3 / (4 * Real.sqrt 2)) ∈
        ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ) := fun a b ↦ by
    rw [sqrt_three_div_eight]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases a <;> cases b <;> simp only [signReal_def, ↓reduceIte, Bool.false_eq_true]
    · right; right; ring
    · right; left; ring
    · right; left; ring
    · left; ring
  rcases mem_e6Roots72.mp hx with ⟨i, j, hij, s₁, s₂, rfl⟩ | ⟨c, rfl⟩
  · rcases mem_schlafli27.mp hy with rfl | ⟨k, t, rfl⟩ | ⟨b, rfl⟩
    · rw [real_inner_comm, inner_e6Pair, schlafliPole_castSucc, schlafliPole_castSucc]
      simp
    · rw [real_inner_comm, inner_e6Pair, schlafliMid_castSucc, schlafliMid_castSucc]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, hij.ne', mul_zero, add_zero]
        have hrew : signReal s₁ * (signReal t * Real.sqrt 3 / 2) / Real.sqrt 2 =
            (signReal (xor s₁ t) + signReal (xor s₁ t)) * (Real.sqrt 3 / (4 * Real.sqrt 2)) := by
          rw [← signReal_mul]; ring
        rw [hrew]; exact htwo _ _
      · by_cases hjk : j = k
        · subst hjk; simp only [hik, ↓reduceIte, mul_zero, zero_add]
          have hrew : signReal s₂ * (signReal t * Real.sqrt 3 / 2) / Real.sqrt 2 =
              (signReal (xor s₂ t) + signReal (xor s₂ t)) * (Real.sqrt 3 / (4 * Real.sqrt 2)) := by
            rw [← signReal_mul]; ring
          rw [hrew]; exact htwo _ _
        · simp [hik, hjk]
    · rw [real_inner_comm, inner_e6Pair, schlafliHex_castSucc, schlafliHex_castSucc]
      have hrew : (signReal s₁ * (signReal (evenSign5 b i) * Real.sqrt 3 / 4) +
            signReal s₂ * (signReal (evenSign5 b j) * Real.sqrt 3 / 4)) / Real.sqrt 2 =
          (signReal (xor s₁ (evenSign5 b i)) + signReal (xor s₂ (evenSign5 b j))) *
            (Real.sqrt 3 / (4 * Real.sqrt 2)) := by
        rw [← signReal_mul, ← signReal_mul]; ring
      rw [hrew]
      exact htwo _ _
  · rcases mem_schlafli27.mp hy with rfl | ⟨k, t, rfl⟩ | ⟨b, rfl⟩
    · rw [real_inner_comm, inner_e6Half, schlafliPole_last, sqrt_three_div_eight]
      simp only [schlafliPole_castSucc, zero_div, mul_zero, Finset.sum_const_zero, zero_add,
        mul_one, Finset.mem_insert, Finset.mem_singleton]
      cases oddSign6 c 5 <;> simp only [signReal_def, ↓reduceIte, Bool.false_eq_true]
      · right; right; ring
      · left; ring
    · rw [real_inner_comm, inner_e6Half, schlafliMid_last]
      have hsum : ∑ i : Fin 5, signReal (c i) *
          ((schlafliMid k t : EuclideanSpace ℝ (Fin 6)) i.castSucc / (2 * Real.sqrt 2)) =
          signReal (xor (c k) t) * (Real.sqrt 3 / (4 * Real.sqrt 2)) := by
        have hterm : ∀ i : Fin 5, signReal (c i) *
            ((schlafliMid k t : EuclideanSpace ℝ (Fin 6)) i.castSucc / (2 * Real.sqrt 2)) =
            if i = k then signReal (xor (c k) t) * (Real.sqrt 3 / (4 * Real.sqrt 2)) else 0 :=
          fun i ↦ by
            rw [schlafliMid_castSucc]
            by_cases hik : i = k
            · subst hik; simp only [↓reduceIte, ← signReal_mul]; ring
            · simp [hik]
        simp [hterm]
      rw [hsum]
      have hrew : signReal (xor (c k) t) * (Real.sqrt 3 / (4 * Real.sqrt 2)) +
            signReal (oddSign6 c 5) * (Real.sqrt 3 * -(1 / 2) / (2 * Real.sqrt 2)) =
          (signReal (xor (c k) t) + signReal (!(oddSign6 c 5))) *
            (Real.sqrt 3 / (4 * Real.sqrt 2)) := by
        rw [signReal_not]; ring
      rw [hrew]
      exact htwo _ _
    · let δ : Fin 6 → Bool := Fin.snoc (evenSign5 b) false
      have hδ_even : Even (minusCount δ) := by
        simpa [δ, minusCount_snoc] using even_minusCount_evenSign5 b
      have hxor_odd : Odd (minusCount fun m : Fin 6 ↦ xor (oddSign6 c m) (δ m)) := by
        have hmod := minusCount_xor_mod_two (oddSign6 c) δ
        rcases odd_minusCount_oddSign6 c with ⟨m₁, hm₁⟩
        rcases hδ_even with ⟨m₂, hm₂⟩
        rw [Nat.odd_iff]; omega
      have hrew : ⟪(e6Half c : EuclideanSpace ℝ (Fin 6)),
            (schlafliHex b : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
          (∑ m : Fin 6, signReal (xor (oddSign6 c m) (δ m))) *
            (Real.sqrt 3 / (8 * Real.sqrt 2)) := by
        rw [real_inner_comm, inner_e6Half, schlafliHex_last]
        rw [Fin.sum_univ_castSucc (f := fun m : Fin 6 ↦ signReal (xor (oddSign6 c m) (δ m))),
          add_mul, Finset.sum_mul]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
        · rw [schlafliHex_castSucc, oddSign6_def, Fin.snoc_castSucc]
          simp only [δ, Fin.snoc_castSucc, ← signReal_mul]; ring
        · change signReal (oddSign6 c 5) * (Real.sqrt 3 * (1 / 4) / (2 * Real.sqrt 2)) =
            signReal (xor (oddSign6 c 5) (δ 5)) * (Real.sqrt 3 / (8 * Real.sqrt 2))
          have hδ5 : δ 5 = false := by
            change Fin.snoc (α := fun _ : Fin 6 ↦ Bool) (evenSign5 b) false (Fin.last 5) = false
            exact @Fin.snoc_last 5 (fun _ ↦ Bool) false (evenSign5 b)
          rw [hδ5, Bool.xor_false]; ring
      rw [hrew]
      exact sum_signReal_mul_mem_of_odd hxor_odd

private lemma inner_e6_symmSchlafli_mem {x y : EuclideanSphere 6}
    (hx : x ∈ e6Roots72) (hy : y ∈ symmSchlafli54) :
    ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ ∈
      ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ) := by
  classical
  rw [symmSchlafli54_def, Finset.mem_union] at hy
  rcases hy with hy | hy
  · exact inner_e6_schlafli27_mem hx hy
  · have hmem := inner_e6_schlafli27_mem hx (mem_antipodalConfig.mp hy)
    have hneg : ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
        -⟪(x : EuclideanSpace ℝ (Fin 6)),
          (antipodalPoint y : EuclideanSpace ℝ (Fin 6))⟫_ℝ := by
      rw [coe_antipodalPoint, inner_neg_right, neg_neg]
    rw [hneg]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h
    · right; right; linarith
    · right; left; linarith
    · left; linarith

private lemma e6Roots72_subset_dualConfig_symmSchlafli54 :
    (e6Roots72 : Set (EuclideanSphere 6)) ⊆ dualConfig 3 symmSchlafli54 := by
  intro x hx
  rw [mem_dualConfig]
  have hsub : dotProductSet x symmSchlafli54 ⊆ {-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_dotProductSet.mp ht
    exact inner_e6_symmSchlafli_mem hx hy
  calc (dotProductSet x symmSchlafli54).card
      ≤ ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ).card := Finset.card_le_card hsub
    _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)

/-- The symmetrized Schläfli configuration $\overline{\omega}_{54}$ is $3$-stiff on $S^5$. -/
theorem isStiffConfig_symmSchlafli54 : IsStiffConfig 3 symmSchlafli54 :=
  (isStiffConfig_iff 3 symmSchlafli54).mpr ⟨by omega, isSphericalDesignSet_symmSchlafli54,
    ⟨e6Half (fun _ ↦ false),
      e6Roots72_subset_dualConfig_symmSchlafli54 (mem_e6Roots72.mpr (Or.inr ⟨_, rfl⟩))⟩⟩

/-- **Lemma 9.1**: the $3$-dual configuration of the symmetrized Schläfli
configuration $\overline{\omega}_{54}$ is the normalized $E_6$ root system
$\overline{\omega}_{72}$. -/
theorem dualConfig_symmSchlafli54 :
    dualConfig 3 symmSchlafli54 = (e6Roots72 : Set (EuclideanSphere 6)) := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ ?_) e6Roots72_subset_dualConfig_symmSchlafli54
  have hdot : dotProductSet x symmSchlafli54 = {-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} := by
    simpa [show (5 : ℝ) + 3 = 8 by norm_num] using
      dotProductSet_eq_of_isStiffConfig_three (d := 5) (by omega) isStiffConfig_symmSchlafli54 hx
  have hmem_dot : ∀ y ∈ schlafli27,
      ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ ∈
        ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ) := fun y hy ↦ by
    rw [← hdot]
    exact mem_dotProductSet.mpr ⟨y, by rw [symmSchlafli54_def]; exact Finset.mem_union_left _ hy,
      rfl⟩
  have hr : Real.sqrt (3 / 8 : ℝ) = Real.sqrt 3 / (2 * Real.sqrt 2) := sqrt_three_div_eight
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hx5_mem : (x : EuclideanSpace ℝ (Fin 6)) 5 ∈
      ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ) := by
    have h := hmem_dot schlafliPole (mem_schlafli27.mpr (Or.inl rfl))
    rw [inner_fin6, schlafliPole_last] at h
    simpa [schlafliPole_castSucc] using h
  have hmid_mem : ∀ i : Fin 5,
      Real.sqrt 3 / 2 * (x : EuclideanSpace ℝ (Fin 6)) i.castSucc -
        (x : EuclideanSpace ℝ (Fin 6)) 5 / 2 ∈
        ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ) := fun i ↦ by
    have h := hmem_dot (schlafliMid i false) (mem_schlafli27.mpr (Or.inr (Or.inl ⟨i, false, rfl⟩)))
    rw [inner_fin6, schlafliMid_last] at h
    have hsum : ∑ k : Fin 5, (x : EuclideanSpace ℝ (Fin 6)) k.castSucc *
        (schlafliMid i false : EuclideanSpace ℝ (Fin 6)) k.castSucc =
        Real.sqrt 3 / 2 * (x : EuclideanSpace ℝ (Fin 6)) i.castSucc := by
      have hterm : ∀ k : Fin 5, (x : EuclideanSpace ℝ (Fin 6)) k.castSucc *
          (schlafliMid i false : EuclideanSpace ℝ (Fin 6)) k.castSucc =
          if k = i then Real.sqrt 3 / 2 * (x : EuclideanSpace ℝ (Fin 6)) i.castSucc else 0 :=
        fun k ↦ by
          rw [schlafliMid_castSucc]
          by_cases hki : k = i
          · subst hki; simp [signReal_def]; ring
          · simp [hki]
      simp [hterm]
    rw [hsum] at h
    convert h using 1; ring
  have hlin_solve : ∀ (u c d : ℝ),
      Real.sqrt 3 / 2 * u - c * (Real.sqrt 3 / (2 * Real.sqrt 2)) / 2 =
        d * (Real.sqrt 3 / (2 * Real.sqrt 2)) →
      u = (c + 2 * d) / (2 * Real.sqrt 2) := by
    intro u c d h
    have hzero : (Real.sqrt 3 / (4 * Real.sqrt 2)) * (2 * Real.sqrt 2 * u - (c + 2 * d)) = 0 := by
      have heq : (Real.sqrt 3 / (4 * Real.sqrt 2)) * (2 * Real.sqrt 2 * u - (c + 2 * d)) =
          (Real.sqrt 3 / 2 * u - c * (Real.sqrt 3 / (2 * Real.sqrt 2)) / 2) -
            d * (Real.sqrt 3 / (2 * Real.sqrt 2)) := by
        field_simp [hsqrt2_pos.ne']; ring
      rw [heq, h, sub_self]
    have hpos : Real.sqrt 3 / (4 * Real.sqrt 2) ≠ 0 := by positivity
    have h1 : 2 * Real.sqrt 2 * u - (c + 2 * d) = 0 := (mul_eq_zero.mp hzero).resolve_left hpos
    field_simp [hsqrt2_pos.ne']; linarith
  have hhalf_case : ∀ (s5 : Bool),
      (x : EuclideanSpace ℝ (Fin 6)) 5 = signReal s5 * Real.sqrt (3 / 8) → x ∈ e6Roots72 := by
    intro s5 hx5
    have hcoord_abs : ∀ i : Fin 5, |(x : EuclideanSpace ℝ (Fin 6)) i.castSucc| =
        1 / (2 * Real.sqrt 2) := by
      intro i
      have hm := hmid_mem i
      rw [hx5, hr] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hle1 : ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 ≤ 1 := by
        have hsq := sum_sq_fin6 x
        have hle := Finset.single_le_sum (f := fun k : Fin 5 ↦
          ((x : EuclideanSpace ℝ (Fin 6)) k.castSucc) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 6)) 5)]
      set xi := (x : EuclideanSpace ℝ (Fin 6)) i.castSucc
      cases s5
      · simp only [signReal_def, Bool.false_eq_true, ↓reduceIte, one_mul] at hm
        rcases hm with h | h | h
        · rw [hlin_solve xi 1 (-1) (by linarith), show (1 + 2 * -1 : ℝ) = -1 by ring, neg_div,
            abs_neg, abs_of_pos (by positivity)]
        · rw [hlin_solve xi 1 0 (by linarith), show (1 + 2 * 0 : ℝ) = 1 by ring,
            abs_of_pos (by positivity)]
        · exfalso
          rw [hlin_solve xi 1 1 (by linarith), show (1 + 2 * 1 : ℝ) = 3 by ring, div_pow, mul_pow,
            Real.sq_sqrt (by norm_num)] at hle1
          norm_num at hle1
      · simp only [signReal_def, ↓reduceIte, neg_one_mul] at hm
        rcases hm with h | h | h
        · exfalso
          rw [hlin_solve xi (-1) (-1) (by linarith), show (-1 + 2 * -1 : ℝ) = -3 by ring, neg_div,
            neg_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hle1
          norm_num at hle1
        · rw [hlin_solve xi (-1) 0 (by linarith), show (-1 + 2 * 0 : ℝ) = -1 by ring, neg_div,
            abs_neg, abs_of_pos (by positivity)]
        · rw [hlin_solve xi (-1) 1 (by linarith), show (-1 + 2 * 1 : ℝ) = 1 by ring,
            abs_of_pos (by positivity)]
    let ε : Fin 6 → Bool := fun j ↦ decide ((x : EuclideanSpace ℝ (Fin 6)) j < 0)
    have hε5 : ε 5 = s5 := by
      cases s5
      · simp only [ε, hx5, signReal_def, Bool.false_eq_true, ↓reduceIte, one_mul,
          decide_eq_false_iff_not, not_lt]; exact Real.sqrt_nonneg _
      · simp only [ε, hx5, signReal_def, ↓reduceIte, neg_one_mul, decide_eq_true_eq]
        exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hdotw := hmem_dot (schlafliHex (fun _ ↦ false))
      (mem_schlafli27.mpr (Or.inr (Or.inr ⟨fun _ ↦ false, rfl⟩)))
    have hrew : ⟪(x : EuclideanSpace ℝ (Fin 6)),
          (schlafliHex (fun _ ↦ false) : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
        (∑ j : Fin 6, signReal (ε j)) * (Real.sqrt 3 / (8 * Real.sqrt 2)) := by
      rw [inner_fin6, schlafliHex_last,
        Fin.sum_univ_castSucc (f := fun j : Fin 6 ↦ signReal (ε j)), add_mul, Finset.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
      · rw [schlafliHex_castSucc, eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc),
          hcoord_abs i]
        have hev0 : evenSign5 (fun _ ↦ false) i = false := by
          refine Fin.lastCases ?_ (fun _ ↦ by simp [evenSign5_def]) i
          rw [evenSign5_def, Fin.snoc_last]; simp [minusCount_def]
        have hsr0 : signReal (evenSign5 (fun _ ↦ false) i) = 1 := by rw [hev0, signReal_def]; rfl
        rw [hsr0]
        change (signReal (ε i.castSucc) * (1 / (2 * Real.sqrt 2))) * (1 * Real.sqrt 3 / 4) =
          signReal (ε i.castSucc) * (Real.sqrt 3 / (8 * Real.sqrt 2))
        ring
      · change (x : EuclideanSpace ℝ (Fin 6)) 5 * (1 / 4) =
          signReal (ε 5) * (Real.sqrt 3 / (8 * Real.sqrt 2))
        rw [hx5, hr, hε5]; ring
    rw [hrew] at hdotw
    have hε_eq := eq_oddSign6_of_odd (odd_minusCount_of_sum_signReal_mul_mem hdotw)
    refine mem_e6Roots72.mpr (Or.inr ⟨fun i : Fin 5 ↦ ε i.castSucc, ext_sphere6 (fun i ↦ ?_) ?_⟩)
    · rw [e6Half_castSucc, eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc),
        hcoord_abs i]; ring
    · rw [e6Half_last, hx5, hr, show oddSign6 (fun i : Fin 5 ↦ ε i.castSucc) 5 = s5 by
        rw [← hε_eq, hε5]]; ring
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx5_mem
  rcases hx5_mem with hx5_neg | hx5_zero | hx5_pos
  · exact hhalf_case true (by rw [hx5_neg, signReal_def]; simp)
  · -- Case x_6 = 0
    have hcoord : ∀ i : Fin 5, (x : EuclideanSpace ℝ (Fin 6)) i.castSucc = 0 ∨
        |(x : EuclideanSpace ℝ (Fin 6)) i.castSucc| = 1 / Real.sqrt 2 := by
      intro i
      have hm := hmid_mem i
      rw [hx5_zero, hr] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      set xi := (x : EuclideanSpace ℝ (Fin 6)) i.castSucc
      rcases hm with h | h | h
      · right
        rw [hlin_solve xi 0 (-1) (by linarith), show (0 + 2 * -1 : ℝ) / (2 * Real.sqrt 2) =
          -(1 / Real.sqrt 2) by ring, abs_neg, abs_of_pos (by positivity)]
      · left
        rw [hlin_solve xi 0 0 (by linarith)]; ring
      · right
        rw [hlin_solve xi 0 1 (by linarith), show (0 + 2 * 1 : ℝ) / (2 * Real.sqrt 2) =
          1 / Real.sqrt 2 by ring, abs_of_pos (by positivity)]
    let S : Finset (Fin 5) :=
      Finset.univ.filter fun i : Fin 5 ↦ (x : EuclideanSpace ℝ (Fin 6)) i.castSucc ≠ 0
    have hS_sq : ∀ i : Fin 5, ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 =
        if i ∈ S then 1 / 2 else 0 := fun i ↦ by
      rcases hcoord i with h0 | habs
      · simp [S, h0]
      · have hne : (x : EuclideanSpace ℝ (Fin 6)) i.castSucc ≠ 0 := fun h0 ↦ by
          rw [h0, abs_zero] at habs; exact (div_pos one_pos hsqrt2_pos).ne habs
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        simp only [hiS, ↓reduceIte]
        rw [← sq_abs, habs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hS_card : S.card = 2 := by
      have hsq := sum_sq_fin6 x
      rw [hx5_zero] at hsq
      simp_rw [hS_sq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hsq
      exact_mod_cast (by linarith : (S.card : ℝ) = 2)
    obtain ⟨i₁, i₂, hne, hSeq⟩ := Finset.card_eq_two.mp hS_card
    have hmk : ∀ (a b : Fin 5) (hab : a < b), S = {a, b} → x ∈ e6Roots72 := by
      intro a b hab hSab
      let sa : Bool := decide ((x : EuclideanSpace ℝ (Fin 6)) a.castSucc < 0)
      let sb : Bool := decide ((x : EuclideanSpace ℝ (Fin 6)) b.castSucc < 0)
      have haS : a ∈ S := by rw [hSab]; simp
      have hbS : b ∈ S := by rw [hSab]; simp
      have ha_abs : |(x : EuclideanSpace ℝ (Fin 6)) a.castSucc| = 1 / Real.sqrt 2 :=
        (hcoord a).resolve_left (Finset.mem_filter.mp haS).2
      have hb_abs : |(x : EuclideanSpace ℝ (Fin 6)) b.castSucc| = 1 / Real.sqrt 2 :=
        (hcoord b).resolve_left (Finset.mem_filter.mp hbS).2
      refine mem_e6Roots72.mpr (Or.inl ⟨a, b, hab, sa, sb, ext_sphere6 (fun k ↦ ?_) ?_⟩)
      · rw [e6Pair_castSucc]
        by_cases hka : k = a
        · subst hka
          simp only [↓reduceIte]
          rw [eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) k.castSucc), ha_abs]
          ring
        · by_cases hkb : k = b
          · subst hkb
            simp only [hka, ↓reduceIte]
            rw [eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) k.castSucc), hb_abs]
            ring
          · simp only [hka, hkb, ↓reduceIte]
            have hnot : k ∉ S := by simp [hSab, hka, hkb]
            simpa [S] using hnot
      · rw [e6Pair_last, hx5_zero]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmk i₁ i₂ hlt hSeq
    · exact hmk i₂ i₁ hgt (by rw [hSeq, Finset.pair_comm])
  · exact hhalf_case false (by rw [hx5_pos, signReal_def]; simp)

/-! ### 3. Lemma 9.2 ($\mathcal{D}_3(\overline{\omega}_{72}) = \overline{\omega}_{54}$) -/

private lemma symmSchlafli54_subset_dualConfig_e6Roots72 :
    (symmSchlafli54 : Set (EuclideanSphere 6)) ⊆ dualConfig 3 e6Roots72 := by
  intro x hx
  rw [mem_dualConfig]
  have hsub : dotProductSet x e6Roots72 ⊆ {-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_dotProductSet.mp ht
    rw [real_inner_comm]
    exact inner_e6_symmSchlafli_mem hy hx
  calc (dotProductSet x e6Roots72).card
      ≤ ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ).card := Finset.card_le_card hsub
    _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)

/-- The normalized $E_6$ root system $\overline{\omega}_{72}$ is $3$-stiff on $S^5$. -/
theorem isStiffConfig_e6Roots72 : IsStiffConfig 3 e6Roots72 :=
  (isStiffConfig_iff 3 e6Roots72).mpr ⟨by omega, isSphericalDesignSet_e6Roots72,
    ⟨schlafliPole, symmSchlafli54_subset_dualConfig_e6Roots72 (by
      classical
      rw [symmSchlafli54_def]
      exact Finset.mem_union_left _ (mem_schlafli27.mpr (Or.inl rfl)))⟩⟩

private lemma exists_e6Pair_of_ne {k l : Fin 5} (hkl : k ≠ l) (sk sl : Bool) :
    ∃ y ∈ e6Roots72, ∀ x : EuclideanSphere 6,
      ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
        (signReal sk * (x : EuclideanSpace ℝ (Fin 6)) k.castSucc +
          signReal sl * (x : EuclideanSpace ℝ (Fin 6)) l.castSucc) / Real.sqrt 2 := by
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · exact ⟨e6Pair k l hlt sk sl, mem_e6Roots72.mpr (Or.inl ⟨k, l, hlt, sk, sl, rfl⟩),
      fun x ↦ inner_e6Pair x k l hlt sk sl⟩
  · exact ⟨e6Pair l k hgt sl sk, mem_e6Roots72.mpr (Or.inl ⟨l, k, hgt, sl, sk, rfl⟩),
      fun x ↦ by rw [inner_e6Pair, add_comm]⟩

/-- **Lemma 9.2**: the $3$-dual configuration of the normalized $E_6$ root system
$\overline{\omega}_{72}$ is the symmetrized Schläfli configuration $\overline{\omega}_{54}$. -/
theorem dualConfig_e6Roots72 :
    dualConfig 3 e6Roots72 = (symmSchlafli54 : Set (EuclideanSphere 6)) := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ ?_) symmSchlafli54_subset_dualConfig_e6Roots72
  have hdot : dotProductSet x e6Roots72 = {-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} := by
    simpa [show (5 : ℝ) + 3 = 8 by norm_num] using
      dotProductSet_eq_of_isStiffConfig_three (d := 5) (by omega) isStiffConfig_e6Roots72 hx
  have hcard_le : (dotProductSet x e6Roots72).card ≤ 3 := mem_dualConfig.mp hx
  have hr : Real.sqrt (3 / 8 : ℝ) = Real.sqrt 3 / (2 * Real.sqrt 2) := sqrt_three_div_eight
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpos_eq_r : ∀ {t : ℝ}, 0 < t → t ∈ dotProductSet x e6Roots72 →
      t = Real.sqrt 3 / (2 * Real.sqrt 2) := fun {t} ht hmem ↦ by
    rw [hdot, hr, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exfalso; linarith [show (0 : ℝ) < Real.sqrt 3 / (2 * Real.sqrt 2) by positivity]
    · exfalso; linarith
    · exact h
  have hpair_mem : ∀ {k l : Fin 5} (_ : k ≠ l) (sk sl : Bool),
      (signReal sk * (x : EuclideanSpace ℝ (Fin 6)) k.castSucc +
        signReal sl * (x : EuclideanSpace ℝ (Fin 6)) l.castSucc) / Real.sqrt 2 ∈
        dotProductSet x e6Roots72 := fun hkl sk sl ↦ by
    obtain ⟨y, hy, hinner⟩ := exists_e6Pair_of_ne hkl sk sl
    exact mem_dotProductSet.mpr ⟨y, hy, hinner x⟩
  -- Step 1: all nonzero |x_i| (i < 5) are equal
  have heq_abs : ∀ {k l : Fin 5},
      (x : EuclideanSpace ℝ (Fin 6)) k.castSucc ≠ 0 →
      (x : EuclideanSpace ℝ (Fin 6)) l.castSucc ≠ 0 →
      |(x : EuclideanSpace ℝ (Fin 6)) k.castSucc| =
        |(x : EuclideanSpace ℝ (Fin 6)) l.castSucc| := by
    have hnot_lt : ∀ {k l : Fin 5},
        0 < |(x : EuclideanSpace ℝ (Fin 6)) k.castSucc| →
        |(x : EuclideanSpace ℝ (Fin 6)) k.castSucc| <
          |(x : EuclideanSpace ℝ (Fin 6)) l.castSucc| → False := by
      intro k l hpos hlt
      have hkl : k ≠ l := fun h ↦ by subst h; exact lt_irrefl _ hlt
      let sk : Bool := decide ((x : EuclideanSpace ℝ (Fin 6)) k.castSucc < 0)
      let sl : Bool := decide ((x : EuclideanSpace ℝ (Fin 6)) l.castSucc < 0)
      set ak := |(x : EuclideanSpace ℝ (Fin 6)) k.castSucc|
      set al := |(x : EuclideanSpace ℝ (Fin 6)) l.castSucc|
      have hm1 : (-ak - al) / Real.sqrt 2 ∈ dotProductSet x e6Roots72 := by
        convert hpair_mem hkl (!sk) (!sl) using 2
        rw [signReal_not, signReal_not, neg_mul, neg_mul, signReal_mul_eq_abs, signReal_mul_eq_abs]
        ring
      have hm2 : (ak - al) / Real.sqrt 2 ∈ dotProductSet x e6Roots72 := by
        convert hpair_mem hkl sk (!sl) using 2
        rw [signReal_not, neg_mul, signReal_mul_eq_abs, signReal_mul_eq_abs]; ring
      have hm3 : (-ak + al) / Real.sqrt 2 ∈ dotProductSet x e6Roots72 := by
        convert hpair_mem hkl (!sk) sl using 2
        rw [signReal_not, neg_mul, signReal_mul_eq_abs, signReal_mul_eq_abs]
      have hm4 : (ak + al) / Real.sqrt 2 ∈ dotProductSet x e6Roots72 := by
        convert hpair_mem hkl sk sl using 2
        rw [signReal_mul_eq_abs, signReal_mul_eq_abs]
      have h12 : (-ak - al) / Real.sqrt 2 < (ak - al) / Real.sqrt 2 :=
        div_lt_div_of_pos_right (by linarith) hsqrt2_pos
      have h23 : (ak - al) / Real.sqrt 2 < (-ak + al) / Real.sqrt 2 :=
        div_lt_div_of_pos_right (by linarith) hsqrt2_pos
      have h34 : (-ak + al) / Real.sqrt 2 < (ak + al) / Real.sqrt 2 :=
        div_lt_div_of_pos_right (by linarith) hsqrt2_pos
      let T : Finset ℝ :=
        {(-ak - al) / Real.sqrt 2, (ak - al) / Real.sqrt 2,
          (-ak + al) / Real.sqrt 2, (ak + al) / Real.sqrt 2}
      have hT_sub : T ⊆ dotProductSet x e6Roots72 := by
        intro t ht
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      have hT_card : T.card = 4 := by
        dsimp only [T]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h34.ne]
        · simp [h23.ne, (h23.trans h34).ne]
        · simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]
      have hle4 := Finset.card_le_card hT_sub
      omega
    intro k l hk hl
    rcases lt_trichotomy |(x : EuclideanSpace ℝ (Fin 6)) k.castSucc|
        |(x : EuclideanSpace ℝ (Fin 6)) l.castSucc| with hlt | heq | hgt
    · exact absurd hlt (fun h ↦ hnot_lt (abs_pos.mpr hk) h)
    · exact heq
    · exact absurd hgt (fun h ↦ hnot_lt (abs_pos.mpr hl) h)
  let S : Finset (Fin 5) :=
    Finset.univ.filter fun i : Fin 5 ↦ (x : EuclideanSpace ℝ (Fin 6)) i.castSucc ≠ 0
  -- Case S = ∅ (k = 0): x = (0, 0, 0, 0, 0, ±1)
  by_cases hS0 : S = ∅
  · have hx50 : ∀ i : Fin 5, (x : EuclideanSpace ℝ (Fin 6)) i.castSucc = 0 := fun i ↦ by
      by_contra hne
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hS0] at hi; exact Finset.notMem_empty i hi
    have hsq := sum_sq_fin6 x
    simp only [hx50, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add] at hsq
    have hpm : (x : EuclideanSpace ℝ (Fin 6)) 5 = 1 ∨ (x : EuclideanSpace ℝ (Fin 6)) 5 = -1 := by
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    rw [Finset.mem_coe, symmSchlafli54_def, Finset.mem_union]
    rcases hpm with h1 | hm1
    · left
      refine mem_schlafli27.mpr (Or.inl (ext_sphere6 (fun i ↦ ?_) ?_))
      · rw [hx50 i, schlafliPole_castSucc]
      · rw [h1, schlafliPole_last]
    · right
      rw [mem_antipodalConfig]
      refine mem_schlafli27.mpr (Or.inl (ext_sphere6 (fun i ↦ ?_) ?_))
      · simp [hx50 i, schlafliPole_castSucc]
      · simp [hm1, schlafliPole_last]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
    set a : ℝ := |(x : EuclideanSpace ℝ (Fin 6)) i₀.castSucc|
    have ha_pos : 0 < a := abs_pos.mpr (Finset.mem_filter.mp hi₀).2
    have hS_abs : ∀ i ∈ S, |(x : EuclideanSpace ℝ (Fin 6)) i.castSucc| = a := fun i hi ↦
      heq_abs (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi₀).2
    have hnotS : ∀ i : Fin 5, i ∉ S → (x : EuclideanSpace ℝ (Fin 6)) i.castSucc = 0 :=
      fun i hi ↦ by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hnorm_a : (S.card : ℝ) * a ^ 2 + ((x : EuclideanSpace ℝ (Fin 6)) 5) ^ 2 = 1 := by
      have hsq := sum_sq_fin6 x
      have hterm : ∀ i : Fin 5, ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2 =
          if i ∈ S then a ^ 2 else 0 := fun i ↦ by
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]; rw [← sq_abs, hS_abs i hi]
        · simp only [hi, ↓reduceIte]; rw [hnotS i hi]; norm_num
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hsq
      exact hsq
    -- Step 2: rule out x_6 = 0
    have hx5_ne : (x : EuclideanSpace ℝ (Fin 6)) 5 ≠ 0 := by
      intro hx5_zero
      rw [hx5_zero, zero_pow (by norm_num), add_zero] at hnorm_a
      let b0 : Fin 5 → Bool := fun i ↦ decide ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc < 0)
      have hdot_b0 : ⟪(x : EuclideanSpace ℝ (Fin 6)),
            (e6Half b0 : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
          (S.card : ℝ) * a / (2 * Real.sqrt 2) := by
        rw [inner_e6Half, hx5_zero, mul_zero, zero_div, mul_zero, add_zero]
        have hterm : ∀ i : Fin 5, signReal (b0 i) *
            ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc / (2 * Real.sqrt 2)) =
            if i ∈ S then a / (2 * Real.sqrt 2) else 0 := fun i ↦ by
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte]; rw [← mul_div_assoc, signReal_mul_eq_abs, hS_abs i hi]
          · simp only [hi, ↓reduceIte]; rw [hnotS i hi, zero_div, mul_zero]
        simp [hterm, mul_div_assoc]
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
      have hb0_eq : (S.card : ℝ) * a / (2 * Real.sqrt 2) = Real.sqrt 3 / (2 * Real.sqrt 2) :=
        hpos_eq_r (by positivity) (mem_dotProductSet.mpr ⟨e6Half b0,
          mem_e6Roots72.mpr (Or.inr ⟨b0, rfl⟩), hdot_b0⟩)
      have hka : (S.card : ℝ) * a = Real.sqrt 3 := by
        have := congrArg (fun t ↦ 2 * Real.sqrt 2 * t) hb0_eq
        field_simp [hsqrt2_pos.ne'] at this; linarith
      have hcard3 : S.card = 3 := by
        have hsq : ((S.card : ℝ) * a) ^ 2 = 3 := by rw [hka, Real.sq_sqrt (by norm_num)]
        have hS3 : (S.card : ℝ) = 3 := by nlinarith
        exact_mod_cast hS3
      let b1 : Fin 5 → Bool := Function.update b0 i₀ (!(b0 i₀))
      have hdot_b1 : ⟪(x : EuclideanSpace ℝ (Fin 6)),
            (e6Half b1 : EuclideanSpace ℝ (Fin 6))⟫_ℝ = a / (2 * Real.sqrt 2) := by
        rw [inner_e6Half, hx5_zero, mul_zero, zero_div, mul_zero, add_zero,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi0_term : signReal (b1 i₀) *
            ((x : EuclideanSpace ℝ (Fin 6)) i₀.castSucc / (2 * Real.sqrt 2)) =
            -(a / (2 * Real.sqrt 2)) := by
          simp only [b1, Function.update_self, signReal_not]
          rw [neg_mul, ← mul_div_assoc, signReal_mul_eq_abs]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, signReal (b1 i) *
            ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc / (2 * Real.sqrt 2)) =
            2 * (a / (2 * Real.sqrt 2)) := by
          have hterm : ∀ i ∈ Finset.univ.erase i₀, signReal (b1 i) *
              ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc / (2 * Real.sqrt 2)) =
              if i ∈ S.erase i₀ then a / (2 * Real.sqrt 2) else 0 := fun i hi ↦ by
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp only [b1, Function.update_of_ne hne]
            by_cases hiS : i ∈ S
            · have hiSe : i ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hne, hiS⟩
              simp only [hiSe, ↓reduceIte]
              rw [← mul_div_assoc, signReal_mul_eq_abs, hS_abs i hiS]
            · have hiSe : i ∉ S.erase i₀ := fun h ↦ hiS (Finset.mem_of_mem_erase h)
              simp only [hiSe, ↓reduceIte, hnotS i hiS, zero_div, mul_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr (Finset.erase_subset_erase i₀ (Finset.subset_univ S)),
            Finset.sum_const, Finset.card_erase_of_mem hi₀, hcard3, nsmul_eq_mul]
          norm_num
        rw [hi0_term, hrest]; ring
      have hb1_eq : a / (2 * Real.sqrt 2) = Real.sqrt 3 / (2 * Real.sqrt 2) :=
        hpos_eq_r (by positivity) (mem_dotProductSet.mpr ⟨e6Half b1,
          mem_e6Roots72.mpr (Or.inr ⟨b1, rfl⟩), hdot_b1⟩)
      have ha3 : a = Real.sqrt 3 := by
        have := congrArg (fun t ↦ 2 * Real.sqrt 2 * t) hb1_eq
        field_simp [hsqrt2_pos.ne'] at this; linarith
      rw [hcard3, ha3, Real.sq_sqrt (by norm_num)] at hnorm_a
      norm_num at hnorm_a
    -- Step 3: case split on S.card ∈ {1, 2, 3, 4, 5}
    have hcard_le5 : S.card ≤ 5 := by
      simpa using Finset.card_le_card (Finset.subset_univ S)
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    have hcases : S.card = 1 ∨ (2 ≤ S.card ∧ S.card ≤ 4) ∨ S.card = 5 := by omega
    rcases hcases with hcard1 | ⟨hge2, hle4⟩ | hcard5
    · -- Case k = 1: x is in the 10-block of schlafli27 or -schlafli27
      have hSeq : S = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi₀, fun j hj ↦ by
          by_contra hne
          have h2 : ({i₀, j} : Finset (Fin 5)).card ≤ S.card :=
            Finset.card_le_card
              (Finset.insert_subset_iff.mpr ⟨hi₀, Finset.singleton_subset_iff.mpr hj⟩)
          rw [Finset.card_pair (Ne.symm hne), hcard1] at h2; omega⟩
      let j₀ : Fin 5 := if i₀ = 0 then 1 else 0
      have hij : i₀ ≠ j₀ := by fin_cases i₀ <;> decide
      have hj0_zero : (x : EuclideanSpace ℝ (Fin 6)) j₀.castSucc = 0 :=
        hnotS j₀ (by simp [hSeq, hij.symm])
      let si : Bool := decide ((x : EuclideanSpace ℝ (Fin 6)) i₀.castSucc < 0)
      have ha_mem : a / Real.sqrt 2 ∈ dotProductSet x e6Roots72 := by
        convert hpair_mem hij si false using 2
        rw [hj0_zero, mul_zero, add_zero, signReal_mul_eq_abs]
      have ha_eq : a = Real.sqrt 3 / 2 := by
        have h := hpos_eq_r (by positivity) ha_mem
        have h2 := congrArg (fun t ↦ 2 * Real.sqrt 2 * t) h
        field_simp [hsqrt2_pos.ne'] at h2; linarith
      have hi0_abs : |(x : EuclideanSpace ℝ (Fin 6)) i₀.castSucc| = Real.sqrt 3 / 2 := ha_eq
      rw [hcard1, ha_eq, div_pow, Real.sq_sqrt (by norm_num)] at hnorm_a
      have hx5_sq : ((x : EuclideanSpace ℝ (Fin 6)) 5) ^ 2 = (1 / 2 : ℝ) ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx5_sq with hx5_p | hx5_n
      · rw [Finset.mem_coe, symmSchlafli54_def, Finset.mem_union]
        right; rw [mem_antipodalConfig]
        refine mem_schlafli27.mpr (Or.inr (Or.inl ⟨i₀, !si, ext_sphere6 (fun k ↦ ?_) ?_⟩))
        · rw [coe_antipodalPoint, PiLp.neg_apply, schlafliMid_castSucc]
          by_cases hki : k = i₀
          · subst hki; simp only [↓reduceIte, signReal_not]
            rw [eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) k.castSucc), hi0_abs]
            change -(signReal si * (Real.sqrt 3 / 2)) = -signReal si * Real.sqrt 3 / 2; ring
          · simp only [hki, ↓reduceIte, hnotS k (by simp [hSeq, hki]), neg_zero]
        · rw [coe_antipodalPoint, PiLp.neg_apply, schlafliMid_last, hx5_p]
      · rw [Finset.mem_coe, symmSchlafli54_def, Finset.mem_union]; left
        refine mem_schlafli27.mpr (Or.inr (Or.inl ⟨i₀, si, ext_sphere6 (fun k ↦ ?_) ?_⟩))
        · rw [schlafliMid_castSucc]
          by_cases hki : k = i₀
          · subst hki; simp only [↓reduceIte]
            rw [eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) k.castSucc), hi0_abs]
            change signReal si * (Real.sqrt 3 / 2) = signReal si * Real.sqrt 3 / 2; ring
          · simp only [hki, ↓reduceIte]; exact hnotS k (by simp [hSeq, hki])
        · rw [schlafliMid_last, hx5_n]
    · -- Case 2 ≤ k ≤ 4: contradiction via a/√2 and 2a/√2 both positive in dotProductSet
      obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hcompl : (Finset.univ \ S).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hdiff := Finset.le_card_sdiff S Finset.univ
        simp only [Finset.card_univ, Fintype.card_fin] at hdiff; omega
      obtain ⟨j₀, hj₀⟩ := hcompl
      have hj0_notS : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀).2
      have h1j : i₁ ≠ j₀ := fun h ↦ hj0_notS (h ▸ hi₁)
      let s1 : Bool := decide ((x : EuclideanSpace ℝ (Fin 6)) i₁.castSucc < 0)
      let s2 : Bool := decide ((x : EuclideanSpace ℝ (Fin 6)) i₂.castSucc < 0)
      have hm1 : a / Real.sqrt 2 ∈ dotProductSet x e6Roots72 := by
        convert hpair_mem h1j s1 false using 2
        rw [hnotS j₀ hj0_notS, mul_zero, add_zero, signReal_mul_eq_abs, hS_abs i₁ hi₁]
      have hm2 : (2 * a) / Real.sqrt 2 ∈ dotProductSet x e6Roots72 := by
        convert hpair_mem h12 s1 s2 using 2
        rw [signReal_mul_eq_abs, signReal_mul_eq_abs, hS_abs i₁ hi₁, hS_abs i₂ hi₂]; ring
      have hcontra := (hpos_eq_r (by positivity) hm1).trans (hpos_eq_r (by positivity) hm2).symm
      have : a = 2 * a := by
        have := congrArg (fun t ↦ Real.sqrt 2 * t) hcontra
        field_simp [hsqrt2_pos.ne'] at this; linarith
      linarith
    · -- Case k = 5: all |x_1| = ... = |x_5| = √3/4, |x_6| = 1/4, even minus-sign parity
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard5)
      have hall_abs : ∀ i : Fin 5, |(x : EuclideanSpace ℝ (Fin 6)) i.castSucc| = a := fun i ↦
        hS_abs i (hS_univ ▸ Finset.mem_univ i)
      let s0 : Bool := decide ((x : EuclideanSpace ℝ (Fin 6)) (0 : Fin 5).castSucc < 0)
      let s1 : Bool := decide ((x : EuclideanSpace ℝ (Fin 6)) (1 : Fin 5).castSucc < 0)
      have hm2 : (2 * a) / Real.sqrt 2 ∈ dotProductSet x e6Roots72 := by
        convert hpair_mem (show (0 : Fin 5) ≠ 1 by decide) s0 s1 using 2
        rw [signReal_mul_eq_abs, signReal_mul_eq_abs, hall_abs 0, hall_abs 1]; ring
      have ha_eq : a = Real.sqrt 3 / 4 := by
        have h2 := congrArg (fun t ↦ 4 * Real.sqrt 2 * t) (hpos_eq_r (by positivity) hm2)
        field_simp [hsqrt2_pos.ne'] at h2; linarith
      rw [hcard5, ha_eq, div_pow, Real.sq_sqrt (by norm_num)] at hnorm_a
      have hx5_abs : |(x : EuclideanSpace ℝ (Fin 6)) 5| = 1 / 4 :=
        (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; linarith)
      let ε : Fin 6 → Bool := fun j ↦ decide ((x : EuclideanSpace ℝ (Fin 6)) j < 0)
      let δ : Fin 6 → Bool := oddSign6 (fun _ ↦ false)
      have hdotu : ⟪(x : EuclideanSpace ℝ (Fin 6)),
            (e6Half (fun _ ↦ false) : EuclideanSpace ℝ (Fin 6))⟫_ℝ ∈
          ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ) := by
        rw [← hdot]
        exact mem_dotProductSet.mpr ⟨e6Half (fun _ ↦ false),
          mem_e6Roots72.mpr (Or.inr ⟨fun _ ↦ false, rfl⟩), rfl⟩
      have hrew : ⟪(x : EuclideanSpace ℝ (Fin 6)),
            (e6Half (fun _ ↦ false) : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
          (∑ j : Fin 6, signReal (xor (ε j) (δ j))) * (Real.sqrt 3 / (8 * Real.sqrt 2)) := by
        rw [inner_e6Half,
          Fin.sum_univ_castSucc (f := fun j : Fin 6 ↦ signReal (xor (ε j) (δ j))),
          add_mul, Finset.sum_mul]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
        · rw [eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc), hall_abs i, ha_eq]
          have hδi : δ i.castSucc = false := by simp [δ, oddSign6_def]
          rw [hδi, Bool.xor_false, signReal_def]; simp; ring
        · change signReal (δ 5) * (Real.sqrt 3 * (x : EuclideanSpace ℝ (Fin 6)) 5 /
              (2 * Real.sqrt 2)) =
            signReal (xor (ε 5) (δ 5)) * (Real.sqrt 3 / (8 * Real.sqrt 2))
          rw [eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) 5), hx5_abs]
          have : signReal (δ 5) * (Real.sqrt 3 * (signReal (ε 5) * (1 / 4)) / (2 * Real.sqrt 2)) =
              (signReal (ε 5) * signReal (δ 5)) * (Real.sqrt 3 / (8 * Real.sqrt 2)) := by ring
          rw [this, signReal_mul]
      rw [hrew] at hdotu
      have hε_even : Even (minusCount ε) := by
        have hmod := minusCount_xor_mod_two ε δ
        have hδ_odd : Odd (minusCount δ) := odd_minusCount_oddSign6 (fun _ ↦ false)
        rcases hδ_odd with ⟨m₁, hm₁⟩
        rcases odd_minusCount_of_sum_signReal_mul_mem hdotu with ⟨m₂, hm₂⟩
        rw [Nat.even_iff]; omega
      have h5sum : minusCount ε = minusCount (fun i : Fin 5 ↦ ε i.castSucc) +
          if ε 5 then 1 else 0 := by
        rw [minusCount_def, Fin.sum_univ_castSucc, minusCount_def]; rfl
      rw [Finset.mem_coe, symmSchlafli54_def, Finset.mem_union]
      cases hε5 : ε 5
      · left
        have hfirst_even : Even (minusCount (fun i : Fin 5 ↦ ε i.castSucc)) := by
          have heq_mc : minusCount (fun i : Fin 5 ↦ ε i.castSucc) = minusCount ε := by
            simp [hε5] at h5sum; exact h5sum.symm
          rw [heq_mc]; exact hε_even
        have heq5 := eq_evenSign5_of_even hfirst_even
        refine mem_schlafli27.mpr (Or.inr (Or.inr
          ⟨fun i : Fin 4 ↦ ε i.castSucc.castSucc, ext_sphere6 (fun i ↦ ?_) ?_⟩))
        · rw [schlafliHex_castSucc, eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc),
            hall_abs i, ha_eq, (congrFun heq5 i).symm]; ring
        · rw [schlafliHex_last, eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) 5), hx5_abs]
          change signReal (ε 5) * (1 / 4) = 1 / 4; rw [hε5, signReal_def]; simp
      · right; rw [mem_antipodalConfig]
        have hfirst_even : Even (minusCount (fun i : Fin 5 ↦ !(ε i.castSucc))) := by
          have hnot := minusCount_not (fun i : Fin 5 ↦ ε i.castSucc)
          rcases hε_even with ⟨m, hm⟩
          simp only [hε5, ↓reduceIte] at h5sum; rw [Nat.even_iff]; omega
        have heq5 := eq_evenSign5_of_even hfirst_even
        refine mem_schlafli27.mpr (Or.inr (Or.inr
          ⟨fun i : Fin 4 ↦ !(ε i.castSucc.castSucc), ext_sphere6 (fun i ↦ ?_) ?_⟩))
        · rw [coe_antipodalPoint, PiLp.neg_apply, schlafliHex_castSucc,
            eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc), hall_abs i, ha_eq,
            (congrFun heq5 i).symm, signReal_not]; ring
        · rw [coe_antipodalPoint, PiLp.neg_apply, schlafliHex_last,
            eq_signReal_mul_abs ((x : EuclideanSpace ℝ (Fin 6)) 5), hx5_abs]
          change -(signReal (ε 5) * (1 / 4)) = 1 / 4; rw [hε5, signReal_def]; simp

/-! ### 4. Theorem 9.3 (Universal Minima for $\overline{\omega}_{54}$ and $E_6$ Roots) -/

/-- **Theorem 9.3(i) (existence of minima on $\overline{\omega}_{72}$)**: for every potential
function $f$ differentiable up to order $3$ on $(0, 4)$ with convex $f^{(4)}$ on $(0, 4)$,
$p_f(\cdot, \overline{\omega}_{54})$ attains its absolute minimum over $S^5$ at every point of
$\overline{\omega}_{72}$. -/
theorem sphericalPotential_le_symmSchlafli54 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere 6} (hy : y ∈ e6Roots72) (x : EuclideanSphere 6) :
    sphericalPotential f symmSchlafli54 y ≤ sphericalPotential f symmSchlafli54 x :=
  sphericalPotential_le_of_isStiffConfig (d := 5) (m := 3) (by omega) hf hf_diff hf_conv
    isStiffConfig_symmSchlafli54 (dualConfig_symmSchlafli54.symm ▸ hy) x

/-- **Theorem 9.3(i) (strict uniqueness)**: when $f^{(4)}$ is strictly convex on $(0, 4)$, a point
$z \in S^5$ attains `minPotential f symmSchlafli54` iff $z \in \overline{\omega}_{72}$. -/
theorem eq_minPotential_iff_mem_e6Roots72_symmSchlafli54 {f : ℝ → EReal}
    (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere 6) :
    sphericalPotential f symmSchlafli54 z = minPotential f symmSchlafli54 ↔ z ∈ e6Roots72 := by
  simpa [dualConfig_symmSchlafli54] using
    eq_minPotential_iff_mem_dualConfig_of_isStiffConfig (d := 5) (m := 3) (by omega) hf hf_diff
      hf_sconv isStiffConfig_symmSchlafli54 z

/-- **Theorem 9.3(i) (universal minima)**: every point of $\overline{\omega}_{72}$ is a universal
minimum of $\overline{\omega}_{54}$ on $S^5$. -/
theorem isUniversalMinimum_symmSchlafli54 {y : EuclideanSphere 6} (hy : y ∈ e6Roots72) :
    IsUniversalMinimum symmSchlafli54 y :=
  isUniversalMinimum_of_isStiffConfig (d := 5) (m := 3) (by omega)
    isStiffConfig_symmSchlafli54 (dualConfig_symmSchlafli54.symm ▸ hy)

/-- **Theorem 9.3(ii) (existence of minima on $\overline{\omega}_{54}$)**: for every potential
function $f$ differentiable up to order $3$ on $(0, 4)$ with convex $f^{(4)}$ on $(0, 4)$,
$p_f(\cdot, \overline{\omega}_{72})$ attains its absolute minimum over $S^5$ at every point of
$\overline{\omega}_{54}$. -/
theorem sphericalPotential_le_e6Roots72 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere 6} (hy : y ∈ symmSchlafli54) (x : EuclideanSphere 6) :
    sphericalPotential f e6Roots72 y ≤ sphericalPotential f e6Roots72 x :=
  sphericalPotential_le_of_isStiffConfig (d := 5) (m := 3) (by omega) hf hf_diff hf_conv
    isStiffConfig_e6Roots72 (dualConfig_e6Roots72.symm ▸ hy) x

/-- **Theorem 9.3(ii) (strict uniqueness)**: when $f^{(4)}$ is strictly convex on $(0, 4)$, a point
$z \in S^5$ attains `minPotential f e6Roots72` iff $z \in \overline{\omega}_{54}$. -/
theorem eq_minPotential_iff_mem_symmSchlafli54_e6Roots72 {f : ℝ → EReal}
    (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere 6) :
    sphericalPotential f e6Roots72 z = minPotential f e6Roots72 ↔ z ∈ symmSchlafli54 := by
  simpa [dualConfig_e6Roots72] using
    eq_minPotential_iff_mem_dualConfig_of_isStiffConfig (d := 5) (m := 3) (by omega) hf hf_diff
      hf_sconv isStiffConfig_e6Roots72 z

/-- **Theorem 9.3(ii) (universal minima)**: every point of $\overline{\omega}_{54}$ is a universal
minimum of $\overline{\omega}_{72}$ on $S^5$. -/
theorem isUniversalMinimum_e6Roots72 {y : EuclideanSphere 6} (hy : y ∈ symmSchlafli54) :
    IsUniversalMinimum e6Roots72 y :=
  isUniversalMinimum_of_isStiffConfig (d := 5) (m := 3) (by omega)
    isStiffConfig_e6Roots72 (dualConfig_e6Roots72.symm ▸ hy)

end Papers.arxiv_2212_04594

end
