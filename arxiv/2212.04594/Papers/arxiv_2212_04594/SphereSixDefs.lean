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

public import Papers.arxiv_2212_04594.MainTheorems

/-!
# Definitions of $S^6$ Configurations: Kissing $56$ and $E_7$ Roots $126$

Foundational definitions and structural properties for Section 10 of Sergiy
Borodachov, *Absolute Minima of Potentials of a Certain Class of Spherical Designs*
(`arXiv:2212.04594`):

1. **Explicit isometry $\mathbb{R}^7 \xrightarrow{\sim} \mathcal{H} \subset \mathbb{R}^8$**:
   using the $8 \times 8$ Walsh–Hadamard matrix (dropping the constant all-ones row), we construct
   an explicit linear isometry `hyperplaneIso` onto the zero-sum hyperplane
   $\mathcal{H} = \{x \in \mathbb{R}^8 : \sum_{i = 0}^7 x_i = 0\}$ and the induced inner-product
   preserving sphere equivalence `sphere6EquivH : EuclideanSphere 7 ≃ ZeroSumSphere6`.
2. **Kissing configuration $\overline{\omega}_{56}$ and $E_7$ minimal vectors
   $\overline{\omega}_{126}$**:
   defined via their exact zero-sum $\mathbb{R}^8$ coordinates pulled back to `EuclideanSphere 7`,
   with cardinality proofs ($56$ and $126$), central symmetry, exact inner-product formulas,
   spherical $5$-design property and $3$-sharpness of $\overline{\omega}_{56}$.

## Main declarations

* `Papers.arxiv_2212_04594.hadamardInt`, `Papers.arxiv_2212_04594.hyperplaneIso`,
  `Papers.arxiv_2212_04594.hyperplaneProj`, `Papers.arxiv_2212_04594.ZeroSumSphere6`,
  `Papers.arxiv_2212_04594.sphere6EquivH`, `Papers.arxiv_2212_04594.inner_sphere6EquivH`,
  `Papers.arxiv_2212_04594.inner_sphere6EquivH_symm`,
  `Papers.arxiv_2212_04594.sphere6EquivH_symm_neg`.
* `Papers.arxiv_2212_04594.kissing56VecH`, `Papers.arxiv_2212_04594.kissing56PtH`,
  `Papers.arxiv_2212_04594.kissing56`, `Papers.arxiv_2212_04594.kissing56_def`,
  `Papers.arxiv_2212_04594.card_kissing56`,
  `Papers.arxiv_2212_04594.antipodalConfig_kissing56`,
  `Papers.arxiv_2212_04594.isSphericalDesignSet_kissing56`,
  `Papers.arxiv_2212_04594.isSharpConfig_kissing56`.
* `Papers.arxiv_2212_04594.e7TypeAVecH`, `Papers.arxiv_2212_04594.e7TypeBVecH`,
  `Papers.arxiv_2212_04594.e7TypeAPtH`, `Papers.arxiv_2212_04594.e7TypeBPtH`,
  `Papers.arxiv_2212_04594.e7TypeA`, `Papers.arxiv_2212_04594.e7TypeB`,
  `Papers.arxiv_2212_04594.e7Roots126`, `Papers.arxiv_2212_04594.e7Roots126_def`,
  `Papers.arxiv_2212_04594.card_e7Roots126`,
  `Papers.arxiv_2212_04594.antipodalConfig_e7Roots126`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`), Section 10:
  - Isometric model $\widetilde{S}^6 = S^7 \cap \mathcal{H}$: `hyperplaneIso`, `ZeroSumSphere6`,
    `sphere6EquivH`.
  - Kissing configuration $\overline{\omega}_{56}$: `kissing56VecH`, `kissing56`,
    `card_kissing56`, `antipodalConfig_kissing56`, `isSphericalDesignSet_kissing56`,
    `isSharpConfig_kissing56`.
  - Normalized $E_7$ minimal vectors $\overline{\omega}_{126}$: `e7TypeAVecH`, `e7TypeBVecH`,
    `e7Roots126`, `card_e7Roots126`, `antipodalConfig_e7Roots126`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset Metric Set
open scoped InnerProductSpace

/-! ### 1. Walsh–Hadamard Linear Isometry $\mathbb{R}^7 \xrightarrow{\sim} \mathcal{H}$ -/

/-- Entry $(a, b)$ of the $8 \times 8$ Walsh–Hadamard matrix with values in $\{\pm 1\}$. -/
def hadamardInt (a b : Fin 8) : ℤ :=
  if ((a.val &&& b.val) % 2 + ((a.val &&& b.val) / 2) % 2 + ((a.val &&& b.val) / 4) % 2) % 2 = 0
  then 1 else -1

/-- Definitional unfolding of `hadamardInt`. -/
theorem hadamardInt_def (a b : Fin 8) : hadamardInt a b =
    if ((a.val &&& b.val) % 2 + ((a.val &&& b.val) / 2) % 2 + ((a.val &&& b.val) / 4) % 2) % 2 = 0
    then 1 else -1 := by rfl

private lemma hadamardInt_zero_left (b : Fin 8) : hadamardInt 0 b = 1 := by
  fin_cases b <;> rfl

private lemma hadamardInt_sum_succ (a : Fin 7) : ∑ b : Fin 8, hadamardInt a.succ b = 0 := by
  fin_cases a <;> decide

private lemma hadamardInt_orth (a₁ a₂ : Fin 8) :
    ∑ b : Fin 8, hadamardInt a₁ b * hadamardInt a₂ b = if a₁ = a₂ then 8 else 0 := by
  fin_cases a₁ <;> fin_cases a₂ <;> decide

private lemma hadamardInt_orth_cols (b₁ b₂ : Fin 8) :
    ∑ a : Fin 8, hadamardInt a b₁ * hadamardInt a b₂ = if b₁ = b₂ then 8 else 0 := by
  fin_cases b₁ <;> fin_cases b₂ <;> decide

private def hyperplaneLinearMap :
    EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toFun u := WithLp.toLp 2 fun b : Fin 8 ↦
    (1 / Real.sqrt 8) * ∑ a : Fin 7, (hadamardInt a.succ b : ℝ) * u a
  map_add' u v := by
    ext b
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext b
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring

private lemma inner_hyperplaneLinearMap (u v : EuclideanSpace ℝ (Fin 7)) :
    ⟪hyperplaneLinearMap u, hyperplaneLinearMap v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hyperplaneLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  have h8 : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  calc ∑ b : Fin 8,
        ((1 / Real.sqrt 8) * ∑ a : Fin 7, (hadamardInt a.succ b : ℝ) * v a) *
          ((1 / Real.sqrt 8) * ∑ c : Fin 7, (hadamardInt c.succ b : ℝ) * u c)
      = (1 / 8 : ℝ) * ∑ b : Fin 8,
          (∑ a : Fin 7, (hadamardInt a.succ b : ℝ) * v a) *
            (∑ c : Fin 7, (hadamardInt c.succ b : ℝ) * u c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hsq : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1 / 8 := by
          rw [← sq, one_div, inv_pow, h8, one_div]
        calc ((1 / Real.sqrt 8) * ∑ a : Fin 7, (hadamardInt a.succ b : ℝ) * v a) *
              ((1 / Real.sqrt 8) * ∑ c : Fin 7, (hadamardInt c.succ b : ℝ) * u c)
            = ((1 / Real.sqrt 8) * (1 / Real.sqrt 8)) *
                ((∑ a : Fin 7, (hadamardInt a.succ b : ℝ) * v a) *
                  (∑ c : Fin 7, (hadamardInt c.succ b : ℝ) * u c)) := by ring
          _ = (1 / 8 : ℝ) *
                ((∑ a : Fin 7, (hadamardInt a.succ b : ℝ) * v a) *
                  (∑ c : Fin 7, (hadamardInt c.succ b : ℝ) * u c)) := by rw [hsq]
    _ = (1 / 8 : ℝ) * ∑ a : Fin 7, ∑ c : Fin 7,
          (∑ b : Fin 8, ((hadamardInt a.succ b * hadamardInt c.succ b : ℤ) : ℝ)) * (v a * u c) :=
      by
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        push_cast; ring
    _ = (1 / 8 : ℝ) * ∑ a : Fin 7, ∑ c : Fin 7,
          (if a.succ = c.succ then (8 : ℝ) else 0) * (v a * u c) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Int.cast_sum, hadamardInt_orth a.succ c.succ]
        split_ifs <;> simp
    _ = ∑ a : Fin 7, v a * u a := by
        simp only [Fin.succ_inj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← Finset.mul_sum]
        ring

/-- Explicit Walsh–Hadamard linear isometry $\mathbb{R}^7 \to \mathbb{R}^8$ onto the zero-sum
hyperplane $\mathcal{H} = \{x \in \mathbb{R}^8 : \sum_b x_b = 0\}$. -/
def hyperplaneIso : EuclideanSpace ℝ (Fin 7) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toLinearMap := hyperplaneLinearMap
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_hyperplaneLinearMap]

/-- Definitional evaluation of `hyperplaneIso`. -/
theorem hyperplaneIso_apply (u : EuclideanSpace ℝ (Fin 7)) (b : Fin 8) :
    hyperplaneIso u b = (1 / Real.sqrt 8) * ∑ a : Fin 7, (hadamardInt a.succ b : ℝ) * u a := by
  rfl

/-- Every image vector of `hyperplaneIso` has coordinate sum $0$. -/
theorem sum_hyperplaneIso (u : EuclideanSpace ℝ (Fin 7)) :
    ∑ b : Fin 8, hyperplaneIso u b = 0 := by
  simp only [hyperplaneIso_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h0 : ∑ a : Fin 7, ∑ b : Fin 8, (hadamardInt a.succ b : ℝ) * u a = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_mul]
    have hs : (∑ b : Fin 8, (hadamardInt a.succ b : ℝ)) = 0 := by
      rw [← Int.cast_sum, hadamardInt_sum_succ a, Int.cast_zero]
    rw [hs, zero_mul]
  rw [h0, mul_zero]

/-- Orthogonal projection back from $\mathbb{R}^8$ to $\mathbb{R}^7$ inverting `hyperplaneIso` on
the zero-sum hyperplane $\mathcal{H}$. -/
def hyperplaneProj (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun a : Fin 7 ↦
    (1 / Real.sqrt 8) * ∑ b : Fin 8, (hadamardInt a.succ b : ℝ) * x b

/-- Definitional evaluation of `hyperplaneProj`. -/
theorem hyperplaneProj_apply (x : EuclideanSpace ℝ (Fin 8)) (a : Fin 7) :
    hyperplaneProj x a = (1 / Real.sqrt 8) * ∑ b : Fin 8, (hadamardInt a.succ b : ℝ) * x b := by
  rfl

/-- `hyperplaneProj` is a left inverse to `hyperplaneIso`. -/
theorem hyperplaneProj_hyperplaneIso (u : EuclideanSpace ℝ (Fin 7)) :
    hyperplaneProj (hyperplaneIso u) = u := by
  ext a
  simp only [hyperplaneProj_apply, hyperplaneIso_apply]
  have h8 : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsq : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1 / 8 := by
    rw [← sq, one_div, inv_pow, h8, one_div]
  calc (1 / Real.sqrt 8) * ∑ b : Fin 8, (hadamardInt a.succ b : ℝ) *
          ((1 / Real.sqrt 8) * ∑ c : Fin 7, (hadamardInt c.succ b : ℝ) * u c)
      = (1 / 8 : ℝ) * ∑ c : Fin 7,
          (∑ b : Fin 8, ((hadamardInt a.succ b * hadamardInt c.succ b : ℤ) : ℝ)) * u c := by
        rw [← hsq]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        push_cast; ring
    _ = (1 / 8 : ℝ) * ∑ c : Fin 7, (if a = c then (8 : ℝ) else 0) * u c := by
        congr 1
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Int.cast_sum, hadamardInt_orth a.succ c.succ]
        simp only [Fin.succ_inj]
        split_ifs <;> simp
    _ = u a := by simp

/-- On the zero-sum hyperplane $\mathcal{H}$, `hyperplaneIso ∘ hyperplaneProj = id`. -/
theorem hyperplaneIso_hyperplaneProj {x : EuclideanSpace ℝ (Fin 8)} (hx : ∑ b : Fin 8, x b = 0) :
    hyperplaneIso (hyperplaneProj x) = x := by
  ext b
  simp only [hyperplaneIso_apply, hyperplaneProj_apply]
  have h8 : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsq : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1 / 8 := by
    rw [← sq, one_div, inv_pow, h8, one_div]
  have hcol : ∀ b' : Fin 8,
      ∑ a : Fin 7, ((hadamardInt a.succ b * hadamardInt a.succ b' : ℤ) : ℝ) =
        (if b = b' then (8 : ℝ) else 0) - 1 := by
    intro b'
    have hfull := congrArg (Int.cast (R := ℝ)) (hadamardInt_orth_cols b b')
    rw [Fin.sum_univ_succ, hadamardInt_zero_left b, hadamardInt_zero_left b', mul_one,
      Int.cast_add, Int.cast_one] at hfull
    have hcast : (∑ a : Fin 7, ((hadamardInt a.succ b * hadamardInt a.succ b' : ℤ) : ℝ)) =
        (((∑ a : Fin 7, hadamardInt a.succ b * hadamardInt a.succ b' : ℤ) : ℝ)) := by
      rw [Int.cast_sum]
    rw [hcast]
    have hif : (((if b = b' then (8 : ℤ) else 0) : ℤ) : ℝ) = if b = b' then 8 else 0 := by
      split_ifs <;> simp
    linarith
  calc (1 / Real.sqrt 8) * ∑ a : Fin 7, (hadamardInt a.succ b : ℝ) *
          ((1 / Real.sqrt 8) * ∑ b' : Fin 8, (hadamardInt a.succ b' : ℝ) * x b')
      = (1 / 8 : ℝ) * ∑ b' : Fin 8,
          (∑ a : Fin 7, ((hadamardInt a.succ b * hadamardInt a.succ b' : ℤ) : ℝ)) * x b' := by
        rw [← hsq]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        push_cast; ring
    _ = (1 / 8 : ℝ) * ∑ b' : Fin 8, ((if b = b' then (8 : ℝ) else 0) - 1) * x b' := by
        congr 1
        exact Finset.sum_congr rfl fun b' _ ↦ by rw [hcol b']
    _ = (1 / 8 : ℝ) * (8 * x b - ∑ b' : Fin 8, x b') := by
        congr 1
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = x b := by rw [hx, sub_zero]; ring

/-- The zero-sum $6$-sphere $\widetilde{S}^6 = S^7 \cap \mathcal{H} \subset \mathbb{R}^8$. -/
abbrev ZeroSumSphere6 : Type := {x : EuclideanSphere 8 // ∑ b : Fin 8, x.1 b = 0}

/-- Explicit inner-product-preserving bijection between `EuclideanSphere 7` ($S^6$) and
$\widetilde{S}^6 = S^7 \cap \mathcal{H} \subset \mathbb{R}^8$. -/
def sphere6EquivH : EuclideanSphere 7 ≃ ZeroSumSphere6 where
  toFun u := ⟨⟨hyperplaneIso u.1, by
    rw [mem_sphere_zero_iff_norm, hyperplaneIso.norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩,
    sum_hyperplaneIso u.1⟩
  invFun x := ⟨hyperplaneProj x.1.1, by
    rw [mem_sphere_zero_iff_norm, ← hyperplaneIso.norm_map, hyperplaneIso_hyperplaneProj x.2,
      mem_sphere_zero_iff_norm.mp x.1.2]⟩
  left_inv u := by
    apply Subtype.ext
    exact hyperplaneProj_hyperplaneIso u.1
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact hyperplaneIso_hyperplaneProj x.2

/-- Underlying vector of `sphere6EquivH u` in $\mathbb{R}^8$. -/
theorem coe_sphere6EquivH (u : EuclideanSphere 7) :
    ((sphere6EquivH u).1 : EuclideanSpace ℝ (Fin 8)) =
      hyperplaneIso (u : EuclideanSpace ℝ (Fin 7)) := by rfl

/-- `sphere6EquivH` preserves Euclidean inner products. -/
theorem inner_sphere6EquivH (u v : EuclideanSphere 7) :
    ⟪((sphere6EquivH u).1 : EuclideanSpace ℝ (Fin 8)),
        ((sphere6EquivH v).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ =
      ⟪(u : EuclideanSpace ℝ (Fin 7)), (v : EuclideanSpace ℝ (Fin 7))⟫_ℝ :=
  inner_hyperplaneLinearMap u.1 v.1

/-- `sphere6EquivH.symm` preserves Euclidean inner products. -/
theorem inner_sphere6EquivH_symm (x y : ZeroSumSphere6) :
    ⟪(sphere6EquivH.symm x : EuclideanSpace ℝ (Fin 7)),
        (sphere6EquivH.symm y : EuclideanSpace ℝ (Fin 7))⟫_ℝ =
      ⟪(x.1 : EuclideanSpace ℝ (Fin 8)), (y.1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ := by
  rw [← inner_sphere6EquivH, sphere6EquivH.apply_symm_apply, sphere6EquivH.apply_symm_apply]

/-- `sphere6EquivH.symm` commutes with negation on the sphere. -/
theorem sphere6EquivH_symm_neg (x : ZeroSumSphere6) :
    sphere6EquivH.symm ⟨antipodalPoint x.1, by
      simp [coe_antipodalPoint, Finset.sum_neg_distrib, x.2]⟩ =
      antipodalPoint (sphere6EquivH.symm x) := by
  apply sphere6EquivH.injective
  rw [sphere6EquivH.apply_symm_apply]
  apply Subtype.ext; apply Subtype.ext
  rw [coe_sphere6EquivH, coe_antipodalPoint, coe_antipodalPoint, map_neg]
  exact congrArg Neg.neg (congrArg (fun z : ZeroSumSphere6 ↦ (z.1 : EuclideanSpace ℝ (Fin 8)))
    (sphere6EquivH.apply_symm_apply x)).symm

/-! ### 2. Kissing Configuration $\overline{\omega}_{56}$ and $E_7$ Minimal Vectors -/

private lemma card_univ_sdiff_fin8 {I : Finset (Fin 8)} {k : ℕ} (hI : I.card = k) :
    (Finset.univ \ I).card = 8 - k := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI]

/-- Coordinate vector in $\mathbb{R}^8$ for the $56$-point kissing configuration indexed by a
$2$-element subset $I \subset \mathrm{Fin}\,8$ and sign `s : Bool` (`false` puts
$-\frac{3}{2\sqrt{6}}$ on $I$ and $\frac{1}{2\sqrt{6}}$ off $I$; `true` negates it). -/
def kissing56VecH (I : Finset (Fin 8)) (s : Bool) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun b : Fin 8 ↦
    (if s then (-1 : ℝ) else 1) * (if b ∈ I then -3 else 1) / (2 * Real.sqrt 6)

/-- Coordinate evaluation of `kissing56VecH`. -/
theorem kissing56VecH_apply (I : Finset (Fin 8)) (s : Bool) (b : Fin 8) :
    kissing56VecH I s b =
      (if s then (-1 : ℝ) else 1) * (if b ∈ I then -3 else 1) / (2 * Real.sqrt 6) := by rfl

private lemma kissing56VecH_sum_zero {I : Finset (Fin 8)} (hI : I.card = 2) (s : Bool) :
    ∑ b : Fin 8, kissing56VecH I s b = 0 := by
  have hcomp : (Finset.univ \ I).card = 6 := card_univ_sdiff_fin8 hI
  simp only [kissing56VecH_apply, ← Finset.sum_div, ← Finset.mul_sum]
  have hsplit : ∑ b : Fin 8, (if b ∈ I then (-3 : ℝ) else 1) = 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hI]
    have hnot : (Finset.univ.filter fun b : Fin 8 ↦ b ∉ I) = Finset.univ \ I := by
      ext b; simp
    rw [hnot, hcomp]
    norm_num
  rw [hsplit, mul_zero, zero_div]

private lemma kissing56VecH_norm_one {I : Finset (Fin 8)} (hI : I.card = 2) (s : Bool) :
    ‖kissing56VecH I s‖ = 1 := by
  have hcomp : (Finset.univ \ I).card = 6 := card_univ_sdiff_fin8 hI
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ b : Fin 8, ‖kissing56VecH I s b‖ ^ 2 =
      (if b ∈ I then (9 : ℝ) else 1) / 24 := by
    intro b
    rw [Real.norm_eq_abs, sq_abs]
    simp only [kissing56VecH_apply, div_pow, mul_pow]
    have hs : (if s then (-1 : ℝ) else 1) ^ 2 = 1 := by cases s <;> norm_num
    rw [hs, one_mul, h6]
    split_ifs <;> norm_num
  simp_rw [hterm, ← Finset.sum_div]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hI]
  have hnot : (Finset.univ.filter fun b : Fin 8 ↦ b ∉ I) = Finset.univ \ I := by
    ext b; simp
  rw [hnot, hcomp]
  norm_num

/-- Point of the $56$-point kissing configuration inside $\widetilde{S}^6 = S^7 \cap \mathcal{H}$,
indexed by a $2$-element subset $I \subset \mathrm{Fin}\,8$ and sign `s : Bool`. -/
def kissing56PtH (I : {S : Finset (Fin 8) // S.card = 2}) (s : Bool) : ZeroSumSphere6 :=
  ⟨⟨kissing56VecH I.1 s, mem_sphere_zero_iff_norm.mpr (kissing56VecH_norm_one I.2 s)⟩,
    kissing56VecH_sum_zero I.2 s⟩

/-- Underlying $\mathbb{R}^8$ vector of `kissing56PtH I s`. -/
theorem coe_kissing56PtH (I : {S : Finset (Fin 8) // S.card = 2}) (s : Bool) :
    ((kissing56PtH I s).1 : EuclideanSpace ℝ (Fin 8)) = kissing56VecH I.1 s := by rfl

/-- Exact inner product between two points of $\overline{\omega}_{56}$ in $\widetilde{S}^6$. -/
theorem inner_kissing56PtH (I J : {S : Finset (Fin 8) // S.card = 2}) (s₁ s₂ : Bool) :
    ⟪((kissing56PtH I s₁).1 : EuclideanSpace ℝ (Fin 8)),
        ((kissing56PtH J s₂).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ =
      (if s₁ = s₂ then (1 : ℝ) else -1) * ((2 * ((I.1 ∩ J.1).card : ℝ) - 1) / 3) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coe_kissing56PtH,
    kissing56VecH_apply]
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hden : (2 * Real.sqrt 6) * (2 * Real.sqrt 6) = 24 := by linear_combination 4 * h6
  have hsign : (if s₂ then (-1 : ℝ) else 1) * (if s₁ then (-1 : ℝ) else 1) =
      if s₁ = s₂ then 1 else -1 := by cases s₁ <;> cases s₂ <;> norm_num
  have hsum_eq : ∑ b : Fin 8,
        ((if s₂ then (-1 : ℝ) else 1) * (if b ∈ J.1 then -3 else 1) / (2 * Real.sqrt 6)) *
          ((if s₁ then (-1 : ℝ) else 1) * (if b ∈ I.1 then -3 else 1) / (2 * Real.sqrt 6)) =
      (if s₁ = s₂ then (1 : ℝ) else -1) *
        ((∑ b : Fin 8, (if b ∈ J.1 then (-3 : ℝ) else 1) * (if b ∈ I.1 then (-3 : ℝ) else 1)) /
          24) := by
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [div_mul_div_comm, hden]
    rw [show ((if s₂ then (-1 : ℝ) else 1) * (if b ∈ J.1 then -3 else 1)) *
        ((if s₁ then (-1 : ℝ) else 1) * (if b ∈ I.1 then -3 else 1)) =
        ((if s₂ then (-1 : ℝ) else 1) * (if s₁ then (-1 : ℝ) else 1)) *
        ((if b ∈ J.1 then -3 else 1) * (if b ∈ I.1 then -3 else 1)) by ring, hsign]
  rw [hsum_eq]
  congr 1
  have hval : ∀ b : Fin 8,
      (if b ∈ J.1 then (-3 : ℝ) else 1) * (if b ∈ I.1 then (-3 : ℝ) else 1) =
        16 * (if b ∈ I.1 ∩ J.1 then (1 : ℝ) else 0) - 4 * (if b ∈ I.1 then 1 else 0) -
          4 * (if b ∈ J.1 then 1 else 0) + 1 := by
    intro b
    by_cases h1 : b ∈ I.1 <;> by_cases h2 : b ∈ J.1 <;> simp [h1, h2] <;> norm_num
  simp_rw [hval, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, I.2, J.2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num
  ring

/-- Inner product of any zero-sum sphere point $x \in \widetilde{S}^6$ with `kissing56PtH I s`. -/
theorem inner_H_kissing56PtH {x : ZeroSumSphere6}
    (I : {S : Finset (Fin 8) // S.card = 2}) (s : Bool) :
    ⟪(x.1 : EuclideanSpace ℝ (Fin 8)), ((kissing56PtH I s).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ =
      -(if s then (-1 : ℝ) else 1) * (2 / Real.sqrt 6) * (∑ b ∈ I.1, x.1.1 b) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coe_kissing56PtH,
    kissing56VecH_apply]
  have hsum : ∑ b : Fin 8, (if b ∈ I.1 then (-3 : ℝ) else 1) * x.1.1 b =
      -4 * ∑ b ∈ I.1, x.1.1 b := by
    have hsplit : ∀ b : Fin 8,
        (if b ∈ I.1 then (-3 : ℝ) else 1) * x.1.1 b =
          -4 * (if b ∈ I.1 then x.1.1 b else 0) + x.1.1 b := by
      intro b; by_cases hb : b ∈ I.1 <;> simp [hb]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter]
    have hx0 : ∑ b : Fin 8, x.1.1 b = 0 := x.2
    linarith
  calc ∑ b : Fin 8,
        ((if s then (-1 : ℝ) else 1) * (if b ∈ I.1 then -3 else 1) / (2 * Real.sqrt 6)) * x.1.1 b
      = ((if s then (-1 : ℝ) else 1) / (2 * Real.sqrt 6)) *
          ∑ b : Fin 8, (if b ∈ I.1 then (-3 : ℝ) else 1) * x.1.1 b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = -(if s then (-1 : ℝ) else 1) * (2 / Real.sqrt 6) * (∑ b ∈ I.1, x.1.1 b) := by
        rw [hsum]; ring

/-- Injectivity of the parameterization `(I, s) ↦ kissing56PtH I s`. -/
theorem kissing56PtH_injective :
    Function.Injective (fun p : {S : Finset (Fin 8) // S.card = 2} × Bool ↦
      kissing56PtH p.1 p.2) := by
  rintro ⟨I, s₁⟩ ⟨J, s₂⟩ h
  dsimp only at h
  have h1 : ⟪((kissing56PtH I s₁).1 : EuclideanSpace ℝ (Fin 8)),
      ((kissing56PtH J s₂).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ = 1 := by
    rw [h, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (kissing56PtH J s₂).1.2, one_pow]
  rw [inner_kissing56PtH] at h1
  have hcard : (I.1 ∩ J.1).card = 2 ∧ s₁ = s₂ := by
    by_cases hs : s₁ = s₂
    · simp only [hs, ↓reduceIte, one_mul] at h1
      have hk : ((I.1 ∩ J.1).card : ℝ) = 2 := by linarith
      exact ⟨by exact_mod_cast hk, hs⟩
    · simp only [hs, ↓reduceIte, neg_one_mul] at h1
      have hk : ((I.1 ∩ J.1).card : ℝ) = -1 := by linarith
      have hnn : (0 : ℝ) ≤ ((I.1 ∩ J.1).card : ℝ) := Nat.cast_nonneg _
      linarith
  have hIJ : I.1 = J.1 := by
    have hsub : I.1 ∩ J.1 = I.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [hcard.1, I.2])
    have hsub2 : I.1 ∩ J.1 = J.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [hcard.1, J.2])
    exact hsub.symm.trans hsub2
  exact Prod.ext (Subtype.ext hIJ) hcard.2

/-- The $56$-point kissing configuration $\overline{\omega}_{56}$ on $S^6$,
defined as the isometric pullback of the $56$ zero-sum vectors in $S^7 \cap \mathcal{H}$ with two
coordinates $\mp\frac{3}{2\sqrt{6}}$ and six coordinates $\pm\frac{1}{2\sqrt{6}}$. -/
def kissing56 : Finset (EuclideanSphere 7) :=
  (Finset.univ : Finset ({S : Finset (Fin 8) // S.card = 2} × Bool)).image
    fun p ↦ sphere6EquivH.symm (kissing56PtH p.1 p.2)

/-- Definitional unfolding of `kissing56`. -/
theorem kissing56_def : kissing56 =
    (Finset.univ : Finset ({S : Finset (Fin 8) // S.card = 2} × Bool)).image
      fun p ↦ sphere6EquivH.symm (kissing56PtH p.1 p.2) := by rfl

private lemma card_two_subsets_fin8 : Fintype.card {S : Finset (Fin 8) // S.card = 2} = 28 := by
  have h := Finset.card_powersetCard 2 (Finset.univ : Finset (Fin 8))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [show Fintype.card {S : Finset (Fin 8) // S.card = 2} =
    Fintype.card (Finset.powersetCard 2 (Finset.univ : Finset (Fin 8))) from
    Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩,
      fun x ↦ ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_coe, h]
  decide

/-- Cardinality of the kissing configuration $\overline{\omega}_{56}$ is $56$. -/
theorem card_kissing56 : kissing56.card = 56 := by
  have hinj : Function.Injective (fun p : {S : Finset (Fin 8) // S.card = 2} × Bool ↦
      sphere6EquivH.symm (kissing56PtH p.1 p.2)) :=
    fun _ _ h ↦ kissing56PtH_injective (sphere6EquivH.symm.injective h)
  rw [kissing56_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, card_two_subsets_fin8]

/-- $\overline{\omega}_{56}$ is centrally symmetric
($-\overline{\omega}_{56} = \overline{\omega}_{56}$). -/
theorem antipodalConfig_kissing56 : antipodalConfig kissing56 = kissing56 := by
  ext z
  rw [mem_antipodalConfig, kissing56_def, Finset.mem_image, Finset.mem_image]
  have hneg : ∀ (I : {S : Finset (Fin 8) // S.card = 2}) (s : Bool),
      antipodalPoint (sphere6EquivH.symm (kissing56PtH I s)) =
        sphere6EquivH.symm (kissing56PtH I (!s)) := by
    intro I s
    rw [← sphere6EquivH_symm_neg]
    congr 1; apply Subtype.ext; apply Subtype.ext; ext b
    simp only [coe_antipodalPoint, PiLp.neg_apply, coe_kissing56PtH, kissing56VecH_apply]
    cases s <;> by_cases hb : b ∈ I.1 <;> simp [hb] <;> ring
  constructor
  · rintro ⟨⟨I, s⟩, _, hz⟩
    refine ⟨⟨I, !s⟩, Finset.mem_univ _, ?_⟩
    rw [← hneg I s, hz, antipodalPoint_antipodalPoint]
  · rintro ⟨⟨I, s⟩, _, rfl⟩
    exact ⟨⟨I, !s⟩, Finset.mem_univ _, (hneg I s).symm⟩

private lemma card_inter_eq_two_subsets (I : {S : Finset (Fin 8) // S.card = 2}) :
    (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 2} ↦ (I.1 ∩ J.1).card = 2).card = 1
    ∧ (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 2} ↦
        (I.1 ∩ J.1).card = 1).card = 12
    ∧ (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 2} ↦
        (I.1 ∩ J.1).card = 0).card = 15 := by
  have hcard : ∀ k : ℕ,
      (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 2} ↦
          (I.1 ∩ J.1).card = k).card =
        (I.1.powersetCard k ×ˢ (Finset.univ \ I.1).powersetCard (2 - k)).card := by
    intro k
    refine Finset.card_bij (fun J _ ↦ (I.1 ∩ J.1, J.1 \ I.1)) ?_ ?_ ?_
    · intro J hJ
      have hk := (Finset.mem_filter.mp hJ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hk⟩,
        Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, ?_⟩⟩
      change (J.1 \ I.1).card = 2 - k
      have hu := Finset.card_inter_add_card_sdiff J.1 I.1
      rw [Finset.inter_comm] at hu
      have hJ2 := J.2; omega
    · intro J₁ _ J₂ _ heq
      have h1 : I.1 ∩ J₁.1 = I.1 ∩ J₂.1 := congrArg Prod.fst heq
      have h2 : J₁.1 \ I.1 = J₂.1 \ I.1 := congrArg Prod.snd heq
      apply Subtype.ext
      rw [← Finset.sdiff_union_inter J₁.1 I.1, Finset.inter_comm J₁.1 I.1, h1, h2,
        Finset.inter_comm I.1 J₂.1, Finset.sdiff_union_inter]
    · intro ⟨A, B⟩ hAB
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      obtain ⟨hAI, hAc⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hBI, hBc⟩ := Finset.mem_powersetCard.mp hB
      have hdisj : Disjoint A B := Disjoint.mono hAI hBI disjoint_sdiff_self_right
      have hAB_card : (A ∪ B).card = 2 := by
        rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]
        have : k ≤ 2 := hAc ▸ (Finset.card_le_card hAI).trans I.2.le
        omega
      refine ⟨⟨A ∪ B, hAB_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hint : I.1 ∩ (A ∪ B) = A := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hxI, hxAB⟩ ↦
            hxAB.resolve_right (fun hxB ↦ (Finset.mem_sdiff.mp (hBI hxB)).2 hxI),
            fun hxA ↦ ⟨hAI hxA, Or.inl hxA⟩⟩
        rw [hint, hAc]
      · refine Prod.ext ?_ ?_
        · ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hxI, hxAB⟩ ↦
            hxAB.resolve_right (fun hxB ↦ (Finset.mem_sdiff.mp (hBI hxB)).2 hxI),
            fun hxA ↦ ⟨hAI hxA, Or.inl hxA⟩⟩
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hxAB, hxI⟩ ↦ hxAB.resolve_left (fun hxA ↦ hxI (hAI hxA)),
            fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBI hxB)).2⟩⟩
  have hcomp : (Finset.univ \ I.1).card = 6 := card_univ_sdiff_fin8 I.2
  simp only [hcard, Finset.card_product, Finset.card_powersetCard, I.2, hcomp]
  decide

private lemma sum_kissing56_indicator (I : {S : Finset (Fin 8) // S.card = 2}) :
    ∑ J : {S : Finset (Fin 8) // S.card = 2},
      (if (I.1 ∩ J.1).card = 2 then (1 : ℝ) else (-1 / 27 : ℝ)) = 0 := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  obtain ⟨h2, _, _⟩ := card_inter_eq_two_subsets I
  have hnot : (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 2} ↦
      ¬ (I.1 ∩ J.1).card = 2).card = 27 := by
    have heq : (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 2} ↦
        ¬ (I.1 ∩ J.1).card = 2) =
        Finset.univ \ (Finset.univ.filter fun J : {S : Finset (Fin 8) // S.card = 2} ↦
          (I.1 ∩ J.1).card = 2) := by
      ext J; simp
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_two_subsets_fin8, h2]
  rw [h2, hnot]; norm_num

/-- The kissing configuration $\overline{\omega}_{56}$ is a spherical $5$-design on $S^6$. -/
theorem isSphericalDesignSet_kissing56 : IsSphericalDesignSet 5 kissing56 := by
  have hne : kissing56.Nonempty := Finset.card_pos.mp (by rw [card_kissing56]; omega)
  have hinj : Function.Injective (fun p : {S : Finset (Fin 8) // S.card = 2} × Bool ↦
      sphere6EquivH.symm (kissing56PtH p.1 p.2)) :=
    fun _ _ h ↦ kissing56PtH_injective (sphere6EquivH.symm.injective h)
  rw [isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (by omega : 1 ≤ 6) hne]
  intro k hk1 hk5
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨0, rfl⟩ antipodalConfig_kissing56
  · rw [kissing56_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_eq_zero fun ⟨I, s₁⟩ _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hP : ∀ J s₂, (Polynomial.sphericalGegenbauerPoly ℝ 7 2).eval
        ⟪(sphere6EquivH.symm (kissing56PtH I s₁) : EuclideanSpace ℝ (Fin 7)),
          (sphere6EquivH.symm (kissing56PtH J s₂) : EuclideanSpace ℝ (Fin 7))⟫_ℝ =
        if (I.1 ∩ J.1).card = 2 then (1 : ℝ) else (-1 / 27 : ℝ) := by
      intro J s₂
      rw [inner_sphere6EquivH_symm, inner_kissing56PtH, eval_sphericalGegenbauerPoly_two (by omega)]
      have hsq : (if s₁ = s₂ then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      have hle : (I.1 ∩ J.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans I.2.le
      rw [mul_pow, hsq, one_mul]
      rcases (by omega : (I.1 ∩ J.1).card = 0 ∨ (I.1 ∩ J.1).card = 1 ∨ (I.1 ∩ J.1).card = 2)
        with h | h | h <;> simp [h] <;> norm_num
    simp_rw [Fintype.sum_prod_type, hP, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [sum_kissing56_indicator I, mul_zero]
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨1, rfl⟩ antipodalConfig_kissing56
  · rw [kissing56_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_eq_zero fun ⟨I, s₁⟩ _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hP : ∀ J s₂, (Polynomial.sphericalGegenbauerPoly ℝ 7 4).eval
        ⟪(sphere6EquivH.symm (kissing56PtH I s₁) : EuclideanSpace ℝ (Fin 7)),
          (sphere6EquivH.symm (kissing56PtH J s₂) : EuclideanSpace ℝ (Fin 7))⟫_ℝ =
        if (I.1 ∩ J.1).card = 2 then (1 : ℝ) else (-1 / 27 : ℝ) := by
      intro J s₂
      rw [inner_sphere6EquivH_symm, inner_kissing56PtH,
        eval_sphericalGegenbauerPoly_four (by omega)]
      have hsq : (if s₁ = s₂ then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      have h4 : (if s₁ = s₂ then (1 : ℝ) else -1) ^ 4 = 1 := by split_ifs <;> norm_num
      have hle : (I.1 ∩ J.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans I.2.le
      rw [mul_pow, mul_pow, hsq, h4, one_mul, one_mul]
      rcases (by omega : (I.1 ∩ J.1).card = 0 ∨ (I.1 ∩ J.1).card = 1 ∨ (I.1 ∩ J.1).card = 2)
        with h | h | h <;> simp [h] <;> norm_num
    simp_rw [Fintype.sum_prod_type, hP, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [sum_kissing56_indicator I, mul_zero]
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨2, rfl⟩ antipodalConfig_kissing56

/-- The off-diagonal dot products of $\overline{\omega}_{56}$ are $\{-1, -1/3, 1/3\}$, so
$\overline{\omega}_{56}$ is a $3$-sharp configuration on $S^6$. -/
theorem isSharpConfig_kissing56 : IsSharpConfig 3 kissing56 := by
  rw [isSharpConfig_iff]
  refine ⟨by omega, isSphericalDesignSet_kissing56, ?_⟩
  have hoff : offDiagDotProducts kissing56 = {-1, -1 / 3, 1 / 3} := by
    ext t
    rw [mem_offDiagDotProducts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      rw [kissing56_def, Finset.mem_image] at hx hy
      obtain ⟨⟨I, s₁⟩, _, rfl⟩ := hx
      obtain ⟨⟨J, s₂⟩, _, rfl⟩ := hy
      dsimp only at hxy ⊢
      rw [inner_sphere6EquivH_symm, inner_kissing56PtH]
      have hne : (I, s₁) ≠ (J, s₂) := fun h ↦ by cases h; exact hxy rfl
      have hle : (I.1 ∩ J.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans I.2.le
      rcases (by omega : (I.1 ∩ J.1).card = 0 ∨ (I.1 ∩ J.1).card = 1 ∨ (I.1 ∩ J.1).card = 2)
        with h0 | h1 | h2
      · by_cases hs : s₁ = s₂ <;> simp [h0, hs]; norm_num
      · by_cases hs : s₁ = s₂ <;> simp [h1, hs] <;> norm_num
      · have hIJ : I = J := Subtype.ext <|
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2, I.2])).symm.trans
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2, J.2]))
        have hs : s₁ ≠ s₂ := fun h ↦ hne (Prod.ext hIJ h)
        simp [h2, hs]; norm_num
    · obtain ⟨I₀, hI0⟩ : ∃ I : {S : Finset (Fin 8) // S.card = 2}, I.1 = {0, 1} :=
        ⟨⟨{0, 1}, by decide⟩, rfl⟩
      obtain ⟨I₁, hI1⟩ : ∃ I : {S : Finset (Fin 8) // S.card = 2}, I.1 = {0, 2} :=
        ⟨⟨{0, 2}, by decide⟩, rfl⟩
      have hmem : ∀ I s, sphere6EquivH.symm (kissing56PtH I s) ∈ kissing56 := fun I s ↦ by
        rw [kissing56_def]; exact Finset.mem_image.mpr ⟨(I, s), Finset.mem_univ _, rfl⟩
      have hne_pt : ∀ I s₁ J s₂, (I, s₁) ≠ (J, s₂) →
          sphere6EquivH.symm (kissing56PtH I s₁) ≠ sphere6EquivH.symm (kissing56PtH J s₂) :=
        fun I s₁ J s₂ hne heq ↦
          hne (@kissing56PtH_injective (I, s₁) (J, s₂) (sphere6EquivH.symm.injective heq))
      have hI00 : (I₀.1 ∩ I₀.1).card = 2 := by rw [Finset.inter_self, I₀.2]
      have hI01 : (I₀.1 ∩ I₁.1).card = 1 := by
        have h : I₀.1 ∩ I₁.1 = {0} := by
          rw [hI0, hI1]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          fin_cases x <;> decide
        rw [h, Finset.card_singleton]
      have hI0_ne_I1 : I₀ ≠ I₁ := by
        intro h
        have h1 : (1 : Fin 8) ∈ I₀.1 := by rw [hI0]; simp
        have h2 : (1 : Fin 8) ∉ I₁.1 := by rw [hI1]; simp
        exact h2 (congrArg Subtype.val h ▸ h1)
      rintro (rfl | rfl | rfl)
      · refine ⟨sphere6EquivH.symm (kissing56PtH I₀ false), hmem _ _,
          sphere6EquivH.symm (kissing56PtH I₀ true), hmem _ _,
          hne_pt I₀ false I₀ true (by simp), ?_⟩
        rw [inner_sphere6EquivH_symm, inner_kissing56PtH, hI00]; norm_num
      · refine ⟨sphere6EquivH.symm (kissing56PtH I₀ false), hmem _ _,
          sphere6EquivH.symm (kissing56PtH I₁ true), hmem _ _,
          hne_pt I₀ false I₁ true (by simp), ?_⟩
        rw [inner_sphere6EquivH_symm, inner_kissing56PtH, hI01]; norm_num
      · refine ⟨sphere6EquivH.symm (kissing56PtH I₀ false), hmem _ _,
          sphere6EquivH.symm (kissing56PtH I₁ false), hmem _ _,
          hne_pt I₀ false I₁ false (fun h ↦ hI0_ne_I1 (congrArg Prod.fst h)), ?_⟩
        rw [inner_sphere6EquivH_symm, inner_kissing56PtH, hI01]; norm_num
  rw [hoff, Finset.card_insert_of_notMem (by simp; norm_num),
    Finset.card_insert_of_notMem (by simp; norm_num), Finset.card_singleton]

/-- Type-A ($56$) vectors of $\overline{\omega}_{126}$ in $\mathcal{H} \subset \mathbb{R}^8$:
$1/\sqrt{2}$ at `i`, $-1/\sqrt{2}$ at `j` (`i ≠ j`), $0$ elsewhere. -/
def e7TypeAVecH (i j : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun b : Fin 8 ↦
    (if b = i then (1 : ℝ) else if b = j then -1 else 0) / Real.sqrt 2

/-- Coordinate evaluation of `e7TypeAVecH`. -/
theorem e7TypeAVecH_apply (i j b : Fin 8) :
    e7TypeAVecH i j b =
      (if b = i then (1 : ℝ) else if b = j then -1 else 0) / Real.sqrt 2 := by rfl

/-- Type-B ($70$) vectors of $\overline{\omega}_{126}$ in $\mathcal{H} \subset \mathbb{R}^8$:
$1/(2\sqrt{2})$ on a $4$-element subset $I \subset \mathrm{Fin}\,8$ and $-1/(2\sqrt{2})$ off $I$. -/
def e7TypeBVecH (I : Finset (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun b : Fin 8 ↦ (if b ∈ I then (1 : ℝ) else -1) / (2 * Real.sqrt 2)

/-- Coordinate evaluation of `e7TypeBVecH`. -/
theorem e7TypeBVecH_apply (I : Finset (Fin 8)) (b : Fin 8) :
    e7TypeBVecH I b = (if b ∈ I then (1 : ℝ) else -1) / (2 * Real.sqrt 2) := by rfl

private lemma e7TypeAVecH_sum_zero {i j : Fin 8} (hij : i ≠ j) :
    ∑ b : Fin 8, e7TypeAVecH i j b = 0 := by
  simp only [e7TypeAVecH_apply, ← Finset.sum_div]
  have hs : ∑ b : Fin 8, (if b = i then (1 : ℝ) else if b = j then -1 else 0) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hcongr : ∑ b ∈ Finset.univ.erase i,
        (if b = i then (1 : ℝ) else if b = j then -1 else 0) =
        ∑ b ∈ Finset.univ.erase i, (if b = j then (-1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun b hb ↦ by simp only [Finset.ne_of_mem_erase hb, ↓reduceIte]
    rw [hcongr, Finset.sum_ite_eq']
    simp [Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩]
  rw [hs, zero_div]

private lemma e7TypeAVecH_norm_one {i j : Fin 8} (hij : i ≠ j) :
    ‖e7TypeAVecH i j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ b : Fin 8, ‖e7TypeAVecH i j b‖ ^ 2 =
      (if b = i then (1 : ℝ) else if b = j then 1 else 0) / 2 := by
    intro b
    rw [Real.norm_eq_abs, sq_abs]
    simp only [e7TypeAVecH_apply, div_pow, h2]
    split_ifs <;> norm_num
  simp_rw [hterm, ← Finset.sum_div]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : ∑ b ∈ Finset.univ.erase i,
      (if b = i then (1 : ℝ) else if b = j then 1 else 0) = 1 := by
    have hcongr : ∑ b ∈ Finset.univ.erase i,
        (if b = i then (1 : ℝ) else if b = j then 1 else 0) =
        ∑ b ∈ Finset.univ.erase i, (if b = j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun b hb ↦ by simp only [Finset.ne_of_mem_erase hb, ↓reduceIte]
    rw [hcongr, Finset.sum_ite_eq']
    simp [Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩]
  rw [hrest]; norm_num

private lemma e7TypeBVecH_sum_zero {I : Finset (Fin 8)} (hI : I.card = 4) :
    ∑ b : Fin 8, e7TypeBVecH I b = 0 := by
  have hcomp : (Finset.univ \ I).card = 4 := card_univ_sdiff_fin8 hI
  simp only [e7TypeBVecH_apply, ← Finset.sum_div]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hI]
  have hnot : (Finset.univ.filter fun b : Fin 8 ↦ b ∉ I) = Finset.univ \ I := by ext b; simp
  rw [hnot, hcomp]; norm_num

private lemma e7TypeBVecH_norm_one (I : Finset (Fin 8)) : ‖e7TypeBVecH I‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ b : Fin 8, ‖e7TypeBVecH I b‖ ^ 2 = (1 : ℝ) / 8 := by
    intro b
    rw [Real.norm_eq_abs, sq_abs]
    simp only [e7TypeBVecH_apply, div_pow, mul_pow, h2]
    split_ifs <;> norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Type-A point of $\overline{\omega}_{126}$ in $\widetilde{S}^6 = S^7 \cap \mathcal{H}$, indexed
by an ordered pair of distinct indices $(i, j)$ in $\mathrm{Fin}\,8$. -/
def e7TypeAPtH (p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2}) : ZeroSumSphere6 :=
  ⟨⟨e7TypeAVecH p.1.1 p.1.2, mem_sphere_zero_iff_norm.mpr (e7TypeAVecH_norm_one p.2)⟩,
    e7TypeAVecH_sum_zero p.2⟩

/-- Underlying $\mathbb{R}^8$ vector of `e7TypeAPtH p`. -/
theorem coe_e7TypeAPtH (p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2}) :
    ((e7TypeAPtH p).1 : EuclideanSpace ℝ (Fin 8)) = e7TypeAVecH p.1.1 p.1.2 := by rfl

/-- Type-B point of $\overline{\omega}_{126}$ in $\widetilde{S}^6 = S^7 \cap \mathcal{H}$, indexed
by a $4$-element subset $I \subset \mathrm{Fin}\,8$. -/
def e7TypeBPtH (I : {S : Finset (Fin 8) // S.card = 4}) : ZeroSumSphere6 :=
  ⟨⟨e7TypeBVecH I.1, mem_sphere_zero_iff_norm.mpr (e7TypeBVecH_norm_one I.1)⟩,
    e7TypeBVecH_sum_zero I.2⟩

/-- Underlying $\mathbb{R}^8$ vector of `e7TypeBPtH I`. -/
theorem coe_e7TypeBPtH (I : {S : Finset (Fin 8) // S.card = 4}) :
    ((e7TypeBPtH I).1 : EuclideanSpace ℝ (Fin 8)) = e7TypeBVecH I.1 := by rfl

/-- The $56$ Type-A roots of $\overline{\omega}_{126}$ pulled back to `EuclideanSphere 7`. -/
def e7TypeA : Finset (EuclideanSphere 7) :=
  (Finset.univ : Finset {p : Fin 8 × Fin 8 // p.1 ≠ p.2}).image
    fun p ↦ sphere6EquivH.symm (e7TypeAPtH p)

/-- Definitional unfolding of `e7TypeA`. -/
theorem e7TypeA_def : e7TypeA =
    (Finset.univ : Finset {p : Fin 8 × Fin 8 // p.1 ≠ p.2}).image
      fun p ↦ sphere6EquivH.symm (e7TypeAPtH p) := by rfl

/-- The $70$ Type-B roots of $\overline{\omega}_{126}$ pulled back to `EuclideanSphere 7`. -/
def e7TypeB : Finset (EuclideanSphere 7) :=
  (Finset.univ : Finset {S : Finset (Fin 8) // S.card = 4}).image
    fun I ↦ sphere6EquivH.symm (e7TypeBPtH I)

/-- Definitional unfolding of `e7TypeB`. -/
theorem e7TypeB_def : e7TypeB =
    (Finset.univ : Finset {S : Finset (Fin 8) // S.card = 4}).image
      fun I ↦ sphere6EquivH.symm (e7TypeBPtH I) := by rfl

/-- The $126$-point configuration $\overline{\omega}_{126}$ of minimal vectors of the $E_7$ root
lattice on $S^6$, obtained by isometric pullback of the $56$ Type-A and $70$ Type-B zero-sum
vectors in $S^7 \cap \mathcal{H}$. -/
def e7Roots126 : Finset (EuclideanSphere 7) := by
  classical exact e7TypeA ∪ e7TypeB

/-- Definitional unfolding of `e7Roots126`. -/
theorem e7Roots126_def : e7Roots126 = by classical exact e7TypeA ∪ e7TypeB := by rfl

/-- Injectivity of the Type-A root parameterization `e7TypeAPtH`. -/
theorem e7TypeAPtH_injective : Function.Injective e7TypeAPtH := by
  intro p q h
  have h1 := congrArg (fun z : ZeroSumSphere6 ↦ z.1.1 p.1.1) h
  have h2 := congrArg (fun z : ZeroSumSphere6 ↦ z.1.1 p.1.2) h
  have hrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [coe_e7TypeAPtH, e7TypeAVecH_apply, ↓reduceIte, p.2.symm] at h1 h2
  have hp1 : p.1.1 = q.1.1 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h1
    split_ifs at h1 <;> (have := (div_eq_div_iff hrt.ne' hrt.ne').mp h1; linarith)
  have hp2 : p.1.2 = q.1.2 := by
    by_contra hne
    have hne1 : p.1.2 ≠ q.1.1 := by rw [← hp1]; exact p.2.symm
    simp only [hne1, hne, ↓reduceIte] at h2
    have := (div_eq_div_iff hrt.ne' hrt.ne').mp h2; linarith
  exact Subtype.ext (Prod.ext hp1 hp2)

/-- Injectivity of the Type-B root parameterization `e7TypeBPtH`. -/
theorem e7TypeBPtH_injective : Function.Injective e7TypeBPtH := by
  intro I J h
  apply Subtype.ext; ext b
  have hb := congrArg (fun z : ZeroSumSphere6 ↦ z.1.1 b) h
  have hrt : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  simp only [coe_e7TypeBPtH, e7TypeBVecH_apply] at hb
  by_cases h1 : b ∈ I.1 <;> by_cases h2 : b ∈ J.1 <;> simp only [h1, h2, ↓reduceIte] at hb
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · exfalso; have := (div_eq_div_iff hrt.ne' hrt.ne').mp hb; linarith
  · exfalso; have := (div_eq_div_iff hrt.ne' hrt.ne').mp hb; linarith
  · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩

/-- Type-A and Type-B roots of $\overline{\omega}_{126}$ are disjoint. -/
theorem disjoint_e7TypeA_e7TypeB : Disjoint e7TypeA e7TypeB := by
  rw [Finset.disjoint_left]
  intro z hzA hzB
  rw [e7TypeA_def] at hzA
  rw [e7TypeB_def] at hzB
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hzA
  obtain ⟨I, _, hEq⟩ := Finset.mem_image.mp hzB
  have hH := sphere6EquivH.symm.injective hEq
  have hex : ∃ b : Fin 8, b ≠ p.1.1 ∧ b ≠ p.1.2 := by
    have hcard : ({p.1.1, p.1.2} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
    have hlt : ({p.1.1, p.1.2} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨b, by simp_all⟩
  obtain ⟨b, hb1, hb2⟩ := hex
  have hval := congrArg (fun w : ZeroSumSphere6 ↦ w.1.1 b) hH
  simp only [coe_e7TypeAPtH, coe_e7TypeBPtH, e7TypeAVecH_apply, e7TypeBVecH_apply, hb1, hb2,
    ↓reduceIte, zero_div] at hval
  have hrt : (2 * Real.sqrt 2) ≠ 0 := by positivity
  split_ifs at hval <;> (have := (div_eq_zero_iff.mp hval).resolve_right hrt; norm_num at this)

/-- Cardinality of $\{S \subseteq \mathrm{Fin}\,8 : |S| = 4\}$ is $70$. -/
theorem card_four_subsets_fin8 : Fintype.card {S : Finset (Fin 8) // S.card = 4} = 70 := by
  have h := Finset.card_powersetCard 4 (Finset.univ : Finset (Fin 8))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [show Fintype.card {S : Finset (Fin 8) // S.card = 4} =
    Fintype.card (Finset.powersetCard 4 (Finset.univ : Finset (Fin 8))) from
    Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩,
      fun x ↦ ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_coe, h]
  decide

/-- Cardinality of $\overline{\omega}_{126}$ is $126$. -/
theorem card_e7Roots126 : e7Roots126.card = 126 := by
  classical
  have hinjA : Function.Injective (fun p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2} ↦
      sphere6EquivH.symm (e7TypeAPtH p)) :=
    fun _ _ h ↦ e7TypeAPtH_injective (sphere6EquivH.symm.injective h)
  have hinjB : Function.Injective (fun I : {S : Finset (Fin 8) // S.card = 4} ↦
      sphere6EquivH.symm (e7TypeBPtH I)) :=
    fun _ _ h ↦ e7TypeBPtH_injective (sphere6EquivH.symm.injective h)
  rw [e7Roots126_def, Finset.card_union_of_disjoint disjoint_e7TypeA_e7TypeB,
    e7TypeA_def, e7TypeB_def, Finset.card_image_of_injective _ hinjA,
    Finset.card_image_of_injective _ hinjB, Finset.card_univ, Finset.card_univ,
    card_four_subsets_fin8]
  have h56 : Fintype.card {p : Fin 8 × Fin 8 // p.1 ≠ p.2} = 56 := by decide
  rw [h56]

/-- $\overline{\omega}_{126}$ is centrally symmetric
($-\overline{\omega}_{126} = \overline{\omega}_{126}$). -/
theorem antipodalConfig_e7Roots126 : antipodalConfig e7Roots126 = e7Roots126 := by
  classical
  have hnegA : ∀ p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2},
      antipodalPoint (sphere6EquivH.symm (e7TypeAPtH p)) =
        sphere6EquivH.symm (e7TypeAPtH ⟨(p.1.2, p.1.1), p.2.symm⟩) := by
    intro p
    rw [← sphere6EquivH_symm_neg]
    congr 1; apply Subtype.ext; apply Subtype.ext; ext b
    simp only [coe_antipodalPoint, PiLp.neg_apply, coe_e7TypeAPtH, e7TypeAVecH_apply]
    by_cases h1 : b = p.1.1
    · subst h1; simp [p.2]; ring
    · by_cases h2 : b = p.1.2
      · subst h2; simp [p.2.symm]; ring
      · simp [h1, h2]
  have hnegB : ∀ I : {S : Finset (Fin 8) // S.card = 4},
      antipodalPoint (sphere6EquivH.symm (e7TypeBPtH I)) =
        sphere6EquivH.symm (e7TypeBPtH ⟨Finset.univ \ I.1, card_univ_sdiff_fin8 I.2⟩) := by
    intro I
    rw [← sphere6EquivH_symm_neg]
    congr 1; apply Subtype.ext; apply Subtype.ext; ext b
    simp only [coe_antipodalPoint, PiLp.neg_apply, coe_e7TypeBPtH, e7TypeBVecH_apply,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hb : b ∈ I.1 <;> simp [hb] <;> ring
  ext z
  rw [mem_antipodalConfig, e7Roots126_def, Finset.mem_union, Finset.mem_union,
    e7TypeA_def, e7TypeB_def]
  constructor
  · rintro (hzA | hzB)
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hzA
      refine Or.inl (Finset.mem_image.mpr ⟨⟨(p.1.2, p.1.1), p.2.symm⟩, Finset.mem_univ _, ?_⟩)
      rw [← hnegA p, hp, antipodalPoint_antipodalPoint]
    · obtain ⟨I, _, hI⟩ := Finset.mem_image.mp hzB
      refine Or.inr (Finset.mem_image.mpr ⟨⟨Finset.univ \ I.1, card_univ_sdiff_fin8 I.2⟩,
        Finset.mem_univ _, ?_⟩)
      rw [← hnegB I, hI, antipodalPoint_antipodalPoint]
  · rintro (hzA | hzB)
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hzA
      exact Or.inl (Finset.mem_image.mpr ⟨⟨(p.1.2, p.1.1), p.2.symm⟩, Finset.mem_univ _,
        (hnegA p).symm⟩)
    · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hzB
      exact Or.inr (Finset.mem_image.mpr ⟨⟨Finset.univ \ I.1, card_univ_sdiff_fin8 I.2⟩,
        Finset.mem_univ _, (hnegB I).symm⟩)

/-- Inner product of any vector $x \in \mathbb{R}^8$ with a Type-A root `e7TypeAPtH p`. -/
theorem inner_e7TypeA_H {x : EuclideanSpace ℝ (Fin 8)} (p : {p : Fin 8 × Fin 8 // p.1 ≠ p.2}) :
    ⟪x, ((e7TypeAPtH p).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ = (x p.1.1 - x p.1.2) / Real.sqrt 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coe_e7TypeAPtH, e7TypeAVecH_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1)]
  simp only [↓reduceIte]
  have hmem2 : p.1.2 ∈ Finset.univ.erase p.1.1 :=
    Finset.mem_erase.mpr ⟨p.2.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem2]
  simp only [p.2.symm, ↓reduceIte]
  have hzero : ∑ b ∈ (Finset.univ.erase p.1.1).erase p.1.2,
      (if b = p.1.1 then (1 : ℝ) else if b = p.1.2 then -1 else 0) / Real.sqrt 2 * x b = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by
      have h1 : b ≠ p.1.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
      have h2 : b ≠ p.1.2 := Finset.ne_of_mem_erase hb
      simp [h1, h2]
  rw [hzero, add_zero]; ring

/-- Exact inner product between two Type-B roots of $\overline{\omega}_{126}$. -/
theorem inner_e7TypeB_e7TypeB (I J : {S : Finset (Fin 8) // S.card = 4}) :
    ⟪((e7TypeBPtH I).1 : EuclideanSpace ℝ (Fin 8)),
        ((e7TypeBPtH J).1 : EuclideanSpace ℝ (Fin 8))⟫_ℝ =
      (((I.1 ∩ J.1).card : ℝ) - 2) / 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coe_e7TypeBPtH, e7TypeBVecH_apply]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by linear_combination 4 * h2
  have hrew : ∀ b : Fin 8,
      ((if b ∈ J.1 then (1 : ℝ) else -1) / (2 * Real.sqrt 2)) *
        ((if b ∈ I.1 then (1 : ℝ) else -1) / (2 * Real.sqrt 2)) =
      (4 * (if b ∈ I.1 ∩ J.1 then (1 : ℝ) else 0) - 2 * (if b ∈ I.1 then 1 else 0) -
        2 * (if b ∈ J.1 then 1 else 0) + 1) / 8 := by
    intro b
    rw [div_mul_div_comm, hden]
    by_cases h1 : b ∈ I.1 <;> by_cases h2 : b ∈ J.1 <;> simp [h1, h2] <;> norm_num
  simp_rw [hrew, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, I.2, J.2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num; ring

end Papers.arxiv_2212_04594

end
