module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15168.Defs

/-!
# Multilinear Reductions and Generic Subrank Specializations

Multilinear map reductions and generic subrank specializations from Section 1.1 and Section 1.2 of
Harm Derksen, Visu Makam, and Jeroen Zuiddam, *Subrank and optimal reduction of scalar
multiplications to generic tensors* (`main-arxiv.tex`,
`arXiv:2205.15168`), formalized under standard Lean axioms:

1. General `(k - 1)`-linear map reductions (`MultilinReducesTo`), `(k - 1)`-ary independent scalar
   multiplications (`scalarMulMultilin`), multilinear subrank (`multilinSubrank`), coordinate
   `k`-tensor-to-multilinear-map equivalences (`coordTensorToMultilin`), and exact agreement with
   coordinate tensor restriction and subrank.
2. Positivity of `genericSubrank` for positive-dimensional formats over infinite fields, together
   with the equidimensional 3-tensor (`genericSubrank3`) and `k`-tensor (`genericSubrankK`)
   specializations and concrete sanity witnesses over `ℚ`.

## Main declarations

- `Papers.«arxiv-2205.15168».MultilinReducesTo`, `Papers.«arxiv-2205.15168».scalarMulMultilin`,
  `Papers.«arxiv-2205.15168».multilinSubrank`, `Papers.«arxiv-2205.15168».coordTensorToMultilin`,
  `Papers.«arxiv-2205.15168».multilinReducesTo_iff_restrictsTo`,
  `Papers.«arxiv-2205.15168».multilinSubrank_coordTensorToMultilin`: general `(k - 1)`-linear
  reduction and subrank equivalence for `2 ≤ k`.
- `Papers.«arxiv-2205.15168».coordSubrankLocus_one`,
  `Papers.«arxiv-2205.15168».genericSubrank_pos_of_pos`,
  `Papers.«arxiv-2205.15168».genericSubrank3`, `Papers.«arxiv-2205.15168».genericSubrank3_le`,
  `Papers.«arxiv-2205.15168».genericSubrank3_mono`,
  `Papers.«arxiv-2205.15168».genericSubrank3_pos`,
  `Papers.«arxiv-2205.15168».genericSubrank3_one`,
  `Papers.«arxiv-2205.15168».genericSubrankK`, `Papers.«arxiv-2205.15168».genericSubrankK_le`,
  `Papers.«arxiv-2205.15168».genericSubrankK_mono`,
  `Papers.«arxiv-2205.15168».genericSubrankK_pos`: generic subrank specializations for 3-tensors
  and `k`-tensors.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 1.1, lines 189–191 and 205–208 (multilinear map reduction, `I_r`, multilinear subrank,
  and generic subrank notation `Q(n)` and `Q(n_1, ..., n_k)`): `MultilinReducesTo`,
  `scalarMulMultilin`, `multilinSubrank`, `coordTensorToMultilin`,
  `multilinReducesTo_iff_restrictsTo`, `multilinSubrank_coordTensorToMultilin`, `genericSubrank3`,
  `genericSubrankK`.

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct

/-! ### Multilinear map reductions, `I_r`, and subrank -/

section MultilinearReduction

variable {K ι : Type*} [CommSemiring K]

/-- Reduction preorder on multilinear maps: `S` reduces to `T` if there exist linear maps
`L i : V i →ₗ[K] W i` and `L₀ : W₀ →ₗ[K] V₀` satisfying `S v = L₀ (T (fun i ↦ L i (v i)))`. -/
def MultilinReducesTo {V : ι → Type*} {V₀ : Type*} {W : ι → Type*} {W₀ : Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] [AddCommMonoid V₀] [Module K V₀]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module K (W i)] [AddCommMonoid W₀] [Module K W₀]
    (S : MultilinearMap (RingHom.id K) V V₀) (T : MultilinearMap (RingHom.id K) W W₀) : Prop :=
  ∃ (L : ∀ i, V i →ₗ[K] W i) (L₀ : W₀ →ₗ[K] V₀),
    ∀ v, S v = L₀ (T (fun i ↦ L i (v i)))

/-- Unfolding identity for `MultilinReducesTo`. -/
theorem multilinReducesTo_def {V : ι → Type*} {V₀ : Type*} {W : ι → Type*} {W₀ : Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] [AddCommMonoid V₀] [Module K V₀]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module K (W i)] [AddCommMonoid W₀] [Module K W₀]
    (S : MultilinearMap (RingHom.id K) V V₀) (T : MultilinearMap (RingHom.id K) W W₀) :
    MultilinReducesTo S T =
      ∃ (L : ∀ i, V i →ₗ[K] W i) (L₀ : W₀ →ₗ[K] V₀),
        ∀ v, S v = L₀ (T (fun i ↦ L i (v i))) := by
  rfl

@[simp, grind =] theorem multilinReducesTo_iff
    {V : ι → Type*} {V₀ : Type*} {W : ι → Type*} {W₀ : Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] [AddCommMonoid V₀] [Module K V₀]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module K (W i)] [AddCommMonoid W₀] [Module K W₀]
    {S : MultilinearMap (RingHom.id K) V V₀} {T : MultilinearMap (RingHom.id K) W W₀} :
    MultilinReducesTo S T ↔
      ∃ (L : ∀ i, V i →ₗ[K] W i) (L₀ : W₀ →ₗ[K] V₀),
        ∀ v, S v = L₀ (T (fun i ↦ L i (v i))) := by
  rfl

/-- Reflexivity of `MultilinReducesTo`. -/
theorem MultilinReducesTo.refl {V : ι → Type*} {V₀ : Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] [AddCommMonoid V₀] [Module K V₀]
    (T : MultilinearMap (RingHom.id K) V V₀) : MultilinReducesTo T T :=
  ⟨fun _ ↦ LinearMap.id, LinearMap.id, fun _ ↦ rfl⟩

/-- Transitivity of `MultilinReducesTo`. -/
theorem MultilinReducesTo.trans {U V W : ι → Type*} {U₀ V₀ W₀ : Type*}
    [∀ i, AddCommMonoid (U i)] [∀ i, Module K (U i)] [AddCommMonoid U₀] [Module K U₀]
    [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] [AddCommMonoid V₀] [Module K V₀]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module K (W i)] [AddCommMonoid W₀] [Module K W₀]
    {S : MultilinearMap (RingHom.id K) U U₀} {T : MultilinearMap (RingHom.id K) V V₀}
    {R : MultilinearMap (RingHom.id K) W W₀}
    (hST : MultilinReducesTo S T) (hTR : MultilinReducesTo T R) : MultilinReducesTo S R := by
  rcases hST with ⟨L, L₀, hS⟩
  rcases hTR with ⟨M, M₀, hT⟩
  exact ⟨fun i ↦ (M i).comp (L i), L₀.comp M₀, fun v ↦ by simp [hS, hT]⟩

variable (K)

/-- The `r`-dimensional `d`-ary scalar multiplication map
`I_r : (K^r)^d → K^r`, sending `v` to `fun a ↦ ∏ i : Fin d, v i a`. -/
def scalarMulMultilin (d r : ℕ) :
    MultilinearMap (RingHom.id K) (fun _ : Fin d ↦ (Fin r → K)) (Fin r → K) where
  toFun v a := ∏ i : Fin d, v i a
  map_update_add' m i x y := by
    classical
    ext a
    have h0 (z : Fin r → K) :
        (fun j ↦ Function.update m i z j a) = Function.update (fun j ↦ m j a) i (z a) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    simp only [Pi.add_apply]
    rw [h0 (x + y), h0 x, h0 y]
    exact (MultilinearMap.mkPiAlgebra K (Fin d) K).map_update_add
      (fun j ↦ m j a) i (x a) (y a)
  map_update_smul' m i c x := by
    classical
    ext a
    have h0 (z : Fin r → K) :
        (fun j ↦ Function.update m i z j a) = Function.update (fun j ↦ m j a) i (z a) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h0 (c • x), h0 x]
    exact (MultilinearMap.mkPiAlgebra K (Fin d) K).map_update_smul
      (fun j ↦ m j a) i c (x a)

/-- Unfolding identity for the underlying function of `scalarMulMultilin`. -/
theorem scalarMulMultilin_def (d r : ℕ) :
    ⇑(scalarMulMultilin K d r) = fun v a ↦ ∏ i : Fin d, v i a := by
  rfl

@[simp, grind =] theorem scalarMulMultilin_apply (d r : ℕ) (v : Fin d → Fin r → K) (a : Fin r) :
    scalarMulMultilin K d r v a = ∏ i : Fin d, v i a := by
  rfl

/-- Subrank of a `d`-linear map `T`, defined as the supremum of `r` such that
`scalarMulMultilin K d r` reduces to `T`. -/
noncomputable def multilinSubrank {d : ℕ} {W : Fin d → Type*} {W₀ : Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module K (W i)] [AddCommMonoid W₀] [Module K W₀]
    (T : MultilinearMap (RingHom.id K) W W₀) : ℕ :=
  sSup {r : ℕ | MultilinReducesTo (scalarMulMultilin K d r) T}

/-- Unfolding identity for `multilinSubrank`. -/
theorem multilinSubrank_def {d : ℕ} {W : Fin d → Type*} {W₀ : Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module K (W i)] [AddCommMonoid W₀] [Module K W₀]
    (T : MultilinearMap (RingHom.id K) W W₀) :
    multilinSubrank K T = sSup {r : ℕ | MultilinReducesTo (scalarMulMultilin K d r) T} := by
  rfl

variable {K}

private def joinFin {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (x : ∀ i : Fin (k - 1), Fin (n (Fin.castLE (Nat.sub_le k 1) i)))
    (a : Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)) : ∀ j : Fin k, Fin (n j) :=
  fun j ↦ if hj : j.1 < k - 1 then x ⟨j.1, hj⟩
    else Fin.cast (congrArg n (Fin.ext (by have := j.isLt; dsimp; omega))) a

private lemma joinFin_castLE {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (x : ∀ i : Fin (k - 1), Fin (n (Fin.castLE (Nat.sub_le k 1) i)))
    (a : Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)) (i : Fin (k - 1)) :
    joinFin hk x a (Fin.castLE (Nat.sub_le k 1) i) = x i := by
  simp [joinFin, i.isLt]

private lemma joinFin_last {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (x : ∀ i : Fin (k - 1), Fin (n (Fin.castLE (Nat.sub_le k 1) i)))
    (a : Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)) :
    joinFin hk x a ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = a := by
  simp [joinFin]

private lemma joinFin_split {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} (y : ∀ j : Fin k, Fin (n j)) :
    joinFin hk (fun i ↦ y (Fin.castLE (Nat.sub_le k 1) i))
      (y ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) = y := by
  ext j
  by_cases hj : j.1 < k - 1
  · simp [joinFin, hj]
  · have hj_eq : j = ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext (by
      have := j.isLt; dsimp; omega)
    have hval : (joinFin hk (fun i ↦ y (Fin.castLE (Nat.sub_le k 1) i))
        (y ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) j).1 =
        (y ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).1 := by
      simp [joinFin, hj]
    rw [hval, hj_eq]

private def joinFinEquiv {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) :
    (∀ i : Fin (k - 1), Fin (n (Fin.castLE (Nat.sub_le k 1) i))) ×
      Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) ≃ ∀ j : Fin k, Fin (n j) where
  toFun p := joinFin hk p.1 p.2
  invFun y := (fun i ↦ y (Fin.castLE (Nat.sub_le k 1) i),
    y ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
  left_inv p := by
    ext i
    · exact congrArg Fin.val (joinFin_castLE hk p.1 p.2 i)
    · exact congrArg Fin.val (joinFin_last hk p.1 p.2)
  right_inv := joinFin_split hk

private def finIdxSplitEquiv {k : ℕ} (hk : 2 ≤ k) : Fin (k - 1) ⊕ Unit ≃ Fin k where
  toFun := Sum.elim (Fin.castLE (Nat.sub_le k 1))
    (fun _ ↦ ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
  invFun j := if hj : j.1 < k - 1 then Sum.inl ⟨j.1, hj⟩ else Sum.inr ()
  left_inv s := by
    rcases s with i | ⟨⟩
    · simp [i.isLt]
    · simp
  right_inv j := by
    by_cases hj : j.1 < k - 1
    · simp [hj]
    · have := j.isLt; simp [hj, Fin.ext_iff]; omega

private lemma prod_fin_split {k : ℕ} (hk : 2 ≤ k) (f : Fin k → K) :
    (∏ j : Fin k, f j) =
      (∏ i : Fin (k - 1), f (Fin.castLE (Nat.sub_le k 1) i)) *
        f ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
  rw [← Fintype.prod_equiv (finIdxSplitEquiv hk) _ f (fun _ ↦ rfl), Fintype.prod_sum_type]
  simp [finIdxSplitEquiv]

private lemma multilinearMap_eq_of_single {d : ℕ} {n : Fin d → ℕ} {W₀ : Type*}
    [AddCommMonoid W₀] [Module K W₀]
    (M N : MultilinearMap (RingHom.id K) (fun i : Fin d ↦ (Fin (n i) → K)) W₀)
    (h : ∀ x : ∀ i : Fin d, Fin (n i),
      M (fun i ↦ Pi.single (x i) 1) = N (fun i ↦ Pi.single (x i) 1)) : M = N := by
  ext v
  have hv (i : Fin d) : v i = ∑ c : Fin (n i), v i c • Pi.single c (1 : K) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  have expand (P : MultilinearMap (RingHom.id K) (fun i : Fin d ↦ (Fin (n i) → K)) W₀) :
      P v = ∑ x : ∀ i : Fin d, Fin (n i),
        (∏ i : Fin d, v i (x i)) • P (fun i ↦ Pi.single (x i) 1) := by
    conv_lhs => rw [show v = fun i ↦ ∑ c : Fin (n i), v i c • Pi.single c (1 : K) from
      funext hv]
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
  rw [expand M, expand N]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [h x]

/-- Canonical `K`-linear equivalence between coordinate `k`-tensors `(∀ i : Fin k, Fin (n i)) → K`
and `(k - 1)`-linear maps into `Fin (n ⟨k - 1, ...⟩) → K` for `2 ≤ k`. -/
def coordTensorToMultilin {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ} :
    ((∀ i : Fin k, Fin (n i)) → K) ≃ₗ[K]
      MultilinearMap (RingHom.id K)
        (fun i : Fin (k - 1) ↦ (Fin (n (Fin.castLE (Nat.sub_le k 1) i)) → K))
        (Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) → K) where
  toFun T :=
    { toFun := fun v a ↦
        ∑ x : ∀ i : Fin (k - 1), Fin (n (Fin.castLE (Nat.sub_le k 1) i)),
          (∏ i : Fin (k - 1), v i (x i)) *
            T (fun j ↦ if hj : j.1 < k - 1 then x ⟨j.1, hj⟩
              else Fin.cast (congrArg n (Fin.ext (by have := j.isLt; dsimp; omega))) a)
      map_update_add' := fun v i u w ↦ by
        ext a; simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hprod : (∏ j : Fin (k - 1), Function.update v i (u + w) j (x j)) =
            (∏ j : Fin (k - 1), Function.update v i u j (x j)) +
              (∏ j : Fin (k - 1), Function.update v i w j (x j)) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hrest (z : Fin (n (Fin.castLE (Nat.sub_le k 1) i)) → K) :
              (∏ j ∈ Finset.univ.erase i, Function.update v i z j (x j)) =
                ∏ j ∈ Finset.univ.erase i, v j (x j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [hrest (u + w), hrest u, hrest w, Function.update_self, Function.update_self,
            Function.update_self, Pi.add_apply, add_mul]
        rw [hprod, add_mul]
      map_update_smul' := fun v i c u ↦ by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hprod : (∏ j : Fin (k - 1), Function.update v i (c • u) j (x j)) =
            c * ∏ j : Fin (k - 1), Function.update v i u j (x j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hrest (z : Fin (n (Fin.castLE (Nat.sub_le k 1) i)) → K) :
              (∏ j ∈ Finset.univ.erase i, Function.update v i z j (x j)) =
                ∏ j ∈ Finset.univ.erase i, v j (x j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [hrest (c • u), hrest u, Function.update_self, Function.update_self,
            Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hprod, mul_assoc] }
  invFun M y := M (fun i ↦ Pi.single (y (Fin.castLE (Nat.sub_le k 1) i)) 1)
    (y ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
  map_add' T₁ T₂ := by
    ext v a; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    ext v a
    simp only [MultilinearMap.coe_mk, Pi.smul_apply, smul_eq_mul, smul_apply,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  left_inv T := by
    ext y
    simp only [MultilinearMap.coe_mk]
    rw [Finset.sum_eq_single (fun i ↦ y (Fin.castLE (Nat.sub_le k 1) i))]
    · simp only [Pi.single_eq_same, Finset.prod_const_one, one_mul]
      change T (joinFin hk (fun i ↦ y (Fin.castLE (Nat.sub_le k 1) i))
        (y ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)) = T y
      rw [joinFin_split]
    · intro x _ hx
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      simp [hi]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  right_inv M := by
    refine multilinearMap_eq_of_single _ M fun x ↦ ?_
    ext a
    simp only [MultilinearMap.coe_mk]
    rw [Finset.sum_eq_single x]
    · simp only [Pi.single_eq_same, Finset.prod_const_one, one_mul]
      change M (fun i ↦ Pi.single (joinFin hk x a (Fin.castLE (Nat.sub_le k 1) i)) 1)
          (joinFin hk x a ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) =
        M (fun i ↦ Pi.single (x i) 1) a
      simp_rw [joinFin_castLE, joinFin_last]
    · intro z _ hz
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      simp [hi]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

@[simp, grind =] theorem coordTensorToMultilin_apply {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (T : (∀ i : Fin k, Fin (n i)) → K)
    (v : ∀ i : Fin (k - 1), Fin (n (Fin.castLE (Nat.sub_le k 1) i)) → K)
    (a : Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)) :
    coordTensorToMultilin hk T v a =
      ∑ x : ∀ i : Fin (k - 1), Fin (n (Fin.castLE (Nat.sub_le k 1) i)),
        (∏ i : Fin (k - 1), v i (x i)) *
          T (fun j ↦ if hj : j.1 < k - 1 then x ⟨j.1, hj⟩
            else Fin.cast (congrArg n (Fin.ext (by have := j.isLt; dsimp; omega))) a) := by
  rfl

@[simp, grind =] theorem coordTensorToMultilin_symm_apply {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (M : MultilinearMap (RingHom.id K)
      (fun i : Fin (k - 1) ↦ (Fin (n (Fin.castLE (Nat.sub_le k 1) i)) → K))
      (Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) → K))
    (y : ∀ i : Fin k, Fin (n i)) :
    (coordTensorToMultilin hk).symm M y =
      M (fun i ↦ Pi.single (y (Fin.castLE (Nat.sub_le k 1) i)) 1)
        (y ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) := by
  rfl

@[simp] theorem coordTensorToMultilin_diagCoord {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    coordTensorToMultilin hk (diagCoord K (Fin k) r) = scalarMulMultilin K (k - 1) r := by
  ext v a
  rw [coordTensorToMultilin_apply, scalarMulMultilin_apply]
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [Finset.sum_eq_single (fun _ : Fin (k - 1) ↦ a)]
  · have hex : ∃ b : Fin r, (joinFin hk (fun _ ↦ a) a : Fin k → Fin r) = fun _ ↦ b :=
      ⟨a, by ext j; simp [joinFin]⟩
    change (∏ i, v i a) * diagCoord K (Fin k) r (joinFin hk (fun _ ↦ a) a) = _
    rw [diagCoord_apply]
    simp [hex]
  · intro x _ hx
    have hnot : ¬ ∃ b : Fin r, (joinFin hk x a : Fin k → Fin r) = fun _ ↦ b := by
      rintro ⟨b, hb⟩
      have hba : a = b := by
        have hlast := congrFun hb ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
        simpa [joinFin_last] using hlast
      apply hx; funext i
      have hi := congrFun hb (Fin.castLE (Nat.sub_le k 1) i)
      simpa [joinFin_castLE, hba] using hi
    change (∏ i, v i (x i)) * diagCoord K (Fin k) r (joinFin hk x a) = 0
    rw [diagCoord_apply]
    simp [hnot]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Equivalence between multilinear reduction of `coordTensorToMultilin hk S` to
`coordTensorToMultilin hk T` and tensor restriction of the corresponding `k`-tensors. -/
theorem multilinReducesTo_iff_restrictsTo {k : ℕ} (hk : 2 ≤ k) {n m : Fin k → ℕ}
    (S : (∀ i : Fin k, Fin (n i)) → K) (T : (∀ i : Fin k, Fin (m i)) → K) :
    MultilinReducesTo (coordTensorToMultilin hk S) (coordTensorToMultilin hk T) ↔
      RestrictsTo K ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm S)
        ((piFunEquiv (R := K) (fun i ↦ Fin (m i))).symm T) := by
  rw [coordRestrictsTo_iff_exists_matAction, multilinReducesTo_iff]
  constructor
  · rintro ⟨L, L₀, hST⟩
    let A : ∀ j : Fin k, Matrix (Fin (n j)) (Fin (m j)) K := fun j ↦
      Matrix.of fun a b ↦
        if hj : j.1 < k - 1 then
          L ⟨j.1, hj⟩ (Pi.single a 1) b
        else
          L₀ (Pi.single (Fin.cast (congrArg m (Fin.ext (by have := j.isLt; dsimp; omega))) b) 1)
            (Fin.cast (congrArg n (Fin.ext (by have := j.isLt; dsimp; omega))) a)
    refine ⟨A, funext fun z ↦ ?_⟩
    have hL₀ (w : Fin (m ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) → K)
        (a : Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)) :
        L₀ w a = ∑ c : Fin (m ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩),
          L₀ (Pi.single c 1) a * w c := by
      conv_lhs => rw [show w = ∑ c, w c • Pi.single c (1 : K) by
        ext c; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      simp [Finset.sum_apply, mul_comm]
    have hS_eval := congrFun (hST (fun i ↦ Pi.single (z (Fin.castLE (Nat.sub_le k 1) i)) 1))
      (z ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    have hS_lhs : coordTensorToMultilin hk S
        (fun i ↦ Pi.single (z (Fin.castLE (Nat.sub_le k 1) i)) 1)
        (z ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) = S z := by
      rw [← coordTensorToMultilin_symm_apply (K := K) hk (coordTensorToMultilin hk S) z,
        LinearEquiv.symm_apply_apply]
    rw [hS_lhs, hL₀] at hS_eval
    rw [coordMatAction_apply, ← Fintype.sum_equiv (joinFinEquiv hk m) _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, hS_eval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [coordTensorToMultilin_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change _ = L₀ (Pi.single c 1) (z ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) *
      ((∏ i, L i (Pi.single (z (Fin.castLE (Nat.sub_le k 1) i)) 1) (x i)) *
        T (joinFin hk x c))
    have heq_j : (joinFinEquiv hk m (x, c)) = joinFin hk x c := rfl
    rw [heq_j, prod_fin_split hk]
    have hA_in (i : Fin (k - 1)) :
        A (Fin.castLE (Nat.sub_le k 1) i) (z (Fin.castLE (Nat.sub_le k 1) i))
          (joinFin hk x c (Fin.castLE (Nat.sub_le k 1) i)) =
        L i (Pi.single (z (Fin.castLE (Nat.sub_le k 1) i)) 1) (x i) := by
      rw [joinFin_castLE]
      dsimp [A]
      split_ifs with h
      · rfl
      · exact (h i.isLt).elim
    have hA_last :
        A ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
          (z ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
          (joinFin hk x c ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) =
        L₀ (Pi.single c 1) (z ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) := by
      rw [joinFin_last]
      dsimp [A]
      split_ifs with h
      · exact (Nat.lt_irrefl _ h).elim
      · simp
    simp_rw [hA_in, hA_last]; ring
  · rintro ⟨A, rfl⟩
    let L : ∀ i : Fin (k - 1),
        (Fin (n (Fin.castLE (Nat.sub_le k 1) i)) → K) →ₗ[K]
          (Fin (m (Fin.castLE (Nat.sub_le k 1) i)) → K) :=
      fun i ↦ Matrix.toLin' (A (Fin.castLE (Nat.sub_le k 1) i))ᵀ
    let L₀ : (Fin (m ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) → K) →ₗ[K]
        (Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) → K) :=
      Matrix.toLin' (A ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    refine ⟨L, L₀, fun v ↦ ?_⟩
    let RHS : MultilinearMap (RingHom.id K)
        (fun i : Fin (k - 1) ↦ (Fin (n (Fin.castLE (Nat.sub_le k 1) i)) → K))
        (Fin (n ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) → K) :=
      L₀.compMultilinearMap ((coordTensorToMultilin hk T).compLinearMap L)
    change coordTensorToMultilin hk (coordMatAction A T) v = RHS v
    refine congrArg (· v) (multilinearMap_eq_of_single _ RHS fun x ↦ ?_)
    ext a
    simp only [RHS, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply]
    have hS : coordTensorToMultilin hk (coordMatAction A T) (fun i ↦ Pi.single (x i) 1) a =
        coordMatAction A T (joinFin hk x a) := by
      rw [coordTensorToMultilin_apply, Finset.sum_eq_single x]
      · simp; rfl
      · intro z _ hz
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hLi (i : Fin (k - 1)) : L i (Pi.single (x i) 1) =
        fun b ↦ A (Fin.castLE (Nat.sub_le k 1) i) (x i) b := by
      ext b; simp [L, Matrix.toLin'_apply']
    have hL₀ (w : Fin (m ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) → K) :
        L₀ w a = ∑ c, A ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ a c * w c := by
      simp [L₀, Matrix.toLin'_apply', Matrix.mulVec, dotProduct]
    rw [hS, hL₀, coordMatAction_apply,
      ← Fintype.sum_equiv (joinFinEquiv hk m) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [coordTensorToMultilin_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y_in _ ↦ ?_
    simp_rw [hLi]
    change (∏ j, A j (joinFin hk x a j) (joinFin hk y_in c j)) * T (joinFin hk y_in c) =
      A ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ a c *
        ((∏ i, A (Fin.castLE (Nat.sub_le k 1) i) (x i) (y_in i)) * T (joinFin hk y_in c))
    rw [prod_fin_split hk]
    simp_rw [joinFin_castLE, joinFin_last]
    ring

/-- The multilinear subrank of `coordTensorToMultilin hk T` equals the coordinate subrank of `T`. -/
theorem multilinSubrank_coordTensorToMultilin {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    {n : Fin k → ℕ} (T : (∀ i : Fin k, Fin (n i)) → K) :
    multilinSubrank K (coordTensorToMultilin hk T) = coordSubrank K T := by
  rw [multilinSubrank_def, coordSubrank_def, subrank_def]
  congr 1
  ext r
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← coordTensorToMultilin_diagCoord hk,
    multilinReducesTo_iff_restrictsTo hk, diagCoord_def, LinearEquiv.symm_apply_apply,
    hasSubrankAtLeast_def]

end MultilinearReduction

/-! ### Generic subrank positivity and `Fin 3` / `Fin k` specializations -/

section GenericSubrankHelpers

/-- When `2 ≤ Fintype.card ι`, `coordSubrankLocus K n 1` is the set of nonzero coordinate
tensors `{T | T ≠ 0}`. -/
theorem coordSubrankLocus_one {K ι : Type*} [Field K] [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    (n : ι → ℕ) :
    coordSubrankLocus K n 1 = {T : (∀ i, Fin (n i)) → K | T ≠ 0} := by
  ext T
  rw [mem_coordSubrankLocus_iff, Set.mem_ofPred_eq, Nat.one_le_iff_ne_zero, ne_eq,
    coordSubrank_eq_zero_iff (K := K) hι]

/-- Over an infinite field `K` and `2 ≤ Fintype.card ι`, any format `n` with `∀ i, 1 ≤ n i`
has `1 ≤ genericSubrank K n`. -/
theorem genericSubrank_pos_of_pos {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    1 ≤ genericSubrank K n := by
  rw [le_genericSubrank_iff hι, coordSubrankLocus_one hι n]
  have hirr : @IsIrreducible ((∀ i, Fin (n i)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))) Set.univ := by
    simpa using AlgebraicGeometry.isIrreducible_affineZariski_submodule (K := K)
      (⊤ : Submodule K ((∀ i, Fin (n i)) → K))
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))
  have _ : T1Space ((∀ i, Fin (n i)) → K) := AlgebraicGeometry.t1Space_affineZariski
  have hopen : IsOpen ({T : (∀ i, Fin (n i)) → K | T ≠ 0}) := by
    rw [show ({T : (∀ i, Fin (n i)) → K | T ≠ 0}) = {(0 : (∀ i, Fin (n i)) → K)}ᶜ from rfl]
    exact isClosed_singleton.isOpen_compl
  have hne : ({T : (∀ i, Fin (n i)) → K | T ≠ 0}).Nonempty :=
    ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h fun i ↦ ⟨0, hn i⟩)⟩
  refine dense_iff_inter_open.mpr fun V hV hVne ↦ ?_
  obtain ⟨T, _, hTV, hTU⟩ := hirr.isPreirreducible V {T | T ≠ 0} hV hopen
    (by simpa using hVne) (by simpa using hne)
  exact ⟨T, hTV, hTU⟩

/-- Generic subrank `Q(n) = Q(n, n, n)` of equidimensional 3-tensors in `K^{n, n, n}`. -/
noncomputable def genericSubrank3 (K : Type*) [Field K] (n : ℕ) : ℕ :=
  genericSubrank K (fun _ : Fin 3 ↦ n)

/-- Unfolding identity for `genericSubrank3`. -/
theorem genericSubrank3_def (K : Type*) [Field K] (n : ℕ) :
    genericSubrank3 K n = genericSubrank K (fun _ : Fin 3 ↦ n) := by
  rfl

/-- Generic subrank of 3-tensors in `K^{n, n, n}` is at most `n`. -/
theorem genericSubrank3_le {K : Type*} [Field K] (n : ℕ) : genericSubrank3 K n ≤ n :=
  genericSubrank_le_dim (by decide : 2 ≤ Fintype.card (Fin 3)) (fun _ ↦ n) 0

@[simp] theorem genericSubrank3_zero {K : Type*} [Field K] : genericSubrank3 K 0 = 0 :=
  Nat.eq_zero_of_le_zero (genericSubrank3_le 0)

/-- Monotonicity of `genericSubrank3` in `n` over an infinite field `K`. -/
theorem genericSubrank3_mono {K : Type*} [Field K] [Infinite K] {m n : ℕ} (hmn : m ≤ n) :
    genericSubrank3 K m ≤ genericSubrank3 K n :=
  genericSubrank_mono_of_le (by decide : 2 ≤ Fintype.card (Fin 3)) (fun _ ↦ hmn)

/-- Over an infinite field `K`, `0 < genericSubrank3 K n` whenever `0 < n`. -/
theorem genericSubrank3_pos {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 0 < n) :
    0 < genericSubrank3 K n :=
  genericSubrank_pos_of_pos (by decide : 2 ≤ Fintype.card (Fin 3)) (fun _ ↦ hn)

/-- Over an infinite field `K`, `1 ≤ genericSubrank3 K n` whenever `1 ≤ n`. -/
theorem one_le_genericSubrank3 {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ genericSubrank3 K n :=
  genericSubrank3_pos hn

@[simp] theorem genericSubrank3_one {K : Type*} [Field K] [Infinite K] :
    genericSubrank3 K 1 = 1 :=
  le_antisymm (genericSubrank3_le 1) (one_le_genericSubrank3 le_rfl)

/-- Generic subrank `Q(n, ..., n)` of equidimensional `k`-tensors in `K^{n, ..., n}`. -/
noncomputable def genericSubrankK (K : Type*) [Field K] (k n : ℕ) : ℕ :=
  genericSubrank K (fun _ : Fin k ↦ n)

/-- Unfolding identity for `genericSubrankK`. -/
theorem genericSubrankK_def (K : Type*) [Field K] (k n : ℕ) :
    genericSubrankK K k n = genericSubrank K (fun _ : Fin k ↦ n) := by
  rfl

/-- Generic subrank of `k`-tensors in `K^{n, ..., n}` is at most `n` when `2 ≤ k`. -/
theorem genericSubrankK_le {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    genericSubrankK K k n ≤ n :=
  genericSubrank_le_dim (by simpa using hk : 2 ≤ Fintype.card (Fin k))
    (fun _ ↦ n) ⟨0, by omega⟩

@[simp] theorem genericSubrankK_zero {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) :
    genericSubrankK K k 0 = 0 :=
  Nat.eq_zero_of_le_zero (genericSubrankK_le hk 0)

/-- Monotonicity of `genericSubrankK` in `n` over an infinite field `K` when `2 ≤ k`. -/
theorem genericSubrankK_mono {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 2 ≤ k)
    {m n : ℕ} (hmn : m ≤ n) : genericSubrankK K k m ≤ genericSubrankK K k n :=
  genericSubrank_mono_of_le (by simpa using hk : 2 ≤ Fintype.card (Fin k)) (fun _ ↦ hmn)

/-- Over an infinite field `K` and `2 ≤ k`, `0 < genericSubrankK K k n` whenever `0 < n`. -/
theorem genericSubrankK_pos {K : Type*} [Field K] [Infinite K] {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) : 0 < genericSubrankK K k n :=
  genericSubrank_pos_of_pos (by simpa using hk : 2 ≤ Fintype.card (Fin k)) (fun _ ↦ hn)

/-- Over an infinite field `K` and `2 ≤ k`, `1 ≤ genericSubrankK K k n` whenever `1 ≤ n`. -/
theorem one_le_genericSubrankK {K : Type*} [Field K] [Infinite K] {k n : ℕ} (hk : 2 ≤ k)
    (hn : 1 ≤ n) : 1 ≤ genericSubrankK K k n :=
  genericSubrankK_pos hk hn

@[simp] theorem genericSubrankK_one {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 2 ≤ k) :
    genericSubrankK K k 1 = 1 :=
  le_antisymm (genericSubrankK_le hk 1) (one_le_genericSubrankK hk le_rfl)

/-- `genericSubrank3 K n` coincides with `genericSubrankK K 3 n`. -/
theorem genericSubrank3_eq_genericSubrankK (K : Type*) [Field K] (n : ℕ) :
    genericSubrank3 K n = genericSubrankK K 3 n := by
  rfl

end GenericSubrankHelpers

/-! ### Concrete sanity witnesses on `ℚ` -/

section Witnesses

/-- Witness on `ℚ`: `bilinSubrank ℚ (coordTensorToBilin (diagCoord ℚ (Fin 3) 2)) = 2`. -/
theorem bilinSubrank_coordTensorToBilin_diagCoord_two_rat :
    bilinSubrank ℚ (coordTensorToBilin (diagCoord ℚ (Fin 3) 2)) = 2 := by
  rw [bilinSubrank_coordTensorToBilin,
    coordSubrank_diagCoord (by decide : 2 ≤ Fintype.card (Fin 3)) 2]

/-- Witness on `ℚ`: `genericSubrank3 ℚ 1 = 1` and `1 ≤ genericSubrank3 ℚ 2 ≤ 2`. -/
theorem genericSubrank3_rat_one_and_two :
    genericSubrank3 ℚ 1 = 1 ∧ 1 ≤ genericSubrank3 ℚ 2 ∧ genericSubrank3 ℚ 2 ≤ 2 :=
  ⟨genericSubrank3_one, one_le_genericSubrank3 (by decide : 1 ≤ 2), genericSubrank3_le 2⟩

end Witnesses

end Papers.arxiv_2205_15168
