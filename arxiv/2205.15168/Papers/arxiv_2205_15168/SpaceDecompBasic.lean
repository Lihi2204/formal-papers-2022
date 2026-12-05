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

public import Papers.arxiv_2205_15168.SubspaceDecompDefs

/-!
# General Properties and Direct Sum Construction for Tensor Space Decompositions

General structural operations on the set `decompSet` of valid tensor-space decomposition parameter
matrices from Harm Derksen, Visu Makam, and Jeroen Zuiddam, *Subrank and optimal reduction of
scalar multiplications to generic tensors* (`main-arxiv.tex`,
`arXiv:2205.15168`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.15168».mem_decompSet_submatrix_equiv`,
  `Papers.«arxiv-2205.15168».mem_decompSet_submatrix_perm`: column-reindexing and
  column-permutation invariance of `decompSet`.
- `Papers.«arxiv-2205.15168».mem_decompSet_of_single_mode`,
  `Papers.«arxiv-2205.15168».mem_decompSet_singleton_one`: full-slice single-mode decompositions
  and the `2 × 1` rank-one base vector `decompMat ![n] ![1]`.
- `Papers.«arxiv-2205.15168».mem_decompSet_concat_one_iff`,
  `Papers.«arxiv-2205.15168».mem_decompSet_concat_one_zero_iff`,
  `Papers.«arxiv-2205.15168».mem_decompSet_concat_one_one_iff`,
  `Papers.«arxiv-2205.15168».mem_decompSet_concat_ones_iff`: characterization of appending a
  `1`-dimensional factor, appending/dropping `[1; 0]`, and `1`-dimensional factor refinement.
- `Papers.«arxiv-2205.15168».mem_decompSet_directSum`,
  `Papers.«arxiv-2205.15168».mem_decompSet_directSum_at`,
  `Papers.«arxiv-2205.15168».mem_decompSet_directSum_fin`: binary and `k`-ary direct sum
  constructions along the last or an arbitrary mode over an infinite field.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 4.1, lines 969–975 (column permutation invariance, appending `[1; 0]`, `[n; 1] ∈ S`,
  and refinement identity `eq:refine`): `mem_decompSet_submatrix_perm`,
  `mem_decompSet_concat_one_zero_iff`, `mem_decompSet_singleton_one`,
  `mem_decompSet_concat_one_one_iff`, `mem_decompSet_concat_ones_iff`.
- Section 4.1, lines 977–1004 (Lemma 4.1, `lem:direct-sum-construction`):
  `mem_decompSet_directSum`, `mem_decompSet_directSum_at`, `mem_decompSet_directSum_fin`.

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

universe u

/-! ### Coordinate reindexing and column permutation invariance -/

private lemma submodule_map_symm_map {K A B : Type*} [CommSemiring K] [AddCommMonoid A]
    [Module K A] [AddCommMonoid B] [Module K B] (e : A ≃ₗ[K] B) (W : Submodule K B) :
    (W.map e.symm.toLinearMap).map e.toLinearMap = W := by
  ext y; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ by rw [← h, LinearEquiv.apply_symm_apply]; exact hx,
    fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

private lemma finrank_iSup_le {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] (f : ι → Submodule K V) :
    Module.finrank K (⨆ i : ι, f i : Submodule K V) ≤ ∑ i : ι, Module.finrank K (f i) := by
  classical
  have hfin : ∀ s : Finset ι,
      Module.finrank K (⨆ i ∈ s, f i : Submodule K V) ≤ ∑ i ∈ s, Module.finrank K (f i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have hb : (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ := by simp
      rw [hb, Finset.sum_empty, finrank_bot]
    | @insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ s, f i)
      omega
  have hu : (⨆ i ∈ Finset.univ, f i) = ⨆ i : ι, f i := by simp
  rw [← hu]
  exact hfin Finset.univ

private def idxReindexEquiv {ι₁ ι₂ : Type*} {n₁ : ι₁ → ℕ} {n₂ : ι₂ → ℕ} (e : ι₁ ≃ ι₂)
    (hn : ∀ i, n₁ i = n₂ (e i)) : (∀ i : ι₁, Fin (n₁ i)) ≃ (∀ j : ι₂, Fin (n₂ j)) where
  toFun x j := Fin.cast (by rw [hn (e.symm j), e.apply_symm_apply]) (x (e.symm j))
  invFun y i := Fin.cast (hn i).symm (y (e i))
  left_inv x := funext fun i ↦ Fin.ext <| by
    simp only [Fin.val_cast]; exact congrArg (fun k ↦ (x k).1) (e.symm_apply_apply i)
  right_inv y := funext fun j ↦ Fin.ext <| by
    simp only [Fin.val_cast]; exact congrArg (fun k ↦ (y k).1) (e.apply_symm_apply j)

private def coordReindexLinearEquiv (K : Type*) [CommSemiring K] {ι₁ ι₂ : Type*}
    {n₁ : ι₁ → ℕ} {n₂ : ι₂ → ℕ} (e : ι₁ ≃ ι₂) (hn : ∀ i, n₁ i = n₂ (e i)) :
    ((∀ i : ι₁, Fin (n₁ i)) → K) ≃ₗ[K] ((∀ j : ι₂, Fin (n₂ j)) → K) :=
  LinearEquiv.funCongrLeft K K (idxReindexEquiv e hn).symm

private def complEquivOfEquiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (i : ι₁) :
    ({i}ᶜ : Set ι₁) ≃ ({e i}ᶜ : Set ι₂) where
  toFun k := ⟨e k.1, fun h ↦ k.2 (e.injective h)⟩
  invFun k' := ⟨e.symm k'.1, fun h ↦ k'.2 (by simpa using congrArg e h)⟩
  left_inv k := Subtype.ext (e.symm_apply_apply k.1)
  right_inv k' := Subtype.ext (e.apply_symm_apply k'.1)

private def coordHatReindexLinearEquiv (K : Type*) [CommSemiring K] {ι₁ ι₂ : Type*}
    {n₁ : ι₁ → ℕ} {n₂ : ι₂ → ℕ} (e : ι₁ ≃ ι₂) (hn : ∀ i, n₁ i = n₂ (e i)) (i : ι₁) :
    coordHatSpace K n₁ i ≃ₗ[K] coordHatSpace K n₂ (e i) :=
  coordReindexLinearEquiv K (complEquivOfEquiv e i) (fun k ↦ hn k.1)

private lemma coordReindexLinearEquiv_coordSlotBilin {K : Type*} [CommSemiring K]
    {ι₁ ι₂ : Type*} {n₁ : ι₁ → ℕ} {n₂ : ι₂ → ℕ} (e : ι₁ ≃ ι₂) (hn : ∀ i, n₁ i = n₂ (e i))
    (i : ι₁) (S : coordHatSpace K n₁ i) (v : Fin (n₁ i) → K) :
    coordReindexLinearEquiv K e hn (coordSlotBilin K n₁ i S v) =
      coordSlotBilin K n₂ (e i) (coordHatReindexLinearEquiv K e hn i S)
        (v ∘ Fin.cast (hn i).symm) := by
  ext y
  simp [coordReindexLinearEquiv, coordHatReindexLinearEquiv, idxReindexEquiv, complEquivOfEquiv]

private lemma map_coordSlotSubmodule_reindex {K : Type*} [CommSemiring K] {ι₁ ι₂ : Type*}
    {n₁ : ι₁ → ℕ} {n₂ : ι₂ → ℕ} (e : ι₁ ≃ ι₂) (hn : ∀ i, n₁ i = n₂ (e i)) (i : ι₁)
    (W : Submodule K (coordHatSpace K n₁ i)) :
    (coordSlotSubmodule n₁ i W).map (coordReindexLinearEquiv K e hn).toLinearMap =
      coordSlotSubmodule n₂ (e i)
        (W.map (coordHatReindexLinearEquiv K e hn i).toLinearMap) := by
  rw [coordSlotSubmodule_eq_span, coordSlotSubmodule_eq_span, Submodule.map_span]
  congr 1; ext T; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨S, hS, v, rfl⟩, rfl⟩
    exact ⟨_, ⟨S, hS, rfl⟩, v ∘ Fin.cast (hn i).symm,
      (coordReindexLinearEquiv_coordSlotBilin e hn i S v).symm⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, v', rfl⟩
    refine ⟨coordSlotBilin K n₁ i S (v' ∘ Fin.cast (hn i)),
      ⟨S, hS, v' ∘ Fin.cast (hn i), rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, coordReindexLinearEquiv_coordSlotBilin]; rfl

/-- Reindexing the columns of a `2 × d'` matrix `M` along an equivalence `e : Fin d ≃ Fin d'`
preserves membership in `decompDimSet`. -/
theorem mem_decompDimSet_submatrix_equiv {d d' : ℕ} (M : Matrix (Fin 2) (Fin d') ℕ)
    (e : Fin d ≃ Fin d') : M.submatrix id e ∈ decompDimSet d ↔ M ∈ decompDimSet d' := by
  simp only [mem_decompDimSet_iff, Matrix.submatrix_apply, id_eq]
  refine and_congr ⟨fun h j ↦ by simpa using h (e.symm j), fun h i ↦ h (e i)⟩ ?_
  rw [Equiv.sum_comp e (fun j ↦ M 1 j * M 0 j), Equiv.prod_comp e (fun j ↦ M 0 j)]

private lemma mem_decompSet_submatrix_of_mem {K : Type u} [Field K] {d d' : ℕ}
    {M : Matrix (Fin 2) (Fin d') ℕ} (e : Fin d ≃ Fin d') (hM : M ∈ decompSet K d') :
    M.submatrix id e ∈ decompSet K d := by
  rw [mem_decompSet_iff_exists_coord] at hM ⊢
  rcases hM with ⟨hdimM, W', hdim', htop'⟩
  refine ⟨(mem_decompDimSet_submatrix_equiv M e).2 hdimM, ?_⟩
  have hn : ∀ i : Fin d, (M.submatrix id e) 0 i = M 0 (e i) := fun _ ↦ rfl
  let Φ := coordReindexLinearEquiv K e hn
  let Ψ := fun i : Fin d ↦ coordHatReindexLinearEquiv K e hn i
  refine ⟨fun i ↦ (W' (e i)).map (Ψ i).symm.toLinearMap,
    fun i ↦ by rw [LinearEquiv.finrank_map_eq, hdim' (e i)]; rfl, ?_⟩
  apply Submodule.map_injective_of_injective Φ.injective
  rw [Submodule.map_iSup, Submodule.map_top, LinearEquiv.range, ← htop']
  have hsup : (⨆ i : Fin d,
      (coordSlotSubmodule ((M.submatrix id e) 0) i ((W' (e i)).map (Ψ i).symm.toLinearMap)).map
        Φ.toLinearMap) =
      ⨆ i : Fin d, coordSlotSubmodule (M 0) (e i) (W' (e i)) := by
    refine iSup_congr fun i ↦ ?_
    rw [map_coordSlotSubmodule_reindex, submodule_map_symm_map]
  rw [hsup]
  exact Equiv.iSup_comp (g := fun j ↦ coordSlotSubmodule (M 0) j (W' j)) e

/-- Reindexing the columns of a `2 × d'` matrix `M` along an equivalence `e : Fin d ≃ Fin d'`
preserves membership in `decompSet`. -/
theorem mem_decompSet_submatrix_equiv {K : Type u} [Field K] {d d' : ℕ}
    (M : Matrix (Fin 2) (Fin d') ℕ) (e : Fin d ≃ Fin d') :
    M.submatrix id e ∈ decompSet K d ↔ M ∈ decompSet K d' := by
  refine ⟨fun h ↦ ?_, mem_decompSet_submatrix_of_mem e⟩
  have h' := mem_decompSet_submatrix_of_mem e.symm h
  have hsub : (M.submatrix id e).submatrix id e.symm = M := by ext r c; simp
  rwa [hsub] at h'

/-- Permuting the columns of a `2 × d` matrix `M` by `σ : Equiv.Perm (Fin d)` preserves
membership in `decompSet`. -/
theorem mem_decompSet_submatrix_perm {K : Type u} [Field K] {d : ℕ}
    (M : Matrix (Fin 2) (Fin d) ℕ) (σ : Equiv.Perm (Fin d)) :
    M.submatrix id σ ∈ decompSet K d ↔ M ∈ decompSet K d :=
  mem_decompSet_submatrix_equiv M σ

/-! ### Single-mode full-slice decompositions and rank-one base vector -/

/-- Any `2 × d` matrix with positive top row `n` whose bottom row `a` vanishes outside a single
column `i₀` where `a i₀ = ∏ j ∈ {i₀}ᶜ, n j` belongs to `decompSet K d`. -/
theorem mem_decompSet_of_single_mode {K : Type u} [Field K] {d : ℕ} {n a : Fin d → ℕ}
    (hn : ∀ i, 0 < n i) (i₀ : Fin d) (ha₀ : a i₀ = ∏ j ∈ ({i₀}ᶜ : Finset (Fin d)), n j)
    (ha : ∀ i, i ≠ i₀ → a i = 0) : decompMat n a ∈ decompSet K d := by
  rw [mem_decompSet_iff_exists_coord, mem_decompDimSet_iff, decompMat_zero, decompMat_one]
  refine ⟨⟨hn, ?_⟩, ?_⟩
  · rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [ha i hi])
      (fun h ↦ (h (Finset.mem_univ i₀)).elim), ha₀, mul_comm,
      ← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i₀)]
    exact congrArg (n i₀ * ·) (Finset.prod_congr (Finset.ext fun j ↦ by simp) fun _ _ ↦ rfl)
  · classical
    refine ⟨fun i ↦ if i = i₀ then ⊤ else ⊥, fun i ↦ ?_, ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        have hif : (if i = i then (⊤ : Submodule K (coordHatSpace K n i)) else ⊥) = ⊤ := by simp
        have hfin : Module.finrank K ↥((fun i_1 ↦
              if i_1 = i then (⊤ : Submodule K (coordHatSpace K n i)) else ⊥) i) =
            Module.finrank K (coordHatSpace K n i) := by
          dsimp only; rw [← finrank_top K (coordHatSpace K n i)]
          exact congrArg (fun S : Submodule K (coordHatSpace K n i) ↦ Module.finrank K S) hif
        rw [hfin, Module.finrank_pi_fintype]
        simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          Fintype.card_pi, Fintype.card_fin, ha₀]
        rw [← Finset.prod_subtype ({i}ᶜ : Finset (Fin d)) (by simp) n]
      · simp [hi, ha i hi]
    · refine top_unique ?_
      have htop : coordSlotSubmodule (K := K) n i₀ (if i₀ = i₀ then ⊤ else ⊥) = ⊤ := by simp
      exact htop ▸ le_iSup (fun i ↦ coordSlotSubmodule n i (if i = i₀ then ⊤ else ⊥)) i₀

/-- For every positive integer `n`, the `2 × 1` matrix `decompMat ![n] ![1]` belongs to
`decompSet K 1`. -/
theorem mem_decompSet_singleton_one {K : Type u} [Field K] {n : ℕ} (hn : 0 < n) :
    decompMat ![n] ![1] ∈ decompSet K 1 :=
  mem_decompSet_of_single_mode (fun i ↦ by fin_cases i; exact hn) 0
    (by
      have he : ({0}ᶜ : Finset (Fin 1)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun j hj ↦ by fin_cases j; simp at hj
      rw [he, Finset.prod_empty]; rfl)
    (fun i hi ↦ (hi (Subsingleton.elim i 0)).elim)

/-! ### Appending `1`-dimensional factors and the refinement identity -/

private lemma decompConcat_assoc_submatrix {d e f : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ)
    (N : Matrix (Fin 2) (Fin e) ℕ) (P : Matrix (Fin 2) (Fin f) ℕ) :
    (decompConcat M (decompConcat N P)).submatrix id (finCongr (Nat.add_assoc d e f)) =
      decompConcat (decompConcat M N) P := by
  ext r c
  refine Fin.addCases (motive := fun c : Fin ((d + e) + f) ↦
      (decompConcat M (decompConcat N P)).submatrix id (finCongr (Nat.add_assoc d e f)) r c =
      decompConcat (decompConcat M N) P r c) (fun c₁ ↦ ?_) (fun k ↦ ?_) c
  · refine Fin.addCases (motive := fun c₁ : Fin (d + e) ↦
        (decompConcat M (decompConcat N P)).submatrix id (finCongr (Nat.add_assoc d e f)) r
          (Fin.castAdd f c₁) = decompConcat (decompConcat M N) P r (Fin.castAdd f c₁))
      (fun i ↦ ?_) (fun j ↦ ?_) c₁
    · have hidx : Fin.cast (Nat.add_assoc d e f) (Fin.castAdd f (Fin.castAdd e i)) =
          Fin.castAdd (e + f) i := Fin.ext (by simp)
      rw [Matrix.submatrix_apply, id_eq, finCongr_apply, hidx, decompConcat_castAdd,
        decompConcat_castAdd, decompConcat_castAdd]
    · have hidx : Fin.cast (Nat.add_assoc d e f) (Fin.castAdd f (Fin.natAdd d j)) =
          Fin.natAdd d (Fin.castAdd f j) := Fin.ext (by simp)
      rw [Matrix.submatrix_apply, id_eq, finCongr_apply, hidx, decompConcat_natAdd,
        decompConcat_castAdd, decompConcat_castAdd, decompConcat_natAdd]
  · have hidx : Fin.cast (Nat.add_assoc d e f) (Fin.natAdd (d + e) k) =
        Fin.natAdd d (Fin.natAdd e k) := Fin.ext (by simp [Nat.add_assoc])
    rw [Matrix.submatrix_apply, id_eq, finCongr_apply, hidx, decompConcat_natAdd,
      decompConcat_natAdd, decompConcat_natAdd]

private def dropOneIdxEquiv {d : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) (b : ℕ) :
    (∀ i : Fin d, Fin (M 0 i)) ≃
      (∀ c : Fin (d + 1), Fin (decompConcat M (decompMat ![1] ![b]) 0 c)) where
  toFun x := Fin.addCases
    (fun i ↦ Fin.cast (decompConcat_castAdd M (decompMat ![1] ![b]) 0 i).symm (x i))
    (fun j ↦ Fin.cast (by simp [Subsingleton.elim j 0]) ⟨0, Nat.zero_lt_one⟩)
  invFun y i := Fin.cast (decompConcat_castAdd M (decompMat ![1] ![b]) 0 i) (y (Fin.castAdd 1 i))
  left_inv x := funext fun i ↦ Fin.ext (by simp)
  right_inv y := funext fun c ↦ by
    refine Fin.addCases (fun i ↦ Fin.ext (by simp)) (fun j ↦ Fin.ext ?_) c
    have hj := (y (Fin.natAdd d j)).2
    have h1 : decompConcat M (decompMat ![1] ![b]) 0 (Fin.natAdd d j) = 1 := by
      simp [Subsingleton.elim j 0]
    simp; omega

private def dropOneHatIdxEquiv {d : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) (b : ℕ) (i : Fin d) :
    (∀ k : ({i}ᶜ : Set (Fin d)), Fin (M 0 k)) ≃
      (∀ c : ({Fin.castAdd 1 i}ᶜ : Set (Fin (d + 1))),
        Fin (decompConcat M (decompMat ![1] ![b]) 0 c)) where
  toFun u c :=
    if hd : c.1.1 < d then
      let k : Fin d := ⟨c.1.1, hd⟩
      have hc_eq : c.1 = Fin.castAdd 1 k := Fin.ext rfl
      have hne : k ≠ i := fun h ↦ c.2 (hc_eq.trans (congrArg _ h))
      Fin.cast (by rw [hc_eq, decompConcat_castAdd]) (u ⟨k, hne⟩)
    else
      have hc_eq : c.1 = Fin.natAdd d 0 := Fin.ext (by have := c.1.2; dsimp; omega)
      Fin.cast (by rw [hc_eq, decompConcat_natAdd, decompMat_zero]; rfl) ⟨0, Nat.zero_lt_one⟩
  invFun v k := Fin.cast (decompConcat_castAdd M (decompMat ![1] ![b]) 0 k.1)
    (v ⟨Fin.castAdd 1 k.1, fun h ↦ k.2 (Fin.castAdd_injective d 1 h)⟩)
  left_inv u := funext fun k ↦ Fin.ext (by simp [k.1.2])
  right_inv v := funext fun c ↦ by
    apply Fin.ext
    by_cases hd : c.1.1 < d
    · have hc_eq : (⟨Fin.castAdd 1 ⟨c.1.1, hd⟩,
          fun h ↦ c.2 ((Fin.ext rfl).trans h)⟩ :
          ({Fin.castAdd 1 i}ᶜ : Set (Fin (d + 1)))) = c := Subtype.ext (Fin.ext rfl)
      simp only [hd, ↓reduceDIte, Fin.val_cast]
      exact congrArg (fun q ↦ (v q).1) hc_eq
    · have hc_eq : c.1 = Fin.natAdd d 0 := Fin.ext (by have := c.1.2; dsimp; omega)
      have hv := (v c).2
      have h1 : decompConcat M (decompMat ![1] ![b]) 0 c.1 = 1 := by
        rw [hc_eq, decompConcat_natAdd, decompMat_zero]; rfl
      simp [hd]; omega

private def lastHatIdxEquiv {d : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) (b : ℕ) :
    (∀ i : Fin d, Fin (M 0 i)) ≃
      (∀ c : ({Fin.natAdd d (0 : Fin 1)}ᶜ : Set (Fin (d + 1))),
        Fin (decompConcat M (decompMat ![1] ![b]) 0 c)) where
  toFun x c :=
    let hd : c.1.1 < d := by
      have := c.1.2
      have hne : c.1.1 ≠ d := fun h ↦ c.2 (Fin.ext h)
      omega
    let k : Fin d := ⟨c.1.1, hd⟩
    have hc_eq : c.1 = Fin.castAdd 1 k := Fin.ext rfl
    Fin.cast (by rw [hc_eq, decompConcat_castAdd]) (x k)
  invFun v i := Fin.cast (decompConcat_castAdd M (decompMat ![1] ![b]) 0 i)
    (v ⟨Fin.castAdd 1 i, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩)
  left_inv x := funext fun i ↦ Fin.ext (by simp)
  right_inv v := funext fun c ↦ by
    have hd : c.1.1 < d := by
      have := c.1.2
      have hne : c.1.1 ≠ d := fun h ↦ c.2 (Fin.ext h)
      omega
    have hc_eq : (⟨Fin.castAdd 1 ⟨c.1.1, hd⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩ :
        ({Fin.natAdd d (0 : Fin 1)}ᶜ : Set (Fin (d + 1)))) = c := Subtype.ext (Fin.ext rfl)
    apply Fin.ext; simp only [Fin.val_cast]
    exact congrArg (fun q ↦ (v q).1) hc_eq

private lemma exists_coordSlotSubmodule_concat_one_sup_eq_top_iff {K : Type u} [Field K] {d : ℕ}
    (M : Matrix (Fin 2) (Fin d) ℕ) (b : ℕ)
    (Z₀ : Submodule K ((∀ c : Fin (d + 1),
      Fin (decompConcat M (decompMat ![1] ![b]) 0 c)) → K)) :
    (∃ W' : ∀ c : Fin (d + 1),
        Submodule K (coordHatSpace K (decompConcat M (decompMat ![1] ![b]) 0) c),
      (∀ c, Module.finrank K (W' c) = decompConcat M (decompMat ![1] ![b]) 1 c) ∧
      (⨆ c : Fin (d + 1),
        coordSlotSubmodule (decompConcat M (decompMat ![1] ![b]) 0) c (W' c)) ⊔ Z₀ = ⊤) ↔
    (∃ (U : ∀ i : Fin d, Submodule K (coordHatSpace K (M 0) i))
        (Y : Submodule K ((∀ i : Fin d, Fin (M 0 i)) → K)),
      (∀ i, Module.finrank K (U i) = M 1 i) ∧ Module.finrank K Y = b ∧
      ((⨆ i : Fin d, coordSlotSubmodule (M 0) i (U i)) ⊔ Y) ⊔
        Z₀.map (LinearEquiv.funCongrLeft K K (dropOneIdxEquiv M b)).toLinearMap = ⊤) := by
  let N := decompMat ![1] ![b]
  let M' := decompConcat M N
  let Φ : ((∀ c : Fin (d + 1), Fin (M' 0 c)) → K) ≃ₗ[K] ((∀ i : Fin d, Fin (M 0 i)) → K) :=
    LinearEquiv.funCongrLeft K K (dropOneIdxEquiv M b)
  let Ψ : ∀ i : Fin d, coordHatSpace K (M' 0) (Fin.castAdd 1 i) ≃ₗ[K] coordHatSpace K (M 0) i :=
    fun i ↦ LinearEquiv.funCongrLeft K K (dropOneHatIdxEquiv M b i)
  let Ψ_last : coordHatSpace K (M' 0) (Fin.natAdd d (0 : Fin 1)) ≃ₗ[K]
      ((∀ i : Fin d, Fin (M 0 i)) → K) :=
    LinearEquiv.funCongrLeft K K (lastHatIdxEquiv M b)
  have hbilin_cast (i : Fin d) (S' : coordHatSpace K (M' 0) (Fin.castAdd 1 i))
      (v' : Fin (M' 0 (Fin.castAdd 1 i)) → K) :
      Φ (coordSlotBilin K (M' 0) (Fin.castAdd 1 i) S' v') =
        coordSlotBilin K (M 0) i (Ψ i S') (v' ∘ Fin.cast (decompConcat_castAdd M N 0 i).symm) := by
    ext x
    change coordSlotBilin K (M' 0) (Fin.castAdd 1 i) S' v' (dropOneIdxEquiv M b x) =
      coordSlotBilin K (M 0) i (fun k ↦ S' (dropOneHatIdxEquiv M b i k))
        (v' ∘ Fin.cast (decompConcat_castAdd M N 0 i).symm) x
    rw [coordSlotBilin_apply, coordSlotBilin_apply]
    congr 1
    · exact congrArg v' (Fin.ext (by simp [dropOneIdxEquiv]))
    · refine congrArg S' (funext fun c ↦ Fin.ext ?_)
      have hdrop_val : ∀ q : Fin (d + 1),
          ((dropOneIdxEquiv M b x) q).1 =
            if h : q.1 < d then (x ⟨q.1, h⟩).1 else 0 := by
        intro q
        refine Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) q
        · simp [dropOneIdxEquiv]
        · simp [dropOneIdxEquiv]
      rw [hdrop_val c.1]
      by_cases hd : c.1.1 < d
      · simp [dropOneHatIdxEquiv, hd]
      · simp [dropOneHatIdxEquiv, hd]
  have hmap_cast (i : Fin d) (W' : Submodule K (coordHatSpace K (M' 0) (Fin.castAdd 1 i))) :
      (coordSlotSubmodule (M' 0) (Fin.castAdd 1 i) W').map Φ.toLinearMap =
        coordSlotSubmodule (M 0) i (W'.map (Ψ i).toLinearMap) := by
    rw [coordSlotSubmodule_eq_span, coordSlotSubmodule_eq_span, Submodule.map_span]
    congr 1; ext T; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨S', hS', v', rfl⟩, rfl⟩
      exact ⟨_, ⟨S', hS', rfl⟩, _, (hbilin_cast i S' v').symm⟩
    · rintro ⟨_, ⟨S', hS', rfl⟩, v, rfl⟩
      refine ⟨coordSlotBilin K (M' 0) (Fin.castAdd 1 i) S'
        (v ∘ Fin.cast (decompConcat_castAdd M N 0 i)),
        ⟨S', hS', _, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, hbilin_cast]; rfl
  have hbilin_last (S' : coordHatSpace K (M' 0) (Fin.natAdd d (0 : Fin 1)))
      (v' : Fin (M' 0 (Fin.natAdd d (0 : Fin 1))) → K) :
      Φ (coordSlotBilin K (M' 0) (Fin.natAdd d (0 : Fin 1)) S' v') =
        v' (Fin.cast (by simp [M', N]) ⟨0, Nat.zero_lt_one⟩) • Ψ_last S' := by
    ext x
    change coordSlotBilin K (M' 0) (Fin.natAdd d 0) S' v' (dropOneIdxEquiv M b x) =
      v' (Fin.cast (by simp [M', N]) ⟨0, Nat.zero_lt_one⟩) * S' (lastHatIdxEquiv M b x)
    rw [coordSlotBilin_apply]
    congr 1
    · congr 1; exact Fin.ext (by simp [dropOneIdxEquiv])
    · refine congrArg S' (funext fun c ↦ Fin.ext ?_)
      have hd : c.1.1 < d := by
        have := c.1.2
        have hne : c.1.1 ≠ d := fun h ↦ c.2 (Fin.ext h)
        omega
      obtain ⟨k, hqk, hkval⟩ : ∃ k : Fin d, c.1 = Fin.castAdd 1 k ∧ k.1 = c.1.1 :=
        ⟨⟨c.1.1, hd⟩, Fin.ext rfl, rfl⟩
      have hLHS : ((dropOneIdxEquiv M b x) c.1).1 = (x ⟨c.1.1, hd⟩).1 := by
        have h1 : ((dropOneIdxEquiv M b x) c.1).1 = (x k).1 := by
          rw [hqk]; simp [dropOneIdxEquiv]
        exact h1.trans (congrArg (fun z : Fin d ↦ (x z).1) (Fin.ext hkval))
      rw [hLHS]; rfl
  have hmap_last (W_last : Submodule K (coordHatSpace K (M' 0) (Fin.natAdd d (0 : Fin 1)))) :
      (coordSlotSubmodule (M' 0) (Fin.natAdd d (0 : Fin 1)) W_last).map Φ.toLinearMap =
        W_last.map Ψ_last.toLinearMap := by
    rw [coordSlotSubmodule_eq_span, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨_, ⟨S', hS', v', rfl⟩, rfl⟩
      rw [LinearEquiv.coe_coe, hbilin_last]
      exact Submodule.smul_mem _ _ ⟨S', hS', rfl⟩
    · rintro _ ⟨S', hS', rfl⟩
      refine Submodule.subset_span ⟨coordSlotBilin K (M' 0) (Fin.natAdd d 0) S' (fun _ ↦ 1),
        ⟨S', hS', fun _ ↦ 1, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, hbilin_last, one_smul]; rfl
  have hiSup_split (f : Fin (d + 1) → Submodule K ((∀ c : Fin (d + 1), Fin (M' 0 c)) → K)) :
      (⨆ c : Fin (d + 1), f c) =
        (⨆ i : Fin d, f (Fin.castAdd 1 i)) ⊔ f (Fin.natAdd d (0 : Fin 1)) :=
    le_antisymm
      (iSup_le fun c ↦ Fin.addCases
        (fun i ↦ (le_iSup (fun k : Fin d ↦ f (Fin.castAdd 1 k)) i).trans le_sup_left)
        (fun j ↦ by rw [Subsingleton.elim j 0]; exact le_sup_right) c)
      (sup_le (iSup_le fun i ↦ le_iSup f (Fin.castAdd 1 i))
        (le_iSup f (Fin.natAdd d (0 : Fin 1))))
  refine ⟨fun ⟨W', hdim', htop'⟩ ↦ ?_, fun ⟨U, Y, hU, hY, htop⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ (W' (Fin.castAdd 1 i)).map (Ψ i).toLinearMap,
      (W' (Fin.natAdd d 0)).map Ψ_last.toLinearMap,
      fun i ↦ by rw [LinearEquiv.finrank_map_eq, hdim']; simp,
      by rw [LinearEquiv.finrank_map_eq, hdim']; simp, ?_⟩
    have htopΦ := congrArg (Submodule.map Φ.toLinearMap) htop'
    rw [Submodule.map_sup, hiSup_split, Submodule.map_sup, Submodule.map_iSup, Submodule.map_top,
      LinearEquiv.range, hmap_last] at htopΦ
    have hsup_cast : (⨆ i : Fin d,
        (coordSlotSubmodule (M' 0) (Fin.castAdd 1 i) (W' (Fin.castAdd 1 i))).map Φ.toLinearMap) =
        ⨆ i : Fin d, coordSlotSubmodule (M 0) i
          ((W' (Fin.castAdd 1 i)).map (Ψ i).toLinearMap) := iSup_congr fun i ↦ hmap_cast i _
    rwa [hsup_cast] at htopΦ
  · let W' : ∀ c : Fin (d + 1), Submodule K (coordHatSpace K (M' 0) c) :=
      Fin.addCases (fun i ↦ (U i).map (Ψ i).symm.toLinearMap)
        (fun j ↦ (Subsingleton.elim j 0) ▸ Y.map Ψ_last.symm.toLinearMap)
    have hW'_cast (i : Fin d) : W' (Fin.castAdd 1 i) = (U i).map (Ψ i).symm.toLinearMap := by
      simp [W']
    have hW'_last : W' (Fin.natAdd d 0) = Y.map Ψ_last.symm.toLinearMap := by simp [W']
    refine ⟨W', fun c ↦ Fin.addCases
      (fun i ↦ by rw [hW'_cast, LinearEquiv.finrank_map_eq, hU i]; simp)
      (fun j ↦ by
        rw [Subsingleton.elim j 0, hW'_last, LinearEquiv.finrank_map_eq, hY]; simp) c, ?_⟩
    apply Submodule.map_injective_of_injective Φ.injective
    rw [Submodule.map_sup, hiSup_split, Submodule.map_sup, Submodule.map_iSup, Submodule.map_top,
      LinearEquiv.range, hW'_last, hmap_last, submodule_map_symm_map, ← htop]
    congr 2
    refine iSup_congr fun i ↦ ?_
    rw [hW'_cast, hmap_cast, submodule_map_symm_map]

/-- Characterization of membership of `decompConcat M (decompMat ![1] ![b])` in
`decompSet K (d + 1)` in terms of coordinate slot subspaces for `M` together with an arbitrary
`b`-dimensional subspace of `(∀ i : Fin d, Fin (M 0 i)) → K`. -/
theorem mem_decompSet_concat_one_iff {K : Type u} [Field K] {d : ℕ}
    (M : Matrix (Fin 2) (Fin d) ℕ) (b : ℕ) :
    decompConcat M (decompMat ![1] ![b]) ∈ decompSet K (d + 1) ↔
      ((∀ i : Fin d, 0 < M 0 i) ∧ (∑ i : Fin d, M 1 i * M 0 i) + b = ∏ i : Fin d, M 0 i) ∧
      ∃ (U : ∀ i : Fin d, Submodule K (coordHatSpace K (M 0) i))
        (Y : Submodule K ((∀ i : Fin d, Fin (M 0 i)) → K)),
        (∀ i, Module.finrank K (U i) = M 1 i) ∧ Module.finrank K Y = b ∧
        (⨆ i : Fin d, coordSlotSubmodule (M 0) i (U i)) ⊔ Y = ⊤ := by
  let N := decompMat ![1] ![b]
  let M' := decompConcat M N
  have hdim_iff : M' ∈ decompDimSet (d + 1) ↔
      (∀ i : Fin d, 0 < M 0 i) ∧ (∑ i : Fin d, M 1 i * M 0 i) + b = ∏ i : Fin d, M 0 i := by
    rw [mem_decompDimSet_iff]
    have hpos : (∀ c : Fin (d + 1), 0 < M' 0 c) ↔ ∀ i : Fin d, 0 < M 0 i :=
      ⟨fun h i ↦ by simpa [M'] using h (Fin.castAdd 1 i), fun h c ↦
        Fin.addCases (fun i ↦ by simpa [M'] using h i)
          (fun j ↦ by simp [M', N, Subsingleton.elim j 0]) c⟩
    have hsum : (∑ c : Fin (d + 1), M' 1 c * M' 0 c) = (∑ i : Fin d, M 1 i * M 0 i) + b := by
      rw [Fin.sum_univ_add]; simp [M', N]
    have hprod : (∏ c : Fin (d + 1), M' 0 c) = ∏ i : Fin d, M 0 i := by
      rw [Fin.prod_univ_add]; simp [M', N]
    rw [hpos, hsum, hprod]
  rw [mem_decompSet_iff_exists_coord]
  refine and_congr hdim_iff ?_
  have hspan := exists_coordSlotSubmodule_concat_one_sup_eq_top_iff (K := K) M b ⊥
  simpa only [sup_bot_eq, Submodule.map_bot] using hspan

/-- Appending or dropping a `1`-dimensional leg with `0`-dimensional slice subspace preserves
membership in `decompSet`. -/
theorem mem_decompSet_concat_one_zero_iff {K : Type u} [Field K] {d : ℕ}
    (M : Matrix (Fin 2) (Fin d) ℕ) :
    decompConcat M (decompMat ![1] ![0]) ∈ decompSet K (d + 1) ↔ M ∈ decompSet K d := by
  rw [mem_decompSet_concat_one_iff, mem_decompSet_iff_exists_coord, mem_decompDimSet_iff, add_zero]
  refine and_congr Iff.rfl ⟨fun ⟨U, Y, hU, hY, htop⟩ ↦ ?_, fun ⟨U, hU, htop⟩ ↦ ?_⟩
  · rw [Submodule.finrank_eq_zero.1 hY, sup_bot_eq] at htop
    exact ⟨U, hU, htop⟩
  · exact ⟨U, ⊥, hU, finrank_bot K _, by rw [sup_bot_eq, htop]⟩

/-- Splitting or merging `1`-dimensional trailing factors `decompMat ![1, 1] ![b₁, b₂]` and
`decompMat ![1] ![b₁ + b₂]` preserves membership in `decompSet`. -/
theorem mem_decompSet_concat_one_one_iff {K : Type u} [Field K] {d : ℕ}
    (M : Matrix (Fin 2) (Fin d) ℕ) (b₁ b₂ : ℕ) :
    decompConcat M (decompMat ![1, 1] ![b₁, b₂]) ∈ decompSet K (d + 2) ↔
      decompConcat M (decompMat ![1] ![b₁ + b₂]) ∈ decompSet K (d + 1) := by
  let M₁ := decompConcat M (decompMat ![1] ![b₁])
  have h11 : decompMat ![1, 1] ![b₁, b₂] =
      decompConcat (decompMat ![1] ![b₁]) (decompMat ![1] ![b₂]) := by
    ext r c; fin_cases c
    · change _ = decompConcat _ _ r (Fin.castAdd 1 0)
      rw [decompConcat_castAdd]; fin_cases r <;> simp
    · change _ = decompConcat _ _ r (Fin.natAdd 1 0)
      rw [decompConcat_natAdd]; fin_cases r <;> simp
  rw [h11, ← mem_decompSet_submatrix_equiv _ (finCongr (Nat.add_assoc d 1 1)),
    decompConcat_assoc_submatrix, mem_decompSet_concat_one_iff, mem_decompSet_concat_one_iff]
  have hdim_M₁ : ((∀ c : Fin (d + 1), 0 < M₁ 0 c) ∧
      (∑ c : Fin (d + 1), M₁ 1 c * M₁ 0 c) + b₂ = ∏ c : Fin (d + 1), M₁ 0 c) ↔
      (∀ i : Fin d, 0 < M 0 i) ∧
      (∑ i : Fin d, M 1 i * M 0 i) + (b₁ + b₂) = ∏ i : Fin d, M 0 i := by
    have hpos : (∀ c : Fin (d + 1), 0 < M₁ 0 c) ↔ ∀ i : Fin d, 0 < M 0 i :=
      ⟨fun h i ↦ by simpa [M₁] using h (Fin.castAdd 1 i), fun h c ↦
        Fin.addCases (fun i ↦ by simpa [M₁] using h i)
          (fun j ↦ by simp [M₁, Subsingleton.elim j 0]) c⟩
    have hsum : (∑ c : Fin (d + 1), M₁ 1 c * M₁ 0 c) + b₂ =
        (∑ i : Fin d, M 1 i * M 0 i) + (b₁ + b₂) := by
      rw [Fin.sum_univ_add]; simp [M₁, Nat.add_assoc]
    have hprod : (∏ c : Fin (d + 1), M₁ 0 c) = ∏ i : Fin d, M 0 i := by
      rw [Fin.prod_univ_add]; simp [M₁]
    rw [hpos, hsum, hprod]
  rw [hdim_M₁]
  refine and_congr_right fun ⟨_, hsum_eq⟩ ↦ ?_
  let Φ₁ := LinearEquiv.funCongrLeft K K (dropOneIdxEquiv M b₁)
  refine ⟨fun ⟨U', Y₂', hU', hY₂', htop'⟩ ↦ ?_, fun ⟨U, Y, hU, hY, htop⟩ ↦ ?_⟩
  · obtain ⟨U, Y₁, hU, hY₁, htop⟩ :=
      (exists_coordSlotSubmodule_concat_one_sup_eq_top_iff M b₁ Y₂').1 ⟨U', hU', htop'⟩
    let Y₂ := Y₂'.map Φ₁.toLinearMap
    have hY₂ : Module.finrank K Y₂ = b₂ := by rw [LinearEquiv.finrank_map_eq, hY₂']
    let S₀ := ⨆ i : Fin d, coordSlotSubmodule (M 0) i (U i)
    have htop_assoc : S₀ ⊔ (Y₁ ⊔ Y₂) = ⊤ := by simpa [S₀, sup_assoc] using htop
    have hfinZ : Module.finrank K ((∀ i : Fin d, Fin (M 0 i)) → K) = ∏ i : Fin d, M 0 i := by
      rw [Module.finrank_pi_fintype]; simp
    have hle_S₀ : Module.finrank K S₀ ≤ ∑ i : Fin d, M 1 i * M 0 i :=
      (finrank_iSup_le _).trans
        (Finset.sum_le_sum fun i _ ↦ by rw [finrank_coordSlotSubmodule, hU i])
    have hle_Y : Module.finrank K (Y₁ ⊔ Y₂ : Submodule K _) ≤ b₁ + b₂ := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq Y₁ Y₂
      rw [hY₁, hY₂] at h; omega
    have hle_top : ∏ i : Fin d, M 0 i ≤
        Module.finrank K S₀ + Module.finrank K (Y₁ ⊔ Y₂ : Submodule K _) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq S₀ (Y₁ ⊔ Y₂)
      rw [htop_assoc, finrank_top, hfinZ] at h; omega
    exact ⟨U, Y₁ ⊔ Y₂, hU, by omega, htop_assoc⟩
  · let B := (Module.finBasis K Y).reindex (finCongr hY)
    let f₁ : Fin b₁ → (∀ i : Fin d, Fin (M 0 i)) → K := fun r ↦ B (Fin.castAdd b₂ r)
    let f₂ : Fin b₂ → (∀ i : Fin d, Fin (M 0 i)) → K := fun r ↦ B (Fin.natAdd b₁ r)
    have hf₁ : LinearIndependent K f₁ := (B.linearIndependent.map' Y.subtype Y.ker_subtype).comp
      (Fin.castAdd b₂) (Fin.castAdd_injective b₁ b₂)
    have hf₂ : LinearIndependent K f₂ := (B.linearIndependent.map' Y.subtype Y.ker_subtype).comp
      (Fin.natAdd b₁) (Fin.natAdd_injective b₂ b₁)
    let Y₁ := Submodule.span K (Set.range f₁)
    let Y₂ := Submodule.span K (Set.range f₂)
    have hY₁ : Module.finrank K Y₁ = b₁ := by simpa [Y₁] using finrank_span_eq_card hf₁
    have hY₂ : Module.finrank K Y₂ = b₂ := by simpa [Y₂] using finrank_span_eq_card hf₂
    have hY_eq : Y₁ ⊔ Y₂ = Y := by
      rw [← Submodule.span_union]
      have hunion : Set.range f₁ ∪ Set.range f₂ = Y.subtype '' Set.range B := by
        ext v; simp only [Set.mem_union, Set.mem_range, Set.mem_image]
        refine ⟨?_, fun ⟨_, ⟨c, rfl⟩, hv⟩ ↦
          hv ▸ Fin.addCases (fun r ↦ Or.inl ⟨r, rfl⟩) (fun r ↦ Or.inr ⟨r, rfl⟩) c⟩
        rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
        · exact ⟨B (Fin.castAdd b₂ r), ⟨Fin.castAdd b₂ r, rfl⟩, rfl⟩
        · exact ⟨B (Fin.natAdd b₁ r), ⟨Fin.natAdd b₁ r, rfl⟩, rfl⟩
      rw [hunion, ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]
    have htop_split : ((⨆ i : Fin d, coordSlotSubmodule (M 0) i (U i)) ⊔ Y₁) ⊔
        (Y₂.map Φ₁.symm.toLinearMap).map Φ₁.toLinearMap = ⊤ := by
      rw [submodule_map_symm_map, sup_assoc, hY_eq, htop]
    obtain ⟨U', hU', htop'⟩ := (exists_coordSlotSubmodule_concat_one_sup_eq_top_iff M b₁
      (Y₂.map Φ₁.symm.toLinearMap)).2 ⟨U, Y₁, hU, hY₁, htop_split⟩
    exact ⟨U', Y₂.map Φ₁.symm.toLinearMap, hU', by rw [LinearEquiv.finrank_map_eq, hY₂], htop'⟩

/-- Appending `k` trailing `1`-dimensional factors with subspace dimensions `b : Fin k → ℕ` is
equivalent to appending a single `1`-dimensional factor with subspace dimension `∑ j, b j`. -/
theorem mem_decompSet_concat_ones_iff {K : Type u} [Field K] {d : ℕ} :
    ∀ {k : ℕ} (M : Matrix (Fin 2) (Fin d) ℕ) (b : Fin k → ℕ),
      decompConcat M (decompMat (fun _ : Fin k ↦ 1) b) ∈ decompSet K (d + k) ↔
        decompConcat M (decompMat ![1] ![∑ j : Fin k, b j]) ∈ decompSet K (d + 1)
  | 0, M, b => by
    have hreidx : (decompConcat M (decompMat (fun _ : Fin 0 ↦ 1) b)).submatrix id
        (finCongr (Nat.add_zero d)).symm = M := by
      ext r c
      have hc : (finCongr (Nat.add_zero d)).symm c = Fin.castAdd 0 c := Fin.ext rfl
      rw [Matrix.submatrix_apply, id_eq, hc, decompConcat_castAdd]
    rw [← mem_decompSet_submatrix_equiv _ (finCongr (Nat.add_zero d)).symm, hreidx,
      Finset.univ_eq_empty, Finset.sum_empty, mem_decompSet_concat_one_zero_iff]
  | 1, M, b => by
    have heq : decompMat (fun _ : Fin 1 ↦ 1) b = decompMat ![1] ![∑ j : Fin 1, b j] := by
      ext r c; rw [Subsingleton.elim c 0]; fin_cases r <;> simp
    rw [heq]
  | k + 2, M, b => by
    let bInit : Fin k → ℕ := fun j ↦ b (Fin.castAdd 2 j)
    let b₁ := b (Fin.natAdd k 0)
    let b₂ := b (Fin.natAdd k 1)
    let bMerge : Fin (k + 1) → ℕ := Fin.addCases bInit ![b₁ + b₂]
    have hsplit₁ : decompMat (fun _ : Fin (k + 2) ↦ 1) b =
        decompConcat (decompMat (fun _ : Fin k ↦ 1) bInit) (decompMat ![1, 1] ![b₁, b₂]) := by
      ext r c
      refine Fin.addCases (fun j ↦ ?_) (fun j₂ ↦ ?_) c
      · rw [decompConcat_castAdd]; fin_cases r <;> simp [bInit]
      · rw [decompConcat_natAdd]; fin_cases j₂ <;> fin_cases r <;> simp [b₁, b₂]
    have hsplit₂ : decompMat (fun _ : Fin (k + 1) ↦ 1) bMerge =
        decompConcat (decompMat (fun _ : Fin k ↦ 1) bInit) (decompMat ![1] ![b₁ + b₂]) := by
      ext r c
      refine Fin.addCases (fun j ↦ ?_) (fun j₂ ↦ ?_) c
      · rw [decompConcat_castAdd]; fin_cases r <;> simp [bMerge, bInit]
      · rw [Subsingleton.elim j₂ 0, decompConcat_natAdd]; fin_cases r <;> simp [bMerge]
    have hsum : ∑ j : Fin (k + 1), bMerge j = ∑ j : Fin (k + 2), b j := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]; simp [bMerge, bInit, b₁, b₂]
    rw [hsplit₁, ← mem_decompSet_submatrix_equiv _ (finCongr (Nat.add_assoc d k 2)),
      decompConcat_assoc_submatrix, mem_decompSet_concat_one_one_iff,
      ← decompConcat_assoc_submatrix, mem_decompSet_submatrix_equiv, ← hsplit₂,
      mem_decompSet_concat_ones_iff M bMerge, hsum]

/-! ### Direct sum construction over an infinite field -/

private lemma isOpen_grassmannianZariski_image_mapEquiv {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] {k : ℕ} (e : V₁ ≃ₗ[K] V₂)
    {𝒢 : Set (Grassmannian K k V₁)}
    (h𝒢 : @IsOpen _ (grassmannianZariskiTopology K k V₁) 𝒢) :
    @IsOpen _ (grassmannianZariskiTopology K k V₂) (Grassmannian.mapEquiv e '' 𝒢) := by
  rw [isOpen_grassmannianZariskiTopology_iff] at h𝒢 ⊢
  let L : (Fin k → V₂) ≃ₗ[K] (Fin k → V₁) := LinearEquiv.piCongrRight fun _ ↦ e.symm
  let S₁ := {f : Fin k → V₁ | ∃ hf : f ∈ fullRankFrameSet K k V₁,
    frameSpan K k V₁ ⟨f, hf⟩ ∈ 𝒢}
  have heq : {f₂ : Fin k → V₂ | ∃ hf₂ : f₂ ∈ fullRankFrameSet K k V₂,
      frameSpan K k V₂ ⟨f₂, hf₂⟩ ∈ Grassmannian.mapEquiv e '' 𝒢} = L ⁻¹' S₁ := by
    ext f₂; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, S₁]
    have hli_iff : f₂ ∈ fullRankFrameSet K k V₂ ↔ L f₂ ∈ fullRankFrameSet K k V₁ := by
      rw [mem_fullRankFrameSet_iff, mem_fullRankFrameSet_iff]
      exact (LinearMap.linearIndependent_iff e.symm.toLinearMap e.symm.ker).symm
    have hspan (hf₂ : f₂ ∈ fullRankFrameSet K k V₂) (hf₁ : L f₂ ∈ fullRankFrameSet K k V₁) :
        Grassmannian.mapEquiv e (frameSpan K k V₁ ⟨L f₂, hf₁⟩) = frameSpan K k V₂ ⟨f₂, hf₂⟩ := by
      apply Grassmannian.ext
      rw [Grassmannian.mapEquiv_submodule, frameSpan_submodule, frameSpan_submodule,
        Submodule.map_span]
      congr 1; ext v₂; simp [L]
    refine ⟨fun ⟨hf₂, W₁, hW₁, hEq⟩ ↦ ?_, fun ⟨hf₁, hW₁⟩ ↦ ?_⟩
    · have hf₁ := hli_iff.1 hf₂
      have hW_eq : frameSpan K k V₁ ⟨L f₂, hf₁⟩ = W₁ :=
        (Grassmannian.mapEquiv e).injective ((hspan hf₂ hf₁).trans hEq.symm)
      exact ⟨hf₁, hW_eq.symm ▸ hW₁⟩
    · have hf₂ := hli_iff.2 hf₁
      exact ⟨hf₂, frameSpan K k V₁ ⟨L f₂, hf₁⟩, hW₁, hspan hf₂ hf₁⟩
  let _ : TopologicalSpace (Fin k → V₁) := Module.zariskiTopology K (Fin k → V₁)
  let _ : TopologicalSpace (Fin k → V₂) := Module.zariskiTopology K (Fin k → V₂)
  exact heq ▸ h𝒢.preimage (LinearMap.continuous_zariski L.toLinearMap)

private lemma exists_open_proj_grassmannian {K : Type u} [Field K] {d : ℕ} (j : Fin d)
    {n a : Fin d → ℕ} {U₀ : Type u} [AddCommGroup U₀] [Module K U₀] [FiniteDimensional K U₀]
    {k₀ : ℕ} (hk : a j = k₀) (e : coordHatSpace K n j ≃ₗ[K] U₀)
    (hM : decompMat n a ∈ decompSet K d) :
    ∃ 𝒰 : Set (Grassmannian K k₀ U₀),
      @IsOpen _ (grassmannianZariskiTopology K k₀ U₀) 𝒰 ∧ 𝒰.Nonempty ∧
      ∀ W₀ ∈ 𝒰, ∃ W : ∀ i : Fin d, Submodule K (coordHatSpace K n i),
        (∀ i, Module.finrank K (W i) = a i) ∧
        W j = W₀.submodule.map e.symm.toLinearMap ∧
        (⨆ i : Fin d, coordSlotSubmodule n i (W i)) = ⊤ := by
  subst hk
  rw [mem_decompSet_iff_open_coordGrassmannian, decompMat_zero, decompMat_one] at hM
  rcases hM with ⟨_, 𝒢, h𝒢_open, h𝒢_ne, h𝒢_top⟩
  let π : (∀ c : Fin d, Grassmannian K (a c) (coordHatSpace K n c)) →
      Grassmannian K (a j) (coordHatSpace K n j) := fun W ↦ W j
  refine ⟨Grassmannian.mapEquiv e '' (π '' 𝒢),
    isOpen_grassmannianZariski_image_mapEquiv e
      (isOpen_grassmannianZariski_image_proj j h𝒢_open),
    (h𝒢_ne.image π).image (Grassmannian.mapEquiv e), ?_⟩
  rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
  refine ⟨fun i ↦ (W i).submodule, fun i ↦ (W i).finrank_submodule, ?_, h𝒢_top W hW⟩
  rw [Grassmannian.mapEquiv_submodule]; exact (submodule_map_symm_map e.symm _).symm

private def updateSumIdxEquiv {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (j₀ : ι) (m₁ m₂ : ℕ) :
    ((∀ c : ι, Fin (Function.update n j₀ m₁ c)) ⊕
     (∀ c : ι, Fin (Function.update n j₀ m₂ c))) ≃
      (∀ c : ι, Fin (Function.update n j₀ (m₁ + m₂) c)) where
  toFun := Sum.elim
    (fun x₁ c ↦ if hc : c = j₀ then
      Fin.cast (by simp [hc]) (Fin.castAdd m₂ (Fin.cast (Function.update_self j₀ m₁ n) (x₁ j₀)))
    else Fin.cast (by simp [hc]) (x₁ c))
    (fun x₂ c ↦ if hc : c = j₀ then
      Fin.cast (by simp [hc]) (Fin.natAdd m₁ (Fin.cast (Function.update_self j₀ m₂ n) (x₂ j₀)))
    else Fin.cast (by simp [hc]) (x₂ c))
  invFun x₃ :=
    if h : (x₃ j₀).1 < m₁ then
      Sum.inl fun c ↦ if hc : c = j₀ then
        Fin.cast (by simp [hc]) (⟨(x₃ j₀).1, h⟩ : Fin m₁)
      else Fin.cast (by simp [hc]) (x₃ c)
    else
      Sum.inr fun c ↦ if hc : c = j₀ then
        Fin.cast (by simp [hc]) (⟨(x₃ j₀).1 - m₁, by
          have hx := (x₃ j₀).2
          have hu : Function.update n j₀ (m₁ + m₂) j₀ = m₁ + m₂ := Function.update_self _ _ _
          omega⟩ : Fin m₂)
      else Fin.cast (by simp [hc]) (x₃ c)
  left_inv s := by
    rcases s with x₁ | x₂
    · have hx : (x₁ j₀).1 < m₁ := (x₁ j₀).2.trans_eq (Function.update_self _ _ _)
      simp only [Sum.elim_inl, ↓reduceDIte, Fin.val_cast, Fin.val_castAdd, hx]
      refine congrArg Sum.inl (funext fun c ↦ Fin.ext ?_)
      by_cases hc : c = j₀
      · subst hc; simp
      · simp [hc]
    · have hge : ¬ m₁ + (x₂ j₀).1 < m₁ := by omega
      simp only [Sum.elim_inr, ↓reduceDIte, Fin.val_cast, Fin.val_natAdd, hge]
      refine congrArg Sum.inr (funext fun c ↦ Fin.ext ?_)
      by_cases hc : c = j₀
      · subst hc; simp
      · simp [hc]
  right_inv x₃ := by
    dsimp only
    by_cases h : (x₃ j₀).1 < m₁
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      refine funext fun c ↦ Fin.ext ?_
      by_cases hc : c = j₀
      · subst hc; simp
      · simp [hc]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      refine funext fun c ↦ Fin.ext ?_
      by_cases hc : c = j₀
      · subst hc; simp; omega
      · simp [hc]

private lemma updateSumIdxEquiv_inl_val {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (j₀ : ι)
    (m₁ m₂ : ℕ) (x₁ : ∀ c : ι, Fin (Function.update n j₀ m₁ c)) (c : ι) :
    (updateSumIdxEquiv n j₀ m₁ m₂ (Sum.inl x₁) c).1 = (x₁ c).1 := by
  by_cases hc : c = j₀
  · subst hc; simp [updateSumIdxEquiv]
  · simp [updateSumIdxEquiv, hc]

private lemma updateSumIdxEquiv_inr_val {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (j₀ : ι)
    (m₁ m₂ : ℕ) (x₂ : ∀ c : ι, Fin (Function.update n j₀ m₂ c)) (c : ι) :
    (updateSumIdxEquiv n j₀ m₁ m₂ (Sum.inr x₂) c).1 =
      if c = j₀ then m₁ + (x₂ j₀).1 else (x₂ c).1 := by
  by_cases hc : c = j₀
  · subst hc; simp [updateSumIdxEquiv]
  · simp [updateSumIdxEquiv, hc]

private def updateSplitLinearEquiv (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    (n : ι → ℕ) (j₀ : ι) (m₁ m₂ : ℕ) :
    ((∀ c : ι, Fin (Function.update n j₀ (m₁ + m₂) c)) → K) ≃ₗ[K]
      (((∀ c : ι, Fin (Function.update n j₀ m₁ c)) → K) ×
       ((∀ c : ι, Fin (Function.update n j₀ m₂ c)) → K)) :=
  (LinearEquiv.funCongrLeft K K (updateSumIdxEquiv n j₀ m₁ m₂)).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K)

private lemma submodule_prod_sup {K M₁ M₂ : Type*} [CommSemiring K] [AddCommMonoid M₁]
    [Module K M₁] [AddCommMonoid M₂] [Module K M₂]
    (A₁ A₂ : Submodule K M₁) (B₁ B₂ : Submodule K M₂) :
    (A₁.prod B₁) ⊔ (A₂.prod B₂) = (A₁ ⊔ A₂).prod (B₁ ⊔ B₂) := by
  refine le_antisymm
    (sup_le (Submodule.prod_mono le_sup_left le_sup_left)
      (Submodule.prod_mono le_sup_right le_sup_right)) ?_
  intro p hp; rcases p with ⟨x, y⟩
  rcases Submodule.mem_prod.1 hp with ⟨hx, hy⟩
  rcases Submodule.mem_sup.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases Submodule.mem_sup.1 hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  exact Submodule.add_mem_sup (s := (x₁, y₁)) (t := (x₂, y₂))
    (Submodule.mem_prod.2 ⟨hx₁, hy₁⟩) (Submodule.mem_prod.2 ⟨hx₂, hy₂⟩)

private lemma span_prod_eq_of_mem {K A B : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]
    [AddCommMonoid B] [Module K B] {G : Set (A × B)} {G₁ : Set A} {G₂ : Set B}
    (hG : ∀ p ∈ G, p.1 ∈ Submodule.span K G₁ ∧ p.2 ∈ Submodule.span K G₂)
    (hG₁ : ∀ a ∈ G₁, (a, (0 : B)) ∈ Submodule.span K G)
    (hG₂ : ∀ b ∈ G₂, ((0 : A), b) ∈ Submodule.span K G) :
    Submodule.span K G = (Submodule.span K G₁).prod (Submodule.span K G₂) := by
  refine le_antisymm (Submodule.span_le.2 fun p hp ↦ Submodule.mem_prod.2 (hG p hp)) ?_
  rintro ⟨a, b⟩ hab
  rcases Submodule.mem_prod.1 hab with ⟨ha, hb⟩
  have ha' : (a, (0 : B)) ∈ Submodule.span K G :=
    (Submodule.span_le.2 fun x hx ↦ hG₁ x hx :
      Submodule.span K G₁ ≤ (Submodule.span K G).comap (LinearMap.inl K A B)) ha
  have hb' : ((0 : A), b) ∈ Submodule.span K G :=
    (Submodule.span_le.2 fun y hy ↦ hG₂ y hy :
      Submodule.span K G₂ ≤ (Submodule.span K G).comap (LinearMap.inr K A B)) hb
  simpa using add_mem ha' hb'

/-- Over an infinite field `K`, summing vector-space dimension `n₁ j + n₂ j = n₃ j` along an
arbitrary column `j : Fin d` while summing `a₁ i + a₂ i = a₃ i` for `i ≠ j` and keeping `n` off `j`
and `a` at `j` fixed preserves membership in `decompSet K d`. -/
theorem mem_decompSet_directSum_at {K : Type u} [Field K] [Infinite K] {d : ℕ} (j : Fin d)
    {n₁ n₂ n₃ a₁ a₂ a₃ : Fin d → ℕ}
    (hn_eq : ∀ i, i ≠ j → n₁ i = n₃ i ∧ n₂ i = n₃ i)
    (hn_j : n₁ j + n₂ j = n₃ j)
    (ha_eq : ∀ i, i ≠ j → a₁ i + a₂ i = a₃ i)
    (ha_j : a₁ j = a₃ j ∧ a₂ j = a₃ j)
    (h₁ : decompMat n₁ a₁ ∈ decompSet K d) (h₂ : decompMat n₂ a₂ ∈ decompSet K d) :
    decompMat n₃ a₃ ∈ decompSet K d := by
  have hn₁_eq : n₁ = Function.update n₃ j (n₁ j) := funext fun i ↦ by
    by_cases hi : i = j <;> [subst hi; skip] <;> [simp; simp [hi, (hn_eq i hi).1]]
  have hn₂_eq : n₂ = Function.update n₃ j (n₂ j) := funext fun i ↦ by
    by_cases hi : i = j <;> [subst hi; skip] <;> [simp; simp [hi, (hn_eq i hi).2]]
  have hn₃_eq : n₃ = Function.update n₃ j (n₁ j + n₂ j) := funext fun i ↦ by
    by_cases hi : i = j <;> [subst hi; skip] <;> [simp [hn_j]; simp [hi]]
  let m₁ := n₁ j
  let m₂ := n₂ j
  let u₁ := Function.update n₃ j m₁
  let u₂ := Function.update n₃ j m₂
  let u₃ := Function.update n₃ j (m₁ + m₂)
  have h₁' : decompMat u₁ a₁ ∈ decompSet K d := by simpa only [u₁, m₁, ← hn₁_eq] using h₁
  have h₂' : decompMat u₂ a₂ ∈ decompSet K d := by simpa only [u₂, m₂, ← hn₂_eq] using h₂
  have hdim₁ : decompMat u₁ a₁ ∈ decompDimSet d := (mem_decompSet_iff.1 h₁').1
  have hdim₂ : decompMat u₂ a₂ ∈ decompDimSet d := (mem_decompSet_iff.1 h₂').1
  rw [mem_decompDimSet_iff, decompMat_zero, decompMat_one] at hdim₁ hdim₂
  have hdim₃ : decompMat u₃ a₃ ∈ decompDimSet d := by
    rw [mem_decompDimSet_iff, decompMat_zero, decompMat_one]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = j
      · subst hi; have := hdim₁.1 i; have := hdim₂.1 i; simp [u₁, u₂, u₃] at *; omega
      · simpa [u₁, u₃, hi] using hdim₁.1 i
    · have hs₁ := hdim₁.2; have hs₂ := hdim₂.2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)] at hs₁ hs₂ ⊢
      have he₁ : ∑ i ∈ Finset.univ.erase j, a₁ i * u₁ i =
          ∑ i ∈ Finset.univ.erase j, a₁ i * n₃ i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [u₁, Finset.ne_of_mem_erase hi]
      have he₂ : ∑ i ∈ Finset.univ.erase j, a₂ i * u₂ i =
          ∑ i ∈ Finset.univ.erase j, a₂ i * n₃ i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [u₂, Finset.ne_of_mem_erase hi]
      have he₃ : ∑ i ∈ Finset.univ.erase j, a₃ i * u₃ i =
          (∑ i ∈ Finset.univ.erase j, a₁ i * n₃ i) + ∑ i ∈ Finset.univ.erase j, a₂ i * n₃ i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hne := Finset.ne_of_mem_erase hi
          simp [u₃, hne, ← ha_eq i hne, add_mul]
      have hp₁ : ∏ i ∈ Finset.univ.erase j, u₁ i = ∏ i ∈ Finset.univ.erase j, n₃ i :=
        Finset.prod_congr rfl fun i hi ↦ by simp [u₁, Finset.ne_of_mem_erase hi]
      have hp₂ : ∏ i ∈ Finset.univ.erase j, u₂ i = ∏ i ∈ Finset.univ.erase j, n₃ i :=
        Finset.prod_congr rfl fun i hi ↦ by simp [u₂, Finset.ne_of_mem_erase hi]
      have hp₃ : ∏ i ∈ Finset.univ.erase j, u₃ i = ∏ i ∈ Finset.univ.erase j, n₃ i :=
        Finset.prod_congr rfl fun i hi ↦ by simp [u₃, Finset.ne_of_mem_erase hi]
      simp only [u₁, u₂, u₃, Function.update_self, ha_j.1, ha_j.2, he₁, he₂, he₃,
        hp₁, hp₂, hp₃, add_mul] at hs₁ hs₂ ⊢
      linarith
  let U_j := coordHatSpace K n₃ j
  let eJ₁ : coordHatSpace K u₁ j ≃ₗ[K] U_j :=
    coordReindexLinearEquiv K (Equiv.refl _)
      (fun c ↦ by simp [u₁, Set.mem_compl_singleton_iff.mp c.2])
  let eJ₂ : coordHatSpace K u₂ j ≃ₗ[K] U_j :=
    coordReindexLinearEquiv K (Equiv.refl _)
      (fun c ↦ by simp [u₂, Set.mem_compl_singleton_iff.mp c.2])
  let eJ₃ : coordHatSpace K u₃ j ≃ₗ[K] U_j :=
    coordReindexLinearEquiv K (Equiv.refl _)
      (fun c ↦ by simp [u₃, Set.mem_compl_singleton_iff.mp c.2])
  obtain ⟨𝒰₁, h𝒰₁_open, h𝒰₁_ne, h𝒰₁⟩ := exists_open_proj_grassmannian j ha_j.1 eJ₁ h₁'
  obtain ⟨𝒰₂, h𝒰₂_open, h𝒰₂_ne, h𝒰₂⟩ := exists_open_proj_grassmannian j ha_j.2 eJ₂ h₂'
  rcases h𝒰₁_ne with ⟨W_witness, hW_witness⟩
  have ha_le : a₃ j ≤ Module.finrank K U_j :=
    W_witness.finrank_submodule ▸ Submodule.finrank_le W_witness.submodule
  let _ : TopologicalSpace (Grassmannian K (a₃ j) U_j) :=
    grassmannianZariskiTopology K (a₃ j) U_j
  have : IrreducibleSpace (Grassmannian K (a₃ j) U_j) := irreducibleSpace_grassmannianZariski ha_le
  obtain ⟨W₀, _, hW₀₁, hW₀₂⟩ := PreirreducibleSpace.isPreirreducible_univ 𝒰₁ 𝒰₂
    h𝒰₁_open h𝒰₂_open ⟨W_witness, trivial, hW_witness⟩
    (let ⟨w, hw⟩ := h𝒰₂_ne; ⟨w, trivial, hw⟩)
  obtain ⟨W₁, hW₁_dim, hW₁_j, hW₁_top⟩ := h𝒰₁ W₀ hW₀₁
  obtain ⟨W₂, hW₂_dim, hW₂_j, hW₂_top⟩ := h𝒰₂ W₀ hW₀₂
  suffices hgoal : decompMat u₃ a₃ ∈ decompSet K d by
    simpa only [u₃, m₁, m₂, ← hn₃_eq] using hgoal
  rw [mem_decompSet_iff_exists_coord, decompMat_zero, decompMat_one]
  refine ⟨hdim₃, ?_⟩
  let splitZ := updateSplitLinearEquiv K n₃ j m₁ m₂
  let baseHat (i : Fin d) : ({i}ᶜ : Set (Fin d)) → ℕ := fun c ↦ n₃ c.1
  let jHat (i : Fin d) (hi : i ≠ j) : ({i}ᶜ : Set (Fin d)) :=
    ⟨j, Set.mem_compl_singleton_iff.mpr hi.symm⟩
  let eHatUpd (i : Fin d) (hi : i ≠ j) (m : ℕ) :
      coordHatSpace K (Function.update n₃ j m) i ≃ₗ[K]
        ((∀ c : ({i}ᶜ : Set (Fin d)), Fin (Function.update (baseHat i) (jHat i hi) m c)) → K) :=
    coordReindexLinearEquiv K (Equiv.refl _) fun c ↦ by
      by_cases hc : c.1 = j
      · have hcj : c = jHat i hi := Subtype.ext hc
        rw [hcj]; simp [baseHat, jHat]
      · have hcj : c ≠ jHat i hi := fun h ↦ hc (congrArg Subtype.val h)
        simp [hc, hcj, baseHat]
  let splitHat (i : Fin d) (hi : i ≠ j) :
      coordHatSpace K u₃ i ≃ₗ[K] (coordHatSpace K u₁ i × coordHatSpace K u₂ i) :=
    (eHatUpd i hi (m₁ + m₂)).trans <|
      (updateSplitLinearEquiv K (baseHat i) (jHat i hi) m₁ m₂).trans <|
        LinearEquiv.prodCongr (eHatUpd i hi m₁).symm (eHatUpd i hi m₂).symm
  let W₃ : ∀ i : Fin d, Submodule K (coordHatSpace K u₃ i) := fun i ↦
    if hi : i = j then hi ▸ W₀.submodule.map eJ₃.symm.toLinearMap
    else ((W₁ i).prod (W₂ i)).map (splitHat i hi).symm.toLinearMap
  have hW₃_j : W₃ j = W₀.submodule.map eJ₃.symm.toLinearMap := by
    dsimp only [W₃]; split_ifs with h
    · rfl
    · exact (h rfl).elim
  have hW₃_ne (i : Fin d) (hi : i ≠ j) :
      W₃ i = ((W₁ i).prod (W₂ i)).map (splitHat i hi).symm.toLinearMap := by
    dsimp only [W₃]; split_ifs with h
    · exact (hi h).elim
    · rfl
  refine ⟨W₃, fun i ↦ ?_, ?_⟩
  · by_cases hi : i = j
    · subst hi; rw [hW₃_j, LinearEquiv.finrank_map_eq, W₀.finrank_submodule]
    · rw [hW₃_ne i hi, LinearEquiv.finrank_map_eq]
      have hprod_equiv : ↥((W₁ i).prod (W₂ i)) ≃ₗ[K] (↥(W₁ i) × ↥(W₂ i)) :=
        { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [hprod_equiv.finrank_eq, Module.finrank_prod, hW₁_dim i, hW₂_dim i, ha_eq i hi]
  · apply Submodule.map_injective_of_injective splitZ.injective
    have hmap_mode (i : Fin d) :
        (coordSlotSubmodule u₃ i (W₃ i)).map splitZ.toLinearMap =
          (coordSlotSubmodule u₁ i (W₁ i)).prod (coordSlotSubmodule u₂ i (W₂ i)) := by
      by_cases hi : i = j
      · subst hi
        rw [hW₃_j, hW₁_j, hW₂_j, coordSlotSubmodule_eq_span, Submodule.map_span,
          coordSlotSubmodule_eq_span, coordSlotSubmodule_eq_span]
        have hbilin_j (u : U_j) (v₃ : Fin (u₃ i) → K) :
            splitZ (coordSlotBilin K u₃ i (eJ₃.symm u) v₃) =
              (coordSlotBilin K u₁ i (eJ₁.symm u)
                (fun a₁ ↦ v₃ (Fin.cast (Function.update_self i (m₁ + m₂) n₃).symm
                  (Fin.castAdd m₂ (Fin.cast (Function.update_self i m₁ n₃) a₁)))),
               coordSlotBilin K u₂ i (eJ₂.symm u)
                (fun a₂ ↦ v₃ (Fin.cast (Function.update_self i (m₁ + m₂) n₃).symm
                  (Fin.natAdd m₁ (Fin.cast (Function.update_self i m₂ n₃) a₂))))) := by
          apply Prod.ext <;> ext x
          · change coordSlotBilin K u₃ i (eJ₃.symm u) v₃
                (updateSumIdxEquiv n₃ i m₁ m₂ (Sum.inl x)) = _
            dsimp only; rw [coordSlotBilin_apply, coordSlotBilin_apply]
            congr 1
            · exact congrArg v₃ (Fin.ext (by simp [updateSumIdxEquiv]))
            · refine congrArg u (funext fun c ↦ Fin.ext ?_)
              simp only [idxReindexEquiv, Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl,
                id_eq, Equiv.coe_fn_mk]
              exact updateSumIdxEquiv_inl_val n₃ i m₁ m₂ x c.1
          · change coordSlotBilin K u₃ i (eJ₃.symm u) v₃
                (updateSumIdxEquiv n₃ i m₁ m₂ (Sum.inr x)) = _
            dsimp only; rw [coordSlotBilin_apply, coordSlotBilin_apply]
            congr 1
            · exact congrArg v₃ (Fin.ext (by simp [updateSumIdxEquiv]))
            · refine congrArg u (funext fun c ↦ Fin.ext ?_)
              have hne : c.1 ≠ i := Set.mem_compl_singleton_iff.mp c.2
              simp only [idxReindexEquiv, Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl,
                id_eq, Equiv.coe_fn_mk]
              exact (Fin.val_cast _ _).trans
                (((updateSumIdxEquiv_inr_val n₃ i m₁ m₂ x c.1).trans (by simp [hne])).trans
                  (Fin.val_cast _ _).symm)
        refine span_prod_eq_of_mem ?_ ?_ ?_
        · rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, v₃, rfl⟩, rfl⟩
          rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, hbilin_j]
          exact ⟨Submodule.subset_span ⟨_, ⟨u, hu, rfl⟩, _, rfl⟩,
            Submodule.subset_span ⟨_, ⟨u, hu, rfl⟩, _, rfl⟩⟩
        · rintro _ ⟨_, ⟨u, hu, rfl⟩, v₁, rfl⟩
          let v₃ : Fin (u₃ i) → K := fun a₃ ↦
            if h : a₃.1 < m₁ then
              v₁ (Fin.cast (Function.update_self i m₁ n₃).symm ⟨a₃.1, h⟩)
            else 0
          refine Submodule.subset_span ⟨coordSlotBilin K u₃ i (eJ₃.symm u) v₃,
            ⟨eJ₃.symm u, ⟨u, hu, rfl⟩, v₃, rfl⟩, ?_⟩
          rw [LinearEquiv.coe_coe, hbilin_j]
          apply Prod.ext <;> dsimp only
          · congr 1; ext a₁
            have ha₁ := a₁.2; have hu1 : u₁ i = m₁ := Function.update_self i m₁ n₃
            have hlt : a₁.1 < m₁ := by omega
            simp [v₃, hlt]
          · ext x; rw [coordSlotBilin_apply]
            simp [v₃]
        · rintro _ ⟨_, ⟨u, hu, rfl⟩, v₂, rfl⟩
          let v₃ : Fin (u₃ i) → K := fun a₃ ↦
            if h : a₃.1 < m₁ then 0 else
              v₂ (Fin.cast (Function.update_self i m₂ n₃).symm ⟨a₃.1 - m₁, by
                have ha₃ := a₃.2; have hu3 : u₃ i = m₁ + m₂ := Function.update_self i (m₁ + m₂) n₃
                omega⟩)
          refine Submodule.subset_span ⟨coordSlotBilin K u₃ i (eJ₃.symm u) v₃,
            ⟨eJ₃.symm u, ⟨u, hu, rfl⟩, v₃, rfl⟩, ?_⟩
          rw [LinearEquiv.coe_coe, hbilin_j]
          apply Prod.ext <;> dsimp only
          · ext x; rw [coordSlotBilin_apply]
            have hlt' : (x i).1 < m₁ := (x i).2.trans_eq (Function.update_self i m₁ n₃)
            simp [v₃, hlt']
          · congr 1; ext a₂
            simp [v₃]
      · rw [hW₃_ne i hi, coordSlotSubmodule_eq_span, Submodule.map_span,
          coordSlotSubmodule_eq_span, coordSlotSubmodule_eq_span]
        have hsplitHat_fst (S : coordHatSpace K u₃ i) (x : ∀ c, Fin (u₁ c)) :
            (splitHat i hi S).1 (fun c ↦ x c.1) =
              S (fun c ↦ updateSumIdxEquiv n₃ j m₁ m₂ (Sum.inl x) c.1) := by
          refine congrArg S (funext fun c ↦ Fin.ext ?_)
          dsimp only [splitHat, eHatUpd, coordReindexLinearEquiv, updateSplitLinearEquiv,
            idxReindexEquiv]
          simp only [Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl, Equiv.coe_fn_mk,
            Equiv.coe_fn_symm_mk, id_eq]
          exact (Fin.val_cast _ _).trans ((updateSumIdxEquiv_inl_val _ _ m₁ m₂ _ c).trans
            ((Fin.val_cast _ _).trans (updateSumIdxEquiv_inl_val n₃ j m₁ m₂ x c.1).symm))
        have hsplitHat_snd (S : coordHatSpace K u₃ i) (x : ∀ c, Fin (u₂ c)) :
            (splitHat i hi S).2 (fun c ↦ x c.1) =
              S (fun c ↦ updateSumIdxEquiv n₃ j m₁ m₂ (Sum.inr x) c.1) := by
          refine congrArg S (funext fun c ↦ Fin.ext ?_)
          dsimp only [splitHat, eHatUpd, coordReindexLinearEquiv, updateSplitLinearEquiv,
            idxReindexEquiv]
          simp only [Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl, Equiv.coe_fn_mk,
            Equiv.coe_fn_symm_mk, id_eq]
          refine (Fin.val_cast _ _).trans ((updateSumIdxEquiv_inr_val _ _ m₁ m₂ _ c).trans ?_)
          by_cases hcj : c.1 = j
          · have hsub : c = jHat i hi := Subtype.ext hcj
            simp only [hsub, ↓reduceIte, updateSumIdxEquiv_inr_val,
              Nat.add_left_cancel_iff, jHat]
            exact Fin.val_cast _ _
          · have hsub : c ≠ jHat i hi := fun h ↦ hcj (congrArg Subtype.val h)
            simp only [hsub, ↓reduceIte, updateSumIdxEquiv_inr_val, hcj]
            exact Fin.val_cast _ _
        have hbilin_i (S₁ : coordHatSpace K u₁ i) (S₂ : coordHatSpace K u₂ i)
            (v₃ : Fin (u₃ i) → K) :
            splitZ (coordSlotBilin K u₃ i ((splitHat i hi).symm (S₁, S₂)) v₃) =
              (coordSlotBilin K u₁ i S₁ (v₃ ∘ Fin.cast (by simp [u₁, u₃, hi])),
               coordSlotBilin K u₂ i S₂ (v₃ ∘ Fin.cast (by simp [u₂, u₃, hi]))) := by
          have hpair := (splitHat i hi).apply_symm_apply (S₁, S₂)
          apply Prod.ext <;> ext x
          · change coordSlotBilin K u₃ i ((splitHat i hi).symm (S₁, S₂)) v₃
                (updateSumIdxEquiv n₃ j m₁ m₂ (Sum.inl x)) = _
            dsimp only; rw [coordSlotBilin_apply, coordSlotBilin_apply]
            have hS₁ := congrFun (congrArg Prod.fst hpair) (fun c ↦ x c.1)
            rw [hsplitHat_fst] at hS₁
            have hv : v₃ (updateSumIdxEquiv n₃ j m₁ m₂ (Sum.inl x) i) =
                (v₃ ∘ Fin.cast (by simp [u₃, hi])) (x i) :=
              congrArg v₃ (Fin.ext (by simp [updateSumIdxEquiv_inl_val]))
            rw [hv, hS₁]
          · change coordSlotBilin K u₃ i ((splitHat i hi).symm (S₁, S₂)) v₃
                (updateSumIdxEquiv n₃ j m₁ m₂ (Sum.inr x)) = _
            dsimp only; rw [coordSlotBilin_apply, coordSlotBilin_apply]
            have hS₂ := congrFun (congrArg Prod.snd hpair) (fun c ↦ x c.1)
            rw [hsplitHat_snd] at hS₂
            have hv : v₃ (updateSumIdxEquiv n₃ j m₁ m₂ (Sum.inr x) i) =
                (v₃ ∘ Fin.cast (by simp [u₃, hi])) (x i) :=
              congrArg v₃ (Fin.ext (by simp [updateSumIdxEquiv_inr_val, hi]))
            rw [hv, hS₂]
        refine span_prod_eq_of_mem ?_ ?_ ?_
        · rintro _ ⟨_, ⟨_, ⟨⟨S₁, S₂⟩, ⟨hS₁, hS₂⟩, rfl⟩, v₃, rfl⟩, rfl⟩
          rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, hbilin_i]
          exact ⟨Submodule.subset_span ⟨S₁, hS₁, _, rfl⟩, Submodule.subset_span ⟨S₂, hS₂, _, rfl⟩⟩
        · rintro _ ⟨S₁, hS₁, v₁, rfl⟩
          let v₃ : Fin (u₃ i) → K := v₁ ∘ Fin.cast (by simp [u₁, u₃, hi])
          refine Submodule.subset_span ⟨coordSlotBilin K u₃ i ((splitHat i hi).symm (S₁, 0)) v₃,
            ⟨_, ⟨(S₁, 0), ⟨hS₁, (W₂ i).zero_mem⟩, rfl⟩, v₃, rfl⟩, ?_⟩
          rw [LinearEquiv.coe_coe, hbilin_i, map_zero, LinearMap.zero_apply]; rfl
        · rintro _ ⟨S₂, hS₂, v₂, rfl⟩
          let v₃ : Fin (u₃ i) → K := v₂ ∘ Fin.cast (by simp [u₂, u₃, hi])
          refine Submodule.subset_span ⟨coordSlotBilin K u₃ i ((splitHat i hi).symm (0, S₂)) v₃,
            ⟨_, ⟨(0, S₂), ⟨(W₁ i).zero_mem, hS₂⟩, rfl⟩, v₃, rfl⟩, ?_⟩
          rw [LinearEquiv.coe_coe, hbilin_i, map_zero, LinearMap.zero_apply]; rfl
    have hiSup_prod (f₁ : Fin d → Submodule K ((∀ c, Fin (u₁ c)) → K))
        (f₂ : Fin d → Submodule K ((∀ c, Fin (u₂ c)) → K)) :
        (⨆ k : Fin d, (f₁ k).prod (f₂ k)) = (⨆ k : Fin d, f₁ k).prod (⨆ k : Fin d, f₂ k) := by
      refine le_antisymm
        (iSup_le fun k ↦ Submodule.prod_mono (le_iSup f₁ k) (le_iSup f₂ k)) ?_
      intro p hp
      rcases p with ⟨x, y⟩
      rcases Submodule.mem_prod.1 hp with ⟨hx, hy⟩
      have hfin : ∀ s : Finset (Fin d), (⨆ k ∈ s, f₁ k).prod (⨆ k ∈ s, f₂ k) ≤
          ⨆ k ∈ s, (f₁ k).prod (f₂ k) := fun s ↦ by
        classical
        induction s using Finset.induction with
        | empty =>
          intro q hq; rcases q with ⟨qx, qy⟩
          rcases Submodule.mem_prod.1 hq with ⟨hqx, hqy⟩
          have hb₁ : (⨆ k ∈ (∅ : Finset (Fin d)), f₁ k) = ⊥ := by simp
          have hb₂ : (⨆ k ∈ (∅ : Finset (Fin d)), f₂ k) = ⊥ := by simp
          rw [hb₁, Submodule.mem_bot] at hqx
          rw [hb₂, Submodule.mem_bot] at hqy
          subst hqx hqy; exact zero_mem _
        | @insert a s _ ih =>
          simp only [Finset.iSup_insert, ← submodule_prod_sup]
          exact sup_le_sup_left ih _
      have hu₁ : (⨆ k ∈ Finset.univ, f₁ k) = ⨆ k : Fin d, f₁ k := by simp
      have hu₂ : (⨆ k ∈ Finset.univ, f₂ k) = ⨆ k : Fin d, f₂ k := by simp
      have hu₃ : (⨆ k ∈ Finset.univ, (f₁ k).prod (f₂ k)) = ⨆ k : Fin d, (f₁ k).prod (f₂ k) := by
        simp
      have huniv : (x, y) ∈ ⨆ k ∈ Finset.univ, (f₁ k).prod (f₂ k) :=
        hfin Finset.univ (Submodule.mem_prod.2 ⟨hu₁.symm ▸ hx, hu₂.symm ▸ hy⟩)
      exact hu₃ ▸ huniv
    rw [Submodule.map_iSup, Submodule.map_top, LinearEquiv.range]
    simp_rw [hmap_mode]
    rw [hiSup_prod, hW₁_top, hW₂_top]
    ext ⟨x, y⟩; simp

/-- Over an infinite field `K`, summing the last vector-space dimension `n_last' + n_last''` and
the first `d` subspace dimensions `a' + a''` while keeping `n` and `a_last` fixed preserves
membership in `decompSet K (d + 1)`. -/
theorem mem_decompSet_directSum {K : Type u} [Field K] [Infinite K] {d : ℕ}
    {n a' a'' : Fin d → ℕ} {n_last' n_last'' a_last : ℕ}
    (h₁ : decompMat (Fin.snoc (α := fun _ ↦ ℕ) n n_last')
      (Fin.snoc (α := fun _ ↦ ℕ) a' a_last) ∈ decompSet K (d + 1))
    (h₂ : decompMat (Fin.snoc (α := fun _ ↦ ℕ) n n_last'')
      (Fin.snoc (α := fun _ ↦ ℕ) a'' a_last) ∈ decompSet K (d + 1)) :
    decompMat (Fin.snoc (α := fun _ ↦ ℕ) n (n_last' + n_last''))
      (Fin.snoc (α := fun _ ↦ ℕ) (a' + a'') a_last) ∈ decompSet K (d + 1) :=
  mem_decompSet_directSum_at (Fin.last d)
    (fun c hc ↦ by
      rcases (⟨c.castPred hc, Fin.castSucc_castPred c hc⟩ : ∃ i, Fin.castSucc i = c) with ⟨i, rfl⟩
      simp)
    (by simp)
    (fun c hc ↦ by
      rcases (⟨c.castPred hc, Fin.castSucc_castPred c hc⟩ : ∃ i, Fin.castSucc i = c) with ⟨i, rfl⟩
      simp)
    (by simp)
    h₁ h₂

/-- `k`-ary iterated direct sum construction along column `j : Fin d` for `0 < k`. -/
theorem mem_decompSet_directSum_fin {K : Type u} [Field K] [Infinite K] {d : ℕ} (j : Fin d) :
    ∀ {k : ℕ} (_ : 0 < k) {nF aF : Fin k → Fin d → ℕ} {nSum aSum : Fin d → ℕ},
      (∀ s i, i ≠ j → nF s i = nSum i) →
      (∑ s : Fin k, nF s j) = nSum j →
      (∀ i, i ≠ j → (∑ s : Fin k, aF s i) = aSum i) →
      (∀ s, aF s j = aSum j) →
      (∀ s : Fin k, decompMat (nF s) (aF s) ∈ decompSet K d) →
      decompMat nSum aSum ∈ decompSet K d
  | 0, hk, _, _, _, _, _, _, _, _, _ => (Nat.lt_irrefl 0 hk).elim
  | 1, _, nF, aF, nSum, aSum, hn_eq, hn_j, ha_eq, ha_j, hF => by
    have hn0 : nF 0 = nSum := funext fun i ↦ by
      by_cases hi : i = j
      · subst hi; simpa using hn_j
      · exact hn_eq 0 i hi
    have ha0 : aF 0 = aSum := funext fun i ↦ by
      by_cases hi : i = j
      · subst hi; exact ha_j 0
      · simpa using ha_eq i hi
    simpa [hn0, ha0] using hF 0
  | k + 2, _, nF, aF, nSum, aSum, hn_eq, hn_j, ha_eq, ha_j, hF => by
    let nInit : Fin d → ℕ := Function.update nSum j (∑ s : Fin (k + 1), nF (Fin.castSucc s) j)
    let aInit : Fin d → ℕ := fun i ↦
      if i = j then aSum j else ∑ s : Fin (k + 1), aF (Fin.castSucc s) i
    have hInit : decompMat nInit aInit ∈ decompSet K d :=
      mem_decompSet_directSum_fin j (Nat.succ_pos k)
        (nF := fun s ↦ nF (Fin.castSucc s)) (aF := fun s ↦ aF (Fin.castSucc s))
        (fun s i hi ↦ by simp [nInit, hi, hn_eq s.castSucc i hi])
        (by simp [nInit])
        (fun i hi ↦ by simp [aInit, hi])
        (fun s ↦ by simp [aInit, ha_j])
        (fun s ↦ hF (Fin.castSucc s))
    refine mem_decompSet_directSum_at j
      (fun i hi ↦ ⟨by simp [nInit, hi], hn_eq (Fin.last (k + 1)) i hi⟩)
      (by simp only [nInit, Function.update_self, ← hn_j, Fin.sum_univ_castSucc])
      (fun i hi ↦ by simp only [aInit, hi, ↓reduceIte, ← ha_eq i hi, Fin.sum_univ_castSucc])
      ⟨by simp [aInit], ha_j (Fin.last (k + 1))⟩
      hInit (hF (Fin.last (k + 1)))

end Papers.arxiv_2205_15168
