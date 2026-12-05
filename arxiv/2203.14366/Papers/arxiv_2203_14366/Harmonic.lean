module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.JohnsonSpace

/-!
# Discrete Homogeneous and Harmonic Functions and Reynolds Averaging

This module formalizes the discrete homogeneous and harmonic function machinery and
symmetric-group Reynolds averaging on Johnson slices under standard Lean axioms
(`arXiv:2203.14366`):

1. **Upward extension and constant slice functions**: the upward subset-sum extension
   `upwardExt` ($\widetilde{f}$), its linear bundling `upwardExtLinear`, the degree-$0$ unit
   `constOne`, and the general constant slice function `constSlice` taking value $1$ on every
   $d$-element slice.
2. **Discrete differentiation, iterated differentiation, and harmonic spaces**: the downward
   differentiation operator `diffOp` ($\gamma$), its $(d - i)$-fold iterate `iterDiffOp`
   ($\gamma^{d-i}$), the discrete harmonic subspace `harmonicSpace` ($\mathrm{Harm}_d(\Omega)$),
   its identification with `Johnson.harmonicSubspace Ω d d`, and vanishing of lower inclusion and
   iterated differentiation operators.
3. **Intersection-sum identity and complement duality**: the fixed-intersection-size sum
   `interSum` ($f^{(i)}(J)$), Bachoc's closed-form evaluation on harmonic functions
   `interSum_eq_of_mem_harmonicSpace`, complement sign duality
   `upwardExt_compl_of_mem_harmonicSpace`, and upper cardinality vanishing
   `upwardExt_eq_zero_of_card_add_gt` and `upwardExt_eq_zero_of_card_gt_sub`.
4. **Symmetric-group action, permutation invariance, and Reynolds operator**: the left
   permutation action `permAct` on `Johnson.Space Ω d`, permutation invariance `IsPermInvariant`
   and its constant-function characterization `isPermInvariant_iff_exists_const`, the Reynolds
   sum `reynoldsSum` ($R(f) = \sum_{\sigma \in S_\Omega} \sigma f$), its closed-form upward
   extension `upwardExt_reynoldsSum`, harmonic vanishing
   `reynoldsSum_eq_zero_of_mem_harmonicSpace` for $d \ne 0$, and concrete nonzero harmonic
   witnesses on `Fin 4` in degrees $1$ and $2$.

## Main declarations

- `upwardExt`, `upwardExtLinear`, `constOne`, `constSlice`, `upwardExt_constSlice`: upward
  extension $\widetilde{f} : 2^\Omega \to \mathbb{R}$ and constant slice functions.
- `diffOp`, `iterDiffOp`, `iterDiffOp_eq_factorial_smul_inclOp`, `harmonicSpace`,
  `harmonicSpace_eq_harmonicSubspace_self`, `inclOp_eq_zero_of_mem_harmonicSpace`,
  `iterDiffOp_eq_zero_of_mem_harmonicSpace`, `sum_superset_eq_zero_of_mem_harmonicSpace`,
  `sum_slice_eq_zero_of_mem_harmonicSpace`: discrete differentiation, iterated differentiation,
  and harmonic spaces.
- `interSum`, `interSum_eq_of_mem_harmonicSpace`, `upwardExt_compl_of_mem_harmonicSpace`,
  `upwardExt_eq_neg_one_pow_mul_compl`, `upwardExt_eq_zero_of_card_add_gt`,
  `upwardExt_eq_zero_of_card_gt_sub`: Bachoc's intersection-sum lemma and complement duality.
- `permAct`, `IsPermInvariant`, `isPermInvariant_constSlice`, `reynoldsSum`,
  `isPermInvariant_reynoldsSum`, `reynoldsSum_of_isPermInvariant`, `sum_perm_upwardExt_map`,
  `upwardExt_reynoldsSum`, `reynoldsSum_eq_zero_of_mem_harmonicSpace`,
  `isPermInvariant_iff_exists_const`, `isPermInvariant_iff_exists_smul_constSlice`:
  symmetric-group action, permutation invariance, and Reynolds averaging.
- `exists_ne_zero_mem_harmonicSpace_one_fin_four`,
  `exists_ne_zero_mem_harmonicSpace_two_fin_four`: nonzero harmonic witnesses on `Fin 4`.

## Source correspondence

From `main.tex`:

- `\label{Equ:FunREd}`, `\label{Equ:TildeF}`: `upwardExt`, `upwardExtLinear`,
  `upwardExt_eq_zero_of_card_lt`, `upwardExt_zero_deg`, `upwardExt_slice`, `constOne`,
  `upwardExt_constOne`, `constSlice`, `upwardExt_constSlice`.
- `\label{Equ:Gamma}`: `diffOp`, `harmonicSpace`, `harmonicSpace_eq_harmonicSubspace_self`.
- `\label{Rem:Gamma}`: `iterDiffOp`, `iterDiffOp_eq_factorial_smul_inclOp`,
  `iterDiffOp_eq_zero_of_mem_harmonicSpace`, `inclOp_eq_zero_of_mem_harmonicSpace`,
  `sum_superset_eq_zero_of_mem_harmonicSpace`, `sum_slice_eq_zero_of_mem_harmonicSpace`.
- `\label{Lem:Bachoc}`: `interSum`, `interSum_eq_of_mem_harmonicSpace`.
- `\label{Rem:BachocLem}`: `upwardExt_compl_of_mem_harmonicSpace`,
  `upwardExt_eq_neg_one_pow_mul_compl`, `upwardExt_eq_zero_of_card_add_gt`,
  `upwardExt_eq_zero_of_card_gt_sub`.
- `\label{Equ:PhiHat}`, `\label{Thm:PhiInv}`, `\label{Thm:WeightedTutteInv}`:
  `permAct`, `IsPermInvariant`, `isPermInvariant_iff_exists_const`, `reynoldsSum`,
  `isPermInvariant_reynoldsSum`, `reynoldsSum_of_isPermInvariant`, `sum_perm_upwardExt_map`,
  `upwardExt_reynoldsSum`, `reynoldsSum_eq_zero_of_mem_harmonicSpace`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson

/-! ### Upward extension and constant slice functions -/

section UpwardExt

variable {Ω : Type*} [Fintype Ω] {d : ℕ}

/-- Upward subset-sum extension $\widetilde{f}(X) = \sum_{Z \in \Omega_d,\, Z \subseteq X} f(Z)$
of a homogeneous function $f \in \mathbb{R}\Omega_d$ to arbitrary finite subsets of $\Omega$. -/
noncomputable def upwardExt (f : Space Ω d) (X : Finset Ω) : ℝ := by
  classical
  exact ∑ Z : Slice Ω d, if Z.1 ⊆ X then f Z else 0

/-- Expansion of `upwardExt` as a slice sum. -/
theorem upwardExt_def [DecidableEq Ω] (f : Space Ω d) (X : Finset Ω) :
    upwardExt f X = ∑ Z : Slice Ω d, if Z.1 ⊆ X then f Z else 0 := by
  unfold upwardExt
  congr 1
  ext Z
  by_cases h : Z.1 ⊆ X <;> simp [h]

@[simp]
theorem upwardExt_zero (X : Finset Ω) : upwardExt (0 : Space Ω d) X = 0 := by
  classical
  simp [upwardExt_def]

/-- Additivity of `upwardExt` in the weight function `f`. -/
theorem upwardExt_add (f g : Space Ω d) (X : Finset Ω) :
    upwardExt (f + g) X = upwardExt f X + upwardExt g X := by
  classical
  rw [upwardExt_def, upwardExt_def, upwardExt_def, ← sum_add_distrib]
  refine sum_congr rfl fun Z _ ↦ ?_
  split_ifs <;> simp

/-- Real scalar homogeneity of `upwardExt` in the weight function `f`. -/
theorem upwardExt_smul (c : ℝ) (f : Space Ω d) (X : Finset Ω) :
    upwardExt (c • f) X = c * upwardExt f X := by
  classical
  rw [upwardExt_def, upwardExt_def, mul_sum]
  refine sum_congr rfl fun Z _ ↦ ?_
  split_ifs <;> simp

/-- Upward subset-sum extension bundled as an `ℝ`-linear map `Space Ω d →ₗ[ℝ] (Finset Ω → ℝ)`. -/
noncomputable def upwardExtLinear : Space Ω d →ₗ[ℝ] Finset Ω → ℝ where
  toFun := upwardExt
  map_add' f g := by ext X; exact upwardExt_add f g X
  map_smul' c f := by ext X; exact upwardExt_smul c f X

/-- Definitional characterization of `upwardExtLinear`. -/
theorem upwardExtLinear_def (f : Space Ω d) : upwardExtLinear f = upwardExt f := by rfl

@[simp]
theorem upwardExtLinear_apply (f : Space Ω d) (X : Finset Ω) :
    upwardExtLinear f X = upwardExt f X := by rfl

/-- The upward extension of a degree-`d` homogeneous function vanishes on subsets of cardinality
strictly less than `d`. -/
theorem upwardExt_eq_zero_of_card_lt {f : Space Ω d} {X : Finset Ω} (hX : #X < d) :
    upwardExt f X = 0 := by
  classical
  rw [upwardExt_def]
  refine sum_eq_zero fun Z _ ↦ ?_
  split_ifs with hZX
  · have hle := card_le_card hZX
    rw [Z.2] at hle
    omega
  · rfl

/-- For degree `0`, `upwardExt f X` is constant and equal to `f ⟨∅, Finset.card_empty⟩`. -/
theorem upwardExt_zero_deg (f : Space Ω 0) (X : Finset Ω) :
    upwardExt f X = f ⟨∅, card_empty⟩ := by
  classical
  rw [upwardExt_def, sum_eq_single ⟨∅, card_empty⟩]
  · simp
  · intro Z _ hZ
    exact absurd (Subtype.ext (card_eq_zero.mp Z.2)) hZ
  · intro h
    exact absurd (mem_univ _) h

/-- On a `k`-element slice `S`, `upwardExt f S.1` agrees with the upward inclusion operator
`inclOpAdj d k f S`. -/
theorem upwardExt_slice [DecidableEq Ω] {k : ℕ} (f : Space Ω d) (S : Slice Ω k) :
    upwardExt f S.1 = inclOpAdj d k f S := by
  rw [upwardExt_def, inclOpAdj_apply]

@[simp]
theorem upwardExt_slice_self (f : Space Ω d) (Z : Slice Ω d) : upwardExt f Z.1 = f Z := by
  classical
  rw [upwardExt_slice, inclOpAdj_self_eq_id]

end UpwardExt

/-- The constant unit function in `Space Ω 0` taking value `1` on the empty slice. -/
noncomputable def constOne (Ω : Type*) : Space Ω 0 :=
  WithLp.toLp 2 fun _ ↦ 1

/-- Definitional expansion of `constOne`. -/
theorem constOne_def (Ω : Type*) : constOne Ω = WithLp.toLp 2 fun _ ↦ 1 := by rfl

@[simp]
theorem constOne_apply {Ω : Type*} (Z : Slice Ω 0) : constOne Ω Z = 1 := by rfl

@[simp]
theorem upwardExt_constOne {Ω : Type*} [Fintype Ω] (X : Finset Ω) :
    upwardExt (constOne Ω) X = 1 := by
  rw [upwardExt_zero_deg, constOne_apply]

/-- The constant slice function in `Space Ω d` taking value `1` on every `d`-element slice. -/
noncomputable def constSlice (Ω : Type*) (d : ℕ) : Space Ω d :=
  WithLp.toLp 2 fun _ ↦ 1

/-- Definitional expansion of `constSlice`. -/
theorem constSlice_def (Ω : Type*) (d : ℕ) : constSlice Ω d = WithLp.toLp 2 fun _ ↦ 1 := by rfl

@[simp]
theorem constSlice_apply {Ω : Type*} {d : ℕ} (Z : Slice Ω d) : constSlice Ω d Z = 1 := by rfl

/-- At degree `0`, `constSlice Ω 0` coincides with `constOne Ω`. -/
theorem constSlice_zero (Ω : Type*) : constSlice Ω 0 = constOne Ω := by rfl

@[simp]
theorem upwardExt_constSlice {Ω : Type*} [Fintype Ω] (d : ℕ) (X : Finset Ω) :
    upwardExt (constSlice Ω d) X = ((#X).choose d : ℝ) := by
  classical
  rw [upwardExt_def]
  simp only [constSlice_apply, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hcard : #(univ.filter fun Z : Slice Ω d ↦ Z.1 ⊆ X) = (#X).choose d := by
    have heq : (univ.filter fun Z : Slice Ω d ↦ Z.1 ⊆ X) =
        (univ.filter fun Z : Slice Ω d ↦ (∅ : Finset Ω) ⊆ Z.1 ∧ Z.1 ⊆ X) := by
      ext Z
      simp
    rw [heq, card_slice_filter_subset (empty_subset X) d]
    simp
  rw [hcard]

/-! ### Discrete differentiation, iterated differentiation, and harmonic space -/

/-- Discrete differentiation operator $\gamma : \mathbb{R}\Omega_{d+1} \to \mathbb{R}\Omega_d$,
realized as the downward inclusion operator `inclOp d (d + 1)`. -/
noncomputable def diffOp {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (d : ℕ) :
    Space Ω (d + 1) →ₗ[ℝ] Space Ω d :=
  inclOp d (d + 1)

/-- Definitional equality `diffOp d = inclOp d (d + 1)`. -/
theorem diffOp_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (d : ℕ) :
    diffOp (Ω := Ω) d = inclOp d (d + 1) := by rfl

@[simp]
theorem diffOp_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (d : ℕ)
    (f : Space Ω (d + 1)) (Y : Slice Ω d) :
    diffOp d f Y = ∑ Z : Slice Ω (d + 1), if Y.1 ⊆ Z.1 then f Z else 0 := by
  rw [diffOp_def, inclOp_apply]

/-- Iterated differentiation operator $\gamma^{d-i} : \mathbb{R}\Omega_d \to \mathbb{R}\Omega_i$
for $i \le d$, defined by $(d - i)$-fold composition of `diffOp`. -/
noncomputable def iterDiffOp {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (i d : ℕ) (h : i ≤ d) :
    Space Ω d →ₗ[ℝ] Space Ω i :=
  Nat.leRecOn (motive := fun k ↦ Space Ω k →ₗ[ℝ] Space Ω i) h
    (fun {k} ih ↦ ih.comp (diffOp k)) LinearMap.id

/-- Definitional recursion formula for `iterDiffOp`. -/
theorem iterDiffOp_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (i d : ℕ) (h : i ≤ d) :
    iterDiffOp (Ω := Ω) i d h =
      Nat.leRecOn (motive := fun k ↦ Space Ω k →ₗ[ℝ] Space Ω i) h
        (fun {k} ih ↦ ih.comp (diffOp k)) LinearMap.id := by rfl

@[simp]
theorem iterDiffOp_self {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (d : ℕ) :
    iterDiffOp (Ω := Ω) d d le_rfl = LinearMap.id := by
  rw [iterDiffOp_def]
  exact Nat.leRecOn_self (motive := fun k ↦ Space Ω k →ₗ[ℝ] Space Ω d) LinearMap.id

/-- One-step recursion `iterDiffOp i (d + 1) h = (iterDiffOp i d hid).comp (diffOp d)`. -/
theorem iterDiffOp_succ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (i d : ℕ)
    (hid : i ≤ d) (h : i ≤ d + 1) :
    iterDiffOp (Ω := Ω) i (d + 1) h = (iterDiffOp i d hid).comp (diffOp d) := by
  rw [iterDiffOp_def, iterDiffOp_def]
  exact Nat.leRecOn_succ (motive := fun k ↦ Space Ω k →ₗ[ℝ] Space Ω i) hid LinearMap.id

/-- Closed-form identification of iterated differentiation with a factorial multiple of the
downward inclusion operator: $\gamma^{d-i} = (d - i)! \, \mathrm{inclOp}(i, d)$. -/
theorem iterDiffOp_eq_factorial_smul_inclOp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (i d : ℕ) (h : i ≤ d) :
    iterDiffOp (Ω := Ω) i d h = ((d - i).factorial : ℝ) • inclOp i d := by
  induction d, h using Nat.le_induction with
  | base =>
    ext f X
    simp [inclOp_self_eq_id]
  | succ k hik ih =>
    rw [iterDiffOp_succ i k hik, ih]
    ext f X
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, diffOp_def, inclOp_comp_inclOp hik,
      smul_smul]
    have hsub : k + 1 - i = (k - i) + 1 := Nat.succ_sub hik
    have hfac : ((k - i).factorial : ℝ) * (((k + 1 - i).choose (k - i)) : ℝ) =
        (((k + 1 - i).factorial) : ℝ) := by
      rw [hsub, Nat.choose_succ_self_right, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]

@[simp]
theorem iterDiffOp_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (i d : ℕ) (h : i ≤ d)
    (f : Space Ω d) (X : Slice Ω i) :
    iterDiffOp i d h f X =
      ((d - i).factorial : ℝ) * ∑ Z : Slice Ω d, if X.1 ⊆ Z.1 then f Z else 0 := by
  rw [iterDiffOp_eq_factorial_smul_inclOp, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, inclOp_apply]

/-- The discrete harmonic space $\mathrm{Harm}_d(\Omega) \le \mathbb{R}\Omega_d$, equal to `⊤` at
degree `0` (where $\Omega_{-1} = \emptyset$) and `ker (diffOp d)` at degree `d + 1`. -/
noncomputable def harmonicSpace (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    ∀ d : ℕ, Submodule ℝ (Space Ω d)
  | 0 => ⊤
  | d + 1 => LinearMap.ker (diffOp d)

@[simp]
theorem harmonicSpace_zero (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    harmonicSpace Ω 0 = ⊤ := by rfl

/-- At positive degree `d + 1`, `harmonicSpace Ω (d + 1)` is `ker (diffOp d)`. -/
theorem harmonicSpace_succ (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (d : ℕ) :
    harmonicSpace Ω (d + 1) = LinearMap.ker (diffOp d) := by rfl

/-- Identification of `harmonicSpace Ω d` with the top-level Johnson harmonic subspace
`harmonicSubspace Ω d d`. -/
theorem harmonicSpace_eq_harmonicSubspace_self (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (d : ℕ) :
    harmonicSpace Ω d = harmonicSubspace Ω d d := by
  cases d with
  | zero => rw [harmonicSpace_zero, harmonicSubspace_zero, inclSubspace_self]
  | succ d =>
    rw [harmonicSpace_succ, harmonicSubspace_succ, inclSubspace_self, top_inf_eq,
      orthogonal_inclSubspace_eq_ker_inclOp, diffOp_def]

section HarmonicSpace

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Membership in `harmonicSpace Ω (d + 1)` is equivalent to `diffOp d f = 0`. -/
theorem mem_harmonicSpace_succ_iff {d : ℕ} {f : Space Ω (d + 1)} :
    f ∈ harmonicSpace Ω (d + 1) ↔ diffOp d f = 0 := by rfl

/-- The constant unit `constOne Ω` belongs to `harmonicSpace Ω 0`. -/
theorem constOne_mem_harmonicSpace : constOne Ω ∈ harmonicSpace Ω 0 := by
  simp

/-- Every downward inclusion operator `inclOp i d` with `i < d` vanishes on `harmonicSpace Ω d`. -/
theorem inclOp_eq_zero_of_mem_harmonicSpace {d i : ℕ} (hi : i < d) {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) : inclOp i d f = 0 := by
  cases d with
  | zero => omega
  | succ d =>
    rw [mem_harmonicSpace_succ_iff, diffOp_def] at hf
    exact ker_inclOp_mono (by omega : i ≤ d) (Nat.le_succ d) hf

/-- Iterated differentiation $\gamma^{d-i}$ vanishes on `harmonicSpace Ω d` for every `i < d`. -/
theorem iterDiffOp_eq_zero_of_mem_harmonicSpace {i d : ℕ} (hi : i < d) {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) : iterDiffOp i d hi.le f = 0 := by
  rw [iterDiffOp_eq_factorial_smul_inclOp, LinearMap.smul_apply,
    inclOp_eq_zero_of_mem_harmonicSpace hi hf, smul_zero]

/-- For `f ∈ harmonicSpace Ω d` and any subset `X` with `#X < d`, the sum of `f Z` over all
`d`-element supersets `Z ⊇ X` vanishes. -/
theorem sum_superset_eq_zero_of_mem_harmonicSpace {d : ℕ} {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) {X : Finset Ω} (hX : #X < d) :
    (∑ Z : Slice Ω d, if X ⊆ Z.1 then f Z else 0) = 0 := by
  have h := congrArg (fun g : Space Ω #X ↦ g ⟨X, rfl⟩)
    (inclOp_eq_zero_of_mem_harmonicSpace hX hf)
  simpa only [inclOp_apply, WithLp.ofLp_zero, Pi.zero_apply] using h

/-- For `d ≠ 0`, the total sum of a degree-`d` harmonic function over all `d`-slices is zero. -/
theorem sum_slice_eq_zero_of_mem_harmonicSpace {d : ℕ} (hd : d ≠ 0) {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) : ∑ Z : Slice Ω d, f Z = 0 := by
  have h := sum_superset_eq_zero_of_mem_harmonicSpace hf
    (X := ∅) (by simp [Nat.pos_of_ne_zero hd])
  simpa using h

/-! ### Bachoc's intersection-sum lemma and complement duality -/

/-- Sum $f^{(i)}(J) = \sum_{Z \in \Omega_d,\, |J \cap Z| = i} f(Z)$ of `f` over `d`-slices meeting
`J` in exactly `i` elements. -/
noncomputable def interSum {d : ℕ} (f : Space Ω d) (i : ℕ) (J : Finset Ω) : ℝ :=
  ∑ Z : Slice Ω d, if #(J ∩ Z.1) = i then f Z else 0

/-- Definitional expansion of `interSum`. -/
theorem interSum_def {d : ℕ} (f : Space Ω d) (i : ℕ) (J : Finset Ω) :
    interSum f i J = ∑ Z : Slice Ω d, if #(J ∩ Z.1) = i then f Z else 0 := by rfl

private lemma sum_inter_eq_of_mem_harmonicSpace {d i : ℕ} (hid : i ≤ d) {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) {J I : Finset Ω} (hIJ : I ⊆ J) (hI : #I = i) :
    (∑ Z : Slice Ω d, if J ∩ Z.1 = I then f Z else 0) =
      (-1 : ℝ) ^ (d - i) * ∑ Z : Slice Ω d, if I ⊆ Z.1 ∧ Z.1 ⊆ J then f Z else 0 := by
  have hIE : ∀ Z : Slice Ω d, (if J ∩ Z.1 = I then f Z else 0) =
      ∑ R ∈ (J \ I).powerset, (-1 : ℝ) ^ #R * (if I ∪ R ⊆ Z.1 then f Z else 0) := fun Z ↦ by
    have hcond : J ∩ Z.1 = I ↔ I ⊆ Z.1 ∧ Disjoint (J \ I) Z.1 := by
      constructor
      · rintro rfl
        exact ⟨inter_subset_right, disjoint_left.mpr fun x hx₁ hx₂ ↦
          (mem_sdiff.mp hx₁).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx₁).1, hx₂⟩)⟩
      · rintro ⟨hIZ, hdisj⟩
        ext x
        simp only [mem_inter]
        refine ⟨fun ⟨hxJ, hxZ⟩ ↦ ?_, fun hxI ↦ ⟨hIJ hxI, hIZ hxI⟩⟩
        by_contra hxI
        exact disjoint_left.mp hdisj (mem_sdiff.mpr ⟨hxJ, hxI⟩) hxZ
    rw [if_congr hcond rfl rfl]
    by_cases hIZ : I ⊆ Z.1
    · have hrhs : ∑ R ∈ (J \ I).powerset, (-1 : ℝ) ^ #R * (if I ∪ R ⊆ Z.1 then f Z else 0) =
          (∑ R ∈ ((J \ I) ∩ Z.1).powerset, (-1 : ℝ) ^ #R) * f Z := by
        rw [sum_mul, ← sum_subset (powerset_mono.mpr inter_subset_left)]
        · refine sum_congr rfl fun R hR ↦ ?_
          have hRZ : R ⊆ Z.1 := (mem_powerset.mp hR).trans inter_subset_right
          simp [union_subset hIZ hRZ]
        · intro R hRJI hRint
          rw [mem_powerset] at hRJI hRint
          have hn : ¬ (I ∪ R ⊆ Z.1) := fun h ↦
            hRint (subset_inter hRJI (subset_union_right.trans h))
          simp [hn]
      rw [hrhs, sum_powerset_neg_one_pow]
      by_cases hdisj : Disjoint (J \ I) Z.1
      · simp [hIZ, hdisj, disjoint_iff_inter_eq_empty.mp hdisj]
      · simp [hIZ, hdisj,
          show (J \ I) ∩ Z.1 ≠ ∅ from fun h ↦ hdisj (disjoint_iff_inter_eq_empty.mpr h)]
    · simp only [hIZ, false_and, ↓reduceIte]
      symm
      refine sum_eq_zero fun R _ ↦ ?_
      have hn : ¬ (I ∪ R ⊆ Z.1) := fun h ↦ hIZ (subset_union_left.trans h)
      simp [hn]
  simp_rw [hIE]
  rw [sum_comm]
  have hterm : ∀ R ∈ (J \ I).powerset,
      (∑ Z : Slice Ω d, (-1 : ℝ) ^ #R * (if I ∪ R ⊆ Z.1 then f Z else 0)) =
        if #R = d - i then
          (-1 : ℝ) ^ (d - i) * ∑ Z : Slice Ω d, if I ∪ R ⊆ Z.1 then f Z else 0
        else 0 := fun R hR ↦ by
    rw [← mul_sum]
    have hdisjIR : Disjoint I R :=
      disjoint_sdiff_self_right.mono_right (mem_powerset.mp hR)
    have hcardIR : #(I ∪ R) = i + #R := by rw [card_union_of_disjoint hdisjIR, hI]
    by_cases hRdi : #R = d - i
    · simp [hRdi]
    · simp only [hRdi, ↓reduceIte]
      rcases lt_or_gt_of_ne hRdi with hlt | hgt
      · rw [sum_superset_eq_zero_of_mem_harmonicSpace hf (by omega : #(I ∪ R) < d), mul_zero]
      · rw [sum_eq_zero (fun Z _ ↦ by
          have hn : ¬ (I ∪ R ⊆ Z.1) := fun h ↦ by
            have hle := card_le_card h; rw [Z.2, hcardIR] at hle; omega
          simp [hn]), mul_zero]
  rw [sum_congr rfl hterm, ← sum_filter, ← mul_sum]
  congr 1
  rw [show (J \ I).powerset.filter (fun R ↦ #R = d - i) = (J \ I).powersetCard (d - i) by
    ext R; simp [mem_powersetCard], sum_comm]
  refine sum_congr rfl fun Z _ ↦ ?_
  by_cases hZ : I ⊆ Z.1 ∧ Z.1 ⊆ J
  · simp only [hZ, and_self, ↓reduceIte]
    rw [sum_eq_single (Z.1 \ I)]
    · simp [union_sdiff_of_subset hZ.1]
    · intro R hR hne
      rw [mem_powersetCard] at hR
      have hn : ¬ (I ∪ R ⊆ Z.1) := fun hsub ↦ by
        have hdisjIR : Disjoint I R := disjoint_sdiff_self_right.mono_right hR.1
        have heq : I ∪ R = Z.1 := eq_of_subset_of_card_le hsub
          (by rw [card_union_of_disjoint hdisjIR, hI, hR.2, Z.2]; omega)
        exact hne (by rw [← heq, union_sdiff_cancel_left hdisjIR])
      simp [hn]
    · intro hmem
      refine absurd (mem_powersetCard.mpr ⟨?_, ?_⟩) hmem
      · exact sdiff_subset_sdiff hZ.2 Subset.rfl
      · rw [card_sdiff_of_subset hZ.1, Z.2, hI]
  · simp only [hZ, ↓reduceIte]
    refine sum_eq_zero fun R hR ↦ ?_
    rw [mem_powersetCard] at hR
    have hn : ¬ (I ∪ R ⊆ Z.1) := fun hsub ↦ by
      have hdisjIR : Disjoint I R := disjoint_sdiff_self_right.mono_right hR.1
      have heq : I ∪ R = Z.1 := eq_of_subset_of_card_le hsub
        (by rw [card_union_of_disjoint hdisjIR, hI, hR.2, Z.2]; omega)
      exact hZ ⟨heq ▸ subset_union_left,
        heq ▸ union_subset hIJ (hR.1.trans sdiff_subset)⟩
    simp [hn]

/-- For any harmonic function `f ∈ harmonicSpace Ω d`, `i ≤ d`, and subset `J : Finset Ω`,
the fixed-intersection-size sum `interSum f i J` equals
`(-1) ^ (d - i) * d.choose i * upwardExt f J`. -/
theorem interSum_eq_of_mem_harmonicSpace {d i : ℕ} (hid : i ≤ d) {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (J : Finset Ω) :
    interSum f i J = (-1 : ℝ) ^ (d - i) * (d.choose i : ℝ) * upwardExt f J := by
  have hlhs : interSum f i J =
      ∑ I ∈ J.powersetCard i, ∑ Z : Slice Ω d, if J ∩ Z.1 = I then f Z else 0 := by
    rw [interSum_def, sum_comm]
    refine sum_congr rfl fun Z _ ↦ ?_
    by_cases hcard : #(J ∩ Z.1) = i
    · simp only [hcard, ↓reduceIte]
      rw [sum_eq_single (J ∩ Z.1) (fun I _ hne ↦ by simp [Ne.symm hne])
        (fun hmem ↦ absurd (mem_powersetCard.mpr ⟨inter_subset_left, hcard⟩) hmem)]
      simp
    · simp only [hcard, ↓reduceIte]
      symm
      refine sum_eq_zero fun I hI ↦ ?_
      have hne : J ∩ Z.1 ≠ I := fun h ↦ hcard (h ▸ (mem_powersetCard.mp hI).2)
      simp [hne]
  rw [hlhs, sum_congr rfl fun I hI ↦ sum_inter_eq_of_mem_harmonicSpace hid hf
    (mem_powersetCard.mp hI).1 (mem_powersetCard.mp hI).2, ← mul_sum, sum_comm]
  have hrhs : (∑ Z : Slice Ω d, ∑ I ∈ J.powersetCard i,
      if I ⊆ Z.1 ∧ Z.1 ⊆ J then f Z else 0) =
      (d.choose i : ℝ) * upwardExt f J := by
    rw [upwardExt_def, mul_sum]
    refine sum_congr rfl fun Z _ ↦ ?_
    by_cases hZJ : Z.1 ⊆ J
    · have hfilt : (J.powersetCard i).filter (fun I ↦ I ⊆ Z.1) = Z.1.powersetCard i := by
        ext I
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.trans hZJ, h2⟩, h1⟩⟩
      have hcongr : (∑ I ∈ J.powersetCard i, if I ⊆ Z.1 ∧ Z.1 ⊆ J then f Z else 0) =
          ∑ I ∈ J.powersetCard i, if I ⊆ Z.1 then f Z else 0 :=
        sum_congr rfl fun I _ ↦ by simp [hZJ]
      rw [hcongr, ← sum_filter, hfilt, sum_const, card_powersetCard, Z.2, nsmul_eq_mul]
      simp only [hZJ, ↓reduceIte]
    · simp only [hZJ, and_false, ↓reduceIte, sum_const_zero, mul_zero]
  rw [hrhs, mul_assoc]

/-- Complement duality for harmonic upward extensions:
`upwardExt f (Finset.univ \ J) = (-1) ^ d * upwardExt f J`. -/
theorem upwardExt_compl_of_mem_harmonicSpace {d : ℕ} {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (J : Finset Ω) :
    upwardExt f (univ \ J) = (-1 : ℝ) ^ d * upwardExt f J := by
  have heq : upwardExt f (univ \ J) = interSum f 0 J := by
    rw [upwardExt_def, interSum_def]
    refine sum_congr rfl fun Z _ ↦ if_congr ?_ rfl rfl
    rw [subset_sdiff, and_iff_right (subset_univ Z.1), card_eq_zero,
      ← disjoint_iff_inter_eq_empty, disjoint_comm]
  rw [heq, interSum_eq_of_mem_harmonicSpace (Nat.zero_le d) hf J]
  simp

/-- Symmetric complement duality for harmonic upward extensions:
`upwardExt f J = (-1) ^ d * upwardExt f (Finset.univ \ J)`. -/
theorem upwardExt_eq_neg_one_pow_mul_compl {d : ℕ} {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (J : Finset Ω) :
    upwardExt f J = (-1 : ℝ) ^ d * upwardExt f (univ \ J) := by
  rw [upwardExt_compl_of_mem_harmonicSpace hf J, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- Upper cardinality vanishing for harmonic upward extensions: if `Fintype.card Ω < #J + d`,
then `upwardExt f J = 0`. -/
theorem upwardExt_eq_zero_of_card_add_gt {d : ℕ} {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) {J : Finset Ω} (hJ : Fintype.card Ω < #J + d) :
    upwardExt f J = 0 := by
  have hJle : #J ≤ Fintype.card Ω := card_le_univ J
  rw [upwardExt_eq_neg_one_pow_mul_compl hf J,
    upwardExt_eq_zero_of_card_lt (by
      rw [card_sdiff_of_subset (subset_univ J), card_univ]; omega),
    mul_zero]

/-- Upper cardinality vanishing in subtracted form: when `d ≤ Fintype.card Ω` and
`Fintype.card Ω - d < #J`, `upwardExt f J = 0`. -/
theorem upwardExt_eq_zero_of_card_gt_sub {d : ℕ} (hd : d ≤ Fintype.card Ω) {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) {J : Finset Ω} (hJ : Fintype.card Ω - d < #J) :
    upwardExt f J = 0 := by
  exact upwardExt_eq_zero_of_card_add_gt hf (by omega)

end HarmonicSpace

/-! ### Symmetric-group action, permutation invariance, and Reynolds sum -/

section PermAct

/-- Left linear action of `Equiv.Perm Ω` on `Space Ω d` defined by
`(permAct σ f) Z = f (σ⁻¹(Z))`. -/
noncomputable def permAct {Ω : Type*} {d : ℕ} (σ : Equiv.Perm Ω) :
    Space Ω d →ₗ[ℝ] Space Ω d where
  toFun f := WithLp.toLp 2 fun Z ↦ f ⟨Z.1.map σ.symm.toEmbedding, by simp [Z.2]⟩
  map_add' f g := by ext Z; simp
  map_smul' c f := by ext Z; simp

/-- Definitional expansion of `permAct`. -/
theorem permAct_def {Ω : Type*} {d : ℕ} (σ : Equiv.Perm Ω) (f : Space Ω d) :
    permAct σ f = WithLp.toLp 2 fun Z ↦ f ⟨Z.1.map σ.symm.toEmbedding, by simp [Z.2]⟩ := by rfl

@[simp]
theorem permAct_apply {Ω : Type*} {d : ℕ} (σ : Equiv.Perm Ω) (f : Space Ω d) (Z : Slice Ω d) :
    permAct σ f Z = f ⟨Z.1.map σ.symm.toEmbedding, by simp [Z.2]⟩ := by rfl

@[simp]
theorem permAct_one {Ω : Type*} {d : ℕ} (f : Space Ω d) :
    permAct (1 : Equiv.Perm Ω) f = f := by
  ext Z
  simp only [permAct_apply]
  apply congrArg f
  ext x
  simp

/-- Group-action law `permAct (σ * τ) f = permAct σ (permAct τ f)`. -/
theorem permAct_mul {Ω : Type*} {d : ℕ} (σ τ : Equiv.Perm Ω) (f : Space Ω d) :
    permAct (σ * τ) f = permAct σ (permAct τ f) := by
  ext Z
  simp only [permAct_apply]
  apply congrArg f
  ext x
  simp [Equiv.Perm.mul_apply]

private def slicePermEquiv {Ω : Type*} {d : ℕ} (σ : Equiv.Perm Ω) : Slice Ω d ≃ Slice Ω d where
  toFun Z := ⟨Z.1.map σ.toEmbedding, by simp [Z.2]⟩
  invFun Z := ⟨Z.1.map σ.symm.toEmbedding, by simp [Z.2]⟩
  left_inv Z := by ext x; simp
  right_inv Z := by ext x; simp

/-- Equivariance of `upwardExt` under `permAct`:
`upwardExt (permAct σ f) X = upwardExt f (X.map σ.symm.toEmbedding)`. -/
theorem upwardExt_permAct {Ω : Type*} [Fintype Ω] {d : ℕ} (σ : Equiv.Perm Ω)
    (f : Space Ω d) (X : Finset Ω) :
    upwardExt (permAct σ f) X = upwardExt f (X.map σ.symm.toEmbedding) := by
  classical
  rw [upwardExt_def, upwardExt_def]
  refine Fintype.sum_equiv (slicePermEquiv σ.symm) _ _ fun Z ↦ ?_
  exact if_congr (map_subset_map (f := σ.symm.toEmbedding)).symm rfl rfl

/-- The discrete harmonic space `harmonicSpace Ω d` is invariant under `permAct σ`. -/
theorem permAct_mem_harmonicSpace {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ}
    (σ : Equiv.Perm Ω) {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d) :
    permAct σ f ∈ harmonicSpace Ω d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [mem_harmonicSpace_succ_iff] at hf ⊢
    ext Y
    change diffOp d (permAct σ f) Y = 0
    have h0 : diffOp d f ⟨Y.1.map σ.symm.toEmbedding, by simp [Y.2]⟩ = 0 := by
      rw [hf]; rfl
    rw [← h0, diffOp_apply, diffOp_apply]
    simp only [permAct_apply]
    refine Fintype.sum_equiv (slicePermEquiv σ.symm) _ _ fun Z ↦ ?_
    exact if_congr (map_subset_map (f := σ.symm.toEmbedding)).symm rfl rfl

/-- Predicate asserting that `f : Space Ω d` is fixed by all permutations `σ : Equiv.Perm Ω`. -/
def IsPermInvariant {Ω : Type*} {d : ℕ} (f : Space Ω d) : Prop :=
  ∀ σ : Equiv.Perm Ω, permAct σ f = f

/-- Definitional characterization of `IsPermInvariant`. -/
theorem isPermInvariant_iff {Ω : Type*} {d : ℕ} {f : Space Ω d} :
    IsPermInvariant f ↔ ∀ σ : Equiv.Perm Ω, permAct σ f = f := by rfl

/-- The constant slice function `constSlice Ω d` is permutation-invariant. -/
theorem isPermInvariant_constSlice (Ω : Type*) (d : ℕ) :
    IsPermInvariant (constSlice Ω d) := by
  intro σ
  ext Z
  simp

end PermAct

section Reynolds

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ}

/-- The Reynolds sum $R(f) = \sum_{\sigma \in S_\Omega} \sigma f$ averaging `f` over all
permutations of `Ω`. -/
noncomputable def reynoldsSum (f : Space Ω d) : Space Ω d :=
  ∑ σ : Equiv.Perm Ω, permAct σ f

/-- Definitional expansion of `reynoldsSum`. -/
theorem reynoldsSum_def (f : Space Ω d) :
    reynoldsSum f = ∑ σ : Equiv.Perm Ω, permAct σ f := by rfl

@[simp]
theorem reynoldsSum_apply (f : Space Ω d) (Z : Slice Ω d) :
    reynoldsSum f Z = ∑ σ : Equiv.Perm Ω, permAct σ f Z := by
  change (WithLp.ofLp (∑ σ : Equiv.Perm Ω, permAct σ f)) Z = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

/-- For every `f : Space Ω d`, its Reynolds sum `reynoldsSum f` is permutation-invariant. -/
theorem isPermInvariant_reynoldsSum (f : Space Ω d) : IsPermInvariant (reynoldsSum f) := by
  intro τ
  rw [reynoldsSum_def, map_sum]
  simp_rw [← permAct_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl

/-- On a permutation-invariant function `f`, `reynoldsSum f` scales `f` by `(Fintype.card Ω)!`. -/
theorem reynoldsSum_of_isPermInvariant {f : Space Ω d} (hf : IsPermInvariant f) :
    reynoldsSum f = ((Fintype.card Ω).factorial : ℝ) • f := by
  rw [reynoldsSum_def, sum_congr rfl fun σ _ ↦ hf σ, sum_const, card_univ, Fintype.card_perm,
    ← Nat.cast_smul_eq_nsmul ℝ]

/-- Summing `upwardExt f (X.map σ.toEmbedding)` over all permutations `σ : Equiv.Perm Ω` equals
`upwardExt (reynoldsSum f) X`. -/
theorem sum_perm_upwardExt_map (f : Space Ω d) (X : Finset Ω) :
    (∑ σ : Equiv.Perm Ω, upwardExt f (X.map σ.toEmbedding)) = upwardExt (reynoldsSum f) X := by
  have hrhs : upwardExt (reynoldsSum f) X =
      ∑ σ : Equiv.Perm Ω, upwardExt f (X.map σ.symm.toEmbedding) := by
    rw [← upwardExtLinear_apply, reynoldsSum_def, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun σ _ ↦ upwardExt_permAct σ f X
  rw [hrhs]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm Ω)) _ _ fun σ ↦ rfl

private lemma card_perm_map_eq {A B : Finset Ω} (hA : #A = d) (hB : #B = d) :
    #(univ.filter fun σ : Equiv.Perm Ω ↦ A.map σ.toEmbedding = B) =
      d.factorial * (Fintype.card Ω - d).factorial := by
  let eqv : {σ : Equiv.Perm Ω // A.map σ.toEmbedding = B} ≃
      (↥A ≃ ↥B) × (↥(univ \ A) ≃ ↥(univ \ B)) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        ( { toFun := fun x ↦ ⟨σ x.1, hσ ▸ mem_map_of_mem σ.toEmbedding x.2⟩
            invFun := fun y ↦ ⟨σ.symm y.1, by
              have hy : y.1 ∈ A.map σ.toEmbedding := hσ ▸ y.2
              rcases mem_map.mp hy with ⟨a, ha, hσa⟩
              simpa [← hσa] using ha⟩
            left_inv := fun x ↦ by ext; simp
            right_inv := fun y ↦ by ext; simp },
          { toFun := fun x ↦ ⟨σ x.1, mem_sdiff.mpr ⟨mem_univ _, fun hB' ↦ by
              rcases mem_map.mp (hσ ▸ hB') with ⟨a, ha, hσa⟩
              exact (mem_sdiff.mp x.2).2 (σ.injective hσa ▸ ha)⟩⟩
            invFun := fun y ↦ ⟨σ.symm y.1, mem_sdiff.mpr ⟨mem_univ _, fun hA' ↦
              (mem_sdiff.mp y.2).2 (hσ ▸ by simpa using mem_map_of_mem σ.toEmbedding hA')⟩⟩
            left_inv := fun x ↦ by ext; simp
            right_inv := fun y ↦ by ext; simp } )
      invFun := fun ⟨e₁, e₂⟩ ↦
        ⟨ { toFun := fun x ↦
              if hx : x ∈ A then (e₁ ⟨x, hx⟩).1
              else (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).1
            invFun := fun y ↦
              if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1
              else (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).1
            left_inv := fun x ↦ by
              by_cases hx : x ∈ A
              · simp [hx, (e₁ ⟨x, hx⟩).2]
              · have hnotB : (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).1 ∉ B :=
                  (mem_sdiff.mp (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).2).2
                simp [hx, hnotB]
            right_inv := fun y ↦ by
              by_cases hy : y ∈ B
              · simp [hy, (e₁.symm ⟨y, hy⟩).2]
              · have hnotA : (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).1 ∉ A :=
                  (mem_sdiff.mp (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).2).2
                simp [hy, hnotA] },
          eq_of_subset_of_card_le
            (fun y hy ↦ by rcases mem_map.mp hy with ⟨x, hx, rfl⟩; simp [hx])
            (by simp [hA, hB]) ⟩
      left_inv := fun ⟨σ, _⟩ ↦ by ext x; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨e₁, e₂⟩ ↦ by
        ext ⟨x, hx⟩
        · simp
        · simp [(mem_sdiff.mp hx).2] }
  have hcard1 : Fintype.card (↥A ≃ ↥B) = d.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hA, hB])), Fintype.card_coe, hA]
  have hcard2 : Fintype.card (↥(univ \ A) ≃ ↥(univ \ B)) = (Fintype.card Ω - d).factorial := by
    have hcA : #(univ \ A) = Fintype.card Ω - d := by
      rw [card_sdiff_of_subset (subset_univ A), card_univ, hA]
    have hcB : #(univ \ B) = Fintype.card Ω - d := by
      rw [card_sdiff_of_subset (subset_univ B), card_univ, hB]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq
      (by rw [Fintype.card_coe, Fintype.card_coe, hcA, hcB])), Fintype.card_coe, hcA]
  rw [← Fintype.card_coe]
  have hsub : {σ : Equiv.Perm Ω // σ ∈ univ.filter fun σ : Equiv.Perm Ω ↦
      A.map σ.toEmbedding = B} ≃ {σ : Equiv.Perm Ω // A.map σ.toEmbedding = B} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_filter.trans (and_iff_right (mem_univ _))
  rw [Fintype.card_congr (hsub.trans eqv), Fintype.card_prod, hcard1, hcard2]

/-- Closed-form formula for the upward extension of a Reynolds sum:
`upwardExt (reynoldsSum f) X = d! * (|Ω| - d)! * (#X).choose d * ∑ Z, f Z`. -/
theorem upwardExt_reynoldsSum (f : Space Ω d) (X : Finset Ω) :
    upwardExt (reynoldsSum f) X =
      (d.factorial : ℝ) * ((Fintype.card Ω - d).factorial : ℝ) *
        ((#X).choose d : ℝ) * ∑ Z : Slice Ω d, f Z := by
  rw [← sum_perm_upwardExt_map]
  simp_rw [upwardExt_def]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun Z _ ↦ ?_
  have hrew : (∑ σ : Equiv.Perm Ω, if Z.1 ⊆ X.map σ.toEmbedding then f Z else 0) =
      ∑ σ : Equiv.Perm Ω, if Z.1.map σ.toEmbedding ⊆ X then f Z else 0 := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm Ω)) _ _ fun σ ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.inv_def]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h x hx
      rcases mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases mem_map.mp (h hz) with ⟨y, hy, hσy⟩
      simpa [← hσy] using hy
    · intro h z hz
      exact mem_map.mpr ⟨σ.symm z, h (mem_map_of_mem σ.symm.toEmbedding hz), by simp⟩
  rw [hrew, ← sum_filter, sum_const, nsmul_eq_mul]
  have hpart : #(univ.filter fun σ : Equiv.Perm Ω ↦ Z.1.map σ.toEmbedding ⊆ X) =
      (#X).choose d * (d.factorial * (Fintype.card Ω - d).factorial) := by
    have hbiu : (univ.filter fun σ : Equiv.Perm Ω ↦ Z.1.map σ.toEmbedding ⊆ X) =
        (X.powersetCard d).biUnion fun B ↦
          univ.filter fun σ : Equiv.Perm Ω ↦ Z.1.map σ.toEmbedding = B := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard]
      exact ⟨fun h ↦ ⟨Z.1.map σ.toEmbedding, ⟨h, by simp [Z.2]⟩, rfl⟩,
        by rintro ⟨B, ⟨hBX, _⟩, rfl⟩; exact hBX⟩
    rw [hbiu, card_biUnion (fun B₁ _ B₂ _ hne ↦ disjoint_left.mpr fun σ h₁ h₂ ↦
      hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)),
      sum_congr rfl fun B hB ↦ card_perm_map_eq Z.2 (mem_powersetCard.mp hB).2,
      sum_const, card_powersetCard, smul_eq_mul]
  rw [hpart]
  push_cast
  ring

/-- Every nonzero-degree harmonic function is annihilated by the Reynolds operator `reynoldsSum`. -/
theorem reynoldsSum_eq_zero_of_mem_harmonicSpace (hd : d ≠ 0) {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) : reynoldsSum f = 0 := by
  ext Z
  rw [← upwardExt_slice_self (reynoldsSum f) Z, upwardExt_reynoldsSum,
    sum_slice_eq_zero_of_mem_harmonicSpace hd hf, mul_zero, WithLp.ofLp_zero, Pi.zero_apply]

end Reynolds

/-- A function `f : Space Ω d` on a finite ground set `Ω` is permutation-invariant if and only if
it is constant across all `d`-element slices. -/
theorem isPermInvariant_iff_exists_const {Ω : Type*} [Finite Ω] {d : ℕ} {f : Space Ω d} :
    IsPermInvariant f ↔ ∃ c : ℝ, ∀ Z : Slice Ω d, f Z = c := by
  constructor
  · intro hf
    classical
    cases nonempty_fintype Ω
    refine ⟨((d.factorial : ℝ) * ((Fintype.card Ω - d).factorial : ℝ) *
      ∑ W : Slice Ω d, f W) / ((Fintype.card Ω).factorial : ℝ), fun Z ↦ ?_⟩
    have hn : ((Fintype.card Ω).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hn, mul_comm (f Z)]
    have hrey : reynoldsSum f Z = ((Fintype.card Ω).factorial : ℝ) * f Z := by
      rw [reynoldsSum_of_isPermInvariant hf, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hrey, ← upwardExt_slice_self (reynoldsSum f) Z, upwardExt_reynoldsSum, Z.2,
      Nat.choose_self, Nat.cast_one, mul_one]
  · rintro ⟨c, hc⟩ σ
    ext Z
    simp [hc]

/-- A function `f : Space Ω d` on a finite ground set `Ω` is permutation-invariant if and only if
it is a real scalar multiple of `constSlice Ω d`. -/
theorem isPermInvariant_iff_exists_smul_constSlice {Ω : Type*} [Finite Ω] {d : ℕ}
    {f : Space Ω d} :
    IsPermInvariant f ↔ ∃ c : ℝ, f = c • constSlice Ω d := by
  rw [isPermInvariant_iff_exists_const]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun Z ↦ by simp [hc]⟩⟩
  ext Z
  simp [hc Z]

/-! ### Non-vacuity witnesses on `Fin 4` -/

private noncomputable def finFourHarmOne : Space (Fin 4) 1 :=
  WithLp.toLp 2 fun Z ↦ if (0 : Fin 4) ∈ Z.1 then 1 else if (1 : Fin 4) ∈ Z.1 then -1 else 0

private noncomputable def finFourHarmTwo : Space (Fin 4) 2 :=
  WithLp.toLp 2 fun Z ↦
    ((if (0 : Fin 4) ∈ Z.1 then (1 : ℝ) else 0) - (if (3 : Fin 4) ∈ Z.1 then 1 else 0)) *
      ((if (1 : Fin 4) ∈ Z.1 then (1 : ℝ) else 0) - (if (2 : Fin 4) ∈ Z.1 then 1 else 0))

/-- Concrete non-vacuity witness: `harmonicSpace (Fin 4) 1` contains a nonzero element. -/
theorem exists_ne_zero_mem_harmonicSpace_one_fin_four :
    ∃ f : Space (Fin 4) 1, f ≠ 0 ∧ f ∈ harmonicSpace (Fin 4) 1 := by
  refine ⟨finFourHarmOne, ?_, ?_⟩
  · intro h0
    have h1 : finFourHarmOne ⟨{0}, by decide⟩ = 1 := by simp [finFourHarmOne]
    rw [h0] at h1; norm_num at h1
  · rw [mem_harmonicSpace_succ_iff]
    ext Y
    rw [diffOp_apply]
    simp only [card_eq_zero.mp Y.2, empty_subset, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    have hsum : (∑ Z : Slice (Fin 4) 1, finFourHarmOne Z) =
        ∑ x : Fin 4, finFourHarmOne ⟨{x}, card_singleton x⟩ := by
      refine (sum_bij (fun x _ ↦ ⟨{x}, card_singleton x⟩) (fun x _ ↦ mem_univ _)
        (fun x₁ _ x₂ _ h ↦ singleton_injective (congrArg Subtype.val h)) ?_
        (fun _ _ ↦ rfl)).symm
      intro Z _
      rcases card_eq_one.mp Z.2 with ⟨x, hx⟩
      exact ⟨x, mem_univ x, Subtype.ext hx.symm⟩
    rw [hsum, Fin.sum_univ_four]
    norm_num [finFourHarmOne]

/-- Concrete non-vacuity witness: `harmonicSpace (Fin 4) 2` contains a nonzero element. -/
theorem exists_ne_zero_mem_harmonicSpace_two_fin_four :
    ∃ f : Space (Fin 4) 2, f ≠ 0 ∧ f ∈ harmonicSpace (Fin 4) 2 := by
  refine ⟨finFourHarmTwo, ?_, ?_⟩
  · intro h0
    have h1 : finFourHarmTwo ⟨{0, 1}, by decide⟩ = 1 := by simp [finFourHarmTwo]
    rw [h0] at h1; norm_num at h1
  · rw [mem_harmonicSpace_succ_iff]
    ext Y
    rw [diffOp_apply]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    rcases card_eq_one.mp Y.2 with ⟨v, hv⟩
    rw [hv, ← sum_filter]
    have hbij : (∑ Z ∈ univ.filter (fun Z : Slice (Fin 4) 2 ↦ ({v} : Finset (Fin 4)) ⊆ Z.1),
        finFourHarmTwo Z) =
        ∑ w ∈ univ.erase v,
          ((if (0 : Fin 4) ∈ ({v, w} : Finset (Fin 4)) then (1 : ℝ) else 0) -
            (if (3 : Fin 4) ∈ ({v, w} : Finset (Fin 4)) then 1 else 0)) *
          ((if (1 : Fin 4) ∈ ({v, w} : Finset (Fin 4)) then (1 : ℝ) else 0) -
            (if (2 : Fin 4) ∈ ({v, w} : Finset (Fin 4)) then 1 else 0)) := by
      refine (sum_bij (fun w hw ↦ ⟨{v, w}, card_pair (ne_of_mem_erase hw).symm⟩)
        (fun _ _ ↦ by simp) ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro w₁ hw₁ w₂ _ heq
        have hmem : w₁ ∈ ({v, w₂} : Finset (Fin 4)) := by
          have hval : ({v, w₁} : Finset (Fin 4)) = {v, w₂} := congrArg Subtype.val heq
          rw [← hval]; simp
        exact (mem_insert.mp hmem).resolve_left (ne_of_mem_erase hw₁) |> mem_singleton.mp
      · intro Z hZ
        simp only [mem_filter, mem_univ, true_and, singleton_subset_iff] at hZ
        rcases card_eq_one.mp (by rw [card_erase_of_mem hZ, Z.2] : #(Z.1.erase v) = 1) with ⟨w, hw⟩
        have hwv : w ≠ v := ne_of_mem_erase (hw ▸ mem_singleton_self w)
        exact ⟨w, mem_erase.mpr ⟨hwv, mem_univ w⟩,
          Subtype.ext (show insert v {w} = Z.1 by rw [← hw, insert_erase hZ])⟩
    rw [hbij, sum_erase_eq_sub (mem_univ v), Fin.sum_univ_four]
    fin_cases v <;> norm_num

end Papers.arxiv_2203_14366
