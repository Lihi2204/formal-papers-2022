module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Wang, "Levi-type Schur-Sergeev duality
   for general linear super groups", arXiv:2206.15213, https://arxiv.org/abs/2206.15213, DOI:
   https://doi.org/10.1142/s0219498823502328. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SchurSuperalgebra.SchurSergeevDuality
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2206_15213.EnhancedSupergroup
import Mathlib.GroupTheory.Perm.Sign

/-!
# Weak Degenerate Double Hecke Algebras and Their Enhanced Tensor Representations

Formalization of the level-$l$ weak degenerate double Hecke algebra $\underline{\mathcal{H}}_r^l$,
the full weak degenerate double Hecke algebra $\underline{\mathcal{H}}_r$, the prefix-support
permutation operators $x_\sigma^{\underline{l}}$, the parity-preserving opposite-algebra
representations $\Xi_l$ on $\underline{V}_l^{\otimes r}$ and $\Xi$ on $\underline{V}^{\otimes r}$
unified across both parities of $v$, and the direct-sum decomposition
$D(m|n, r) = \bigoplus_{l=0}^r D(m|n, r)_l$, under standard Lean axioms.
-/

namespace Papers.arxiv_2206_15213

public section

/-! ### Adjacent transpositions and permutation support lemmas -/

section PermSupport

/-- The `i`-th adjacent transposition `(i, i + 1)` in `Equiv.Perm (Fin r)`. -/
def adjSwap (r : ℕ) (i : Fin (r - 1)) : Equiv.Perm (Fin r) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- Definitional equation for `adjSwap`. -/
theorem adjSwap_def (r : ℕ) (i : Fin (r - 1)) :
    adjSwap r i = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by rfl

/-- Every adjacent transposition squares to `1`. -/
@[simp] theorem adjSwap_mul_self (r : ℕ) (i : Fin (r - 1)) :
    adjSwap r i * adjSwap r i = 1 := by
  rw [adjSwap_def]; exact Equiv.swap_mul_self _ _

private theorem swap_comm_of_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

private theorem swap_braid_three {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

/-- Adjacent transpositions at distance greater than `1` commute. -/
theorem adjSwap_comm_of_dist_gt_one {r : ℕ} {i j : Fin (r - 1)} (h : 1 < Nat.dist i.val j.val) :
    adjSwap r i * adjSwap r j = adjSwap r j * adjSwap r i := by
  have hsep : i.val + 1 < j.val ∨ j.val + 1 < i.val := by
    by_cases hle : i.val ≤ j.val
    · rw [Nat.dist_eq_sub_of_le hle] at h; omega
    · rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_not_le hle)] at h; omega
  rw [adjSwap_def, adjSwap_def]
  exact swap_comm_of_disjoint (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega))

/-- Adjacent transpositions at distance `1` satisfy the braid relation. -/
theorem adjSwap_braid_of_dist_eq_one {r : ℕ} {i j : Fin (r - 1)} (h : Nat.dist i.val j.val = 1) :
    adjSwap r i * adjSwap r j * adjSwap r i = adjSwap r j * adjSwap r i * adjSwap r j := by
  have hcase : j.val = i.val + 1 ∨ i.val = j.val + 1 := by
    by_cases hle : i.val ≤ j.val
    · rw [Nat.dist_eq_sub_of_le hle] at h; omega
    · rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_not_le hle)] at h; omega
  rcases hcase with hj | hi
  · rw [adjSwap_def, show adjSwap r j = Equiv.swap ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩ by
      rw [adjSwap_def]; congr 1 <;> exact Fin.ext (by dsimp only; omega)]
    exact swap_braid_three (Fin.ne_of_val_ne (by dsimp only; omega))
      (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))
  · rw [show adjSwap r i = Equiv.swap ⟨j.val + 1, by omega⟩ ⟨j.val + 2, by omega⟩ by
      rw [adjSwap_def]; congr 1 <;> exact Fin.ext (by dsimp only; omega), adjSwap_def]
    exact (swap_braid_three (Fin.ne_of_val_ne (by dsimp only; omega))
      (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))).symm

/-- Adjacent transpositions generate `Equiv.Perm (Fin r)` as a submonoid. -/
theorem mclosure_adjSwap (r : ℕ) : Submonoid.closure (Set.range (adjSwap r)) = ⊤ := by
  cases r with
  | zero => rw [eq_top_iff]; intro w _; rw [Subsingleton.elim w 1]; exact one_mem _
  | succ n =>
    have hrange : Set.range (adjSwap (n + 1)) =
        Set.range (fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      ext w; simp only [Set.mem_range]; exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi⟩⟩
    rw [hrange]; exact Equiv.Perm.mclosure_swap_castSucc_succ n

/-- For any subset `I ⊆ Fin r` of cardinality `l`, there exists a permutation `w` pulling `I` back
to `prefixFinset r l`. -/
theorem exists_perm_preimage_eq_prefixFinset {r l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    ∃ w : Equiv.Perm (Fin r), ∀ p : Fin r, p ∈ prefixFinset r l ↔ w p ∈ I := by
  have hl : l ≤ r := by rw [← hI]; simpa using I.card_le_univ
  let e₁ : {p : Fin r // p ∈ prefixFinset r l} ≃ {p : Fin r // p ∈ I} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, card_prefixFinset hl, hI])
  let e₂ : {p : Fin r // p ∉ prefixFinset r l} ≃ {p : Fin r // p ∉ I} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, card_prefixFinset hl, hI])
  refine ⟨(Equiv.sumCompl (· ∈ prefixFinset r l)).symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ I))), fun p ↦ ?_⟩
  by_cases hp : p ∈ prefixFinset r l
  · simp [hp, (e₁ ⟨p, hp⟩).2]
  · simp [hp, (e₂ ⟨p, hp⟩).2]

private theorem enhTensorBasis_eq_tensorBasis (R : Type*) [CommSemiring R] (m n r : ℕ) :
    enhTensorBasis R m n r = SchurSuperalgebra.tensorBasis R (EnhIdx m n) r := by
  rw [enhTensorBasis_def, SchurSuperalgebra.tensorBasis_def]

private theorem stdTensorBasis_eq_tensorBasis (R : Type*) [CommSemiring R] (m n r : ℕ) :
    stdTensorBasis R m n r = SchurSuperalgebra.tensorBasis R (StdIdx m n) r := by
  rw [stdTensorBasis_def, SchurSuperalgebra.tensorBasis_def]

/-- Membership characterization for the support of a permuted enhanced tuple. -/
theorem mem_enhSupport_comp_perm_iff (m n : ℕ) {r : ℕ}
    (j : Fin r → EnhIdx m n) (w : Equiv.Perm (Fin r)) (p : Fin r) :
    p ∈ enhSupport m n (j ∘ w) ↔ w p ∈ enhSupport m n j := by
  simp [mem_enhSupport_iff]

/-- Support of `j ∘ w` is the image of the support of `j` under `w.symm`. -/
theorem enhSupport_comp_perm (m n : ℕ) {r : ℕ} (j : Fin r → EnhIdx m n)
    (w : Equiv.Perm (Fin r)) :
    enhSupport m n (j ∘ w) = (enhSupport m n j).map w.symm.toEmbedding := by
  ext p; simp only [mem_enhSupport_comp_perm_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hp ↦ ⟨w p, hp, Equiv.symm_apply_apply w p⟩,
    fun ⟨q, hq, hqp⟩ ↦ by rwa [← hqp, Equiv.apply_symm_apply]⟩

/-- Permuting tensor positions preserves the cardinality of `enhSupport`. -/
@[simp, grind =] theorem card_enhSupport_comp_perm (m n : ℕ) {r : ℕ}
    (j : Fin r → EnhIdx m n) (w : Equiv.Perm (Fin r)) :
    (enhSupport m n (j ∘ w)).card = (enhSupport m n j).card := by
  rw [enhSupport_comp_perm, Finset.card_map]

/-- If `w` pulls `I` back to `prefixFinset r l`, then `j ∘ w` has prefix support iff `j` has
support `I`. -/
theorem enhSupport_comp_perm_eq_prefix_iff (m n : ℕ) {r l : ℕ} {I : Finset (Fin r)}
    {w : Equiv.Perm (Fin r)} (hw : ∀ p : Fin r, p ∈ prefixFinset r l ↔ w p ∈ I)
    (j : Fin r → EnhIdx m n) :
    enhSupport m n (j ∘ w) = prefixFinset r l ↔ enhSupport m n j = I := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext p; rw [mem_enhSupport_comp_perm_iff, h, hw p]⟩
  ext q; have hq := congr_arg (fun S ↦ w.symm q ∈ S) h
  simpa [mem_enhSupport_comp_perm_iff, hw (w.symm q)] using hq

private theorem map_symm_eq_prefixFinset {r l : ℕ} {I : Finset (Fin r)} {w : Equiv.Perm (Fin r)}
    (hw : ∀ p : Fin r, p ∈ prefixFinset r l ↔ w p ∈ I) :
    I.map w.symm.toEmbedding = prefixFinset r l := by
  ext p; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ (hw p).mpr (by rw [← hqp, Equiv.apply_symm_apply]; exact hq),
    fun hp ↦ ⟨w p, (hw p).mp hp, Equiv.symm_apply_apply w p⟩⟩

private theorem map_prefixFinset_eq {r l : ℕ} {I : Finset (Fin r)} {w : Equiv.Perm (Fin r)}
    (hw : ∀ p : Fin r, p ∈ prefixFinset r l ↔ w p ∈ I) :
    (prefixFinset r l).map (w⁻¹ : Equiv.Perm (Fin r)).symm.toEmbedding = I := by
  ext q; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.inv_def, Equiv.symm_symm]
  exact ⟨fun ⟨p, hp, h⟩ ↦ h ▸ (hw p).mp hp,
    fun hq ↦ ⟨w.symm q, (hw (w.symm q)).mpr (by simpa using hq), Equiv.apply_symm_apply w q⟩⟩

/-- Every signed permutation operator preserves `enhSubspaceL R m n r l`. -/
theorem permOp_mapsTo_enhSubspaceL (R : Type*) [CommRing R] (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (w : Equiv.Perm (Fin r)) {x : TensorPower R r (EnhIdx m n → R)}
    (hx : x ∈ enhSubspaceL R m n r l) :
    SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w x ∈ enhSubspaceL R m n r l := by
  rw [enhSubspaceL_def] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨j, hj, rfl⟩
  rw [enhTensorBasis_eq_tensorBasis, SchurSuperalgebra.permOp_apply_basis,
    ← enhTensorBasis_eq_tensorBasis]
  exact Submodule.smul_mem _ _ (enhTensorBasis_mem_enhSubspaceL R m n r l
    (by rw [card_enhSupport_comp_perm]; exact hj))

/-- A signed permutation operator `permOp w` maps `enhSubspaceI I` into
`enhSubspaceI (I.map w.symm.toEmbedding)`. -/
theorem permOp_mapsTo_enhSubspaceI (R : Type*) [CommRing R] (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (I : Finset (Fin r)) (w : Equiv.Perm (Fin r)) {x : TensorPower R r (EnhIdx m n → R)}
    (hx : x ∈ enhSubspaceI R m n r I) :
    SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w x ∈
      enhSubspaceI R m n r (I.map w.symm.toEmbedding) := by
  rw [enhSubspaceI_def] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨j, hj, rfl⟩
  rw [enhTensorBasis_eq_tensorBasis, SchurSuperalgebra.permOp_apply_basis,
    ← enhTensorBasis_eq_tensorBasis]
  exact Submodule.smul_mem _ _ (enhTensorBasis_mem_enhSubspaceI R m n r
    (by rw [enhSupport_comp_perm, show enhSupport m n j = I from hj]))

/-- If `w` pulls `I` back to `prefixFinset r l`, then `permOp w` maps `enhSubspaceI I` into
`enhSubspaceI (prefixFinset r l)`. -/
theorem permOp_mapsTo_enhSubspaceI_prefix (R : Type*) [CommRing R] (m n : ℕ) (vOdd : Bool)
    {r l : ℕ} {I : Finset (Fin r)} {w : Equiv.Perm (Fin r)}
    (hw : ∀ p : Fin r, p ∈ prefixFinset r l ↔ w p ∈ I)
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceI R m n r I) :
    SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w x ∈
      enhSubspaceI R m n r (prefixFinset r l) := by
  rw [← map_symm_eq_prefixFinset hw]; exact permOp_mapsTo_enhSubspaceI R m n vOdd I w hx

/-- If `w` pulls `I` back to `prefixFinset r l`, then `permOp w⁻¹` maps
`enhSubspaceI (prefixFinset r l)` into `enhSubspaceI I`. -/
theorem permOp_inv_mapsTo_enhSubspaceI (R : Type*) [CommRing R] (m n : ℕ) (vOdd : Bool)
    {r l : ℕ} {I : Finset (Fin r)} {w : Equiv.Perm (Fin r)}
    (hw : ∀ p : Fin r, p ∈ prefixFinset r l ↔ w p ∈ I)
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceI R m n r (prefixFinset r l)) :
    SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w⁻¹ x ∈ enhSubspaceI R m n r I := by
  rw [← map_prefixFinset_eq hw]
  exact permOp_mapsTo_enhSubspaceI R m n vOdd (prefixFinset r l) w⁻¹ hx

end PermSupport

/-! ### Level-`l` weak degenerate double Hecke algebra -/

section WeakDDHeckeLevel

/-- Generators of the level-`l` weak degenerate double Hecke algebra
`\underline{\mathcal{H}}_r^l`. -/
inductive WeakDDHeckeLevelGen (r l : ℕ) : Type
  | s (i : Fin (r - 1))
  | x (σ : Equiv.Perm (Fin l))

/-- Defining relations of the level-`l` weak degenerate double Hecke algebra
`\underline{\mathcal{H}}_r^l`. -/
inductive WeakDDHeckeLevelRel (R : Type*) [CommSemiring R] (r l : ℕ) :
    FreeAlgebra R (WeakDDHeckeLevelGen r l) → FreeAlgebra R (WeakDDHeckeLevelGen r l) → Prop
  | s_sq (i : Fin (r - 1)) :
      WeakDDHeckeLevelRel R r l (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.s i)) 1
  | s_comm (i j : Fin (r - 1)) (h : 1 < Nat.dist i.val j.val) :
      WeakDDHeckeLevelRel R r l (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.s j))
        (FreeAlgebra.ι R (.s j) * FreeAlgebra.ι R (.s i))
  | s_braid (i j : Fin (r - 1)) (h : Nat.dist i.val j.val = 1) :
      WeakDDHeckeLevelRel R r l
        (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.s j) * FreeAlgebra.ι R (.s i))
        (FreeAlgebra.ι R (.s j) * FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.s j))
  | x_mul (σ μ : Equiv.Perm (Fin l)) :
      WeakDDHeckeLevelRel R r l (FreeAlgebra.ι R (.x σ) * FreeAlgebra.ι R (.x μ))
        (FreeAlgebra.ι R (.x (σ * μ)))
  | s_mul_x (i : Fin (r - 1)) (hi : i.val + 1 < l) (σ : Equiv.Perm (Fin l)) :
      WeakDDHeckeLevelRel R r l (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.x σ))
        (FreeAlgebra.ι R (.x (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩ * σ)))
  | x_mul_s (i : Fin (r - 1)) (hi : i.val + 1 < l) (σ : Equiv.Perm (Fin l)) :
      WeakDDHeckeLevelRel R r l (FreeAlgebra.ι R (.x σ) * FreeAlgebra.ι R (.s i))
        (FreeAlgebra.ι R (.x (σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩)))
  | s_comm_x (i : Fin (r - 1)) (hi : l ≤ i.val) (σ : Equiv.Perm (Fin l)) :
      WeakDDHeckeLevelRel R r l (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.x σ))
        (FreeAlgebra.ι R (.x σ) * FreeAlgebra.ι R (.s i))

/-- The level-`l` weak degenerate double Hecke algebra `\underline{\mathcal{H}}_r^l` over `R`. -/
abbrev WeakDDHeckeLevel (R : Type*) [CommSemiring R] (r l : ℕ) : Type _ :=
  RingQuot (WeakDDHeckeLevelRel R r l)

variable (R : Type*) [CommSemiring R]

/-- Adjacent transposition generator `s_i` in `WeakDDHeckeLevel R r l`. -/
def weakDDHeckeLevelS (r l : ℕ) (i : Fin (r - 1)) : WeakDDHeckeLevel R r l :=
  RingQuot.mkAlgHom R (WeakDDHeckeLevelRel R r l) (FreeAlgebra.ι R (.s i))

/-- Definitional equation for `weakDDHeckeLevelS`. -/
theorem weakDDHeckeLevelS_def (r l : ℕ) (i : Fin (r - 1)) :
    weakDDHeckeLevelS R r l i =
      RingQuot.mkAlgHom R (WeakDDHeckeLevelRel R r l) (FreeAlgebra.ι R (.s i)) := by rfl

/-- Prefix permutation generator `x_σ` in `WeakDDHeckeLevel R r l`. -/
def weakDDHeckeLevelX (r l : ℕ) (σ : Equiv.Perm (Fin l)) : WeakDDHeckeLevel R r l :=
  RingQuot.mkAlgHom R (WeakDDHeckeLevelRel R r l) (FreeAlgebra.ι R (.x σ))

/-- Definitional equation for `weakDDHeckeLevelX`. -/
theorem weakDDHeckeLevelX_def (r l : ℕ) (σ : Equiv.Perm (Fin l)) :
    weakDDHeckeLevelX R r l σ =
      RingQuot.mkAlgHom R (WeakDDHeckeLevelRel R r l) (FreeAlgebra.ι R (.x σ)) := by rfl

/-- Quadratic relation `s_i * s_i = 1` in `WeakDDHeckeLevel R r l`. -/
theorem weakDDHeckeLevelS_mul_self (r l : ℕ) (i : Fin (r - 1)) :
    weakDDHeckeLevelS R r l i * weakDDHeckeLevelS R r l i = 1 := by
  rw [weakDDHeckeLevelS_def, ← map_mul, ← map_one (RingQuot.mkAlgHom R _)]
  exact RingQuot.mkAlgHom_rel R (.s_sq i)

/-- Far commutation relation for `s_i` and `s_j` in `WeakDDHeckeLevel R r l`. -/
theorem weakDDHeckeLevelS_comm {r l : ℕ} {i j : Fin (r - 1)} (h : 1 < Nat.dist i.val j.val) :
    weakDDHeckeLevelS R r l i * weakDDHeckeLevelS R r l j =
      weakDDHeckeLevelS R r l j * weakDDHeckeLevelS R r l i := by
  rw [weakDDHeckeLevelS_def, weakDDHeckeLevelS_def, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.s_comm i j h)

/-- Braid relation for `s_i` and `s_j` in `WeakDDHeckeLevel R r l`. -/
theorem weakDDHeckeLevelS_braid {r l : ℕ} {i j : Fin (r - 1)} (h : Nat.dist i.val j.val = 1) :
    weakDDHeckeLevelS R r l i * weakDDHeckeLevelS R r l j * weakDDHeckeLevelS R r l i =
      weakDDHeckeLevelS R r l j * weakDDHeckeLevelS R r l i * weakDDHeckeLevelS R r l j := by
  rw [weakDDHeckeLevelS_def, weakDDHeckeLevelS_def, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.s_braid i j h)

/-- Multiplication relation `x_σ * x_μ = x_{σ * μ}` in `WeakDDHeckeLevel R r l`. -/
theorem weakDDHeckeLevelX_mul (r l : ℕ) (σ μ : Equiv.Perm (Fin l)) :
    weakDDHeckeLevelX R r l σ * weakDDHeckeLevelX R r l μ = weakDDHeckeLevelX R r l (σ * μ) := by
  rw [weakDDHeckeLevelX_def, weakDDHeckeLevelX_def, weakDDHeckeLevelX_def, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.x_mul σ μ)

/-- Left absorption relation `s_i * x_σ = x_{s_i * σ}` for `i + 1 < l`. -/
theorem weakDDHeckeLevelS_mul_X {r l : ℕ} (i : Fin (r - 1)) (hi : i.val + 1 < l)
    (σ : Equiv.Perm (Fin l)) :
    weakDDHeckeLevelS R r l i * weakDDHeckeLevelX R r l σ =
      weakDDHeckeLevelX R r l (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩ * σ) := by
  rw [weakDDHeckeLevelS_def, weakDDHeckeLevelX_def, weakDDHeckeLevelX_def, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.s_mul_x i hi σ)

/-- Right absorption relation `x_σ * s_i = x_{σ * s_i}` for `i + 1 < l`. -/
theorem weakDDHeckeLevelX_mul_S {r l : ℕ} (i : Fin (r - 1)) (hi : i.val + 1 < l)
    (σ : Equiv.Perm (Fin l)) :
    weakDDHeckeLevelX R r l σ * weakDDHeckeLevelS R r l i =
      weakDDHeckeLevelX R r l (σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩) := by
  rw [weakDDHeckeLevelS_def, weakDDHeckeLevelX_def, weakDDHeckeLevelX_def, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.x_mul_s i hi σ)

/-- Commutation relation `s_i * x_σ = x_σ * s_i` for `l ≤ i`. -/
theorem weakDDHeckeLevelS_comm_X {r l : ℕ} (i : Fin (r - 1)) (hi : l ≤ i.val)
    (σ : Equiv.Perm (Fin l)) :
    weakDDHeckeLevelS R r l i * weakDDHeckeLevelX R r l σ =
      weakDDHeckeLevelX R r l σ * weakDDHeckeLevelS R r l i := by
  rw [weakDDHeckeLevelS_def, weakDDHeckeLevelX_def, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.s_comm_x i hi σ)

section LevelLift

variable {R} {A : Type*} [Semiring A] [Algebra R A] {r l : ℕ}
variable (fs : Fin (r - 1) → A) (fx : Equiv.Perm (Fin l) → A)
variable (hs_sq : ∀ i, fs i * fs i = 1)
variable (hs_comm : ∀ i j, 1 < Nat.dist i.val j.val → fs i * fs j = fs j * fs i)
variable (hs_braid : ∀ i j, Nat.dist i.val j.val = 1 → fs i * fs j * fs i = fs j * fs i * fs j)
variable (hx_mul : ∀ σ μ, fx σ * fx μ = fx (σ * μ))
variable (hs_mul_x : ∀ (i : Fin (r - 1)) (hi : i.val + 1 < l) (σ : Equiv.Perm (Fin l)),
  fs i * fx σ = fx (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩ * σ))
variable (hx_mul_s : ∀ (i : Fin (r - 1)) (hi : i.val + 1 < l) (σ : Equiv.Perm (Fin l)),
  fx σ * fs i = fx (σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩))
variable (hs_comm_x : ∀ (i : Fin (r - 1)), l ≤ i.val →
  ∀ σ : Equiv.Perm (Fin l), fs i * fx σ = fx σ * fs i)

/-- Universal property of `WeakDDHeckeLevel R r l`. -/
noncomputable def weakDDHeckeLevelLift : WeakDDHeckeLevel R r l →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun g : WeakDDHeckeLevelGen r l ↦
      match g with | .s i => fs i | .x σ => fx σ), by
      intro _ _ hab; cases hab with
      | s_sq i => simpa using hs_sq i | s_comm i j h => simpa using hs_comm i j h
      | s_braid i j h => simpa using hs_braid i j h | x_mul σ μ => simpa using hx_mul σ μ
      | s_mul_x i hi σ => simpa using hs_mul_x i hi σ
      | x_mul_s i hi σ => simpa using hx_mul_s i hi σ
      | s_comm_x i hi σ => simpa using hs_comm_x i hi σ⟩

/-- Evaluation of `weakDDHeckeLevelLift` on `weakDDHeckeLevelS`. -/
@[simp] theorem weakDDHeckeLevelLift_S (i : Fin (r - 1)) :
    weakDDHeckeLevelLift fs fx hs_sq hs_comm hs_braid hx_mul hs_mul_x hx_mul_s hs_comm_x
      (weakDDHeckeLevelS R r l i) = fs i := by
  rw [weakDDHeckeLevelS_def, weakDDHeckeLevelLift, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- Evaluation of `weakDDHeckeLevelLift` on `weakDDHeckeLevelX`. -/
@[simp] theorem weakDDHeckeLevelLift_X (σ : Equiv.Perm (Fin l)) :
    weakDDHeckeLevelLift fs fx hs_sq hs_comm hs_braid hx_mul hs_mul_x hx_mul_s hs_comm_x
      (weakDDHeckeLevelX R r l σ) = fx σ := by
  rw [weakDDHeckeLevelX_def, weakDDHeckeLevelLift, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

end LevelLift

variable {R} in
/-- Induction principle for `WeakDDHeckeLevel R r l`. -/
theorem weakDDHeckeLevel_induction {r l : ℕ} {motive : WeakDDHeckeLevel R r l → Prop}
    (halg : ∀ c : R, motive (algebraMap R (WeakDDHeckeLevel R r l) c))
    (hs : ∀ i : Fin (r - 1), motive (weakDDHeckeLevelS R r l i))
    (hx : ∀ σ : Equiv.Perm (Fin l), motive (weakDDHeckeLevelX R r l σ))
    (hmul : ∀ a b, motive a → motive b → motive (a * b))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (a : WeakDDHeckeLevel R r l) : motive a := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective R (WeakDDHeckeLevelRel R r l) a
  induction u using FreeAlgebra.induction with
  | grade0 c => simpa only [AlgHom.commutes] using halg c
  | grade1 g => cases g with | s i => exact hs i | x σ => exact hx σ
  | mul u v hu hv => simpa only [map_mul] using hmul _ _ hu hv
  | add u v hu hv => simpa only [map_add] using hadd _ _ hu hv

end WeakDDHeckeLevel

/-! ### Full weak degenerate double Hecke algebra -/

section WeakDDHecke

/-- Generators of the weak degenerate double Hecke algebra `\underline{\mathcal{H}}_r`. -/
inductive WeakDDHeckeGen (r : ℕ) : Type
  | s (i : Fin (r - 1))
  | x (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1))

/-- Defining relations of the weak degenerate double Hecke algebra `\underline{\mathcal{H}}_r`. -/
inductive WeakDDHeckeRel (R : Type*) [CommSemiring R] (r : ℕ) :
    FreeAlgebra R (WeakDDHeckeGen r) → FreeAlgebra R (WeakDDHeckeGen r) → Prop
  | s_sq (i : Fin (r - 1)) :
      WeakDDHeckeRel R r (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.s i)) 1
  | s_comm (i j : Fin (r - 1)) (h : 1 < Nat.dist i.val j.val) :
      WeakDDHeckeRel R r (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.s j))
        (FreeAlgebra.ι R (.s j) * FreeAlgebra.ι R (.s i))
  | s_braid (i j : Fin (r - 1)) (h : Nat.dist i.val j.val = 1) :
      WeakDDHeckeRel R r
        (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.s j) * FreeAlgebra.ι R (.s i))
        (FreeAlgebra.ι R (.s j) * FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.s j))
  | x_mul (l : Fin (r + 1)) (σ μ : Equiv.Perm (Fin l.1)) :
      WeakDDHeckeRel R r (FreeAlgebra.ι R (.x l σ) * FreeAlgebra.ι R (.x l μ))
        (FreeAlgebra.ι R (.x l (σ * μ)))
  | s_mul_x (l : Fin (r + 1)) (i : Fin (r - 1)) (hi : i.val + 1 < l.1)
      (σ : Equiv.Perm (Fin l.1)) :
      WeakDDHeckeRel R r (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.x l σ))
        (FreeAlgebra.ι R (.x l (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩ * σ)))
  | x_mul_s (l : Fin (r + 1)) (i : Fin (r - 1)) (hi : i.val + 1 < l.1)
      (σ : Equiv.Perm (Fin l.1)) :
      WeakDDHeckeRel R r (FreeAlgebra.ι R (.x l σ) * FreeAlgebra.ι R (.s i))
        (FreeAlgebra.ι R (.x l (σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩)))
  | s_comm_x (l : Fin (r + 1)) (i : Fin (r - 1)) (hi : l.1 ≤ i.val) (σ : Equiv.Perm (Fin l.1)) :
      WeakDDHeckeRel R r (FreeAlgebra.ι R (.s i) * FreeAlgebra.ι R (.x l σ))
        (FreeAlgebra.ι R (.x l σ) * FreeAlgebra.ι R (.s i))
  | x_orth (l k : Fin (r + 1)) (hlk : l ≠ k) (δ : Equiv.Perm (Fin l.1))
      (γ : Equiv.Perm (Fin k.1)) :
      WeakDDHeckeRel R r (FreeAlgebra.ι R (.x l δ) * FreeAlgebra.ι R (.x k γ)) 0

/-- The weak degenerate double Hecke algebra `\underline{\mathcal{H}}_r` over `R`. -/
abbrev WeakDDHecke (R : Type*) [CommSemiring R] (r : ℕ) : Type _ :=
  RingQuot (WeakDDHeckeRel R r)

variable (R : Type*) [CommSemiring R]

/-- Adjacent transposition generator `s_i` in `WeakDDHecke R r`. -/
def weakDDHeckeS (r : ℕ) (i : Fin (r - 1)) : WeakDDHecke R r :=
  RingQuot.mkAlgHom R (WeakDDHeckeRel R r) (FreeAlgebra.ι R (.s i))

/-- Definitional equation for `weakDDHeckeS`. -/
theorem weakDDHeckeS_def (r : ℕ) (i : Fin (r - 1)) :
    weakDDHeckeS R r i = RingQuot.mkAlgHom R (WeakDDHeckeRel R r) (FreeAlgebra.ι R (.s i)) := by
  rfl

/-- Level-`l` prefix permutation generator `x_σ^{(l)}` in `WeakDDHecke R r`. -/
def weakDDHeckeX (r : ℕ) (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) : WeakDDHecke R r :=
  RingQuot.mkAlgHom R (WeakDDHeckeRel R r) (FreeAlgebra.ι R (.x l σ))

/-- Definitional equation for `weakDDHeckeX`. -/
theorem weakDDHeckeX_def (r : ℕ) (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    weakDDHeckeX R r l σ =
      RingQuot.mkAlgHom R (WeakDDHeckeRel R r) (FreeAlgebra.ι R (.x l σ)) := by rfl

/-- Quadratic relation `s_i * s_i = 1` in `WeakDDHecke R r`. -/
theorem weakDDHeckeS_mul_self (r : ℕ) (i : Fin (r - 1)) :
    weakDDHeckeS R r i * weakDDHeckeS R r i = 1 := by
  rw [weakDDHeckeS_def, ← map_mul, ← map_one (RingQuot.mkAlgHom R _)]
  exact RingQuot.mkAlgHom_rel R (.s_sq i)

/-- Far commutation relation for `s_i` and `s_j` in `WeakDDHecke R r`. -/
theorem weakDDHeckeS_comm {r : ℕ} {i j : Fin (r - 1)} (h : 1 < Nat.dist i.val j.val) :
    weakDDHeckeS R r i * weakDDHeckeS R r j = weakDDHeckeS R r j * weakDDHeckeS R r i := by
  rw [weakDDHeckeS_def, weakDDHeckeS_def, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.s_comm i j h)

/-- Braid relation for `s_i` and `s_j` in `WeakDDHecke R r`. -/
theorem weakDDHeckeS_braid {r : ℕ} {i j : Fin (r - 1)} (h : Nat.dist i.val j.val = 1) :
    weakDDHeckeS R r i * weakDDHeckeS R r j * weakDDHeckeS R r i =
      weakDDHeckeS R r j * weakDDHeckeS R r i * weakDDHeckeS R r j := by
  rw [weakDDHeckeS_def, weakDDHeckeS_def, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.s_braid i j h)

/-- Multiplication relation `x_σ^{(l)} * x_μ^{(l)} = x_{σ * μ}^{(l)}` in `WeakDDHecke R r`. -/
theorem weakDDHeckeX_mul {r : ℕ} (l : Fin (r + 1)) (σ μ : Equiv.Perm (Fin l.1)) :
    weakDDHeckeX R r l σ * weakDDHeckeX R r l μ = weakDDHeckeX R r l (σ * μ) := by
  rw [weakDDHeckeX_def, weakDDHeckeX_def, weakDDHeckeX_def, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.x_mul l σ μ)

/-- Left absorption relation `s_i * x_σ^{(l)} = x_{s_i * σ}^{(l)}` for `i + 1 < l`. -/
theorem weakDDHeckeS_mul_X {r : ℕ} (l : Fin (r + 1)) (i : Fin (r - 1)) (hi : i.val + 1 < l.1)
    (σ : Equiv.Perm (Fin l.1)) :
    weakDDHeckeS R r i * weakDDHeckeX R r l σ =
      weakDDHeckeX R r l (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩ * σ) := by
  rw [weakDDHeckeS_def, weakDDHeckeX_def, weakDDHeckeX_def, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.s_mul_x l i hi σ)

/-- Right absorption relation `x_σ^{(l)} * s_i = x_{σ * s_i}^{(l)}` for `i + 1 < l`. -/
theorem weakDDHeckeX_mul_S {r : ℕ} (l : Fin (r + 1)) (i : Fin (r - 1)) (hi : i.val + 1 < l.1)
    (σ : Equiv.Perm (Fin l.1)) :
    weakDDHeckeX R r l σ * weakDDHeckeS R r i =
      weakDDHeckeX R r l (σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩) := by
  rw [weakDDHeckeS_def, weakDDHeckeX_def, weakDDHeckeX_def, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.x_mul_s l i hi σ)

/-- Commutation relation `s_i * x_σ^{(l)} = x_σ^{(l)} * s_i` for `l ≤ i`. -/
theorem weakDDHeckeS_comm_X {r : ℕ} (l : Fin (r + 1)) (i : Fin (r - 1)) (hi : l.1 ≤ i.val)
    (σ : Equiv.Perm (Fin l.1)) :
    weakDDHeckeS R r i * weakDDHeckeX R r l σ = weakDDHeckeX R r l σ * weakDDHeckeS R r i := by
  rw [weakDDHeckeS_def, weakDDHeckeX_def, ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.s_comm_x l i hi σ)

/-- Orthogonality relation `x_δ^{(l)} * x_γ^{(k)} = 0` for `l ≠ k`. -/
theorem weakDDHeckeX_mul_of_ne {r : ℕ} {l k : Fin (r + 1)} (hlk : l ≠ k)
    (δ : Equiv.Perm (Fin l.1)) (γ : Equiv.Perm (Fin k.1)) :
    weakDDHeckeX R r l δ * weakDDHeckeX R r k γ = 0 := by
  rw [weakDDHeckeX_def, weakDDHeckeX_def, ← map_mul, ← map_zero (RingQuot.mkAlgHom R _)]
  exact RingQuot.mkAlgHom_rel R (.x_orth l k hlk δ γ)

section FullLift

variable {R} {A : Type*} [Semiring A] [Algebra R A] {r : ℕ}
variable (fs : Fin (r - 1) → A) (fx : (l : Fin (r + 1)) → Equiv.Perm (Fin l.1) → A)
variable (hs_sq : ∀ i, fs i * fs i = 1)
variable (hs_comm : ∀ i j, 1 < Nat.dist i.val j.val → fs i * fs j = fs j * fs i)
variable (hs_braid : ∀ i j, Nat.dist i.val j.val = 1 → fs i * fs j * fs i = fs j * fs i * fs j)
variable (hx_mul : ∀ (l : Fin (r + 1)) (σ μ : Equiv.Perm (Fin l.1)),
  fx l σ * fx l μ = fx l (σ * μ))
variable (hs_mul_x : ∀ (l : Fin (r + 1)) (i : Fin (r - 1)) (hi : i.val + 1 < l.1)
  (σ : Equiv.Perm (Fin l.1)),
  fs i * fx l σ = fx l (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩ * σ))
variable (hx_mul_s : ∀ (l : Fin (r + 1)) (i : Fin (r - 1)) (hi : i.val + 1 < l.1)
  (σ : Equiv.Perm (Fin l.1)),
  fx l σ * fs i = fx l (σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩))
variable (hs_comm_x : ∀ (l : Fin (r + 1)) (i : Fin (r - 1)), l.1 ≤ i.val →
  ∀ σ : Equiv.Perm (Fin l.1), fs i * fx l σ = fx l σ * fs i)
variable (hx_orth : ∀ (l k : Fin (r + 1)), l ≠ k → ∀ (δ : Equiv.Perm (Fin l.1))
  (γ : Equiv.Perm (Fin k.1)), fx l δ * fx k γ = 0)

/-- Universal property of `WeakDDHecke R r`. -/
noncomputable def weakDDHeckeLift : WeakDDHecke R r →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun g : WeakDDHeckeGen r ↦
      match g with | .s i => fs i | .x l σ => fx l σ), by
      intro _ _ hab; cases hab with
      | s_sq i => simpa using hs_sq i | s_comm i j h => simpa using hs_comm i j h
      | s_braid i j h => simpa using hs_braid i j h | x_mul l σ μ => simpa using hx_mul l σ μ
      | s_mul_x l i hi σ => simpa using hs_mul_x l i hi σ
      | x_mul_s l i hi σ => simpa using hx_mul_s l i hi σ
      | s_comm_x l i hi σ => simpa using hs_comm_x l i hi σ
      | x_orth l k hlk δ γ => simpa using hx_orth l k hlk δ γ⟩

/-- Evaluation of `weakDDHeckeLift` on `weakDDHeckeS`. -/
@[simp] theorem weakDDHeckeLift_S (i : Fin (r - 1)) :
    weakDDHeckeLift fs fx hs_sq hs_comm hs_braid hx_mul hs_mul_x hx_mul_s hs_comm_x hx_orth
      (weakDDHeckeS R r i) = fs i := by
  rw [weakDDHeckeS_def, weakDDHeckeLift, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- Evaluation of `weakDDHeckeLift` on `weakDDHeckeX`. -/
@[simp] theorem weakDDHeckeLift_X (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    weakDDHeckeLift fs fx hs_sq hs_comm hs_braid hx_mul hs_mul_x hx_mul_s hs_comm_x hx_orth
      (weakDDHeckeX R r l σ) = fx l σ := by
  rw [weakDDHeckeX_def, weakDDHeckeLift, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

end FullLift

variable {R} in
/-- Induction principle for `WeakDDHecke R r`. -/
theorem weakDDHecke_induction {r : ℕ} {motive : WeakDDHecke R r → Prop}
    (halg : ∀ c : R, motive (algebraMap R (WeakDDHecke R r) c))
    (hs : ∀ i : Fin (r - 1), motive (weakDDHeckeS R r i))
    (hx : ∀ (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)), motive (weakDDHeckeX R r l σ))
    (hmul : ∀ a b, motive a → motive b → motive (a * b))
    (hadd : ∀ a b, motive a → motive b → motive (a + b)) (a : WeakDDHecke R r) : motive a := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective R (WeakDDHeckeRel R r) a
  induction u using FreeAlgebra.induction with
  | grade0 c => simpa only [AlgHom.commutes] using halg c
  | grade1 g => cases g with | s i => exact hs i | x l σ => exact hx l σ
  | mul u v hu hv => simpa only [map_mul] using hmul _ _ hu hv
  | add u v hu hv => simpa only [map_add] using hadd _ _ hu hv

/-- Canonical algebra homomorphism `WeakDDHeckeLevel R r l →ₐ[R] WeakDDHecke R r` for `l ≤ r`. -/
noncomputable def weakDDHeckeLevelToWeakDDHecke {r l : ℕ} (hl : l ≤ r) :
    WeakDDHeckeLevel R r l →ₐ[R] WeakDDHecke R r :=
  weakDDHeckeLevelLift (weakDDHeckeS R r) (weakDDHeckeX R r ⟨l, Nat.lt_succ_of_le hl⟩)
    (weakDDHeckeS_mul_self R r) (fun _ _ h ↦ weakDDHeckeS_comm R h)
    (fun _ _ h ↦ weakDDHeckeS_braid R h) (weakDDHeckeX_mul R ⟨l, Nat.lt_succ_of_le hl⟩)
    (weakDDHeckeS_mul_X R ⟨l, Nat.lt_succ_of_le hl⟩)
    (weakDDHeckeX_mul_S R ⟨l, Nat.lt_succ_of_le hl⟩)
    (weakDDHeckeS_comm_X R ⟨l, Nat.lt_succ_of_le hl⟩)

/-- Canonical algebra projection `WeakDDHecke R r →ₐ[R] WeakDDHeckeLevel R r l.1` sending
`x^{(k)}` to `0` for `k ≠ l`. -/
noncomputable def weakDDHeckeToLevel {r : ℕ} (l : Fin (r + 1)) :
    WeakDDHecke R r →ₐ[R] WeakDDHeckeLevel R r l.1 :=
  weakDDHeckeLift (weakDDHeckeLevelS R r l.1)
    (fun k σ ↦ if h : k = l then weakDDHeckeLevelX R r l.1 (h ▸ σ) else 0)
    (weakDDHeckeLevelS_mul_self R r l.1) (fun _ _ h ↦ weakDDHeckeLevelS_comm R h)
    (fun _ _ h ↦ weakDDHeckeLevelS_braid R h)
    (fun k σ μ ↦ by by_cases h : k = l <;> [subst h; skip] <;> simp [*, weakDDHeckeLevelX_mul])
    (fun k i hi σ ↦ by
      by_cases h : k = l <;> [subst h; skip] <;> simp [*, weakDDHeckeLevelS_mul_X])
    (fun k i hi σ ↦ by
      by_cases h : k = l <;> [subst h; skip] <;> simp [*, weakDDHeckeLevelX_mul_S])
    (fun k i hi σ ↦ by
      by_cases h : k = l <;> [subst h; skip] <;> simp [*, weakDDHeckeLevelS_comm_X])
    (fun k₁ k₂ hne δ γ ↦ by
      by_cases h₁ : k₁ = l
      · simp [h₁, show k₂ ≠ l from fun h ↦ hne (h₁.trans h.symm)]
      · simp [h₁])

end WeakDDHecke

/-! ### Prefix-support permutation operators and representations -/

section Representations

private def algHomFromOp {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] Bᵐᵒᵖ) : Aᵐᵒᵖ →ₐ[R] B where
  toFun a := MulOpposite.unop (φ (MulOpposite.unop a))
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' c := by
    change MulOpposite.unop (φ (algebraMap R A c)) = algebraMap R B c
    rw [φ.commutes]; rfl

private theorem stdIsOdd_eq_enhIsOdd_comp_incl (m n : ℕ) (vOdd : Bool) :
    (fun a : StdIdx m n ↦ enhIsOdd m n vOdd (inclStdIdx m n a)) = stdIsOdd m n :=
  funext (enhIsOdd_inclStdIdx m n vOdd)

private theorem exists_enhIndexOf_of_support_eq (m n : ℕ) {r l : ℕ} {I : Finset (Fin r)}
    (hI : I.card = l) {j : Fin r → EnhIdx m n} (hj : enhSupport m n j = I) :
    ∃ i : Fin l → StdIdx m n, j = enhIndexOf m n I hI i := by
  refine ⟨fun k ↦ enhRestrict m n j (Fin.cast ((congr_arg Finset.card hj).trans hI).symm k), ?_⟩
  have hgen : ∀ (J : Finset (Fin r)) (hJ : J = I) (f : Fin J.card → StdIdx m n),
      enhIndexOf m n J rfl f =
        enhIndexOf m n I hI
          (fun k ↦ f (Fin.cast ((congr_arg Finset.card hJ).trans hI).symm k)) := by
    rintro J rfl f; subst hI; rfl
  exact (enhIndexOf_enhSupport_enhRestrict m n j).symm.trans
    (hgen (enhSupport m n j) hj (enhRestrict m n j))

variable (R : Type*) [CommRing R]

private noncomputable def prefixProj (m n r l : ℕ) :
    TensorPower R r (EnhIdx m n → R) →ₗ[R] enhSubspaceI R m n r (prefixFinset r l) :=
  (enhSubspaceIProj R m n r (prefixFinset r l)).codRestrict
    (enhSubspaceI R m n r (prefixFinset r l)) (enhSubspaceIProj_mem R m n r (prefixFinset r l))

/-- The prefix-support permutation operator `x_σ^{\underline{l}}` acting as `permOp σ` on
`\underline{V}_{\underline{l}}^{\otimes r}` and `0` on all other support summands. -/
noncomputable def enhXOp (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) : Module.End R (TensorPower R r (EnhIdx m n → R)) :=
  (enhSubspaceI R m n r (prefixFinset r l)).subtype.comp
    ((enhSubspacePrefixEquiv R m n hl).toLinearMap.comp
      ((SchurSuperalgebra.permOp R (fun a ↦ enhIsOdd m n vOdd (inclStdIdx m n a)) σ).comp
        ((enhSubspacePrefixEquiv R m n hl).symm.toLinearMap.comp (prefixProj R m n r l))))

/-- `enhXOp` intertwines `enhSubspacePrefixEquiv` with `SchurSuperalgebra.permOp` on
`V^{\otimes l}`. -/
@[simp] theorem enhXOp_apply_enhSubspacePrefixEquiv (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) (x : TensorPower R l (StdIdx m n → R)) :
    enhXOp R m n vOdd hl σ (enhSubspacePrefixEquiv R m n hl x :
        TensorPower R r (EnhIdx m n → R)) =
      (enhSubspacePrefixEquiv R m n hl (SchurSuperalgebra.permOp R (stdIsOdd m n) σ x) :
        TensorPower R r (EnhIdx m n → R)) := by
  have hproj : prefixProj R m n r l (enhSubspacePrefixEquiv R m n hl x :
      TensorPower R r (EnhIdx m n → R)) = enhSubspacePrefixEquiv R m n hl x :=
    Subtype.ext (enhSubspaceIProj_eq_self_of_mem R m n r (enhSubspacePrefixEquiv R m n hl x).2)
  change (enhSubspacePrefixEquiv R m n hl
    (SchurSuperalgebra.permOp R (fun a ↦ enhIsOdd m n vOdd (inclStdIdx m n a)) σ
      ((enhSubspacePrefixEquiv R m n hl).symm
        (prefixProj R m n r l (enhSubspacePrefixEquiv R m n hl x :
          TensorPower R r (EnhIdx m n → R))))) : TensorPower R r (EnhIdx m n → R)) = _
  rw [hproj, LinearEquiv.symm_apply_apply, stdIsOdd_eq_enhIsOdd_comp_incl]

/-- Action of `enhXOp` on a prefix enhanced basis vector `v_{i, \underline{l}}`. -/
@[simp] theorem enhXOp_apply_enhBasisVec_prefix (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) (i : Fin l → StdIdx m n) :
    enhXOp R m n vOdd hl σ (enhBasisVec R m n (prefixFinset r l) (card_prefixFinset hl) i) =
      (SchurSuperalgebra.superInvSign (stdIsOdd m n) i σ : R) •
        enhBasisVec R m n (prefixFinset r l) (card_prefixFinset hl) (i ∘ σ) := by
  rw [← enhSubspacePrefixEquiv_stdTensorBasis R m n hl i, enhXOp_apply_enhSubspacePrefixEquiv,
    stdTensorBasis_eq_tensorBasis, SchurSuperalgebra.permOp_apply_basis,
    ← stdTensorBasis_eq_tensorBasis, map_smul, Submodule.coe_smul,
    enhSubspacePrefixEquiv_stdTensorBasis]

/-- `enhXOp` annihilates every basis vector whose support differs from `prefixFinset r l`. -/
theorem enhXOp_apply_enhBasisVec_of_ne (m n : ℕ) (vOdd : Bool) {r l k : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) {I : Finset (Fin r)} (hI : I.card = k) (hne : I ≠ prefixFinset r l)
    (i : Fin k → StdIdx m n) :
    enhXOp R m n vOdd hl σ (enhBasisVec R m n I hI i) = 0 := by
  have hproj : prefixProj R m n r l (enhBasisVec R m n I hI i) = 0 := by
    apply Subtype.ext; rw [prefixProj, LinearMap.codRestrict_apply, enhSubspaceIProj_enhBasisVec]
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  change ((enhSubspaceI R m n r (prefixFinset r l)).subtype (enhSubspacePrefixEquiv R m n hl
    (SchurSuperalgebra.permOp R (fun a ↦ enhIsOdd m n vOdd (inclStdIdx m n a)) σ
      ((enhSubspacePrefixEquiv R m n hl).symm
        (prefixProj R m n r l (enhBasisVec R m n I hI i)))))) = 0
  rw [hproj, map_zero, map_zero, map_zero, map_zero]

/-- `enhXOp` annihilates any enhanced tensor basis vector whose support is not `prefixFinset r l`.
-/
theorem enhXOp_apply_enhTensorBasis_of_ne (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) {j : Fin r → EnhIdx m n} (hj : enhSupport m n j ≠ prefixFinset r l) :
    enhXOp R m n vOdd hl σ (enhTensorBasis R m n r j) = 0 := by
  have hvec : enhTensorBasis R m n r j =
      enhBasisVec R m n (enhSupport m n j) rfl (enhRestrict m n j) := by
    rw [enhBasisVec_def, enhIndexOf_enhSupport_enhRestrict]
  rw [hvec]; exact enhXOp_apply_enhBasisVec_of_ne R m n vOdd hl σ rfl hj (enhRestrict m n j)

/-- `enhXOp` at the identity permutation is the support projection onto `prefixFinset r l`. -/
@[simp] theorem enhXOp_one (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r) :
    enhXOp R m n vOdd hl 1 = enhSubspaceIProj R m n r (prefixFinset r l) := by
  apply LinearMap.ext; intro x
  change ((enhSubspacePrefixEquiv R m n hl
    (SchurSuperalgebra.permOp R (fun a ↦ enhIsOdd m n vOdd (inclStdIdx m n a)) 1
      ((enhSubspacePrefixEquiv R m n hl).symm (prefixProj R m n r l x)))) :
      TensorPower R r (EnhIdx m n → R)) = _
  rw [SchurSuperalgebra.permOp_one, one_apply_eq_self, LinearEquiv.apply_symm_apply]; rfl

/-- Right-action composition law for `enhXOp`: `x_μ * x_σ = x_{σ * μ}`. -/
theorem enhXOp_mul (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ μ : Equiv.Perm (Fin l)) :
    enhXOp R m n vOdd hl μ * enhXOp R m n vOdd hl σ = enhXOp R m n vOdd hl (σ * μ) := by
  apply (enhTensorBasis R m n r).ext; intro j; rw [mul_apply_eq_comp]
  by_cases hj : enhSupport m n j = prefixFinset r l
  · obtain ⟨i, rfl⟩ := exists_enhIndexOf_of_support_eq m n (card_prefixFinset hl) hj
    rw [← enhBasisVec_def, enhXOp_apply_enhBasisVec_prefix, map_smul,
      enhXOp_apply_enhBasisVec_prefix, enhXOp_apply_enhBasisVec_prefix, smul_smul,
      ← Int.cast_mul, ← SchurSuperalgebra.superInvSign_mul]; rfl
  · rw [enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ hj, map_zero,
      enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl (σ * μ) hj]

/-- Operators `enhXOp` at distinct levels multiply to `0`. -/
theorem enhXOp_mul_of_ne (m n : ℕ) (vOdd : Bool) {r l₁ l₂ : ℕ} (hl₁ : l₁ ≤ r) (hl₂ : l₂ ≤ r)
    (hne : l₁ ≠ l₂) (δ : Equiv.Perm (Fin l₁)) (γ : Equiv.Perm (Fin l₂)) :
    enhXOp R m n vOdd hl₂ γ * enhXOp R m n vOdd hl₁ δ = 0 := by
  apply (enhTensorBasis R m n r).ext; intro j; rw [mul_apply_eq_comp, LinearMap.zero_apply]
  by_cases hj : enhSupport m n j = prefixFinset r l₁
  · obtain ⟨i, rfl⟩ := exists_enhIndexOf_of_support_eq m n (card_prefixFinset hl₁) hj
    have hpre : prefixFinset r l₁ ≠ prefixFinset r l₂ := fun heq ↦ hne <| by
      have hc := congr_arg Finset.card heq
      rwa [card_prefixFinset hl₁, card_prefixFinset hl₂] at hc
    rw [← enhBasisVec_def, enhXOp_apply_enhBasisVec_prefix, map_smul,
      enhXOp_apply_enhBasisVec_of_ne R m n vOdd hl₂ γ (card_prefixFinset hl₁) hpre, smul_zero]
  · rw [enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl₁ δ hj, map_zero]

/-- The image of `enhXOp` lies in `enhSubspaceI R m n r (prefixFinset r l)`. -/
theorem enhXOp_mem_enhSubspaceI_prefix (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) (x : TensorPower R r (EnhIdx m n → R)) :
    enhXOp R m n vOdd hl σ x ∈ enhSubspaceI R m n r (prefixFinset r l) :=
  (enhSubspacePrefixEquiv R m n hl _).2

/-- Every `enhXOp` at level `l` maps the enhanced tensor space into `enhSubspaceL R m n r l`. -/
theorem enhXOp_mapsTo_enhSubspaceL (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) (x : TensorPower R r (EnhIdx m n → R)) :
    enhXOp R m n vOdd hl σ x ∈ enhSubspaceL R m n r l := by
  have hle : enhSubspaceI R m n r (prefixFinset r l) ≤ enhSubspaceL R m n r l := by
    rw [enhSubspaceL_eq_iSup_enhSubspaceI]
    exact le_iSup (fun I : {I : Finset (Fin r) // I.card = l} ↦ enhSubspaceI R m n r I.1)
      ⟨prefixFinset r l, card_prefixFinset hl⟩
  exact hle (enhXOp_mem_enhSubspaceI_prefix R m n vOdd hl σ x)

/-- `enhXOp` at level `l` vanishes on `enhSubspaceL R m n r k` for `k ≠ l`. -/
theorem enhXOp_apply_of_mem_enhSubspaceL_ne (m n : ℕ) (vOdd : Bool) {r l k : ℕ} (hl : l ≤ r)
    (hkl : k ≠ l) (σ : Equiv.Perm (Fin l)) {x : TensorPower R r (EnhIdx m n → R)}
    (hx : x ∈ enhSubspaceL R m n r k) :
    enhXOp R m n vOdd hl σ x = 0 := by
  rw [enhSubspaceL_def] at hx
  refine Submodule.span_induction ?_ ?_ (fun _ _ _ _ ha hb ↦ ?_) (fun c _ _ ha ↦ ?_) hx
  · rintro _ ⟨j, hj, rfl⟩
    refine enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ fun heq ↦ hkl ?_
    exact (show (enhSupport m n j).card = k from hj).symm.trans
      (by rw [heq, card_prefixFinset hl])
  · exact map_zero _
  · rw [map_add, ha, hb, add_zero]
  · rw [map_smul, ha, smul_zero]

private theorem enhIndexOf_prefix_apply_of_lt (m n : ℕ) {r l : ℕ} (hl : l ≤ r)
    (t : Fin l → StdIdx m n) (p : Fin r) (hp : p.val < l) :
    enhIndexOf m n (prefixFinset r l) (card_prefixFinset hl) t p =
      inclStdIdx m n (t ⟨p.val, hp⟩) := by
  have hmem : p ∈ prefixFinset r l := (mem_prefixFinset_iff r l p).mpr hp
  rw [enhIndexOf_apply_of_mem m n (prefixFinset r l) (card_prefixFinset hl) t hmem]
  congr 2; exact Fin.ext (orderIsoOfFin_symm_prefixFinset_val hl p hmem)

private theorem tupleParity_enhIndexOf_prefix_comp (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (t : Fin l → StdIdx m n) (σ : Equiv.Perm (Fin l)) :
    SchurSuperalgebra.tupleParity (enhIsOdd m n vOdd)
        (enhIndexOf m n (prefixFinset r l) (card_prefixFinset hl) (t ∘ σ)) =
      SchurSuperalgebra.tupleParity (enhIsOdd m n vOdd)
        (enhIndexOf m n (prefixFinset r l) (card_prefixFinset hl) t) := by
  rw [SchurSuperalgebra.tupleParity_def, SchurSuperalgebra.tupleParity_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin r ↦ p.val < l),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin r ↦ p.val < l)]
  congr 1
  · have hsum : ∀ u : Fin l → StdIdx m n,
        ∑ p ∈ Finset.univ.filter (fun p : Fin r ↦ p.val < l),
          SchurSuperalgebra.elemParity (enhIsOdd m n vOdd)
            (enhIndexOf m n (prefixFinset r l) (card_prefixFinset hl) u p) =
          ∑ k : Fin l, SchurSuperalgebra.elemParity (stdIsOdd m n) (u k) := fun u ↦ by
      refine Finset.sum_bij (fun p hp ↦ (⟨p.val, (Finset.mem_filter.mp hp).2⟩ : Fin l))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ _ p₂ _ h ↦ Fin.ext (congr_arg (fun x : Fin l ↦ x.val) h))
        (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
        (fun p hp ↦ ?_)
      rw [enhIndexOf_prefix_apply_of_lt m n hl u p (Finset.mem_filter.mp hp).2]
      simp [SchurSuperalgebra.elemParity_def]
    rw [hsum (t ∘ σ), hsum t]
    exact Equiv.sum_comp σ (fun k ↦ SchurSuperalgebra.elemParity (stdIsOdd m n) (t k))
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ prefixFinset r l := by
      rw [mem_prefixFinset_iff]; exact (Finset.mem_filter.mp hp).2
    rw [enhIndexOf_apply_of_notMem m n _ _ _ hnot, enhIndexOf_apply_of_notMem m n _ _ _ hnot]

/-- Every `enhXOp` preserves the `ZMod 2`-parity grading of enhanced tensor space. -/
theorem enhXOp_mem_evenEndSubalgebra (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) :
    enhXOp R m n vOdd hl σ ∈
      SchurSuperalgebra.evenEndSubalgebra R
        (SchurSuperalgebra.tensorParitySubmodule R (enhIsOdd m n vOdd) r) := by
  rw [SchurSuperalgebra.mem_evenEndSubalgebra_iff]
  intro p x hx
  rw [SchurSuperalgebra.tensorParitySubmodule_def] at hx
  refine Submodule.span_induction ?_ ?_ (fun _ _ _ _ ha hb ↦ ?_) (fun c _ _ ha ↦ ?_) hx
  · rintro _ ⟨j, rfl, rfl⟩
    rw [← enhTensorBasis_eq_tensorBasis]
    by_cases hj : enhSupport m n j = prefixFinset r l
    · obtain ⟨i, rfl⟩ := exists_enhIndexOf_of_support_eq m n (card_prefixFinset hl) hj
      rw [← enhBasisVec_def, enhXOp_apply_enhBasisVec_prefix]
      refine Submodule.smul_mem _ _ ?_
      rw [enhBasisVec_def, enhTensorBasis_eq_tensorBasis,
        ← tupleParity_enhIndexOf_prefix_comp m n vOdd hl i σ]
      exact SchurSuperalgebra.tensorBasis_mem_tensorParitySubmodule R (enhIsOdd m n vOdd) _
    · rw [enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ hj]; exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · rw [map_add]; exact Submodule.add_mem _ ha hb
  · rw [map_smul]; exact Submodule.smul_mem _ c ha

private theorem adjSwap_mem_prefix_iff_of_lt {r l : ℕ} (i : Fin (r - 1)) (hi : i.val + 1 < l)
    (p : Fin r) : adjSwap r i p ∈ prefixFinset r l ↔ p ∈ prefixFinset r l := by
  simp only [mem_prefixFinset_iff, adjSwap_def, Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private theorem adjSwap_mem_prefix_iff_of_ge {r l : ℕ} (i : Fin (r - 1)) (hi : l ≤ i.val)
    (p : Fin r) : adjSwap r i p ∈ prefixFinset r l ↔ p ∈ prefixFinset r l := by
  simp only [mem_prefixFinset_iff, adjSwap_def, Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private theorem enhIndexOf_prefix_comp_adjSwap_of_lt (m n : ℕ) {r l : ℕ} (hl : l ≤ r)
    (i : Fin (r - 1)) (hi : i.val + 1 < l) (t : Fin l → StdIdx m n) :
    enhIndexOf m n (prefixFinset r l) (card_prefixFinset hl) t ∘ adjSwap r i =
      enhIndexOf m n (prefixFinset r l) (card_prefixFinset hl)
        (t ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩) := by
  funext p; dsimp only [Function.comp_apply]
  by_cases hp : p.val < l
  · have hq : (adjSwap r i p).val < l := (mem_prefixFinset_iff r l _).mp
      ((adjSwap_mem_prefix_iff_of_lt i hi p).mpr ((mem_prefixFinset_iff r l p).mpr hp))
    rw [enhIndexOf_prefix_apply_of_lt m n hl t (adjSwap r i p) hq,
      enhIndexOf_prefix_apply_of_lt m n hl _ p hp]
    congr 2; apply Fin.ext
    simp only [adjSwap_def, Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff]
  · have hnotp : p ∉ prefixFinset r l := by rwa [mem_prefixFinset_iff]
    have hnotq : adjSwap r i p ∉ prefixFinset r l := by rwa [adjSwap_mem_prefix_iff_of_lt i hi p]
    rw [enhIndexOf_apply_of_notMem m n _ _ _ hnotq, enhIndexOf_apply_of_notMem m n _ _ _ hnotp]

private theorem permOp_adjSwap_enhSubspacePrefixEquiv_of_lt (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (hl : l ≤ r) (i : Fin (r - 1)) (hi : i.val + 1 < l) (x : TensorPower R l (StdIdx m n → R)) :
    SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i)
        (enhSubspacePrefixEquiv R m n hl x : TensorPower R r (EnhIdx m n → R)) =
      (enhSubspacePrefixEquiv R m n hl (SchurSuperalgebra.permOp R (stdIsOdd m n)
        (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩) x) :
        TensorPower R r (EnhIdx m n → R)) := by
  have hlin : (SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i)).comp
      ((enhSubspaceI R m n r (prefixFinset r l)).subtype.comp
        (enhSubspacePrefixEquiv R m n hl).toLinearMap) =
      ((enhSubspaceI R m n r (prefixFinset r l)).subtype.comp
        (enhSubspacePrefixEquiv R m n hl).toLinearMap).comp
        (SchurSuperalgebra.permOp R (stdIsOdd m n)
          (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩)) := by
    apply (stdTensorBasis R m n l).ext; intro t
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      enhSubspacePrefixEquiv_stdTensorBasis]
    rw [enhBasisVec_def, enhTensorBasis_eq_tensorBasis, adjSwap_def,
      SchurSuperalgebra.permOp_swap_adj_apply_basis R (enhIsOdd m n vOdd)
        (by omega : i.val + 1 < r),
      ← adjSwap_def, enhIndexOf_prefix_comp_adjSwap_of_lt m n hl i hi t,
      ← enhTensorBasis_eq_tensorBasis, stdTensorBasis_eq_tensorBasis,
      SchurSuperalgebra.permOp_swap_adj_apply_basis R (stdIsOdd m n) hi,
      ← stdTensorBasis_eq_tensorBasis, map_smul, Submodule.coe_smul,
      enhSubspacePrefixEquiv_stdTensorBasis, enhBasisVec_def]
    congr 1
    rw [enhIndexOf_prefix_apply_of_lt m n hl t ⟨i.val, by omega⟩ (by dsimp only; omega),
      enhIndexOf_prefix_apply_of_lt m n hl t ⟨i.val + 1, by omega⟩ hi,
      enhIsOdd_inclStdIdx, enhIsOdd_inclStdIdx]
  exact LinearMap.congr_fun hlin x

private theorem enhSupport_comp_adjSwap_ne_prefix (m n : ℕ) {r l : ℕ} (i : Fin (r - 1))
    {j : Fin r → EnhIdx m n} (hj : enhSupport m n j ≠ prefixFinset r l)
    (hpres : ∀ p : Fin r, adjSwap r i p ∈ prefixFinset r l ↔ p ∈ prefixFinset r l) :
    enhSupport m n (j ∘ adjSwap r i) ≠ prefixFinset r l := fun h ↦ hj <| by
  ext p; have hp := congr_arg (fun S ↦ adjSwap r i p ∈ S) h
  have hinv : adjSwap r i (adjSwap r i p) = p := by
    rw [← Equiv.Perm.mul_apply, adjSwap_mul_self]; rfl
  simpa [mem_enhSupport_comp_perm_iff, hpres p, hinv] using hp

/-- Left absorption identity `enhXOp σ * permOp (adjSwap r i) = enhXOp (s_i * σ)` for
`i + 1 < l`. -/
theorem enhXOp_mul_permOp_adjSwap_of_lt (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (i : Fin (r - 1)) (hi : i.val + 1 < l) (σ : Equiv.Perm (Fin l)) :
    enhXOp R m n vOdd hl σ * SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i) =
      enhXOp R m n vOdd hl (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩ * σ) := by
  apply (enhTensorBasis R m n r).ext; intro j; rw [mul_apply_eq_comp]
  by_cases hj : enhSupport m n j = prefixFinset r l
  · obtain ⟨t, rfl⟩ := exists_enhIndexOf_of_support_eq m n (card_prefixFinset hl) hj
    rw [← enhBasisVec_def, ← enhSubspacePrefixEquiv_stdTensorBasis R m n hl t,
      permOp_adjSwap_enhSubspacePrefixEquiv_of_lt R m n vOdd hl i hi,
      enhXOp_apply_enhSubspacePrefixEquiv, enhXOp_apply_enhSubspacePrefixEquiv,
      ← mul_apply_eq_comp, ← SchurSuperalgebra.permOp_mul]
  · have hj' := enhSupport_comp_adjSwap_ne_prefix m n i hj (adjSwap_mem_prefix_iff_of_lt i hi)
    rw [enhTensorBasis_eq_tensorBasis, SchurSuperalgebra.permOp_apply_basis,
      ← enhTensorBasis_eq_tensorBasis, map_smul,
      enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ hj', smul_zero,
      enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl _ hj]

/-- Right absorption identity `permOp (adjSwap r i) * enhXOp σ = enhXOp (σ * s_i)` for
`i + 1 < l`. -/
theorem permOp_adjSwap_mul_enhXOp_of_lt (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (i : Fin (r - 1)) (hi : i.val + 1 < l) (σ : Equiv.Perm (Fin l)) :
    SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i) * enhXOp R m n vOdd hl σ =
      enhXOp R m n vOdd hl (σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, hi⟩) := by
  apply (enhTensorBasis R m n r).ext; intro j; rw [mul_apply_eq_comp]
  by_cases hj : enhSupport m n j = prefixFinset r l
  · obtain ⟨t, rfl⟩ := exists_enhIndexOf_of_support_eq m n (card_prefixFinset hl) hj
    rw [← enhBasisVec_def, ← enhSubspacePrefixEquiv_stdTensorBasis R m n hl t,
      enhXOp_apply_enhSubspacePrefixEquiv,
      permOp_adjSwap_enhSubspacePrefixEquiv_of_lt R m n vOdd hl i hi,
      enhXOp_apply_enhSubspacePrefixEquiv, ← mul_apply_eq_comp, ← SchurSuperalgebra.permOp_mul]
  · rw [enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ hj, map_zero,
      enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl _ hj]

private theorem permOp_adjSwap_enhBasisVec_prefix_of_ge (m n : ℕ) (vOdd : Bool) {r l : ℕ}
    (hl : l ≤ r) (i : Fin (r - 1)) (hi : l ≤ i.val) (t : Fin l → StdIdx m n) :
    SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i)
        (enhBasisVec R m n (prefixFinset r l) (card_prefixFinset hl) t) =
      (if vOdd = true then (-1 : R) else 1) •
        enhBasisVec R m n (prefixFinset r l) (card_prefixFinset hl) t := by
  have ha : (⟨i.val, by omega⟩ : Fin r) ∉ prefixFinset r l := by
    rw [mem_prefixFinset_iff]; dsimp only; omega
  have hb : (⟨i.val + 1, by omega⟩ : Fin r) ∉ prefixFinset r l := by
    rw [mem_prefixFinset_iff]; dsimp only; omega
  have hja := enhIndexOf_apply_of_notMem m n (prefixFinset r l) (card_prefixFinset hl) t ha
  have hjb := enhIndexOf_apply_of_notMem m n (prefixFinset r l) (card_prefixFinset hl) t hb
  rw [enhBasisVec_def, enhTensorBasis_eq_tensorBasis, adjSwap_def,
    SchurSuperalgebra.permOp_swap_adj_apply_basis R (enhIsOdd m n vOdd)
      (by omega : i.val + 1 < r),
    SchurSuperalgebra.comp_swap_of_eq (hja.trans hjb.symm), hja, hjb,
    enhIsOdd_enhVecIdx, Bool.and_self, ← enhTensorBasis_eq_tensorBasis]

/-- Commutation identity `permOp (adjSwap r i) * enhXOp σ = enhXOp σ * permOp (adjSwap r i)` for
`l ≤ i`, holding for both parities `vOdd`. -/
theorem permOp_adjSwap_comm_enhXOp_of_ge (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (i : Fin (r - 1)) (hi : l ≤ i.val) (σ : Equiv.Perm (Fin l)) :
    SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i) * enhXOp R m n vOdd hl σ =
      enhXOp R m n vOdd hl σ * SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i) := by
  apply (enhTensorBasis R m n r).ext; intro j; rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hj : enhSupport m n j = prefixFinset r l
  · obtain ⟨t, rfl⟩ := exists_enhIndexOf_of_support_eq m n (card_prefixFinset hl) hj
    rw [← enhBasisVec_def, enhXOp_apply_enhBasisVec_prefix, map_smul,
      permOp_adjSwap_enhBasisVec_prefix_of_ge R m n vOdd hl i hi (t ∘ σ),
      permOp_adjSwap_enhBasisVec_prefix_of_ge R m n vOdd hl i hi t,
      map_smul, enhXOp_apply_enhBasisVec_prefix, smul_comm]
  · have hj' := enhSupport_comp_adjSwap_ne_prefix m n i hj (adjSwap_mem_prefix_iff_of_ge i hi)
    rw [enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ hj, map_zero,
      enhTensorBasis_eq_tensorBasis, SchurSuperalgebra.permOp_apply_basis,
      ← enhTensorBasis_eq_tensorBasis, map_smul,
      enhXOp_apply_enhTensorBasis_of_ne R m n vOdd hl σ hj', smul_zero]

/-- Opposite-algebra representation `\Xi : (\underline{\mathcal{H}}_r)^{\mathrm{op}} →ₐ[R]
\mathrm{End}_R(\underline{V}^{\otimes r})`. -/
noncomputable def weakDDHeckeRep (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    (WeakDDHecke R r)ᵐᵒᵖ →ₐ[R] Module.End R (TensorPower R r (EnhIdx m n → R)) :=
  algHomFromOp <| weakDDHeckeLift
    (fun i ↦ MulOpposite.op (SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i)))
    (fun l σ ↦ MulOpposite.op (enhXOp R m n vOdd (Nat.le_of_lt_succ l.2) σ))
    (fun i ↦ MulOpposite.unop_injective <| by
      simp [← SchurSuperalgebra.permOp_mul, SchurSuperalgebra.permOp_one])
    (fun i j h ↦ MulOpposite.unop_injective <| by
      simp [← SchurSuperalgebra.permOp_mul, adjSwap_comm_of_dist_gt_one h])
    (fun i j h ↦ MulOpposite.unop_injective <| by
      simp [← SchurSuperalgebra.permOp_mul, adjSwap_braid_of_dist_eq_one h])
    (fun l σ μ ↦ MulOpposite.unop_injective <| by
      simpa using enhXOp_mul R m n vOdd (Nat.le_of_lt_succ l.2) σ μ)
    (fun l i hi σ ↦ MulOpposite.unop_injective <| by
      simpa using enhXOp_mul_permOp_adjSwap_of_lt R m n vOdd (Nat.le_of_lt_succ l.2) i hi σ)
    (fun l i hi σ ↦ MulOpposite.unop_injective <| by
      simpa using permOp_adjSwap_mul_enhXOp_of_lt R m n vOdd (Nat.le_of_lt_succ l.2) i hi σ)
    (fun l i hi σ ↦ MulOpposite.unop_injective <| by
      simpa using (permOp_adjSwap_comm_enhXOp_of_ge R m n vOdd
        (Nat.le_of_lt_succ l.2) i hi σ).symm)
    (fun l k hlk δ γ ↦ MulOpposite.unop_injective <| by
      simpa using enhXOp_mul_of_ne R m n vOdd (Nat.le_of_lt_succ l.2) (Nat.le_of_lt_succ k.2)
        (fun h ↦ hlk (Fin.ext h)) δ γ)

/-- Action of `weakDDHeckeRep` on `MulOpposite.op (weakDDHeckeS R r i)`. -/
@[simp] theorem weakDDHeckeRep_op_S (m n : ℕ) (vOdd : Bool) (r : ℕ) (i : Fin (r - 1)) :
    weakDDHeckeRep R m n vOdd r (MulOpposite.op (weakDDHeckeS R r i)) =
      SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i) := by
  change MulOpposite.unop (weakDDHeckeLift _ _ _ _ _ _ _ _ _ _ (weakDDHeckeS R r i)) = _
  rw [weakDDHeckeLift_S, MulOpposite.unop_op]

/-- Action of `weakDDHeckeRep` on `MulOpposite.op (weakDDHeckeX R r l σ)`. -/
@[simp] theorem weakDDHeckeRep_op_X (m n : ℕ) (vOdd : Bool) (r : ℕ) (l : Fin (r + 1))
    (σ : Equiv.Perm (Fin l.1)) :
    weakDDHeckeRep R m n vOdd r (MulOpposite.op (weakDDHeckeX R r l σ)) =
      enhXOp R m n vOdd (Nat.le_of_lt_succ l.2) σ := by
  change MulOpposite.unop (weakDDHeckeLift _ _ _ _ _ _ _ _ _ _ (weakDDHeckeX R r l σ)) = _
  rw [weakDDHeckeLift_X, MulOpposite.unop_op]

/-- The image of `weakDDHeckeX R r l σ` under `weakDDHeckeRep` vanishes on
`enhSubspaceL R m n r k` for `k ≠ l.1`. -/
theorem weakDDHeckeRep_op_X_apply_of_mem_enhSubspaceL_ne (m n : ℕ) (vOdd : Bool) {r k : ℕ}
    (l : Fin (r + 1)) (hkl : k ≠ l.1) (σ : Equiv.Perm (Fin l.1))
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceL R m n r k) :
    weakDDHeckeRep R m n vOdd r (MulOpposite.op (weakDDHeckeX R r l σ)) x = 0 := by
  rw [weakDDHeckeRep_op_X]
  exact enhXOp_apply_of_mem_enhSubspaceL_ne R m n vOdd (Nat.le_of_lt_succ l.2) hkl σ hx

/-- Every operator in the image of `weakDDHeckeRep` preserves every level subspace
`enhSubspaceL R m n r l`. -/
theorem weakDDHeckeRep_mapsTo_enhSubspaceL (m n : ℕ) (vOdd : Bool) {r : ℕ} (l : ℕ)
    (a : (WeakDDHecke R r)ᵐᵒᵖ) {x : TensorPower R r (EnhIdx m n → R)}
    (hx : x ∈ enhSubspaceL R m n r l) :
    weakDDHeckeRep R m n vOdd r a x ∈ enhSubspaceL R m n r l := by
  obtain ⟨u, rfl⟩ := MulOpposite.op_surjective a
  induction u using weakDDHecke_induction generalizing x with
  | halg c =>
    rw [show weakDDHeckeRep R m n vOdd r (MulOpposite.op (algebraMap R (WeakDDHecke R r) c)) =
      algebraMap R _ c from (weakDDHeckeRep R m n vOdd r).commutes c]
    exact Submodule.smul_mem _ c hx
  | hs i => rw [weakDDHeckeRep_op_S]; exact permOp_mapsTo_enhSubspaceL R m n vOdd (adjSwap r i) hx
  | hx k σ =>
    rw [weakDDHeckeRep_op_X]
    by_cases hkl : l = k.1
    · subst hkl; exact enhXOp_mapsTo_enhSubspaceL R m n vOdd (Nat.le_of_lt_succ k.2) σ x
    · rw [enhXOp_apply_of_mem_enhSubspaceL_ne R m n vOdd (Nat.le_of_lt_succ k.2) hkl σ hx]
      exact Submodule.zero_mem _
  | hmul _ _ hu hv => rw [MulOpposite.op_mul, map_mul, mul_apply_eq_comp]; exact hv (hu hx)
  | hadd _ _ hu hv =>
    rw [MulOpposite.op_add, map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (hu hx) (hv hx)

/-- Every operator in the image of `weakDDHeckeRep` preserves the `ZMod 2`-parity grading of
enhanced tensor space. -/
theorem weakDDHeckeRep_mem_evenEndSubalgebra (m n : ℕ) (vOdd : Bool) (r : ℕ)
    (a : (WeakDDHecke R r)ᵐᵒᵖ) :
    weakDDHeckeRep R m n vOdd r a ∈
      SchurSuperalgebra.evenEndSubalgebra R
        (SchurSuperalgebra.tensorParitySubmodule R (enhIsOdd m n vOdd) r) := by
  obtain ⟨u, rfl⟩ := MulOpposite.op_surjective a
  induction u using weakDDHecke_induction with
  | halg c =>
    rw [show weakDDHeckeRep R m n vOdd r (MulOpposite.op (algebraMap R (WeakDDHecke R r) c)) =
      algebraMap R _ c from (weakDDHeckeRep R m n vOdd r).commutes c]; exact algebraMap_mem _ c
  | hs i =>
    rw [weakDDHeckeRep_op_S]
    exact SchurSuperalgebra.permOp_mem_evenEndSubalgebra R (enhIsOdd m n vOdd) (adjSwap r i)
  | hx l σ =>
    rw [weakDDHeckeRep_op_X]
    exact enhXOp_mem_evenEndSubalgebra R m n vOdd (Nat.le_of_lt_succ l.2) σ
  | hmul _ _ hu hv => rw [MulOpposite.op_mul, map_mul]; exact mul_mem hv hu
  | hadd _ _ hu hv => rw [MulOpposite.op_add, map_add]; exact add_mem hu hv

/-- Opposite-algebra representation `\Xi_l : (\underline{\mathcal{H}}_r^l)^{\mathrm{op}} →ₐ[R]
\mathrm{End}_R(\underline{V}_l^{\otimes r})`. -/
noncomputable def weakDDHeckeLevelRep (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r) :
    (WeakDDHeckeLevel R r l)ᵐᵒᵖ →ₐ[R] Module.End R (enhSubspaceL R m n r l) where
  toFun a :=
    (weakDDHeckeRep R m n vOdd r
        (MulOpposite.op (weakDDHeckeLevelToWeakDDHecke R hl (MulOpposite.unop a)))).restrict
      fun _ hx ↦ weakDDHeckeRep_mapsTo_enhSubspaceL R m n vOdd l _ hx
  map_one' := by apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext; simp [one_apply_eq_self]
  map_mul' _ _ := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext; simp [mul_apply_eq_comp]
  map_zero' := by apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext; simp
  map_add' _ _ := by apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext; simp
  commutes' c := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    have hc : weakDDHeckeRep R m n vOdd r (MulOpposite.op (weakDDHeckeLevelToWeakDDHecke R hl
        (algebraMap R (WeakDDHeckeLevel R r l) c))) = algebraMap R _ c := by
      rw [(weakDDHeckeLevelToWeakDDHecke R hl).commutes]
      exact (weakDDHeckeRep R m n vOdd r).commutes c
    change weakDDHeckeRep R m n vOdd r (MulOpposite.op (weakDDHeckeLevelToWeakDDHecke R hl
      (algebraMap R (WeakDDHeckeLevel R r l) c))) x = _; rw [hc]; rfl

/-- Action of `weakDDHeckeLevelRep` on `MulOpposite.op (weakDDHeckeLevelS R r l i)`. -/
@[simp] theorem weakDDHeckeLevelRep_op_S (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (i : Fin (r - 1)) :
    weakDDHeckeLevelRep R m n vOdd hl (MulOpposite.op (weakDDHeckeLevelS R r l i)) =
      (SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) (adjSwap r i)).restrict
        (fun _ hx ↦ permOp_mapsTo_enhSubspaceL R m n vOdd (adjSwap r i) hx) := by
  apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
  change weakDDHeckeRep R m n vOdd r
    (MulOpposite.op (weakDDHeckeLevelToWeakDDHecke R hl (weakDDHeckeLevelS R r l i))) x = _
  rw [weakDDHeckeLevelToWeakDDHecke, weakDDHeckeLevelLift_S, weakDDHeckeRep_op_S]; rfl

/-- Action of `weakDDHeckeLevelRep` on `MulOpposite.op (weakDDHeckeLevelX R r l σ)`. -/
@[simp] theorem weakDDHeckeLevelRep_op_X (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) :
    weakDDHeckeLevelRep R m n vOdd hl (MulOpposite.op (weakDDHeckeLevelX R r l σ)) =
      (enhXOp R m n vOdd hl σ).restrict
        (fun _ _ ↦ enhXOp_mapsTo_enhSubspaceL R m n vOdd hl σ _) := by
  apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
  change weakDDHeckeRep R m n vOdd r
    (MulOpposite.op (weakDDHeckeLevelToWeakDDHecke R hl (weakDDHeckeLevelX R r l σ))) x = _
  rw [weakDDHeckeLevelToWeakDDHecke, weakDDHeckeLevelLift_X, weakDDHeckeRep_op_X]; rfl

/-- Every operator in the image of `weakDDHeckeLevelRep` preserves the `ZMod 2`-parity grading
on `enhSubspaceL R m n r l`. -/
theorem weakDDHeckeLevelRep_mem_evenEnd (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (a : (WeakDDHeckeLevel R r l)ᵐᵒᵖ) :
    weakDDHeckeLevelRep R m n vOdd hl a ∈
      SchurSuperalgebra.evenEndSubalgebra R
        (fun p ↦ (SchurSuperalgebra.tensorParitySubmodule R (enhIsOdd m n vOdd) r p).comap
          (enhSubspaceL R m n r l).subtype) := by
  rw [SchurSuperalgebra.mem_evenEndSubalgebra_iff]
  intro p x hx
  exact (SchurSuperalgebra.mem_evenEndSubalgebra_iff.mp
    (weakDDHeckeRep_mem_evenEndSubalgebra R m n vOdd r _)) p x.1 hx

end Representations

/-! ### Image algebras, zero-extension maps, and level decomposition -/

section ImageAlgebras

private noncomputable def levelProj (R : Type*) [CommSemiring R] (m n r l : ℕ) :
    TensorPower R r (EnhIdx m n → R) →ₗ[R] enhSubspaceL R m n r l :=
  (enhSubspaceLProj R m n r l).codRestrict (enhSubspaceL R m n r l)
    (enhSubspaceLProj_mem R m n r l)

/-- Non-unital algebra homomorphism extending an endomorphism of `enhSubspaceL R m n r l` by `0`
on all other summands `enhSubspaceL R m n r k` (`k ≠ l`). -/
noncomputable def extLevelEnd (R : Type*) [CommSemiring R] (m n r l : ℕ) :
    Module.End R (enhSubspaceL R m n r l) →ₙₐ[R]
      Module.End R (TensorPower R r (EnhIdx m n → R)) where
  toFun f := (enhSubspaceL R m n r l).subtype.comp (f.comp (levelProj R m n r l))
  map_zero' := by apply LinearMap.ext; intro x; simp
  map_add' f g := by apply LinearMap.ext; intro x; simp
  map_smul' c f := by apply LinearMap.ext; intro x; simp
  map_mul' f g := by
    apply LinearMap.ext; intro x
    have hproj : levelProj R m n r l (g (levelProj R m n r l x) :
        TensorPower R r (EnhIdx m n → R)) = g (levelProj R m n r l x) :=
      Subtype.ext (enhSubspaceLProj_eq_self_of_mem R m n r l (g _).2)
    rw [mul_apply_eq_comp]
    change (f (g (levelProj R m n r l x)) : TensorPower R r (EnhIdx m n → R)) =
      (f (levelProj R m n r l (g (levelProj R m n r l x) :
        TensorPower R r (EnhIdx m n → R))) : TensorPower R r (EnhIdx m n → R))
    rw [hproj]

/-- `extLevelEnd` agrees with `f` on `enhSubspaceL R m n r l`. -/
@[simp] theorem extLevelEnd_apply_of_mem (R : Type*) [CommSemiring R] (m n r l : ℕ)
    (f : Module.End R (enhSubspaceL R m n r l)) {x : TensorPower R r (EnhIdx m n → R)}
    (hx : x ∈ enhSubspaceL R m n r l) :
    extLevelEnd R m n r l f x = (f ⟨x, hx⟩ : TensorPower R r (EnhIdx m n → R)) := by
  have hproj : levelProj R m n r l x = ⟨x, hx⟩ :=
    Subtype.ext (enhSubspaceLProj_eq_self_of_mem R m n r l hx)
  change (f (levelProj R m n r l x) : TensorPower R r (EnhIdx m n → R)) = _; rw [hproj]

/-- `extLevelEnd` vanishes on `enhSubspaceL R m n r k` for `k ≠ l`. -/
theorem extLevelEnd_apply_of_mem_ne (R : Type*) [CommSemiring R] (m n r : ℕ) {l k : ℕ}
    (hkl : k ≠ l) (f : Module.End R (enhSubspaceL R m n r l))
    {x : TensorPower R r (EnhIdx m n → R)} (hx : x ∈ enhSubspaceL R m n r k) :
    extLevelEnd R m n r l f x = 0 := by
  have hproj : levelProj R m n r l x = 0 :=
    Subtype.ext (enhSubspaceLProj_eq_zero_of_mem_ne R m n r hkl hx)
  change (f (levelProj R m n r l x) : TensorPower R r (EnhIdx m n → R)) = 0
  rw [hproj, map_zero, ZeroMemClass.coe_zero]

/-- The image of `extLevelEnd R m n r l f` always lies in `enhSubspaceL R m n r l`. -/
theorem extLevelEnd_mem_enhSubspaceL (R : Type*) [CommSemiring R] (m n r l : ℕ)
    (f : Module.End R (enhSubspaceL R m n r l)) (x : TensorPower R r (EnhIdx m n → R)) :
    extLevelEnd R m n r l f x ∈ enhSubspaceL R m n r l := (f _).2

/-- `extLevelEnd R m n r l` is injective. -/
theorem extLevelEnd_injective (R : Type*) [CommSemiring R] (m n r l : ℕ) :
    Function.Injective (extLevelEnd R m n r l) := by
  intro f g h; apply LinearMap.ext; intro x; apply Subtype.ext
  have hx := LinearMap.congr_fun h x.1
  rwa [extLevelEnd_apply_of_mem R m n r l f x.2, extLevelEnd_apply_of_mem R m n r l g x.2] at hx

/-- Zero-extended endomorphisms from distinct levels multiply to `0`. -/
theorem extLevelEnd_mul_of_ne (R : Type*) [CommSemiring R] (m n r : ℕ) {l k : ℕ} (hlk : l ≠ k)
    (f : Module.End R (enhSubspaceL R m n r l))
    (g : Module.End R (enhSubspaceL R m n r k)) :
    extLevelEnd R m n r l f * extLevelEnd R m n r k g = 0 := by
  apply LinearMap.ext; intro x; rw [mul_apply_eq_comp, LinearMap.zero_apply]
  exact extLevelEnd_apply_of_mem_ne R m n r hlk.symm f
    (extLevelEnd_mem_enhSubspaceL R m n r k g x)

/-- Extending the identity on `enhSubspaceL R m n r l` yields `enhSubspaceLProj R m n r l`. -/
@[simp] theorem extLevelEnd_one (R : Type*) [CommSemiring R] (m n r l : ℕ) :
    extLevelEnd R m n r l 1 = enhSubspaceLProj R m n r l := by apply LinearMap.ext; intro x; rfl

/-- Uniqueness of level decompositions under `extLevelEnd`. -/
theorem extLevelEnd_sum_eq_zero_iff (R : Type*) [CommSemiring R] (m n r : ℕ)
    (g : ∀ l : Fin (r + 1), Module.End R (enhSubspaceL R m n r l.1)) :
    (∑ l : Fin (r + 1), extLevelEnd R m n r l.1 (g l)) = 0 ↔ ∀ l, g l = 0 := by
  refine ⟨fun h k ↦ ?_, fun h ↦ Finset.sum_eq_zero fun l _ ↦ by rw [h l, map_zero]⟩
  apply LinearMap.ext; intro x; apply Subtype.ext
  have hx := LinearMap.congr_fun h x.1
  rw [LinearMap.sum_apply, LinearMap.zero_apply, Finset.sum_eq_single k] at hx
  · simpa [extLevelEnd_apply_of_mem R m n r k.1 (g k) x.2] using hx
  · intro l _ hlk
    exact extLevelEnd_apply_of_mem_ne R m n r (fun heq ↦ hlk (Fin.ext heq.symm)) (g l) x.2
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

variable (R : Type*) [CommRing R]

/-- The image subalgebra `D(m|n, r) = \Xi((\underline{\mathcal{H}}_r)^{\mathrm{op}})` inside
`Module.End R (TensorPower R r (EnhIdx m n → R))`. -/
noncomputable def weakDDHeckeImage (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    Subalgebra R (Module.End R (TensorPower R r (EnhIdx m n → R))) :=
  (weakDDHeckeRep R m n vOdd r).range

/-- Definitional equation for `weakDDHeckeImage`. -/
theorem weakDDHeckeImage_def (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    weakDDHeckeImage R m n vOdd r = (weakDDHeckeRep R m n vOdd r).range := by rfl

/-- The level-`l` image subalgebra
`D(m|n, r)_l = \Xi_l((\underline{\mathcal{H}}_r^l)^{\mathrm{op}})` inside
`Module.End R (enhSubspaceL R m n r l)`. -/
noncomputable def weakDDHeckeLevelImage (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r) :
    Subalgebra R (Module.End R (enhSubspaceL R m n r l)) :=
  (weakDDHeckeLevelRep R m n vOdd hl).range

/-- Definitional equation for `weakDDHeckeLevelImage`. -/
theorem weakDDHeckeLevelImage_def (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r) :
    weakDDHeckeLevelImage R m n vOdd hl = (weakDDHeckeLevelRep R m n vOdd hl).range := by rfl

/-- Every signed permutation operator `permOp w` belongs to `weakDDHeckeImage`. -/
theorem permOp_mem_weakDDHeckeImage (m n : ℕ) (vOdd : Bool) {r : ℕ} (w : Equiv.Perm (Fin r)) :
    SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w ∈ weakDDHeckeImage R m n vOdd r := by
  have hmem : w ∈ Submonoid.closure (Set.range (adjSwap r)) := by rw [mclosure_adjSwap]; trivial
  refine Submonoid.closure_induction ?_ ?_ ?_ hmem
  · rintro _ ⟨i, rfl⟩
    exact ⟨MulOpposite.op (weakDDHeckeS R r i), weakDDHeckeRep_op_S R m n vOdd r i⟩
  · rw [SchurSuperalgebra.permOp_one]; exact one_mem _
  · intro w₁ w₂ _ _ hw₁ hw₂; rw [SchurSuperalgebra.permOp_mul]; exact mul_mem hw₂ hw₁

/-- The symmetric group image subalgebra is contained in `weakDDHeckeImage`. -/
theorem symGroupImage_le_weakDDHeckeImage (m n : ℕ) (vOdd : Bool) (r : ℕ) :
    SchurSuperalgebra.symGroupImage R (enhIsOdd m n vOdd) r ≤ weakDDHeckeImage R m n vOdd r := by
  rw [SchurSuperalgebra.symGroupImage_def]
  rintro _ ⟨a, rfl⟩
  obtain ⟨u, rfl⟩ := MulOpposite.op_surjective a
  change SchurSuperalgebra.symGroupRep R (enhIsOdd m n vOdd) r (MulOpposite.op u) ∈ _
  induction u using MonoidAlgebra.induction_linear with
  | zero => rw [MulOpposite.op_zero, map_zero]; exact zero_mem _
  | add x y hx hy => rw [MulOpposite.op_add, map_add]; exact add_mem hx hy
  | single w c =>
    rw [SchurSuperalgebra.symGroupRep_op_single]
    exact Subalgebra.smul_mem _ (permOp_mem_weakDDHeckeImage R m n vOdd w) c

/-- Every `enhXOp` belongs to `weakDDHeckeImage`. -/
theorem enhXOp_mem_weakDDHeckeImage (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) :
    enhXOp R m n vOdd hl σ ∈ weakDDHeckeImage R m n vOdd r :=
  ⟨MulOpposite.op (weakDDHeckeX R r ⟨l, Nat.lt_succ_of_le hl⟩ σ),
    weakDDHeckeRep_op_X R m n vOdd r ⟨l, Nat.lt_succ_of_le hl⟩ σ⟩

/-- Support projection `enhSubspaceIProj R m n r I` as a conjugate of `enhXOp ... 1`. -/
theorem enhSubspaceIProj_eq_conj_enhXOp (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (I : Finset (Fin r)) (w : Equiv.Perm (Fin r))
    (hw : ∀ p : Fin r, p ∈ prefixFinset r l ↔ w p ∈ I) :
    enhSubspaceIProj R m n r I =
      SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w⁻¹ *
        enhXOp R m n vOdd hl 1 *
        SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w := by
  apply (enhTensorBasis R m n r).ext; intro j
  rw [enhXOp_one, enhSubspaceIProj_enhTensorBasis, mul_apply_eq_comp, mul_apply_eq_comp,
    enhTensorBasis_eq_tensorBasis, SchurSuperalgebra.permOp_apply_basis,
    ← enhTensorBasis_eq_tensorBasis, map_smul, enhSubspaceIProj_enhTensorBasis]
  by_cases hj : enhSupport m n j = I
  · have hjw := (enhSupport_comp_perm_eq_prefix_iff m n hw j).mpr hj
    rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, ite_eq_left_iff.mpr fun h ↦ (h hjw).elim]
    have hmul : SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w⁻¹
        ((SchurSuperalgebra.superInvSign (enhIsOdd m n vOdd) j w : R) •
          enhTensorBasis R m n r (j ∘ w)) =
        (SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w⁻¹ *
          SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w) (enhTensorBasis R m n r j) := by
      rw [mul_apply_eq_comp, enhTensorBasis_eq_tensorBasis, SchurSuperalgebra.permOp_apply_basis]
    rw [hmul, SchurSuperalgebra.permOp_inv_mul, one_apply_eq_self]
  · have hjw : enhSupport m n (j ∘ w) ≠ prefixFinset r l :=
      fun h ↦ hj ((enhSupport_comp_perm_eq_prefix_iff m n hw j).mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, ite_eq_right_iff.mpr fun h ↦ (hjw h).elim,
      smul_zero, map_zero]

/-- Every support projection `enhSubspaceIProj R m n r I` belongs to `weakDDHeckeImage`. -/
theorem enhSubspaceIProj_mem_weakDDHeckeImage (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (I : Finset (Fin r)) :
    enhSubspaceIProj R m n r I ∈ weakDDHeckeImage R m n vOdd r := by
  have hl : I.card ≤ r := by simpa using I.card_le_univ
  obtain ⟨w, hw⟩ := exists_perm_preimage_eq_prefixFinset I rfl
  rw [enhSubspaceIProj_eq_conj_enhXOp R m n vOdd hl I w hw]
  exact mul_mem (mul_mem (permOp_mem_weakDDHeckeImage R m n vOdd w⁻¹)
    (enhXOp_mem_weakDDHeckeImage R m n vOdd hl 1))
    (permOp_mem_weakDDHeckeImage R m n vOdd w)

/-- Every level projection `enhSubspaceLProj R m n r l` belongs to `weakDDHeckeImage`. -/
theorem enhSubspaceLProj_mem_weakDDHeckeImage (m n : ℕ) (vOdd : Bool) (r l : ℕ) :
    enhSubspaceLProj R m n r l ∈ weakDDHeckeImage R m n vOdd r := by
  rw [enhSubspaceLProj_eq_sum_enhSubspaceIProj]
  exact Subalgebra.sum_mem _ fun I _ ↦ enhSubspaceIProj_mem_weakDDHeckeImage R m n vOdd I

/-- Every element of `weakDDHeckeImage` preserves `enhSubspaceL R m n r l`. -/
theorem weakDDHeckeImage_mapsTo_enhSubspaceL (m n : ℕ) (vOdd : Bool) {r : ℕ} (l : ℕ)
    {f : Module.End R (TensorPower R r (EnhIdx m n → R))}
    (hf : f ∈ weakDDHeckeImage R m n vOdd r) {x : TensorPower R r (EnhIdx m n → R)}
    (hx : x ∈ enhSubspaceL R m n r l) :
    f x ∈ enhSubspaceL R m n r l := by
  obtain ⟨a, rfl⟩ := hf; exact weakDDHeckeRep_mapsTo_enhSubspaceL R m n vOdd l a hx

private theorem weakDDHeckeRep_restrict_eq_levelRep (m n : ℕ) (vOdd : Bool) {r : ℕ}
    (l : Fin (r + 1)) (u : WeakDDHecke R r) :
    (weakDDHeckeRep R m n vOdd r (MulOpposite.op u)).restrict
        (fun _ hx ↦ weakDDHeckeRep_mapsTo_enhSubspaceL R m n vOdd l.1 (MulOpposite.op u) hx) =
      weakDDHeckeLevelRep R m n vOdd (Nat.le_of_lt_succ l.2)
        (MulOpposite.op (weakDDHeckeToLevel R l u)) := by
  induction u using weakDDHecke_induction with
  | halg c =>
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, (weakDDHeckeToLevel R l).commutes,
      show weakDDHeckeRep R m n vOdd r (MulOpposite.op (algebraMap R (WeakDDHecke R r) c)) =
        algebraMap R _ c from (weakDDHeckeRep R m n vOdd r).commutes c,
      show weakDDHeckeLevelRep R m n vOdd (Nat.le_of_lt_succ l.2)
        (MulOpposite.op (algebraMap R (WeakDDHeckeLevel R r l.1) c)) = algebraMap R _ c from
        (weakDDHeckeLevelRep R m n vOdd (Nat.le_of_lt_succ l.2)).commutes c]; rfl
  | hs i =>
    have hto : weakDDHeckeToLevel R l (weakDDHeckeS R r i) = weakDDHeckeLevelS R r l.1 i := by
      rw [weakDDHeckeToLevel, weakDDHeckeLift_S]
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext; simp [hto]
  | hx k σ =>
    have hto : weakDDHeckeToLevel R l (weakDDHeckeX R r k σ) =
        if h : k = l then weakDDHeckeLevelX R r l.1 (h ▸ σ) else 0 := by
      rw [weakDDHeckeToLevel, weakDDHeckeLift_X]
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, hto]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp only [hkl, dite_false, MulOpposite.op_zero, map_zero, LinearMap.zero_apply,
        ZeroMemClass.coe_zero]
      exact weakDDHeckeRep_op_X_apply_of_mem_enhSubspaceL_ne R m n vOdd k
        (fun h ↦ hkl (Fin.ext h.symm)) σ hx
  | hmul u v hu hv =>
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, MulOpposite.op_mul, map_mul, mul_apply_eq_comp,
      map_mul, MulOpposite.op_mul, map_mul, mul_apply_eq_comp, ← LinearMap.congr_fun hu ⟨x, hx⟩]
    exact congr_arg Subtype.val (LinearMap.congr_fun hv
      ⟨weakDDHeckeRep R m n vOdd r (MulOpposite.op u) x,
        weakDDHeckeRep_mapsTo_enhSubspaceL R m n vOdd l.1 (MulOpposite.op u) hx⟩)
  | hadd u v hu hv =>
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, MulOpposite.op_add, map_add, LinearMap.add_apply,
      map_add, MulOpposite.op_add, map_add, LinearMap.add_apply, Submodule.coe_add,
      ← congr_arg Subtype.val (LinearMap.congr_fun hu ⟨x, hx⟩),
      ← congr_arg Subtype.val (LinearMap.congr_fun hv ⟨x, hx⟩)]; rfl

/-- The restriction of any `f ∈ weakDDHeckeImage` to `enhSubspaceL R m n r l` belongs to
`weakDDHeckeLevelImage`. -/
theorem weakDDHeckeImage_restrict_mem_levelImage (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    {f : Module.End R (TensorPower R r (EnhIdx m n → R))}
    (hf : f ∈ weakDDHeckeImage R m n vOdd r) :
    f.restrict (fun _ hx ↦ weakDDHeckeImage_mapsTo_enhSubspaceL R m n vOdd l hf hx) ∈
      weakDDHeckeLevelImage R m n vOdd hl := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨u, rfl⟩ := MulOpposite.op_surjective a
  let lf : Fin (r + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
  exact ⟨MulOpposite.op (weakDDHeckeToLevel R lf u),
    (weakDDHeckeRep_restrict_eq_levelRep R m n vOdd lf u).symm⟩

/-- The restriction of any `permOp w` to `enhSubspaceL R m n r l` belongs to
`weakDDHeckeLevelImage`. -/
theorem permOp_restrict_mem_weakDDHeckeLevelImage (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (w : Equiv.Perm (Fin r)) :
    (SchurSuperalgebra.permOp R (enhIsOdd m n vOdd) w).restrict
        (fun _ hx ↦ permOp_mapsTo_enhSubspaceL R m n vOdd w hx) ∈
      weakDDHeckeLevelImage R m n vOdd hl :=
  weakDDHeckeImage_restrict_mem_levelImage R m n vOdd hl
    (permOp_mem_weakDDHeckeImage R m n vOdd w)

/-- The restriction of `enhXOp` to `enhSubspaceL R m n r l` belongs to `weakDDHeckeLevelImage`. -/
theorem enhXOp_restrict_mem_weakDDHeckeLevelImage (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    (σ : Equiv.Perm (Fin l)) :
    (enhXOp R m n vOdd hl σ).restrict
        (fun _ _ ↦ enhXOp_mapsTo_enhSubspaceL R m n vOdd hl σ _) ∈
      weakDDHeckeLevelImage R m n vOdd hl :=
  ⟨MulOpposite.op (weakDDHeckeLevelX R r l σ), weakDDHeckeLevelRep_op_X R m n vOdd hl σ⟩

/-- Extending any element of `weakDDHeckeLevelImage` by `0` on other levels yields an element of
`weakDDHeckeImage`. -/
theorem extLevelEnd_mem_weakDDHeckeImage (m n : ℕ) (vOdd : Bool) {r l : ℕ} (hl : l ≤ r)
    {f : Module.End R (enhSubspaceL R m n r l)}
    (hf : f ∈ weakDDHeckeLevelImage R m n vOdd hl) :
    extLevelEnd R m n r l f ∈ weakDDHeckeImage R m n vOdd r := by
  obtain ⟨a, ha⟩ := hf
  have hEq : extLevelEnd R m n r l f =
      enhSubspaceLProj R m n r l *
        weakDDHeckeRep R m n vOdd r
          (MulOpposite.op (weakDDHeckeLevelToWeakDDHecke R hl (MulOpposite.unop a))) := by
    rw [← ha]
    apply (enhTensorBasis R m n r).ext; intro j
    rw [mul_apply_eq_comp]
    by_cases hj : (enhSupport m n j).card = l
    · have hmem : enhTensorBasis R m n r j ∈ enhSubspaceL R m n r l :=
        enhTensorBasis_mem_enhSubspaceL R m n r l hj
      rw [extLevelEnd_apply_of_mem R m n r l _ hmem,
        enhSubspaceLProj_eq_self_of_mem R m n r l
          (weakDDHeckeRep_mapsTo_enhSubspaceL R m n vOdd l _ hmem)]
      rfl
    · have hmem : enhTensorBasis R m n r j ∈ enhSubspaceL R m n r (enhSupport m n j).card :=
        enhTensorBasis_mem_enhSubspaceL R m n r _ rfl
      rw [extLevelEnd_apply_of_mem_ne R m n r hj _ hmem,
        enhSubspaceLProj_eq_zero_of_mem_ne R m n r hj
          (weakDDHeckeRep_mapsTo_enhSubspaceL R m n vOdd _ _ hmem)]
  rw [hEq]
  exact mul_mem (enhSubspaceLProj_mem_weakDDHeckeImage R m n vOdd r l)
    ⟨MulOpposite.op (weakDDHeckeLevelToWeakDDHecke R hl (MulOpposite.unop a)), rfl⟩

/-- Every element of `weakDDHeckeImage` decomposes as the sum of the zero-extensions of its
restrictions to `enhSubspaceL R m n r l` for `l = 0, ..., r`. -/
theorem eq_sum_extLevelEnd_restrict_of_mem_weakDDHeckeImage (m n : ℕ) (vOdd : Bool) {r : ℕ}
    {f : Module.End R (TensorPower R r (EnhIdx m n → R))}
    (hf : f ∈ weakDDHeckeImage R m n vOdd r) :
    f = ∑ l : Fin (r + 1),
      extLevelEnd R m n r l.1
        (f.restrict (fun _ hx ↦ weakDDHeckeImage_mapsTo_enhSubspaceL R m n vOdd l.1 hf hx)) := by
  apply (enhTensorBasis R m n r).ext; intro j
  rw [LinearMap.sum_apply]
  let k : Fin (r + 1) := ⟨(enhSupport m n j).card, Nat.lt_succ_of_le (card_enhSupport_le m n j)⟩
  have hmem : enhTensorBasis R m n r j ∈ enhSubspaceL R m n r k.1 :=
    enhTensorBasis_mem_enhSubspaceL R m n r k.1 rfl
  rw [Finset.sum_eq_single k]
  · rw [extLevelEnd_apply_of_mem R m n r k.1 _ hmem, LinearMap.coe_restrict_apply]
  · intro l _ hlk
    exact extLevelEnd_apply_of_mem_ne R m n r (fun h ↦ hlk (Fin.ext h.symm)) _ hmem
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- Direct-sum characterization of `weakDDHeckeImage`: `D(m|n, r) = ⨁_{l=0}^r D(m|n, r)_l`. -/
theorem weakDDHeckeImage_eq_sum_extLevelEnd (m n : ℕ) (vOdd : Bool) (r : ℕ)
    (f : Module.End R (TensorPower R r (EnhIdx m n → R))) :
    f ∈ weakDDHeckeImage R m n vOdd r ↔
      ∃ g : ∀ l : Fin (r + 1), Module.End R (enhSubspaceL R m n r l.1),
        (∀ l : Fin (r + 1), g l ∈ weakDDHeckeLevelImage R m n vOdd (Nat.le_of_lt_succ l.2)) ∧
        f = ∑ l : Fin (r + 1), extLevelEnd R m n r l.1 (g l) := by
  refine ⟨fun hf ↦ ⟨fun l ↦ f.restrict
      (fun _ hx ↦ weakDDHeckeImage_mapsTo_enhSubspaceL R m n vOdd l.1 hf hx),
    fun l ↦ weakDDHeckeImage_restrict_mem_levelImage R m n vOdd (Nat.le_of_lt_succ l.2) hf,
    eq_sum_extLevelEnd_restrict_of_mem_weakDDHeckeImage R m n vOdd hf⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  exact Subalgebra.sum_mem _ fun l _ ↦
    extLevelEnd_mem_weakDDHeckeImage R m n vOdd (Nat.le_of_lt_succ l.2) (hg l)

end ImageAlgebras

end

end Papers.arxiv_2206_15213
