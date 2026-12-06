module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bert Lindenhovius, Thomas Vetterlein, "A
   characterisation of orthomodular spaces by Sasaki maps", arXiv:2207.09148,
   https://arxiv.org/abs/2207.09148, DOI: https://doi.org/10.1007/s10773-022-05261-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09148.SasakiLattice
public import PaperLib.Algebra.Star.VeryProper

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Transitivity, Mayet's Equal-Length Lemma, and Classical Hilbert Spaces (Section 5)

Formalizes Section 5 of Bert Lindenhovius and Thomas Vetterlein, *A characterisation of orthomodular
spaces by Sasaki maps* (`arXiv:2207.09148`, *Int J Theor Phys* 62, 59 (2023),
DOI `10.1007/s10773-022-05261-0`):

- Transitivity of orthosets (`isTransitive_iff_spec`), linear independence of pairwise orthogonal
  vectors (`linearIndependent_of_pairwise_apply_eq_zero`), finite-dimensional closedness and
  orthomodularity (`sup_perpSubmodule_eq_top_of_finiteDimensional`,
  `isClosedSubmodule_of_finiteDimensional`, `isOrthomodular_of_finiteDimensional`), and coordinate
  forms over very proper `*`-division rings (`isAnisotropic_pi`, `isOrthomodular_pi`).
- Finite-dimensional rank bounds and extraction of an infinite orthogonal sequence from infinite
  rank (`rank_projective_lt_top_of_finiteDimensional`, `exists_orthogonal_seq_of_infinite_rank`,
  `rank_projective_eq_top_of_orthogonal_seq`).
- Characteristic-free, noncommutative proof of Mayet's equal-length symmetry lemma on projective
  orthosets (`mayet_equalLength_of_orthoEquiv_fix_perp`) and infinite equal-length orthogonal
  sequence extraction (`transitive_infinite_rank_equalLength_seq`).
- Semilinear transport to classical `ℓ²` Hilbert spaces over `ℝ`, `ℂ`, and `ℍ[ℝ]`
  (`semilinear_hilbert_orthoEquiv`), Theorem 5.1 (`\label{thm:Soler}`,
  `soler_orthomodular_classical_hilbert`), Theorem 5.3
  (`transitive_sasakiSpace_characterizes_classical_hilbert`, via
  `OrthomodularSpace.soler_orthomodular_hilbert` and
  `OrthomodularSpace.maeda_maeda_representation`), concrete `ℓ²(ℕ, k)` realizations
  (`hilbertForm_nat_realizes_classical_hilbert_char`, `classical_hilbert_nat_realization`), and
  sign sharpness (`neg_hilbertForm_nat_witness`, `neg_hilbertForm_nat_sign_sharpness`).
-/

@[expose] public section

namespace Papers.arxiv_2207_09148

open MulOpposite Order Order.Orthoset OrthomodularSpace StarAlgebra TauCeti
open PaperLib (IsVeryProperStar)
open scoped Order.Orthoset

/-! ### Transitivity, Finite-Dimensional Orthomodularity, and Infinite Rank -/

section RankAndFiniteDim

/-- Transitivity of an orthoset and its invariance under orthoset isomorphisms. -/
theorem isTransitive_iff_spec {X Y : Type*} [Orthoset X] [Orthoset Y] (e : X ≃⊥ₒ Y) :
    (IsTransitive X ↔
      ∀ u v : X, ∃ τ : X ≃⊥ₒ X, τ u = v ∧ ∀ x : X, x ⊥ₒ u → x ⊥ₒ v → τ x = x) ∧
    (IsTransitive X ↔ IsTransitive Y) :=
  ⟨Iff.rfl, e.isTransitive_iff⟩

section LinearBasics
variable {K H : Type*} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]

/-- Any family of nonzero pairwise orthogonal vectors in an anisotropic `*`-Hermitian space is
right `K`-linearly independent. -/
theorem linearIndependent_of_pairwise_apply_eq_zero {h : StarHermitianForm K H}
    (han : IsAnisotropic h) {ι : Type*} {v : ι → H}
    (hne : ∀ i, v i ≠ 0) (horth : Pairwise fun i j ↦ h (v i) (v j) = 0) :
    LinearIndependent Kᵐᵒᵖ v := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hzero : h (v i) (∑ j ∈ s, g j • v j) = 0 := by rw [hsum, h.zero_right]
  rw [h.sum_right] at hzero
  have hterm : ∀ j ∈ s, h (v i) (g j • v j) = if j = i then h (v i) (v i) * (g i).unop else 0 :=
    fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, h.smul_right_op]
      · simp only [hji, ↓reduceIte, h.smul_right_op, horth (Ne.symm hji), zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hzero
  simp only [hi, ↓reduceIte] at hzero
  rcases mul_eq_zero.mp hzero with hii | hgi
  · exact absurd hii (han.self_ne_zero (hne i))
  · exact unop_injective (hgi.trans unop_zero.symm)

omit [StarRing K] in
private lemma finiteDimensional_submodule_of_le {M N : Submodule Kᵐᵒᵖ H}
    [FiniteDimensional Kᵐᵒᵖ M] (hNM : N ≤ M) : FiniteDimensional Kᵐᵒᵖ N :=
  Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hNM)

/-- Any finite-dimensional submodule `M` of an anisotropic `*`-Hermitian space satisfies
`M ⊔ M⊥ = ⊤`. -/
theorem sup_perpSubmodule_eq_top_of_finiteDimensional {h : StarHermitianForm K H}
    (han : IsAnisotropic h) (M : Submodule Kᵐᵒᵖ H) [FiniteDimensional Kᵐᵒᵖ M] :
    M ⊔ perpSubmodule h (M : Set H) = ⊤ := by
  suffices hmain : ∀ k : ℕ, ∀ N : Submodule Kᵐᵒᵖ H,
      [FiniteDimensional Kᵐᵒᵖ N] → Module.finrank Kᵐᵒᵖ N ≤ k →
        N ⊔ perpSubmodule h (N : Set H) = ⊤ from hmain (Module.finrank Kᵐᵒᵖ M) M le_rfl
  intro k; induction k with
  | zero =>
    intro N _ hrank
    rw [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hrank), perpSubmodule_bot, sup_top_eq]
  | succ k ih =>
    intro N _ hrank; by_cases hNbot : N = ⊥
    · rw [hNbot, perpSubmodule_bot, sup_top_eq]
    · have hNne : N ≠ ⊥ := hNbot; rw [ne_eq, Submodule.eq_bot_iff] at hNne; push Not at hNne
      obtain ⟨v, hvN, hv0⟩ := hNne; have hvv : h v v ≠ 0 := han.self_ne_zero hv0
      let N₀ : Submodule Kᵐᵒᵖ H := N ⊓ perpSubmodule h ({v} : Set H)
      have hN₀lt : N₀ < N := lt_of_le_of_ne inf_le_left fun hEq ↦ hvv ((hEq ▸ hvN).2 v rfl)
      have _ : FiniteDimensional Kᵐᵒᵖ N₀ := finiteDimensional_submodule_of_le inf_le_left
      have hlt_rank : Module.finrank Kᵐᵒᵖ N₀ < Module.finrank Kᵐᵒᵖ N :=
        Submodule.finrank_lt_finrank_of_lt hN₀lt
      have hN₀sup : N₀ ⊔ perpSubmodule h (N₀ : Set H) = ⊤ := ih N₀ (by omega)
      have hN_eq : N = (Kᵐᵒᵖ ∙ v) ⊔ N₀ := by
        refine le_antisymm ?_ (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvN)
          inf_le_left)
        intro m hm
        let lam : K := (h v v)⁻¹ * h v m; let m₀ : H := m - op lam • v
        have hm₀perp : m₀ ∈ perpSubmodule h ({v} : Set H) := fun u hu ↦ by
          rw [Set.mem_singleton_iff.mp hu, apply_eq_zero_comm]
          dsimp only [m₀, lam]
          rw [h.sub_right, h.op_smul_right, ← mul_assoc, mul_inv_cancel₀ hvv, one_mul, sub_self]
        rw [← add_sub_cancel (op lam • v) m]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
          (Submodule.subset_span rfl))) (Submodule.mem_sup_right
            ⟨N.sub_mem hm (N.smul_mem (op lam) hvN), hm₀perp⟩)
      rw [eq_top_iff]; intro x _; let α : K := (h v v)⁻¹ * h v x
      obtain ⟨n₀, hn₀, w, hwN₀, hxw⟩ :=
        Submodule.mem_sup.mp (show x - op α • v ∈ N₀ ⊔ perpSubmodule h (N₀ : Set H) from
          hN₀sup ▸ trivial)
      let β : K := (h v v)⁻¹ * h v w; let w₀ : H := w - op β • v
      have hw₀_perp_v : w₀ ∈ perpSubmodule h ({v} : Set H) := fun u hu ↦ by
        rw [Set.mem_singleton_iff.mp hu, apply_eq_zero_comm]
        dsimp only [w₀, β]
        rw [h.sub_right, h.op_smul_right, ← mul_assoc, mul_inv_cancel₀ hvv, one_mul, sub_self]
      have hw₀_perp_N : w₀ ∈ perpSubmodule h (N : Set H) := by
        rw [hN_eq, perpSubmodule_sup, Submodule.mem_inf]
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          rw [← op_unop c, h.op_smul_right, hw₀_perp_v v rfl, zero_mul]
        · dsimp only [w₀]
          rw [h.sub_left, hwN₀ z hz, h.op_smul_left, (apply_eq_zero_comm h).mp (hz.2 v rfl),
            mul_zero, sub_zero]
      have hx_eq : x = (op α • v + n₀ + op β • v) + w₀ := by
        have hx_add : x = op α • v + (n₀ + w) := by rw [hxw, add_sub_cancel]
        rw [hx_add]; dsimp only [w₀]; abel
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (N.add_mem (N.add_mem (N.smul_mem _ hvN)
        hn₀.1) (N.smul_mem _ hvN))) (Submodule.mem_sup_right hw₀_perp_N)

/-- Every finite-dimensional submodule `M` of an anisotropic `*`-Hermitian space is orthoclosed. -/
theorem isClosedSubmodule_of_finiteDimensional {h : StarHermitianForm K H}
    (han : IsAnisotropic h) (M : Submodule Kᵐᵒᵖ H) [FiniteDimensional Kᵐᵒᵖ M] :
    IsClosedSubmodule h M := by
  refine le_antisymm ?_ (le_perpSubmodule_perpSubmodule h M)
  intro x hx
  obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ M ⊔ perpSubmodule h (M : Set H) from
      (sup_perpSubmodule_eq_top_of_finiteDimensional han M) ▸ trivial)
  have hwcc : w ∈ perpSubmodule h (perpSubmodule h (M : Set H) : Set H) := by
    rw [← add_sub_cancel_left m w]
    exact (perpSubmodule h _).sub_mem hx (le_perpSubmodule_perpSubmodule h M hm)
  rwa [han w (hwcc w hw), add_zero]

/-- Every finite-dimensional anisotropic `*`-Hermitian space is orthomodular. -/
theorem isOrthomodular_of_finiteDimensional {h : StarHermitianForm K H}
    (han : IsAnisotropic h) [FiniteDimensional Kᵐᵒᵖ H] : IsOrthomodular h :=
  ⟨han, fun M _ ↦ sup_perpSubmodule_eq_top_of_finiteDimensional han M⟩

/-- Coordinate form `StarHermitianForm.pi K ι` over a very proper `*`-division ring is
anisotropic. -/
theorem isAnisotropic_pi [IsVeryProperStar K] (ι : Type*) [Fintype ι] :
    IsAnisotropic (StarHermitianForm.pi K ι) := fun x hx ↦ by
  have hxsum : ∑ i : ι, star (x i) * x i = 0 := by simpa [StarHermitianForm.pi_apply] using hx
  funext i
  exact IsVeryProperStar.eq_zero_of_finset_sum_star_mul_self_eq_zero Finset.univ x hxsum i
    (Finset.mem_univ i)

/-- Coordinate form `StarHermitianForm.pi K ι` over a very proper `*`-division ring is
orthomodular. -/
theorem isOrthomodular_pi [IsVeryProperStar K] (ι : Type*) [Fintype ι] :
    IsOrthomodular (StarHermitianForm.pi K ι) := by
  classical
  have htop : Submodule.span Kᵐᵒᵖ (Set.range fun i : ι ↦ Pi.single i (1 : K)) = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ by
      rw [show v = ∑ i : ι, op (v i) • Pi.single i (1 : K) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have _ : FiniteDimensional Kᵐᵒᵖ (ι → K) :=
    have _ := FiniteDimensional.span_of_finite Kᵐᵒᵖ (Set.finite_range (fun i : ι ↦
      Pi.single i (1 : K)))
    Module.Finite.equiv (LinearEquiv.ofTop _ htop)
  exact isOrthomodular_of_finiteDimensional (isAnisotropic_pi ι)

/-- In a finite-dimensional anisotropic Hermitian space, `Projective h han` has finite rank. -/
theorem rank_projective_lt_top_of_finiteDimensional {h : StarHermitianForm K H}
    (han : IsAnisotropic h) [FiniteDimensional Kᵐᵒᵖ H] :
    Order.Orthoset.rank (Projective h han) < ⊤ := by
  have hle : Order.Orthoset.rank (Projective h han) ≤ (Module.finrank Kᵐᵒᵖ H : ℕ∞) := by
    refine iSup₂_le fun s hs ↦ ?_
    let v : s → H := fun p ↦ p.1.pt.rep
    have hli : LinearIndependent Kᵐᵒᵖ v := linearIndependent_of_pairwise_apply_eq_zero han
      (fun p ↦ p.1.pt.rep_ne_zero)
      fun p q hpq ↦ Projective.perp_iff_rep.mp (hs p.2 q.2 fun hEq ↦ hpq (Subtype.ext hEq))
    have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_coe] at hcard
    exact Nat.cast_le.mpr hcard
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top _)

/-- Infinite rank of `Projective h han` yields an infinite pairwise orthogonal sequence in `H`. -/
theorem exists_orthogonal_seq_of_infinite_rank {h : StarHermitianForm K H} (han : IsAnisotropic h)
    (hrank : Order.Orthoset.rank (Projective h han) = ⊤) :
    ∃ v : ℕ → H, (∀ i, v i ≠ 0) ∧ Pairwise fun i j ↦ h (v i) (v j) = 0 := by
  have step : ∀ (n : ℕ) (u : Fin n → H),
      (∀ i, u i ≠ 0) → (Pairwise fun i j ↦ h (u i) (u j) = 0) →
        ∃ w : H, w ≠ 0 ∧ ∀ i, h (u i) w = 0 := fun n u _ _ ↦ by
    let M : Submodule Kᵐᵒᵖ H := Submodule.span Kᵐᵒᵖ (Set.range u)
    have _ : FiniteDimensional Kᵐᵒᵖ M := FiniteDimensional.span_of_finite Kᵐᵒᵖ (Set.finite_range u)
    have hperp_ne : perpSubmodule h (M : Set H) ≠ ⊥ := fun hbot ↦ by
      have htop : M = ⊤ := by
        have hsup := sup_perpSubmodule_eq_top_of_finiteDimensional han M
        rwa [hbot, sup_bot_eq] at hsup
      have _ : FiniteDimensional Kᵐᵒᵖ H := Module.Finite.equiv (LinearEquiv.ofTop M htop)
      exact (rank_projective_lt_top_of_finiteDimensional han).ne hrank
    rw [ne_eq, Submodule.eq_bot_iff] at hperp_ne; push Not at hperp_ne
    obtain ⟨w, hwM, hw0⟩ := hperp_ne
    exact ⟨w, hw0, fun i ↦ (apply_eq_zero_comm h).mp (hwM (u i) (Submodule.subset_span ⟨i, rfl⟩))⟩
  let P : (n : ℕ) → {u : Fin n → H // (∀ i, u i ≠ 0) ∧ Pairwise fun i j ↦ h (u i) (u j) = 0} :=
    Nat.rec ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ fun n prev ↦
      let hex := step n prev.1 prev.2.1 prev.2.2
      let w : H := Classical.choose hex
      have hw := Classical.choose_spec hex
      ⟨Fin.snoc prev.1 w,
        Fin.lastCases (by simpa only [Fin.snoc_last] using hw.1)
          (fun j ↦ by simpa only [Fin.snoc_castSucc] using prev.2.1 j),
        fun i j hij ↦ by
          revert hij
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
          · exact absurd rfl hij
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (apply_eq_zero_comm h).mp (hw.2 j')
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hw.2 i'
          · simp only [Fin.snoc_castSucc]
            exact prev.2.2 fun hEq ↦ hij (congrArg Fin.castSucc hEq)⟩
  have hcompat : ∀ (n m : ℕ) (hnm : n ≤ m) (i : Fin n),
      (P m).1 ⟨i.1, lt_of_lt_of_le i.2 hnm⟩ = (P n).1 i := by
    intro n m hnm i; induction hnm with
    | refl => rfl
    | @step k hnk ih =>
      have hidx : (⟨i.1, Nat.lt_succ_of_lt (lt_of_lt_of_le i.2 hnk)⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨i.1, lt_of_lt_of_le i.2 hnk⟩ := rfl
      have hsnoc : (P (k + 1)).1 =
          Fin.snoc (α := fun _ ↦ H) (P k).1
            (Classical.choose (step k (P k).1 (P k).2.1 (P k).2.2)) := rfl
      rw [hsnoc, hidx, Fin.snoc_castSucc]; exact ih
  refine ⟨fun n ↦ (P (n + 1)).1 (Fin.last n), fun n ↦ (P (n + 1)).2.1 (Fin.last n),
    fun {i j} hij ↦ ?_⟩
  wlog hlt : i < j generalizing i j
  · exact (apply_eq_zero_comm h).mp (this hij.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hij.symm))
  have h1 := (hcompat (i + 1) (j + 1) (by omega) (Fin.last i)).symm
  change h ((P (i + 1)).1 (Fin.last i)) ((P (j + 1)).1 (Fin.last j)) = 0
  rw [h1]; exact (P (j + 1)).2.2 (Fin.ne_of_val_ne (by simp only [Fin.val_last]; exact hlt.ne))

/-- An infinite sequence of nonzero pairwise orthogonal vectors certifies infinite rank `⊤`. -/
theorem rank_projective_eq_top_of_orthogonal_seq {h : StarHermitianForm K H}
    (han : IsAnisotropic h) (v : ℕ → H) (hne : ∀ i, v i ≠ 0)
    (horth : Pairwise fun i j ↦ h (v i) (v j) = 0) :
    Order.Orthoset.rank (Projective h han) = ⊤ := by
  classical
  have hbound : ∀ n : ℕ, (n : ℕ∞) ≤ Order.Orthoset.rank (Projective h han) := fun n ↦ by
    have hinj : Function.Injective (fun i : Fin n ↦ Projective.mk h han (v i.1) (hne i.1)) :=
      fun i j hEq ↦ by
        by_contra hij
        dsimp only at hEq
        have h0 := (Projective.perp_mk_iff (h := h) (han := han) (hne i.1) (hne j.1)).mpr
          (horth (Fin.val_ne_of_ne hij))
        rw [hEq] at h0; exact not_perp_self _ h0
    let s : Finset (Projective h han) :=
      (Finset.univ : Finset (Fin n)).image (fun i ↦ Projective.mk h han (v i.1) (hne i.1))
    refine coe_nat_le_rank_iff.mpr
      ⟨s, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], fun _ hp _ hq hpq ↦ ?_⟩
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨i, rfl⟩ := hp; obtain ⟨j, rfl⟩ := hq
    rw [Projective.perp_mk_iff]; exact horth (Fin.val_ne_of_ne fun hEq ↦ hpq (by rw [hEq]))
  by_contra hne_top; obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
  exact Nat.not_succ_le_self m (Nat.cast_le.mp (hm ▸ hbound (m + 1)))

end LinearBasics

end RankAndFiniteDim

/-! ### Mayet's Equal-Length Lemma and Infinite Equal-Length Sequences -/

section MayetLemma

variable {K H : Type*} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]

private lemma mem_join_singletonClosed_iff {h : StarHermitianForm K H} (han : IsAnisotropic h)
    {x y z : H} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    Projective.mk h han z hz ∈
        singletonClosed (Projective.isPointClosed_projective h han) (Projective.mk h han x hx) ⊔
        singletonClosed (Projective.isPointClosed_projective h han) (Projective.mk h han y hy) ↔
      ∃ a b : K, z = op a • x + op b • y := by
  let M : ClosedSubspace h han :=
    ClosedSubspace.spanSingleton h han x ⊔ ClosedSubspace.spanSingleton h han y
  have he_sing : ∀ (w : H) (hw : w ≠ 0),
      Projective.closedSubspaceOrderIsoOrthoClosed h han (ClosedSubspace.spanSingleton h han w) =
        singletonClosed (Projective.isPointClosed_projective h han) (Projective.mk h han w hw) :=
    fun w hw ↦ OrthoClosed.ext fun p ↦ by
      induction p using Projective.ind with | H0 u hu =>
      rw [Projective.mk_mem_closedSubspaceOrderIsoOrthoClosed_iff, mem_singletonClosed_iff,
        ClosedSubspace.mem_spanSingleton_iff, Projective.mk_eq_mk_iff hu hw]
  have heM : Projective.closedSubspaceOrderIsoOrthoClosed h han M =
      singletonClosed (Projective.isPointClosed_projective h han) (Projective.mk h han x hx) ⊔
      singletonClosed (Projective.isPointClosed_projective h han) (Projective.mk h han y hy) := by
    change Projective.closedSubspaceOrderIsoOrthoClosed h han
      (ClosedSubspace.spanSingleton h han x ⊔ ClosedSubspace.spanSingleton h han y) = _
    rw [(Projective.closedSubspaceOrderIsoOrthoClosed h han).map_sup, he_sing x hx, he_sing y hy]
  rw [← heM, Projective.mk_mem_closedSubspaceOrderIsoOrthoClosed_iff,
    ← ClosedSubspace.mem_toSubmodule_iff, ClosedSubspace.toSubmodule_sup_spanSingleton,
    ClosedSubspace.toSubmodule_spanSingleton, Submodule.mem_sup]
  refine ⟨?_, fun ⟨a, b, hab⟩ ↦ hab ▸ ⟨op a • x, Submodule.smul_mem _ _
    (Submodule.subset_span rfl), op b • y, Submodule.smul_mem _ _
      (Submodule.subset_span rfl), rfl⟩⟩
  rintro ⟨_, hxsp, _, hysp, hsum⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxsp
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hysp
  exact ⟨a.unop, b.unop, by rw [op_unop, op_unop, hsum]⟩

private lemma congr_singletonClosed {h : StarHermitianForm K H} (han : IsAnisotropic h)
    (τ : Projective h han ≃⊥ₒ Projective h han) (p : Projective h han) :
    OrthoClosed.congr τ (singletonClosed (Projective.isPointClosed_projective h han) p) =
      singletonClosed (Projective.isPointClosed_projective h han) (τ p) := by
  ext q; rw [OrthoClosed.mem_congr_iff, mem_singletonClosed_iff, mem_singletonClosed_iff]
  exact ⟨fun hq ↦ by rw [← hq, τ.apply_symm_apply], fun hq ↦ by rw [hq, τ.symm_apply_apply]⟩

private lemma perp_of_eq_mk {h : StarHermitianForm K H} (han : IsAnisotropic h)
    {x y z : H} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hmk : Projective.mk h han y hy = Projective.mk h han x hx) (hzx : h z x = 0) :
    h z y = 0 := by
  have hpx := (Projective.perp_mk_iff (h := h) (han := han) hz hx).mpr hzx
  rw [← hmk] at hpx; exact (Projective.perp_mk_iff (h := h) (han := han) hz hy).mp hpx

private lemma exists_coeff_orthoEquiv_add {h : StarHermitianForm K H} (han : IsAnisotropic h)
    {e f u : H} (he : e ≠ 0) (hf : f ≠ 0) (hu : u ≠ 0)
    (heu : h e u = 0) (hfu : h f u = 0)
    (τ : Projective h han ≃⊥ₒ Projective h han)
    (hτef : τ (Projective.mk h han e he) = Projective.mk h han f hf)
    (hτu : τ (Projective.mk h han u hu) = Projective.mk h han u hu) :
    ∃ α : K, α ≠ 0 ∧ ∃ heu' : e + u ≠ 0, ∃ hα' : op α • f + u ≠ 0,
      τ (Projective.mk h han (e + u) heu') = Projective.mk h han (op α • f + u) hα' := by
  let hpc := Projective.isPointClosed_projective h han
  have heu' : e + u ≠ 0 := fun h0 ↦ by
    have hz : h e (e + u) = 0 := by rw [h0, h.zero_right]
    rw [h.add_right, heu, add_zero] at hz; exact han.self_ne_zero he hz
  have hmem : Projective.mk h han (e + u) heu' ∈
      singletonClosed hpc (Projective.mk h han e he) ⊔
      singletonClosed hpc (Projective.mk h han u hu) :=
    (mem_join_singletonClosed_iff han he hu heu').mpr ⟨1, 1, by simp⟩
  have hcongr_mem : τ (Projective.mk h han (e + u) heu') ∈
      singletonClosed hpc (Projective.mk h han f hf) ⊔
      singletonClosed hpc (Projective.mk h han u hu) := by
    have h1 := (OrthoClosed.mem_congr_iff τ).mpr (by rwa [τ.symm_apply_apply])
    rw [(OrthoClosed.congr τ).map_sup, congr_singletonClosed, congr_singletonClosed,
      hτef, hτu] at h1
    exact h1
  induction hq : τ (Projective.mk h han (e + u) heu') using Projective.ind with | H0 z hz =>
  rw [hq] at hcongr_mem
  obtain ⟨a, b, hz_eq⟩ := (mem_join_singletonClosed_iff han hf hu hz).mp hcongr_mem
  have hb0 : b ≠ 0 := fun hb ↦ by
    have ha0 : a ≠ 0 := fun ha ↦ hz (by simp only [hz_eq, ha, hb, op_zero, zero_smul, add_zero])
    have hinj : Projective.mk h han (e + u) heu' = Projective.mk h han e he := τ.injective <|
      hq.trans (((Projective.mk_eq_mk_iff hz hf).mpr
        ⟨a, by rw [hz_eq, hb, op_zero, zero_smul, add_zero]⟩).trans hτef.symm)
    have hperp := (Projective.perp_mk_iff (h := h) (han := han) hu he).mpr
      ((apply_eq_zero_comm h).mp heu)
    rw [← hinj, Projective.perp_mk_iff, h.add_right, (apply_eq_zero_comm h).mp heu,
      zero_add] at hperp
    exact han.self_ne_zero hu hperp
  have ha0 : a ≠ 0 := fun ha ↦ by
    have hinj : Projective.mk h han (e + u) heu' = Projective.mk h han u hu := τ.injective <|
      hq.trans (((Projective.mk_eq_mk_iff hz hu).mpr
        ⟨b, by rw [hz_eq, ha, op_zero, zero_smul, zero_add]⟩).trans hτu.symm)
    have hperp : h e (e + u) = 0 := by
      have hp := (Projective.perp_mk_iff (h := h) (han := han) he hu).mpr heu
      rwa [← hinj, Projective.perp_mk_iff] at hp
    rw [h.add_right, heu, add_zero] at hperp; exact han.self_ne_zero he hperp
  let α : K := a * b⁻¹
  have hα' : op α • f + u ≠ 0 := fun h0 ↦ by
    have hzz : h u (op α • f + u) = 0 := by rw [h0, h.zero_right]
    rw [h.add_right, h.op_smul_right, (apply_eq_zero_comm h).mp hfu, zero_mul, zero_add] at hzz
    exact han.self_ne_zero hu hzz
  have hEq : Projective.mk h han z hz = Projective.mk h han (op α • f + u) hα' :=
    (Projective.mk_eq_mk_iff hz hα').mpr
      ⟨b, by rw [hz_eq, smul_add, smul_smul, ← op_mul]; simp only [α, inv_mul_cancel_right₀ hb0]⟩
  exact ⟨α, mul_ne_zero ha0 (inv_ne_zero hb0), heu', hα', hq.trans hEq⟩

private lemma coeff_eq_of_perp_pair {h : StarHermitianForm K H} (han : IsAnisotropic h)
    {e f g m : H} (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hm : m ≠ 0)
    (heg : h e g = 0) (hem : h e m = 0) (hfg : h f g = 0) (hfm : h f m = 0) (hgm : h g m = 0)
    (τ : Projective h han ≃⊥ₒ Projective h han)
    (hτef : τ (Projective.mk h han e he) = Projective.mk h han f hf)
    (hτg : τ (Projective.mk h han g hg) = Projective.mk h han g hg)
    (hτm : τ (Projective.mk h han m hm) = Projective.mk h han m hm)
    (hτgm : ∃ hgm0 : g + m ≠ 0,
      τ (Projective.mk h han (g + m) hgm0) = Projective.mk h han (g + m) hgm0)
    {α₁ α₂ : K} {heg0 : e + g ≠ 0} {hα₁ : op α₁ • f + g ≠ 0}
    {hem0 : e + m ≠ 0} {hα₂ : op α₂ • f + m ≠ 0}
    (h1 : τ (Projective.mk h han (e + g) heg0) = Projective.mk h han (op α₁ • f + g) hα₁)
    (h2 : τ (Projective.mk h han (e + m) hem0) = Projective.mk h han (op α₂ • f + m) hα₂) :
    α₁ = α₂ := by
  let hpc := Projective.isPointClosed_projective h han
  obtain ⟨hgm0, hτgm_eq⟩ := hτgm
  obtain ⟨γ, _, he_gm, hγ, hτ_egm⟩ := exists_coeff_orthoEquiv_add han he hf hgm0
    (by rw [h.add_right, heg, hem, add_zero]) (by rw [h.add_right, hfg, hfm, add_zero])
    τ hτef hτgm_eq
  have hmem_a : τ (Projective.mk h han (e + (g + m)) he_gm) ∈
      singletonClosed hpc (Projective.mk h han (op α₁ • f + g) hα₁) ⊔
      singletonClosed hpc (Projective.mk h han m hm) := by
    have hmem0 : Projective.mk h han (e + (g + m)) he_gm ∈
        singletonClosed hpc (Projective.mk h han (e + g) heg0) ⊔
        singletonClosed hpc (Projective.mk h han m hm) :=
      (mem_join_singletonClosed_iff han heg0 hm he_gm).mpr ⟨1, 1, by simp [add_assoc]⟩
    have h1' := (OrthoClosed.mem_congr_iff τ).mpr (by rwa [τ.symm_apply_apply])
    rwa [(OrthoClosed.congr τ).map_sup, congr_singletonClosed, congr_singletonClosed,
      h1, hτm] at h1'
  rw [hτ_egm] at hmem_a
  obtain ⟨a₁, b₁, hdecomp1⟩ := (mem_join_singletonClosed_iff han hα₁ hm hγ).mp hmem_a
  have ha₁ : a₁ = 1 := by
    have hg_pair := congrArg (h g) hdecomp1
    simp only [h.add_right, h.op_smul_right, (apply_eq_zero_comm h).mp hfg, hgm,
      zero_mul, add_zero, zero_add] at hg_pair
    exact (mul_left_cancel₀ (han.self_ne_zero hg) (by rw [mul_one]; exact hg_pair)).symm
  have hγα₁ : γ = α₁ := by
    have hf_pair := congrArg (h f) hdecomp1
    simp only [h.add_right, h.op_smul_right, hfg, hfm, zero_mul, add_zero, ha₁, mul_one] at hf_pair
    exact mul_left_cancel₀ (han.self_ne_zero hf) hf_pair
  have hmem_b : τ (Projective.mk h han (e + (g + m)) he_gm) ∈
      singletonClosed hpc (Projective.mk h han (op α₂ • f + m) hα₂) ⊔
      singletonClosed hpc (Projective.mk h han g hg) := by
    have hmem0 : Projective.mk h han (e + (g + m)) he_gm ∈
        singletonClosed hpc (Projective.mk h han (e + m) hem0) ⊔
        singletonClosed hpc (Projective.mk h han g hg) :=
      (mem_join_singletonClosed_iff han hem0 hg he_gm).mpr
        ⟨1, 1, by simp only [op_one, one_smul]; abel⟩
    have h2' := (OrthoClosed.mem_congr_iff τ).mpr (by rwa [τ.symm_apply_apply])
    rwa [(OrthoClosed.congr τ).map_sup, congr_singletonClosed, congr_singletonClosed,
      h2, hτg] at h2'
  rw [hτ_egm] at hmem_b
  obtain ⟨a₂, b₂, hdecomp2⟩ := (mem_join_singletonClosed_iff han hα₂ hg hγ).mp hmem_b
  have ha₂ : a₂ = 1 := by
    have hm_pair := congrArg (h m) hdecomp2
    simp only [h.add_right, h.op_smul_right, (apply_eq_zero_comm h).mp hfm,
      (apply_eq_zero_comm h).mp hgm, zero_mul, add_zero, zero_add] at hm_pair
    exact (mul_left_cancel₀ (han.self_ne_zero hm) (by rw [mul_one]; exact hm_pair)).symm
  have hγα₂ : γ = α₂ := by
    have hf_pair := congrArg (h f) hdecomp2
    simp only [h.add_right, h.op_smul_right, hfg, hfm, zero_mul, add_zero, ha₂, mul_one] at hf_pair
    exact mul_left_cancel₀ (han.self_ne_zero hf) hf_pair
  exact hγα₁.symm.trans hγα₂

/-- **Mayet's equal-length symmetry lemma**: in any anisotropic `*`-Hermitian space `(K, H, h)`,
an automorphism fixing `{[e], [f]}^⊥` when `[e], [f]` share two mutually orthogonal
perpendiculars rescales `f` to `f'` with `h f' f' = h e e`. -/
theorem mayet_equalLength_of_orthoEquiv_fix_perp
    {h : StarHermitianForm K H} (han : IsAnisotropic h)
    {e f g m : H} (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hm : m ≠ 0)
    (heg : h e g = 0) (hem : h e m = 0) (hfg : h f g = 0) (hfm : h f m = 0) (hgm : h g m = 0)
    (τ : Projective h han ≃⊥ₒ Projective h han)
    (hτef : τ (Projective.mk h han e he) = Projective.mk h han f hf)
    (hfix : ∀ x : Projective h han,
      x ⊥ₒ Projective.mk h han e he → x ⊥ₒ Projective.mk h han f hf → τ x = x) :
    ∃ (f' : H) (hf' : f' ≠ 0),
      Projective.mk h han f' hf' = Projective.mk h han f hf ∧ h f' f' = h e e := by
  have hτg := hfix _ ((Projective.perp_mk_iff (h := h) (han := han) hg he).mpr
    ((apply_eq_zero_comm h).mp heg))
    ((Projective.perp_mk_iff (h := h) (han := han) hg hf).mpr ((apply_eq_zero_comm h).mp hfg))
  have hτm := hfix _ ((Projective.perp_mk_iff (h := h) (han := han) hm he).mpr
    ((apply_eq_zero_comm h).mp hem))
    ((Projective.perp_mk_iff (h := h) (han := han) hm hf).mpr ((apply_eq_zero_comm h).mp hfm))
  have hgm0 : g + m ≠ 0 := fun h0 ↦ by
    have hz : h g (g + m) = 0 := by rw [h0, h.zero_right]
    rw [h.add_right, hgm, add_zero] at hz; exact han.self_ne_zero hg hz
  have hτgm := hfix _ ((Projective.perp_mk_iff (h := h) (han := han) hgm0 he).mpr
      (by rw [h.add_left, (apply_eq_zero_comm h).mp heg, (apply_eq_zero_comm h).mp hem, add_zero]))
    ((Projective.perp_mk_iff (h := h) (han := han) hgm0 hf).mpr
      (by rw [h.add_left, (apply_eq_zero_comm h).mp hfg, (apply_eq_zero_comm h).mp hfm, add_zero]))
  obtain ⟨αg, hαg0, heg0, hαg', hτ_eg⟩ :=
    exists_coeff_orthoEquiv_add han he hf hg heg hfg τ hτef hτg
  obtain ⟨αm, _, _, _, hτ_em⟩ := exists_coeff_orthoEquiv_add han he hf hm hem hfm τ hτef hτm
  have hα_eq_gm := coeff_eq_of_perp_pair han he hf hg hm heg hem hfg hfm hgm τ hτef hτg hτm
    ⟨hgm0, hτgm⟩ hτ_eg hτ_em
  let s : K := -((h g g)⁻¹ * h e e)
  have hs0 : s ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (han.self_ne_zero hg))
    (han.self_ne_zero he))
  let g' : H := op s • g
  have hg'0 : g' ≠ 0 := fun h0 ↦ hg <| by
    simpa only [g', smul_smul, ← op_mul, mul_inv_cancel₀ hs0, op_one, one_smul, smul_zero] using
      congrArg (op s⁻¹ • ·) h0
  have heg' : h e g' = 0 := by dsimp only [g']; rw [h.op_smul_right, heg, zero_mul]
  have hfg' : h f g' = 0 := by dsimp only [g']; rw [h.op_smul_right, hfg, zero_mul]
  have hg'm : h g' m = 0 := by dsimp only [g']; rw [h.op_smul_left, hgm, mul_zero]
  have hτg' := hfix _ ((Projective.perp_mk_iff (h := h) (han := han) hg'0 he).mpr
    ((apply_eq_zero_comm h).mp heg'))
    ((Projective.perp_mk_iff (h := h) (han := han) hg'0 hf).mpr ((apply_eq_zero_comm h).mp hfg'))
  have hg'm0 : g' + m ≠ 0 := fun h0 ↦ by
    have hz : h g' (g' + m) = 0 := by rw [h0, h.zero_right]
    rw [h.add_right, hg'm, add_zero] at hz; exact han.self_ne_zero hg'0 hz
  have hτg'm := hfix _ ((Projective.perp_mk_iff (h := h) (han := han) hg'm0 he).mpr
      (by rw [h.add_left, (apply_eq_zero_comm h).mp heg', (apply_eq_zero_comm h).mp hem, add_zero]))
    ((Projective.perp_mk_iff (h := h) (han := han) hg'm0 hf).mpr
      (by rw [h.add_left, (apply_eq_zero_comm h).mp hfg', (apply_eq_zero_comm h).mp hfm, add_zero]))
  obtain ⟨αg', _, heg'0, hαg'', hτ_eg'⟩ :=
    exists_coeff_orthoEquiv_add han he hf hg'0 heg' hfg' τ hτef hτg'
  have hα_same : αg' = αg := (coeff_eq_of_perp_pair han he hf hg'0 hm heg' hem hfg' hfm hg'm
    τ hτef hτg' hτm ⟨hg'm0, hτg'm⟩ hτ_eg' hτ_em).trans hα_eq_gm.symm
  have horth_e : h (e + g) (e + g') = 0 := by
    dsimp only [g', s]
    simp only [h.add_left, h.add_right, h.op_smul_right,
      heg, (apply_eq_zero_comm h).mp heg, zero_mul, add_zero, zero_add]
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (han.self_ne_zero hg), one_mul, add_neg_cancel]
  have horth_f : h (op αg • f + g) (op αg • f + g') = 0 := by
    have hp2 := τ.map_perp_iff.mpr ((Projective.perp_mk_iff (h := h) (han := han) heg0 heg'0).mpr
      horth_e)
    rw [hτ_eg, hτ_eg', Projective.perp_mk_iff] at hp2
    have h' : op αg • f + g' ≠ 0 := by rwa [← hα_same]
    exact perp_of_eq_mk han hαg'' h' hαg'
      ((Projective.mk_eq_mk_iff h' hαg'').mpr ⟨1, by rw [op_one, one_smul, hα_same]⟩) hp2
  have hff_eq : h (op αg • f) (op αg • f) = h e e := by
    have hcalc : h (op αg • f + g) (op αg • f + g') = h (op αg • f) (op αg • f) - h e e := by
      dsimp only [g', s]
      simp only [h.add_left, h.add_right, h.op_smul_right, h.op_smul_left,
        hfg, (apply_eq_zero_comm h).mp hfg, mul_zero, zero_mul, add_zero, zero_add]
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (han.self_ne_zero hg), one_mul, sub_eq_add_neg]
    rwa [hcalc, sub_eq_zero] at horth_f
  have hf'_ne : op αg • f ≠ 0 := fun h0 ↦ hf <| by
    simpa only [smul_smul, ← op_mul, mul_inv_cancel₀ hαg0, op_one, one_smul, smul_zero] using
      congrArg (op αg⁻¹ • ·) h0
  exact ⟨op αg • f, hf'_ne, (Projective.mk_eq_mk_iff hf'_ne hf).mpr ⟨αg, rfl⟩, hff_eq⟩

end MayetLemma

/-- In a transitive anisotropic Hermitian space of infinite rank, `H` contains an infinite
pairwise orthogonal sequence of nonzero equal-length vectors. -/
theorem transitive_infinite_rank_equalLength_seq {K H X : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (han : IsAnisotropic h)
    [Orthoset X] (e : X ≃⊥ₒ Projective h han) (htr : IsTransitive X)
    (hrank : Order.Orthoset.rank X = ⊤) :
    ∃ u : ℕ → H, (∀ i, u i ≠ 0) ∧ (Pairwise fun i j ↦ h (u i) (u j) = 0) ∧
      ∀ i, h (u i) (u i) = h (u 0) (u 0) := by
  classical
  have htrP : IsTransitive (Projective h han) := e.isTransitive_iff.mp htr
  have hrankP : Order.Orthoset.rank (Projective h han) = ⊤ := e.rank_eq.symm.trans hrank
  obtain ⟨v, hvne, hvorth⟩ := exists_orthogonal_seq_of_infinite_rank han hrankP
  have hstep : ∀ i : ℕ, ∃ w : H, ∃ hw : w ≠ 0,
      Projective.mk h han w hw = Projective.mk h han (v i) (hvne i) ∧
        h w w = h (v 0) (v 0) := fun i ↦ by
    cases i with
    | zero => exact ⟨v 0, hvne 0, rfl, rfl⟩
    | succ n =>
      obtain ⟨τ, hτef, hfix⟩ := htrP (Projective.mk h han (v 0) (hvne 0))
        (Projective.mk h han (v (n + 1)) (hvne (n + 1)))
      exact mayet_equalLength_of_orthoEquiv_fix_perp han
        (hvne 0) (hvne (n + 1)) (hvne (n + 2)) (hvne (n + 3))
        (hvorth (by omega)) (hvorth (by omega))
        (hvorth (by omega)) (hvorth (by omega)) (hvorth (by omega)) τ hτef hfix
  let u : ℕ → H := fun i ↦ if hi : i = 0 then v 0 else Classical.choose (hstep i)
  have hu_spec : ∀ i : ℕ, ∃ hu : u i ≠ 0,
      Projective.mk h han (u i) hu = Projective.mk h han (v i) (hvne i) ∧
        h (u i) (u i) = h (v 0) (v 0) := fun i ↦ by
    dsimp only [u]; split_ifs with hi
    · subst hi; exact ⟨hvne 0, rfl, rfl⟩
    · exact Classical.choose_spec (hstep i)
  refine ⟨u, fun i ↦ (hu_spec i).1, fun {i j} hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    rw [← Projective.perp_mk_iff (h := h) (han := han) (hu_spec i).1 (hu_spec j).1,
      (hu_spec i).2.1, (hu_spec j).2.1, Projective.perp_mk_iff]
    exact hvorth hij
  · rw [show u 0 = v 0 by simp [u]]; exact (hu_spec i).2.2

/-! ### Semilinear Transport and Classical `ℓ²(ℕ, k)` Realizations (Sec 5) -/

section ClassicalHilbertRealization

open scoped OrthomodularSpace

/-- Semilinear Hilbert transport: `eX : X ≃⊥ₒ Projective h han` plus `eH` yields
`X ≃⊥ₒ Projective (hilbertForm k ι)`. -/
theorem semilinear_hilbert_orthoEquiv {K H X : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (han : IsAnisotropic h)
    [Orthoset X] (eX : X ≃⊥ₒ Projective h han)
    {k : RealDivKind} {ι : Type*} (φ : k.Carrier ≃⋆+* K)
    (eH : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ H)
    (he_smul : ∀ (a : k.Carrier) (x : lp (fun _ : ι ↦ k.Carrier) 2),
      eH (op a • x) = op (φ a) • eH x)
    (he_form : (∀ x y, h (eH x) (eH y) = φ (hilbertForm k ι x y)) ∨
      (∀ x y, h (eH x) (eH y) = -φ (hilbertForm k ι x y))) :
    Nonempty (X ≃⊥ₒ Projective (hilbertForm k ι) (hilbertForm_isAnisotropic k ι)) :=
  let ⟨eP⟩ := OrthomodularSpace.projective_orthoEquiv_hilbertForm_of_addEquiv han φ eH
    he_smul he_form
  ⟨eX.trans eP⟩

/-- **Theorem 5.1 (Solèr's theorem)** (`\label{thm:Soler}`): any orthomodular space `(K, H, h)`
containing an infinite set of mutually orthogonal vectors of equal length has division `*`-ring
`K` isomorphic to `ℝ`, `ℂ`, or `ℍ[ℝ]` (`RealDivKind`) and `H` semilinearly isomorphic to
`ℓ²(ι, k.Carrier)` for an infinite index type `ι`, intertwining `h` with `±φ ∘ hilbertForm k ι`.
Depends on `OrthomodularSpace.soler_orthomodular_hilbert`. -/
theorem soler_orthomodular_classical_hilbert.{u, v} {K : Type u} {H : Type v}
    [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    {S : Set H} (hS_inf : S.Infinite) (hS_orth : S.Pairwise fun x y ↦ h x y = 0)
    (hS_eq : ∀ x ∈ S, ∀ y ∈ S, h x x = h y y) :
    ∃ (k : RealDivKind) (ι : Type v) (φ : k.Carrier ≃⋆+* K)
      (e : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ H),
      Infinite ι ∧
      (∀ (a : k.Carrier) (x : lp (fun _ : ι ↦ k.Carrier) 2),
        e (op a • x) = op (φ a) • e x) ∧
      ((∀ x y, h (e x) (e y) = φ (hilbertForm k ι x y)) ∨
        (∀ x y, h (e x) (e y) = -φ (hilbertForm k ι x y))) :=
  soler_orthomodular_hilbert_of_infinite_set hom hS_inf hS_orth hS_eq

/-- **Theorem 5.3**: every transitive, irreducible, point-closed Sasaki space `X` of infinite
rank (`Order.Orthoset.rank X = ⊤`) is isomorphic as an orthoset to the projective orthoset of a
classical Hilbert space `ℓ²(ι, k.Carrier)` over `ℝ`, `ℂ`, or `ℍ[ℝ]` (`RealDivKind`) with
infinite index type `ι`. Depends on `OrthomodularSpace.maeda_maeda_representation` and
`OrthomodularSpace.soler_orthomodular_hilbert`. -/
theorem transitive_sasakiSpace_characterizes_classical_hilbert.{u} {X : Type u} [Orthoset X]
    (htr : IsTransitive X) (hirr : IsIrreducible X) (hpc : IsPointClosed X)
    (hS : IsSasakiSpace X) (hrank : Order.Orthoset.rank X = ⊤) :
    ∃ (k : RealDivKind) (ι : Type u) (_ : Infinite ι),
      Nonempty (X ≃⊥ₒ Projective (hilbertForm k ι) (hilbertForm_isAnisotropic k ι)) := by
  have hrank4 : (4 : ℕ∞) ≤ Order.Orthoset.rank X := hrank ▸ le_top
  obtain ⟨K, H, _, _, _, _, h, hom, eX, _⟩ :=
    sasakiSpace_characterizes_orthomodularSpace hirr hpc hS hrank4
  obtain ⟨u, hu_ne, hu_orth, hu_eq⟩ :=
    transitive_infinite_rank_equalLength_seq hom.isAnisotropic eX htr hrank
  obtain ⟨k, ι, φ, eH, hinf, he_smul, he_form⟩ :=
    soler_orthomodular_hilbert hom u hu_ne hu_orth hu_eq
  exact ⟨k, ι, hinf, semilinear_hilbert_orthoEquiv hom.isAnisotropic eX φ eH he_smul he_form⟩

/-- Concrete realization of classical Hilbert hypotheses on `ℓ²(ℕ, k.Carrier)` for
`k ∈ {ℝ, ℂ, ℍ[ℝ]}`. -/
theorem hilbertForm_nat_realizes_classical_hilbert_char (k : RealDivKind) :
    let h := hilbertForm k ℕ
    let han := hilbertForm_isAnisotropic k ℕ
    let X := Projective h han
    IsOrthomodular h ∧
      (∃ u : ℕ → lp (fun _ : ℕ ↦ k.Carrier) 2,
        (∀ i, u i ≠ 0) ∧ (Pairwise fun i j ↦ h (u i) (u j) = 0) ∧
        ∀ i, h (u i) (u i) = h (u 0) (u 0)) ∧
      IsPointClosed X ∧ IsIrreducible X ∧ IsTransitive X ∧ IsSasakiSpace X ∧
      Order.Orthoset.rank X = ⊤ :=
  ⟨hilbertForm_isOrthomodular k ℕ,
    ⟨fun i ↦ lp.single 2 i (1 : k.Carrier), single_one_ne_zero k,
      (hilbertForm_single_one_pairwise k).1,
      fun i ↦ by rw [(hilbertForm_single_one_pairwise k).2 i,
        (hilbertForm_single_one_pairwise k).2 0]⟩,
    Projective.isPointClosed_projective _ _,
    Projective.isIrreducible_projective _ _,
    isTransitive_projective_hilbertForm k ℕ,
    (projective_isSasakiSpace_of_isOrthomodular (hilbertForm_isOrthomodular k ℕ)).1,
    rank_projective_eq_top_of_orthogonal_seq (hilbertForm_isAnisotropic k ℕ)
      (fun i : ℕ ↦ lp.single 2 i (1 : k.Carrier)) (single_one_ne_zero k)
      (hilbertForm_single_one_pairwise k).1⟩

/-- Every classical `ℓ²(ℕ, k)` Hilbert space (`k ∈ {ℝ, ℂ, ℍ[ℝ]}`) is an orthomodular space whose
projective orthoset is a transitive, irreducible, point-closed Sasaki space of infinite rank. -/
theorem classical_hilbert_nat_realization (k : RealDivKind) :
    let h := hilbertForm k ℕ
    let han := hilbertForm_isAnisotropic k ℕ
    let X := Projective h han
    IsOrthomodular h ∧
      (∃ u : ℕ → lp (fun _ : ℕ ↦ k.Carrier) 2,
        (∀ i, u i ≠ 0) ∧ (Pairwise fun i j ↦ h (u i) (u j) = 0) ∧
        ∀ i, h (u i) (u i) = h (u 0) (u 0)) ∧
      IsPointClosed X ∧ IsIrreducible X ∧ IsTransitive X ∧ IsSasakiSpace X ∧
      Order.Orthoset.rank X = ⊤ :=
  hilbertForm_nat_realizes_classical_hilbert_char k

/-- Negative-definite real Hilbert witness `-hilbertForm .real ℕ`. -/
theorem neg_hilbertForm_nat_witness :
    IsOrthomodular (-hilbertForm .real ℕ) ∧
      ∃ u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        (∀ i, u i ≠ 0) ∧
        (Pairwise fun i j ↦ (-hilbertForm .real ℕ) (u i) (u j) = 0) ∧
        (∀ i, (-hilbertForm .real ℕ) (u i) (u i) = (-hilbertForm .real ℕ) (u 0) (u 0)) ∧
        (∀ i, (-hilbertForm .real ℕ) (u i) (u i) = (-1 : ℝ)) :=
  ⟨(isOrthomodular_neg_iff (hilbertForm .real ℕ)).mpr (hilbertForm_isOrthomodular .real ℕ),
    fun i ↦ lp.single 2 i (1 : ℝ), single_one_ne_zero .real,
    fun {i j} hij ↦ by
      dsimp only; rw [StarHermitianForm.neg_apply, neg_eq_zero]
      exact (hilbertForm_single_one_pairwise .real).1 hij,
    fun i ↦ by rw [StarHermitianForm.neg_apply, StarHermitianForm.neg_apply,
      (hilbertForm_single_one_pairwise .real).2 i, (hilbertForm_single_one_pairwise .real).2 0],
    fun i ↦ by rw [StarHermitianForm.neg_apply, (hilbertForm_single_one_pairwise .real).2 i]⟩

/-- Sign sharpness witness: `-hilbertForm .real ℕ` is an orthomodular space admitting an infinite
equal-length orthogonal sequence, yet admits no positive sign-preserving intertwining equivalence
with any `hilbertForm k ι`. -/
theorem neg_hilbertForm_nat_sign_sharpness.{v} :
    IsOrthomodular (-hilbertForm .real ℕ) ∧
      (∃ u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        (∀ i, u i ≠ 0) ∧
        (Pairwise fun i j ↦ (-hilbertForm .real ℕ) (u i) (u j) = 0) ∧
        (∀ i, (-hilbertForm .real ℕ) (u i) (u i) = (-hilbertForm .real ℕ) (u 0) (u 0))) ∧
      ¬ ∃ (k : RealDivKind) (ι : Type v) (φ : k.Carrier ≃⋆+* ℝ)
          (e : lp (fun _ : ι ↦ k.Carrier) 2 ≃+ lp (fun _ : ℕ ↦ ℝ) 2),
          ∀ x y, (-hilbertForm .real ℕ) (e x) (e y) = φ (hilbertForm k ι x y) := by
  obtain ⟨hom, u, hu_ne, hu_orth, hu_eq, _⟩ := neg_hilbertForm_nat_witness
  refine ⟨hom, ⟨u, hu_ne, hu_orth, hu_eq⟩, ?_⟩
  rintro ⟨k, ι, φ, e, hpos⟩
  let x : lp (fun _ : ι ↦ k.Carrier) 2 := e.symm (lp.single 2 0 (1 : ℝ))
  have hleft : (-hilbertForm .real ℕ) (e x) (e x) = -1 := by
    rw [e.apply_symm_apply, StarHermitianForm.neg_apply,
      (hilbertForm_single_one_pairwise .real).2 0]
  have hsq : hilbertForm k ι x x =
      ((‖x‖ : ℝ) • (1 : k.Carrier)) * ((‖x‖ : ℝ) • (1 : k.Carrier)) := by
    rw [hilbertForm_self, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, sq]
  have hright : (0 : ℝ) ≤ φ (hilbertForm k ι x x) := by
    rw [hsq, map_mul]; exact mul_self_nonneg _
  have heq := hpos x x; linarith

end ClassicalHilbertRealization

end Papers.arxiv_2207_09148
