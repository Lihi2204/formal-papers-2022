module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors",
   lipics-ccc-2022-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.9. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_9.Decomposition

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Direct Sum Construction for Tensor Space Decompositions (Lemma 25)

Formalization of Lemma 25 (the direct sum construction on `𝒮`) and its column-indexed /
iterated variants from Harm Derksen, Visu Makam, and Jeroen Zuiddam,
*Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors*
(LIPIcs CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.9`, §4.1, line 664).
-/

public section

namespace Papers.lipics_ccc_2022_9

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩

@[simp]
private lemma finCastEquiv_apply {a b : ℕ} (h : a = b) (x : Fin a) :
    finCastEquiv h x = Fin.cast h x := rfl

private def piLinEquiv (K : Type*) [Field K] {α β : Type*} (e : β ≃ α) :
    (α → K) ≃ₗ[K] (β → K) where
  toFun f b := f (e b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g a := g (e.symm a)
  left_inv f := by ext a; simp
  right_inv g := by ext b; simp

private lemma piLinEquiv_apply {K : Type*} [Field K] {α β : Type*} (e : β ≃ α)
    (f : α → K) (b : β) : piLinEquiv K e f b = f (e b) := rfl

private abbrev snocNat {d : ℕ} (n : Fin d → ℕ) (x : ℕ) : Fin (d + 1) → ℕ :=
  Fin.snoc (α := fun _ ↦ ℕ) n x

private lemma snocNat_castSucc {d : ℕ} (n : Fin d → ℕ) (x : ℕ) (i : Fin d) :
    snocNat n x i.castSucc = n i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) x n i

private lemma snocNat_last {d : ℕ} (n : Fin d → ℕ) (x : ℕ) :
    snocNat n x (Fin.last d) = x :=
  Fin.snoc_last (α := fun _ ↦ ℕ) x n

/-! ### Lemma 25: Direct sum construction (§4.1, line 664) -/

section DirectSumLemma25

private lemma exists_poly_subset_of_isOpen {K σ : Type*} [Field K]
    {U : Set (σ → K)} (hopen : @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K σ) U)
    (hne : U.Nonempty) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ ∀ z, MvPolynomial.aeval z p ≠ 0 → z ∈ U := by
  rw [AlgebraicGeometry.isOpen_affineZariski_iff] at hopen
  obtain ⟨I, hI⟩ := hopen; obtain ⟨z₀, hz₀⟩ := hne
  have hnot : z₀ ∉ MvPolynomial.zeroLocus K I := by rw [hI]; simp [hz₀]
  rw [MvPolynomial.mem_zeroLocus_iff] at hnot; push Not at hnot
  obtain ⟨p, hpI, hp0⟩ := hnot
  refine ⟨p, fun h0 ↦ hp0 (by simp [h0]), fun z hz ↦ ?_⟩
  by_contra hzU
  exact hz ((by rw [hI]; exact hzU : z ∈ MvPolynomial.zeroLocus K I) p hpI)

private lemma exists_sumRingEquiv_coeff_ne_zero {K σ τ : Type*} [Field K]
    (p : MvPolynomial (σ ⊕ τ) K) (hp : p ≠ 0) :
    ∃ m : σ →₀ ℕ, ((MvPolynomial.sumRingEquiv K σ τ) p).coeff m ≠ 0 := by
  have hq0 : (MvPolynomial.sumRingEquiv K σ τ) p ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.sumRingEquiv K σ τ).injective).2 hp
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hq0
  exact ⟨m, MvPolynomial.mem_support_iff.1 hm⟩

private lemma exists_eval_fiber_ne_zero {K σ τ : Type*} [Field K] [Infinite K]
    (p : MvPolynomial (σ ⊕ τ) K) (m : σ →₀ ℕ) (y : τ → K)
    (hm : MvPolynomial.eval y (((MvPolynomial.sumRingEquiv K σ τ) p).coeff m) ≠ 0) :
    ∃ x : σ → K, MvPolynomial.aeval (Sum.elim x y) p ≠ 0 := by
  let r : MvPolynomial σ K := MvPolynomial.map (MvPolynomial.eval y)
    ((MvPolynomial.sumRingEquiv K σ τ) p)
  have hr0 : r ≠ 0 := fun h0 ↦ hm (by
    have hc := congrArg (fun f : MvPolynomial σ K ↦ f.coeff m) h0
    rw [MvPolynomial.coeff_map] at hc
    simpa using hc)
  have hnot : r ∉ MvPolynomial.vanishingIdeal K (Set.univ : Set (σ → K)) := by
    rw [MvPolynomial.vanishingIdeal_univ]; exact hr0
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot; push Not at hnot
  obtain ⟨x, -, hx⟩ := hnot
  refine ⟨x, ?_⟩
  have hcomp : ((MvPolynomial.eval x).comp
      ((MvPolynomial.map (MvPolynomial.eval y)).comp
        (MvPolynomial.sumRingEquiv K σ τ).toRingHom)) =
      (MvPolynomial.aeval (Sum.elim x y)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ by simp [MvPolynomial.sumRingEquiv_C]) (fun s ↦ ?_)
    rcases s with s | t <;> simp [MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.sumRingEquiv_X_inr]
  have hx' : ((MvPolynomial.eval x).comp
      ((MvPolynomial.map (MvPolynomial.eval y)).comp
        (MvPolynomial.sumRingEquiv K σ τ).toRingHom)) p ≠ 0 := by
    change MvPolynomial.eval x r ≠ 0
    simpa [MvPolynomial.coe_aeval_eq_eval] using hx
  rwa [hcomp] at hx'

private lemma exists_eval_proj_ne_zero {K σ₁ σ₂ τ : Type*} [Field K] [Infinite K]
    (p₁ : MvPolynomial (σ₁ ⊕ τ) K) (hp₁ : p₁ ≠ 0)
    (p₂ : MvPolynomial (σ₂ ⊕ τ) K) (hp₂ : p₂ ≠ 0) :
    ∃ (y : τ → K) (x₁ : σ₁ → K) (x₂ : σ₂ → K),
      MvPolynomial.aeval (Sum.elim x₁ y) p₁ ≠ 0 ∧
      MvPolynomial.aeval (Sum.elim x₂ y) p₂ ≠ 0 := by
  obtain ⟨m₁, hm₁⟩ := exists_sumRingEquiv_coeff_ne_zero p₁ hp₁
  obtain ⟨m₂, hm₂⟩ := exists_sumRingEquiv_coeff_ne_zero p₂ hp₂
  let c₁ := ((MvPolynomial.sumRingEquiv K σ₁ τ) p₁).coeff m₁
  let c₂ := ((MvPolynomial.sumRingEquiv K σ₂ τ) p₂).coeff m₂
  have hnot : c₁ * c₂ ∉ MvPolynomial.vanishingIdeal K (Set.univ : Set (τ → K)) := by
    rw [MvPolynomial.vanishingIdeal_univ]; exact mul_ne_zero hm₁ hm₂
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot; push Not at hnot
  obtain ⟨y, -, hy⟩ := hnot
  rw [map_mul] at hy
  simp only [mul_ne_zero_iff] at hy
  obtain ⟨x₁, hx₁⟩ := exists_eval_fiber_ne_zero p₁ m₁ y
    (by simpa [MvPolynomial.coe_aeval_eq_eval] using hy.1)
  obtain ⟨x₂, hx₂⟩ := exists_eval_fiber_ne_zero p₂ m₂ y
    (by simpa [MvPolynomial.coe_aeval_eq_eval] using hy.2)
  exact ⟨y, x₁, x₂, hx₁, hx₂⟩

private def lastComplEquiv {d : ℕ} (n' : Fin d → ℕ) (x : ℕ) :
    (∀ k : ({Fin.last d}ᶜ : Set (Fin (d + 1))), Fin (snocNat n' x k)) ≃
      (∀ i : Fin d, Fin (n' i)) where
  toFun y i := Fin.cast (snocNat_castSucc n' x i) (y ⟨i.castSucc, Fin.castSucc_ne_last i⟩)
  invFun z k :=
    let i : Fin d := ⟨k.1.val, Nat.lt_of_le_of_ne (Fin.is_le k.1) (Fin.val_ne_of_ne k.2)⟩
    have hcast : snocNat n' x k.1 = n' i := by
      rw [show k.1 = i.castSucc from Fin.ext rfl, snocNat_castSucc]
    Fin.cast hcast.symm (z i)
  left_inv _ := funext fun _ ↦ Fin.ext (by simp)
  right_inv _ := funext fun _ ↦ Fin.ext (by simp)

private def decompSnocEquiv {d : ℕ} (n' : Fin d → ℕ) (m : ℕ) (a : Fin d → ℕ) (b : ℕ) :
    DecompTupleIdx (snocNat n' m) (snocNat a b) ≃
      ((i : Fin d) × Fin (a i) ×
        (∀ k : ({i.castSucc}ᶜ : Set (Fin (d + 1))), Fin (snocNat n' m k))) ⊕
      (Fin b × (∀ i : Fin d, Fin (n' i))) where
  toFun p := Fin.lastCases
    (fun ⟨t, y⟩ ↦ Sum.inr (Fin.cast (snocNat_last a b) t, lastComplEquiv n' m y))
    (fun i ⟨t, y⟩ ↦ Sum.inl ⟨i, Fin.cast (snocNat_castSucc a b i) t, y⟩) p.1 p.2
  invFun
    | Sum.inl ⟨i, t, y⟩ => ⟨i.castSucc, Fin.cast (snocNat_castSucc a b i).symm t, y⟩
    | Sum.inr ⟨t, z⟩ =>
        ⟨Fin.last d, Fin.cast (snocNat_last a b).symm t, (lastComplEquiv n' m).symm z⟩
  left_inv p := by
    rcases p with ⟨j, t, y⟩
    induction j using Fin.lastCases <;> simp [Fin.lastCases_last, Fin.lastCases_castSucc]
  right_inv
    | Sum.inl ⟨_, _, _⟩ => by simp [Fin.lastCases_castSucc]
    | Sum.inr ⟨_, _⟩ => by simp [Fin.lastCases_last]

private def snocCastFin {d : ℕ} (n' : Fin d → ℕ) (x y : ℕ) (k : Fin (d + 1))
    (hk : k ≠ Fin.last d) : Fin (snocNat n' x k) ≃ Fin (snocNat n' y k) :=
  let l : Fin d := ⟨k.val, Nat.lt_of_le_of_ne (Fin.is_le k) (Fin.val_ne_of_ne hk)⟩
  have h1 : snocNat n' x k = n' l := by rw [show k = l.castSucc from Fin.ext rfl, snocNat_castSucc]
  have h2 : snocNat n' y k = n' l := by rw [show k = l.castSucc from Fin.ext rfl, snocNat_castSucc]
  finCastEquiv (h1.trans h2.symm)

@[simp]
private lemma snocCastFin_val {d : ℕ} (n' : Fin d → ℕ) (x y : ℕ) (k : Fin (d + 1))
    (hk : k ≠ Fin.last d) (a : Fin (snocNat n' x k)) :
    (snocCastFin n' x y k hk a).val = a.val := rfl

private lemma mem_iSup_fin_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k : ℕ} (M : Fin k → Submodule K V) (v : V) :
    v ∈ ⨆ i, M i ↔ ∃ f : ∀ i, M i, ∑ i, (f i : V) = v := by
  refine ⟨fun hv ↦ ?_, fun ⟨f, hf⟩ ↦ hf ▸ Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem i (f i).2⟩
  induction k generalizing v with
  | zero =>
    rw [iSup_of_empty, Submodule.mem_bot] at hv
    exact ⟨fun i ↦ i.elim0, by simp [hv]⟩
  | succ k ih =>
    have hsplit : (⨆ i : Fin (k + 1), M i) = (⨆ i : Fin k, M i.castSucc) ⊔ M (Fin.last k) :=
      le_antisymm (iSup_le (Fin.lastCases le_sup_right
        (fun i ↦ (le_iSup (fun j ↦ M j.castSucc) i).trans le_sup_left)))
        (sup_le (iSup_le fun i ↦ le_iSup M i.castSucc) (le_iSup M (Fin.last k)))
    rw [hsplit, Submodule.mem_sup] at hv
    obtain ⟨u, hu, w, hw, rfl⟩ := hv
    obtain ⟨f, hf⟩ := ih (fun i ↦ M i.castSucc) u hu
    exact ⟨Fin.lastCases ⟨w, hw⟩ f, by simp [Fin.sum_univ_castSucc, hf]⟩

/-- **Lemma 25 (Direct sum construction, last column, §4.1, line 664)**:
if `(n', m₁) / (a₁, b) ∈ 𝒮` and `(n', m₂) / (a₂, b) ∈ 𝒮`, then
`(n', m₁ + m₂) / (a₁ + a₂, b) ∈ 𝒮`. -/
theorem lemma_25 {K : Type*} [Field K] [Infinite K] {d : ℕ}
    (n' : Fin d → ℕ) (m₁ m₂ : ℕ) (a₁ a₂ : Fin d → ℕ) (b : ℕ)
    (h₁ : HasGenericTensorDecomp K (Fin.snoc n' m₁) (Fin.snoc a₁ b))
    (h₂ : HasGenericTensorDecomp K (Fin.snoc n' m₂) (Fin.snoc a₂ b)) :
    HasGenericTensorDecomp K (Fin.snoc n' (m₁ + m₂)) (Fin.snoc (a₁ + a₂) b) := by
  change HasGenericTensorDecomp K (snocNat n' (m₁ + m₂)) (snocNat (a₁ + a₂) b)
  let n₁ := snocNat n' m₁; let n₂ := snocNat n' m₂; let n := snocNat n' (m₁ + m₂)
  let c₁ := snocNat a₁ b; let c₂ := snocNat a₂ b; let c := snocNat (a₁ + a₂) b
  rw [hasGenericTensorDecomp_iff, hasGenericSliceCover_iff] at h₁ h₂
  obtain ⟨hp₁, U₁, ho₁, hne₁, hU₁⟩ := h₁
  obtain ⟨hp₂, U₂, ho₂, hne₂, hU₂⟩ := h₂
  rw [isDecompParam_iff] at hp₁ hp₂
  have hparam : IsDecompParam n c := by
    rw [isDecompParam_iff]
    refine ⟨Fin.lastCases (by
        have hpos₁ := hp₁.1 (Fin.last d); simp only [snocNat_last] at hpos₁
        simpa [n, snocNat_last] using Nat.add_pos_left hpos₁ m₂)
      (fun i ↦ by simpa [n, snocNat_castSucc] using hp₁.1 i.castSucc), ?_⟩
    have hs₁ := hp₁.2; have hs₂ := hp₂.2
    simp only [n, c, snocNat, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply] at hs₁ hs₂ ⊢
    calc (∑ i : Fin d, (a₁ i + a₂ i) * n' i) + b * (m₁ + m₂)
        = ((∑ i : Fin d, a₁ i * n' i) + b * m₁) +
            ((∑ i : Fin d, a₂ i * n' i) + b * m₂) := by
          simp_rw [add_mul, Finset.sum_add_distrib]; ring
      _ = (∏ i : Fin d, n' i) * m₁ + (∏ i : Fin d, n' i) * m₂ := by rw [hs₁, hs₂]
      _ = (∏ i : Fin d, n' i) * (m₁ + m₂) := by ring
  rw [hasGenericTensorDecomp_iff_exists_submodules]
  refine ⟨hparam, ?_⟩
  obtain ⟨p₁, hp₁_nz, hp₁_sub⟩ := exists_poly_subset_of_isOpen ho₁ hne₁
  obtain ⟨p₂, hp₂_nz, hp₂_sub⟩ := exists_poly_subset_of_isOpen ho₂ hne₂
  let e₁ := decompSnocEquiv n' m₁ a₁ b; let e₂ := decompSnocEquiv n' m₂ a₂ b
  have hq₁_nz : MvPolynomial.rename e₁ p₁ ≠ 0 := fun h0 ↦ hp₁_nz (by
    simpa using congrArg (MvPolynomial.rename e₁.symm) h0)
  have hq₂_nz : MvPolynomial.rename e₂ p₂ ≠ 0 := fun h0 ↦ hp₂_nz (by
    simpa using congrArg (MvPolynomial.rename e₂.symm) h0)
  obtain ⟨y, x₁, x₂, hx₁, hx₂⟩ := exists_eval_proj_ne_zero _ hq₁_nz _ hq₂_nz
  let B₁ : DecompTupleIdx n₁ c₁ → K := Sum.elim x₁ y ∘ e₁
  let B₂ : DecompTupleIdx n₂ c₂ → K := Sum.elim x₂ y ∘ e₂
  obtain ⟨hli₁, hcov₁⟩ := hU₁ B₁ (hp₁_sub B₁ (by simpa [B₁, MvPolynomial.aeval_rename] using hx₁))
  obtain ⟨hli₂, hcov₂⟩ := hU₂ B₂ (hp₂_sub B₂ (by simpa [B₂, MvPolynomial.aeval_rename] using hx₂))
  let W₁ := fun j ↦ decompTupleSubmodule K B₁ j
  let W₂ := fun j ↦ decompTupleSubmodule K B₂ j
  have hdim₁ (j : Fin (d + 1)) : Module.finrank K (W₁ j) = c₁ j := by
    have h := finrank_span_eq_card (hli₁ j)
    rw [← decompTupleSubmodule_eq_span, Fintype.card_fin] at h; exact h
  have hdim₂ (j : Fin (d + 1)) : Module.finrank K (W₂ j) = c₂ j := by
    have h := finrank_span_eq_card (hli₂ j)
    rw [← decompTupleSubmodule_eq_span, Fintype.card_fin] at h; exact h
  let W₀ : Submodule K ((∀ i : Fin d, Fin (n' i)) → K) :=
    Submodule.span K (Set.range fun t : Fin b ↦ fun z ↦ y (t, z))
  have hW_last (x : ℕ) (a : Fin d → ℕ) (B : DecompTupleIdx (snocNat n' x) (snocNat a b) → K)
      (hB : ∀ t z, B ⟨Fin.last d, (Fin.cast (snocNat_last a b).symm t,
        (lastComplEquiv n' x).symm z)⟩ = y (t, z)) :
      decompTupleSubmodule K B (Fin.last d) =
        W₀.map (piLinEquiv K (lastComplEquiv n' x)).toLinearMap := by
    rw [decompTupleSubmodule_eq_span, Submodule.map_span, ← Set.range_comp]
    let eB : Fin (snocNat a b (Fin.last d)) ≃ Fin b := finCastEquiv (snocNat_last a b)
    rw [← eB.surjective.range_comp]
    refine congrArg (Submodule.span K) (congrArg Set.range (funext fun t ↦ funext fun z ↦ ?_))
    simp only [Function.comp_apply, decompTupleGen_apply, piLinEquiv_apply, LinearEquiv.coe_coe]
    exact hB (Fin.cast (snocNat_last a b) t) (lastComplEquiv n' x z)
  have hW₁_last : W₁ (Fin.last d) = W₀.map (piLinEquiv K (lastComplEquiv n' m₁)).toLinearMap :=
    hW_last m₁ a₁ B₁ fun t z ↦ by simp [B₁, e₁, decompSnocEquiv, Fin.lastCases_last]
  have hW₂_last : W₂ (Fin.last d) = W₀.map (piLinEquiv K (lastComplEquiv n' m₂)).toLinearMap :=
    hW_last m₂ a₂ B₂ fun t z ↦ by simp [B₂, e₂, decompSnocEquiv, Fin.lastCases_last]
  have hW₀_dim : Module.finrank K W₀ = b := by
    have h1 := hdim₁ (Fin.last d)
    rw [hW₁_last, LinearEquiv.finrank_map_eq] at h1; simpa [c₁, snocNat_last] using h1
  let splitAll : ((∀ j, Fin (n j)) → K) →ₗ[K]
      (((∀ j, Fin (n₁ j)) → K) × ((∀ j, Fin (n₂ j)) → K)) :=
    { toFun := fun T ↦
        (fun x ↦ T (Fin.lastCases (Fin.cast (snocNat_last n' (m₁ + m₂)).symm
            (Fin.castAdd m₂ (Fin.cast (snocNat_last n' m₁) (x (Fin.last d)))))
          (fun i ↦ snocCastFin n' m₁ (m₁ + m₂) i.castSucc (Fin.castSucc_ne_last i)
            (x i.castSucc))),
         fun x ↦ T (Fin.lastCases (Fin.cast (snocNat_last n' (m₁ + m₂)).symm
            (Fin.natAdd m₁ (Fin.cast (snocNat_last n' m₂) (x (Fin.last d)))))
          (fun i ↦ snocCastFin n' m₂ (m₁ + m₂) i.castSucc (Fin.castSucc_ne_last i)
            (x i.castSucc))))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let joinAll : (((∀ j, Fin (n₁ j)) → K) × ((∀ j, Fin (n₂ j)) → K)) →ₗ[K]
      ((∀ j, Fin (n j)) → K) :=
    { toFun := fun (T₁, T₂) x ↦
        if hlt : (x (Fin.last d)).val < m₁ then
          T₁ (Fin.lastCases (Fin.cast (snocNat_last n' m₁).symm ⟨(x (Fin.last d)).val, hlt⟩)
            (fun i ↦ snocCastFin n' (m₁ + m₂) m₁ i.castSucc (Fin.castSucc_ne_last i)
              (x i.castSucc)))
        else
          T₂ (Fin.lastCases (Fin.cast (snocNat_last n' m₂).symm
              ⟨(x (Fin.last d)).val - m₁, by
                have h2 := (x (Fin.last d)).isLt; simp only [n, snocNat_last] at h2; omega⟩)
            (fun i ↦ snocCastFin n' (m₁ + m₂) m₂ i.castSucc (Fin.castSucc_ne_last i)
              (x i.castSucc)))
      map_add' := fun _ _ ↦ by
        ext x; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by
        ext x; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> rfl }
  have hjoin_split (T : (∀ j, Fin (n j)) → K) : joinAll (splitAll T) = T := by
    ext x; dsimp only [joinAll, splitAll, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with hlt
    · congr 1; funext j; induction j using Fin.lastCases with
      | last => apply Fin.ext; simp [Fin.lastCases_last]
      | cast i => apply Fin.ext; simp [Fin.lastCases_castSucc]
    · congr 1; funext j; induction j using Fin.lastCases with
      | last => apply Fin.ext; simp [Fin.lastCases_last]; omega
      | cast i => apply Fin.ext; simp [Fin.lastCases_castSucc]
  let complJoin (i : Fin d) :
      (((∀ k : ({i.castSucc}ᶜ : Set (Fin (d + 1))), Fin (n₁ k)) → K) ×
       ((∀ k : ({i.castSucc}ᶜ : Set (Fin (d + 1))), Fin (n₂ k)) → K)) ≃ₗ[K]
      ((∀ k : ({i.castSucc}ᶜ : Set (Fin (d + 1))), Fin (n k)) → K) :=
    { toFun := fun (f₁, f₂) y ↦
        if hlt : (y ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).val < m₁ then
          f₁ fun k ↦ if hk : k.1 = Fin.last d then
              Fin.cast (show m₁ = n₁ k.1 by rw [hk]; exact (snocNat_last n' m₁).symm)
                ⟨(y ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).val, hlt⟩
            else snocCastFin n' (m₁ + m₂) m₁ k.1 hk (y k)
        else
          f₂ fun k ↦ if hk : k.1 = Fin.last d then
              Fin.cast (show m₂ = n₂ k.1 by rw [hk]; exact (snocNat_last n' m₂).symm)
                ⟨(y ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).val - m₁, by
                  have h2 := (y ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).isLt
                  simp only [n, snocNat_last] at h2; omega⟩
            else snocCastFin n' (m₁ + m₂) m₂ k.1 hk (y k)
      map_add' := fun _ _ ↦ by
        ext y; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by
        ext y; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> rfl
      invFun := fun f ↦
        (fun y₁ ↦ f fun k ↦ if hk : k.1 = Fin.last d then
            Fin.cast (show m₁ + m₂ = n k.1 by rw [hk]; exact (snocNat_last n' (m₁ + m₂)).symm)
              (Fin.castAdd m₂ (Fin.cast
                (show n₁ k.1 = m₁ by rw [hk]; exact snocNat_last n' m₁) (y₁ k)))
          else snocCastFin n' m₁ (m₁ + m₂) k.1 hk (y₁ k),
         fun y₂ ↦ f fun k ↦ if hk : k.1 = Fin.last d then
            Fin.cast (show m₁ + m₂ = n k.1 by rw [hk]; exact (snocNat_last n' (m₁ + m₂)).symm)
              (Fin.natAdd m₁ (Fin.cast
                (show n₂ k.1 = m₂ by rw [hk]; exact snocNat_last n' m₂) (y₂ k)))
          else snocCastFin n' m₂ (m₁ + m₂) k.1 hk (y₂ k))
      left_inv := fun ⟨_, _⟩ ↦ by
        ext y₁
        · dsimp only
          simp only [↓reduceDIte, Fin.val_cast, Fin.val_castAdd]
          have hlt : (y₁ ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).val < m₁ := by
            simpa [n₁, snocNat_last] using
              (y₁ ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).isLt
          simp only [hlt, ↓reduceDIte]
          congr 1; funext k; by_cases hk : k.1 = Fin.last d
          · have hk' : k = ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩ := Subtype.ext hk
            subst hk'; simp
          · simp only [hk, ↓reduceDIte]; apply Fin.ext; simp
        · dsimp only
          simp only [↓reduceDIte, Fin.val_cast, Fin.val_natAdd]
          have hlt : ¬ m₁ + (y₁ ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).val < m₁ := by omega
          simp only [hlt, ↓reduceDIte]
          congr 1; funext k; by_cases hk : k.1 = Fin.last d
          · have hk' : k = ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩ := Subtype.ext hk
            subst hk'; simp
          · simp only [hk, ↓reduceDIte]; apply Fin.ext; simp
      right_inv := fun f ↦ by
        ext y; dsimp only; by_cases hlt : (y ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).val < m₁
        · simp only [hlt, ↓reduceDIte]
          congr 1; funext k; by_cases hk : k.1 = Fin.last d
          · have hk' : k = ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩ := Subtype.ext hk
            subst hk'; simp
          · simp only [hk, ↓reduceDIte]; apply Fin.ext; simp
        · simp only [hlt, ↓reduceDIte]
          congr 1; funext k; by_cases hk : k.1 = Fin.last d
          · have hk' : k = ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩ := Subtype.ext hk
            subst hk'; simp only [↓reduceDIte]; apply Fin.ext
            have hy := (y ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).isLt
            simp only [n, snocNat_last] at hy; simp; omega
          · simp only [hk, ↓reduceDIte]; apply Fin.ext; simp }
  let W : ∀ j : Fin (d + 1),
      Submodule K ((∀ k : ({j}ᶜ : Set (Fin (d + 1))), Fin (n k)) → K) :=
    Fin.lastCases (W₀.map (piLinEquiv K (lastComplEquiv n' (m₁ + m₂))).toLinearMap) fun i ↦
      ((W₁ i.castSucc).prod (W₂ i.castSucc)).map (complJoin i).toLinearMap
  refine ⟨W, fun j ↦ Fin.lastCases
    (by rw [(LinearEquiv.ofEq _ _ Fin.lastCases_last).finrank_eq,
      LinearEquiv.finrank_map_eq, hW₀_dim, snocNat_last])
    (fun i ↦ by
      let pEquiv : ↥((W₁ i.castSucc).prod (W₂ i.castSucc)) ≃ₗ[K]
          ↥(W₁ i.castSucc) × ↥(W₂ i.castSucc) :=
        { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [(LinearEquiv.ofEq _ _ (Fin.lastCases_castSucc i)).finrank_eq,
        LinearEquiv.finrank_map_eq, pEquiv.finrank_eq, Module.finrank_prod,
        hdim₁ i.castSucc, hdim₂ i.castSucc]
      simp [c₁, c₂]) j, ?_⟩
  have hmem_join (j : Fin (d + 1)) (S₁ : (∀ k, Fin (n₁ k)) → K)
      (S₂ : (∀ k, Fin (n₂ k)) → K) (hS₁ : S₁ ∈ sliceLift K j (W₁ j))
      (hS₂ : S₂ ∈ sliceLift K j (W₂ j)) :
      joinAll (S₁, S₂) ∈ sliceLift K j (W j) := by
    rw [mem_sliceLift_iff]; intro a
    induction j using Fin.lastCases with
    | last =>
      dsimp only [W]; rw [Fin.lastCases_last]
      have hlast_pt (x : ℕ) (S : (∀ k, Fin (snocNat n' x k)) → K)
          (bIdx : Fin (snocNat n' x (Fin.last d)))
          (hS : sliceAt K (Fin.last d) bIdx S ∈
            W₀.map (piLinEquiv K (lastComplEquiv n' x)).toLinearMap)
          (hEq : ∀ y, sliceAt K (Fin.last d) a (joinAll (S₁, S₂)) y =
            sliceAt K (Fin.last d) bIdx S ((lastComplEquiv n' x).symm fun i ↦
              Fin.cast (snocNat_castSucc n' (m₁ + m₂) i)
                (y ⟨i.castSucc, Fin.castSucc_ne_last i⟩))) :
          sliceAt K (Fin.last d) a (joinAll (S₁, S₂)) ∈
            W₀.map (piLinEquiv K (lastComplEquiv n' (m₁ + m₂))).toLinearMap := by
        obtain ⟨u, hu, hu_eq⟩ := hS
        refine ⟨u, hu, by
          ext y; rw [hEq y]
          have hpt := congrFun hu_eq ((lastComplEquiv n' x).symm fun i ↦
            Fin.cast (snocNat_castSucc n' (m₁ + m₂) i)
              (y ⟨i.castSucc, Fin.castSucc_ne_last i⟩))
          simp only [LinearEquiv.coe_coe, piLinEquiv_apply, Equiv.apply_symm_apply] at hpt ⊢
          rw [← hpt]; rfl⟩
      by_cases hlt : a.val < m₁
      · refine hlast_pt m₁ S₁ (Fin.cast (snocNat_last n' m₁).symm ⟨a.val, hlt⟩)
          (hW₁_last ▸ (mem_sliceLift_iff (K := K)).1 hS₁ _) fun y ↦ ?_
        simp only [sliceAt_apply, joinAll, LinearMap.coe_mk, AddHom.coe_mk]
        have hlt' : (Function.subtypeNeLift (M := fun k ↦ Fin (n k))
            (Fin.last d) y a (Fin.last d)).val < m₁ := by
          simpa [Function.subtypeNeLift_compl_self] using hlt
        simp only [hlt', ↓reduceDIte]
        congr 1; funext k; induction k using Fin.lastCases with
        | last => apply Fin.ext; simp [Function.subtypeNeLift_compl_self]
        | cast i =>
          apply Fin.ext
          simp [Function.subtypeNeLift_compl_of_ne _ _ _ _ (Fin.castSucc_ne_last i),
            lastComplEquiv]
      · have hlt₂ : a.val - m₁ < m₂ := by
          have := a.isLt; simp only [n, snocNat_last] at this; omega
        refine hlast_pt m₂ S₂ (Fin.cast (snocNat_last n' m₂).symm ⟨a.val - m₁, hlt₂⟩)
          (hW₂_last ▸ (mem_sliceLift_iff (K := K)).1 hS₂ _) fun y ↦ ?_
        simp only [sliceAt_apply, joinAll, LinearMap.coe_mk, AddHom.coe_mk]
        have hlt' : ¬ (Function.subtypeNeLift (M := fun k ↦ Fin (n k))
            (Fin.last d) y a (Fin.last d)).val < m₁ := by
          simpa [Function.subtypeNeLift_compl_self] using hlt
        simp only [hlt', ↓reduceDIte]
        congr 1; funext k; induction k using Fin.lastCases with
        | last => apply Fin.ext; simp [Function.subtypeNeLift_compl_self]
        | cast i =>
          apply Fin.ext
          simp [Function.subtypeNeLift_compl_of_ne _ _ _ _ (Fin.castSucc_ne_last i),
            lastComplEquiv]
    | cast i =>
      dsimp only [W]; rw [Fin.lastCases_castSucc]
      refine ⟨(sliceAt K i.castSucc (snocCastFin n' (m₁ + m₂) m₁ i.castSucc
          (Fin.castSucc_ne_last i) a) S₁,
        sliceAt K i.castSucc (snocCastFin n' (m₁ + m₂) m₂ i.castSucc
          (Fin.castSucc_ne_last i) a) S₂),
        ⟨(mem_sliceLift_iff (K := K)).1 hS₁ _, (mem_sliceLift_iff (K := K)).1 hS₂ _⟩, ?_⟩
      ext y
      simp only [complJoin, sliceAt_apply, joinAll, LinearMap.coe_mk, AddHom.coe_mk]
      have heq_last : (Function.subtypeNeLift (M := fun k ↦ Fin (n k)) i.castSucc y a
          (Fin.last d)).val = (y ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).val := by
        simp [Function.subtypeNeLift_compl_of_ne _ _ _ _ (Fin.castSucc_ne_last i).symm]
      by_cases hlt : (y ⟨Fin.last d, (Fin.castSucc_ne_last i).symm⟩).val < m₁
      · have hlt' : (Function.subtypeNeLift (M := fun k ↦ Fin (n k)) i.castSucc y a
            (Fin.last d)).val < m₁ := by rw [heq_last]; exact hlt
        simp only [hlt, hlt', ↓reduceDIte]; congr 1; funext k
        induction k using Fin.lastCases with
        | last => apply Fin.ext; simp [Function.subtypeNeLift_compl_of_ne _ _ _ _
            (Fin.castSucc_ne_last i).symm]
        | cast l =>
          by_cases hli : l = i
          · subst hli; apply Fin.ext; simp [Function.subtypeNeLift_compl_self]
          · apply Fin.ext
            have hne : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_injective d h)
            simp [Function.subtypeNeLift_compl_of_ne _ _ _ _ hne, Fin.castSucc_ne_last l]
      · have hlt' : ¬ (Function.subtypeNeLift (M := fun k ↦ Fin (n k)) i.castSucc y a
            (Fin.last d)).val < m₁ := by rw [heq_last]; exact hlt
        simp only [hlt, hlt', ↓reduceDIte]; congr 1; funext k
        induction k using Fin.lastCases with
        | last => apply Fin.ext; simp [Function.subtypeNeLift_compl_of_ne _ _ _ _
            (Fin.castSucc_ne_last i).symm]
        | cast l =>
          by_cases hli : l = i
          · subst hli; apply Fin.ext; simp [Function.subtypeNeLift_compl_self]
          · apply Fin.ext
            have hne : l.castSucc ≠ i.castSucc := fun h ↦ hli (Fin.castSucc_injective d h)
            simp [Function.subtypeNeLift_compl_of_ne _ _ _ _ hne, Fin.castSucc_ne_last l]
  refine le_antisymm le_top fun T _ ↦ ?_
  obtain ⟨f₁, hf₁⟩ := (mem_iSup_fin_iff (fun j ↦ sliceLift K j (W₁ j)) (splitAll T).1).1
    (by rw [hcov₁]; trivial)
  obtain ⟨f₂, hf₂⟩ := (mem_iSup_fin_iff (fun j ↦ sliceLift K j (W₂ j)) (splitAll T).2).1
    (by rw [hcov₂]; trivial)
  have hsum : ∑ j : Fin (d + 1), joinAll ((f₁ j : _), (f₂ j : _)) = T := by
    calc ∑ j : Fin (d + 1), joinAll ((f₁ j : _), (f₂ j : _))
        = joinAll (∑ j : Fin (d + 1), ((f₁ j : _), (f₂ j : _))) := (map_sum joinAll _ _).symm
      _ = joinAll (∑ j : Fin (d + 1), (f₁ j : _), ∑ j : Fin (d + 1), (f₂ j : _)) := by
          congr 1; exact Prod.ext Prod.fst_sum Prod.snd_sum
      _ = joinAll (splitAll T) := by rw [hf₁, hf₂]
      _ = T := hjoin_split T
  rw [← hsum]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.mem_iSup_of_mem j (hmem_join j _ _ (f₁ j).2 (f₂ j).2)

/-- **Lemma 25 (Direct sum along any coordinate `idx : Fin d`)**. -/
theorem lemma_25_at {K : Type*} [Field K] [Infinite K] {d : ℕ} (idx : Fin d)
    {n₁ n₂ a₁ a₂ : Fin d → ℕ}
    (hn : ∀ i, i ≠ idx → n₁ i = n₂ i) (ha : a₁ idx = a₂ idx)
    (h₁ : HasGenericTensorDecomp K n₁ a₁) (h₂ : HasGenericTensorDecomp K n₂ a₂) :
    HasGenericTensorDecomp K
      (fun i ↦ if i = idx then n₁ idx + n₂ idx else n₁ i)
      (fun i ↦ if i = idx then a₁ idx else a₁ i + a₂ i) := by
  cases d with
  | zero => exact idx.elim0
  | succ d' =>
    let σ := Equiv.swap idx (Fin.last d')
    have h₁' := hasGenericTensorDecomp_permute σ h₁
    have h₂' := hasGenericTensorDecomp_permute σ h₂
    let n' : Fin d' → ℕ := fun i ↦ n₁ (σ i.castSucc)
    let b₁ : Fin d' → ℕ := fun i ↦ a₁ (σ i.castSucc)
    let b₂ : Fin d' → ℕ := fun i ↦ a₂ (σ i.castSucc)
    have hneq_swap (i : Fin d') : σ i.castSucc ≠ idx := fun h ↦ Fin.castSucc_ne_last i
      (σ.injective (h.trans (Equiv.swap_apply_right idx (Fin.last d')).symm))
    have hn₁_eq : n₁ ∘ σ = Fin.snoc n' (n₁ idx) := funext (Fin.lastCases
      (by simp [σ]) (fun i ↦ by simp [n']))
    have hn₂_eq : n₂ ∘ σ = Fin.snoc n' (n₂ idx) := funext (Fin.lastCases
      (by simp [σ]) (fun i ↦ by simp [n', (hn _ (hneq_swap i)).symm]))
    have ha₁_eq : a₁ ∘ σ = Fin.snoc b₁ (a₁ idx) := funext (Fin.lastCases
      (by simp [σ]) (fun i ↦ by simp [b₁]))
    have ha₂_eq : a₂ ∘ σ = Fin.snoc b₂ (a₁ idx) := funext (Fin.lastCases
      (by simp [σ, ha]) (fun i ↦ by simp [b₂]))
    rw [hn₁_eq, ha₁_eq] at h₁'
    rw [hn₂_eq, ha₂_eq] at h₂'
    have hsum := hasGenericTensorDecomp_permute σ
      (lemma_25 n' (n₁ idx) (n₂ idx) b₁ b₂ (a₁ idx) h₁' h₂')
    have hcast_eq (f : Fin d' → ℕ) (v : ℕ) (g : Fin (d' + 1) → ℕ)
        (hg : ∀ (i : Fin (d' + 1)) (hi : i ≠ idx),
          g i = f ⟨(σ i).val, Nat.lt_of_le_of_ne (Fin.is_le _)
            (Fin.val_ne_of_ne fun h ↦ hi
              (σ.injective (h.trans (Equiv.swap_apply_left idx (Fin.last d')).symm)))⟩) :
        (Fin.snoc (α := fun _ ↦ ℕ) f v) ∘ σ = fun i ↦ if i = idx then v else g i := by
      ext i; by_cases hi : i = idx
      · subst hi; simp [σ]
      · have hne : σ i ≠ Fin.last d' :=
          fun h ↦ hi (σ.injective (h.trans (Equiv.swap_apply_left idx (Fin.last d')).symm))
        let k : Fin d' := ⟨(σ i).val, Nat.lt_of_le_of_ne (Fin.is_le _) (Fin.val_ne_of_ne hne)⟩
        have hk : k.castSucc = σ i := Fin.ext rfl
        have h1 : Fin.snoc (α := fun _ ↦ ℕ) f v (σ i) = f k := by rw [← hk, Fin.snoc_castSucc]
        rw [Function.comp_apply, h1]; simp only [hi, ↓reduceIte]; exact (hg i hi).symm
    have hnout : (Fin.snoc (α := fun _ ↦ ℕ) n' (n₁ idx + n₂ idx)) ∘ σ =
        fun i ↦ if i = idx then n₁ idx + n₂ idx else n₁ i :=
      hcast_eq n' _ n₁ (fun i hi ↦ by
        simp [n', show (⟨(σ i).val, _⟩ : Fin d').castSucc = σ i from Fin.ext rfl, σ])
    have haout : (Fin.snoc (α := fun _ ↦ ℕ) (b₁ + b₂) (a₁ idx)) ∘ σ =
        fun i ↦ if i = idx then a₁ idx else a₁ i + a₂ i :=
      hcast_eq (b₁ + b₂) _ (fun i ↦ a₁ i + a₂ i) (fun i hi ↦ by
        simp [b₁, b₂, show (⟨(σ i).val, _⟩ : Fin d').castSucc = σ i from Fin.ext rfl, σ])
    rwa [hnout, haout] at hsum

/-- **Lemma 25 (Iterated direct sum of `m` parameter matrices along coordinate `idx`)**. -/
theorem lemma_25_sum {K : Type*} [Field K] [Infinite K] {d : ℕ} (idx : Fin d)
    {m : ℕ} (hm : 0 < m) (n a : Fin m → Fin d → ℕ)
    (hn : ∀ t i, i ≠ idx → n t i = n ⟨0, hm⟩ i)
    (ha : ∀ t, a t idx = a ⟨0, hm⟩ idx)
    (h : ∀ t, HasGenericTensorDecomp K (n t) (a t)) :
    HasGenericTensorDecomp K
      (fun i ↦ if i = idx then ∑ t : Fin m, n t idx else n ⟨0, hm⟩ i)
      (fun i ↦ if i = idx then a ⟨0, hm⟩ idx else ∑ t : Fin m, a t i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction k with
  | zero =>
    have hn0 : (fun i ↦ if i = idx then ∑ t : Fin 1, n t idx else n ⟨0, hm⟩ i) = n 0 := by
      ext i; by_cases h : i = idx <;> [subst h; skip] <;> simp [h]
    have ha0 : (fun i ↦ if i = idx then a ⟨0, hm⟩ idx else ∑ t : Fin 1, a t i) = a 0 := by
      ext i; by_cases h : i = idx <;> [subst h; skip] <;> simp [h]
    rw [hn0, ha0]; exact h 0
  | succ k ih =>
    have hih := ih (Nat.succ_pos k) (fun t ↦ n t.castSucc) (fun t ↦ a t.castSucc)
      (fun t i hi ↦ hn t.castSucc i hi) (fun t ↦ ha t.castSucc) (fun t ↦ h t.castSucc)
    have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).castSucc = ⟨0, hm⟩ := Fin.ext rfl
    have hstep := lemma_25_at idx
      (n₁ := fun i ↦ if i = idx then ∑ t : Fin (k + 1), n t.castSucc idx else n ⟨0, hm⟩ i)
      (n₂ := n (Fin.last (k + 1)))
      (a₁ := fun i ↦ if i = idx then a ⟨0, hm⟩ idx else ∑ t : Fin (k + 1), a t.castSucc i)
      (a₂ := a (Fin.last (k + 1)))
      (fun i hi ↦ by
        simp only [hi, ↓reduceIte]
        exact (hn (Fin.last (k + 1)) i hi).symm)
      (by simp [ha (Fin.last (k + 1))])
      (by simpa [h0] using hih) (h (Fin.last (k + 1)))
    have hneq : (fun i ↦ if i = idx then
          (if idx = idx then ∑ t : Fin (k + 1), n t.castSucc idx else n ⟨0, hm⟩ idx) +
            n (Fin.last (k + 1)) idx
        else if i = idx then ∑ t : Fin (k + 1), n t.castSucc idx else n ⟨0, hm⟩ i) =
        (fun i ↦ if i = idx then ∑ t : Fin (k + 1 + 1), n t idx else n ⟨0, hm⟩ i) := by
      ext i; split_ifs with hi hidx <;> simp_all [Fin.sum_univ_castSucc]
    have haeq : (fun i ↦ if i = idx then
          if idx = idx then a ⟨0, hm⟩ idx else ∑ t : Fin (k + 1), a t.castSucc idx
        else (if i = idx then a ⟨0, hm⟩ idx else ∑ t : Fin (k + 1), a t.castSucc i) +
            a (Fin.last (k + 1)) i) =
        (fun i ↦ if i = idx then a ⟨0, hm⟩ idx else ∑ t : Fin (k + 1 + 1), a t i) := by
      ext i; split_ifs with hi hidx <;> simp_all [Fin.sum_univ_castSucc]
    rwa [hneq, haeq] at hstep

end DirectSumLemma25

end Papers.lipics_ccc_2022_9
