module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09788.DecompositionProperties

/-!
# Explicit `(1 + n)`-Decomposed Action and Nilpotency/Kernel Properties of Hodge Stars

This module completes the formalization of Section 3.1,
Section 3.2, and Appendix A.2 of Fecko (2024):

1. **Action of `spatialHodgeStarAt` (`*̂`) on basis forms and spatial volume forms**:
   - `\eqref{hat*e^1e^n}`: `*̂(e¹ ∧ ⋯ ∧ eⁿ) = 1`, and dually `*̂ 1 = e¹ ∧ ⋯ ∧ eⁿ`.
   - Standard Euclidean involution `*̂ *̂ β = (-1)^{p(n-p)} β` on spatial `p`-forms.
2. **Explicit `(1 + n)`-decomposed formulae for all four Hodge star operators**:
   - Galilean `hodgeStarHParam` (`\eqref{omega^0dots=0}`, `\eqref{*onhatrGalhab}`,
     `\eqref{*onalphawithlambdaGalhab}`) and `hodgeStarH` (`\eqref{starGalilei1}`, `λ = -1`):
     `*_G(e⁰ ∧ ŝ + r̂) = e⁰ ∧ *̂ r̂` for `p < n + 1`.
   - Carrollian `hodgeStarHParam` (`\eqref{omega^idotsjdots=0}`, `\eqref{*onE0hatsCartildehab}`,
     `\eqref{*onalphawithlambdaCarhab}`) and `hodgeStarH` (`\eqref{starCarroll1}`, `λ = -1`,
     `μ = (-1)^n`): `*_C(e⁰ ∧ ŝ + r̂) = *̂ η̂ ŝ` for `p > 0`.
   - Galilean `hodgeStarKParam` / `hodgeStarK` (`\eqref{*Galkabp<n}`, `\eqref{*Galkabp=n}`,
     `\eqref{*Galkabp=n+1}`, `\eqref{*Galkabp=n+1_2}`) and Carrollian `hodgeStarKParam` /
     `hodgeStarK` (`\eqref{*Cartildekabp=0}`, `\eqref{*Cartildekabp=1}`,
     `\eqref{*Cartildekabp=2dots}`, `\eqref{*Cartildekabp=0_2}`).
3. **Nilpotency, extremal squares, non-injectivity, and kernels (Section 3.2)**:
   - `\eqref{iteratedvanishes}`: `*_G ∘ *_G = 0` and `*_C ∘ *_C = 0` for `0 < p < n + 1`.
   - Extremal degrees (`p = 0, n + 1`): `*_G ∘ *_G = id` and `*_C ∘ *_C = (-1)^n • id`.
   - Kernel characterizations (`\eqref{starGalilei10}`, `\eqref{starCarroll10}`) and non-injectivity
     for `0 < p < n + 1`.
-/

public section

noncomputable section

open scoped Manifold Topology
open Module TauCeti

namespace Papers.arxiv_2206_09788

/-! ### 1. Basis Action and Involution of the Spatial Euclidean Hodge Star `*̂` -/

section SpatialHodgeBasis

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V]

/-- Two continuous alternating `q`-forms on `V` agree if they agree on all basis tuples `e ∘ b`. -/
theorem ext_basis_comp {d q : ℕ} (e : Basis (Fin d) ℝ V)
    {α β : V [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ b : Fin q → Fin d, α (e ∘ b) = β (e ∘ b)) : α = β := by
  cases d with
  | zero =>
    have hv0 : ∀ v : V, v = 0 := fun v ↦ e.ext_elem fun i ↦ i.elim0
    cases q with
    | zero =>
      ext v
      have hv_eq : v = e ∘ Fin.elim0 := funext fun i ↦ i.elim0
      rw [hv_eq, h Fin.elim0]
    | succ k =>
      ext v
      have hv_eq : v = 0 := funext fun i ↦ hv0 (v i)
      rw [hv_eq, α.map_zero, β.map_zero]
  | succ n =>
    rw [eq_sum_basisCovectorWedge e α, eq_sum_basisCovectorWedge e β]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ by rw [h b]

/-- Evaluating `spatialBasisWedge e c₀` on `e ∘ Fin.succ ∘ c`. -/
theorem spatialBasisWedge_apply_spatial {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (c₀ c : Fin p → Fin n) :
    spatialBasisWedge e c₀ (e ∘ Fin.succ ∘ c) =
      (Matrix.of fun r s : Fin p ↦ if c r = c₀ s then (1 : ℝ) else 0).det := by
  rw [spatialBasisWedge_def]
  have hcomp : (e ∘ Fin.succ ∘ c) = e ∘ (Fin.succ ∘ c) := rfl
  rw [hcomp, basisCovectorWedge_apply_basis, ← Matrix.det_transpose, Matrix.det_apply]
  simp [Matrix.of_apply, Matrix.transpose_apply, Fin.succ_inj, eq_comm, Units.smul_def,
    zsmul_eq_mul]

/-- `spatialBasisWedge e c` vanishes whenever `c` is not injective. -/
theorem spatialBasisWedge_of_not_injective {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {c : Fin p → Fin n} (hc : ¬ Function.Injective c) :
    spatialBasisWedge e c = 0 := by
  rw [Function.Injective] at hc
  push Not at hc
  obtain ⟨r₁, r₂, hceq, hrne⟩ := hc
  rw [spatialBasisWedge_def]
  ext v
  rw [basisCovectorWedge_apply]
  exact Matrix.det_zero_of_row_eq hrne (funext fun s ↦ by simp [Matrix.of_apply, hceq])

/-- `spatialBasisWedge e (c ∘ σ) = (Equiv.Perm.sign σ : ℝ) • spatialBasisWedge e c`. -/
theorem spatialBasisWedge_comp_perm {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (c : Fin p → Fin n) (σ : Equiv.Perm (Fin p)) :
    spatialBasisWedge e (c ∘ σ) = (Equiv.Perm.sign σ : ℝ) • spatialBasisWedge e c := by
  ext v
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, spatialBasisWedge_def,
    spatialBasisWedge_def, basisCovectorWedge_apply, basisCovectorWedge_apply]
  dsimp only [Function.comp_apply]
  have hsub : (Matrix.of fun r s : Fin p ↦
      continuousDualBasis e (Fin.succ (c (σ r))) (v s)) =
      (Matrix.of fun r s : Fin p ↦
        continuousDualBasis e (Fin.succ (c r)) (v s)).submatrix σ id := by
    ext r s; rfl
  rw [hsub, Matrix.det_permute]

/-- Action of `spatialHodgeStarAt` on a spatial basis `p`-form `spatialBasisWedge e c₀`. -/
theorem spatialHodgeStarAt_spatialBasisWedge {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n) (c₀ : Fin p → Fin n) :
    spatialHodgeStarAt e hpq (spatialBasisWedge e c₀) =
      ((Nat.factorial q : ℝ)⁻¹) •
        ∑ d : Fin q → Fin n,
          leviCivitaSign (Fin.append c₀ d ∘ finCongr hpq.symm) • spatialBasisWedge e d := by
  by_cases hc₀ : Function.Injective c₀
  · have hsum_c : ∀ d : Fin q → Fin n,
        (∑ c : Fin p → Fin n,
          spatialBasisWedge e c₀ (e ∘ Fin.succ ∘ c) *
            leviCivitaSign (Fin.append c d ∘ finCongr hpq.symm)) =
          (Nat.factorial p : ℝ) * leviCivitaSign (Fin.append c₀ d ∘ finCongr hpq.symm) := by
      intro d
      let S : Finset (Fin p → Fin n) :=
        Finset.univ.image (fun σ : Equiv.Perm (Fin p) ↦ c₀ ∘ σ)
      have hsub : (∑ c : Fin p → Fin n,
            spatialBasisWedge e c₀ (e ∘ Fin.succ ∘ c) *
              leviCivitaSign (Fin.append c d ∘ finCongr hpq.symm)) =
          ∑ c ∈ S,
            spatialBasisWedge e c₀ (e ∘ Fin.succ ∘ c) *
              leviCivitaSign (Fin.append c d ∘ finCongr hpq.symm) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun c _ hcS ↦ ?_
        have hzero : spatialBasisWedge e c₀ (e ∘ Fin.succ ∘ c) = 0 := by
          rw [spatialBasisWedge_apply_spatial]
          by_cases hrange : ∀ r : Fin p, ∃ s : Fin p, c r = c₀ s
          · have hnotinj : ¬ Function.Injective c := by
              intro hinj
              apply hcS
              rw [Finset.mem_image]
              let g : Fin p → Fin p := fun r ↦ (hrange r).choose
              have hginj : Function.Injective g := by
                intro r₁ r₂ hgeq
                apply hinj
                have h1 : c₀ (g r₁) = c r₁ := (hrange r₁).choose_spec.symm
                have h2 : c₀ (g r₂) = c r₂ := (hrange r₂).choose_spec.symm
                rw [← h1, ← h2, hgeq]
              have hgbij : Function.Bijective g :=
                (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩
              refine ⟨Equiv.ofBijective g hgbij, Finset.mem_univ _, ?_⟩
              funext r
              exact (hrange r).choose_spec.symm
            rw [Function.Injective] at hnotinj
            push Not at hnotinj
            obtain ⟨r₁, r₂, hceq, hrne⟩ := hnotinj
            exact Matrix.det_zero_of_row_eq hrne (funext fun s ↦ by simp [Matrix.of_apply, hceq])
          · push Not at hrange
            obtain ⟨r₀, hr₀⟩ := hrange
            exact Matrix.det_eq_zero_of_row_eq_zero r₀ fun s ↦ by simp [Matrix.of_apply, hr₀ s]
        rw [hzero, zero_mul]
      rw [hsub, Finset.sum_image]
      · have hterm (σ : Equiv.Perm (Fin p)) :
            spatialBasisWedge e c₀ (e ∘ Fin.succ ∘ (c₀ ∘ σ)) *
              leviCivitaSign (Fin.append (c₀ ∘ σ) d ∘ finCongr hpq.symm) =
            leviCivitaSign (Fin.append c₀ d ∘ finCongr hpq.symm) := by
          rw [spatialBasisWedge_apply_spatial]
          have hmat : (Matrix.of fun r s : Fin p ↦ if c₀ (σ r) = c₀ s then (1 : ℝ) else 0) =
              Matrix.transpose (Matrix.of fun r s : Fin p ↦ if σ s = r then (1 : ℝ) else 0) := by
            ext r s
            simp [Matrix.of_apply, Matrix.transpose_apply, hc₀.eq_iff, eq_comm]
          have hdet1 : (Matrix.of fun r s : Fin p ↦ if c₀ (σ r) = c₀ s then (1 : ℝ) else 0).det =
              (Equiv.Perm.sign σ : ℝ) := by
            rw [hmat, Matrix.det_transpose, ← leviCivitaSign_def, leviCivitaSign_perm]
          let τ : Equiv.Perm (Fin n) :=
            Equiv.permCongr (finSumFinEquiv.trans (finCongr hpq))
              (σ.sumCongr (Equiv.refl (Fin q)))
          have hcomp_τ : (Fin.append (c₀ ∘ σ) d ∘ finCongr hpq.symm) =
              (Fin.append c₀ d ∘ finCongr hpq.symm) ∘ τ := by
            ext idx
            obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr hpq.symm idx)
            have hidx : finCongr hpq.symm idx = finSumFinEquiv u := hu.symm
            rcases u with r | s <;>
              simp [τ, Fin.append, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hidx]
          have hsign_τ : (Equiv.Perm.sign τ : ℝ) = (Equiv.Perm.sign σ : ℝ) := by
            simp [τ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl]
          dsimp only [Function.comp_apply]
          rw [hdet1, hcomp_τ, leviCivitaSign_comp_perm, hsign_τ, ← mul_assoc]
          have hsq : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
            rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
          rw [hsq, one_mul]
        simp_rw [hterm]
        simp [Fintype.card_perm, Fintype.card_fin]
      · intro σ₁ _ σ₂ _ h
        exact Equiv.ext fun r ↦ hc₀ (congrFun h r)
    ext v
    simp only [spatialHodgeStarAt_def, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sum_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ d : Fin q → Fin n,
        (∑ c : Fin p → Fin n,
          spatialBasisWedge e c₀ (e ∘ Fin.succ ∘ c) *
            leviCivitaSign (Fin.append c d ∘ finCongr hpq.symm) *
              spatialBasisWedge e d v) =
          (Nat.factorial p : ℝ) *
            (leviCivitaSign (Fin.append c₀ d ∘ finCongr hpq.symm) * spatialBasisWedge e d v) := by
      intro d
      simp_rw [← Finset.sum_mul, hsum_c d, mul_assoc]
    simp_rw [hinner]
    rw [← Finset.mul_sum, mul_inv]
    ring_nf
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)), one_mul]
  · rw [spatialBasisWedge_of_not_injective e hc₀, spatialHodgeStarAt_zero]
    symm
    rw [Finset.sum_eq_zero, smul_zero]
    intro d _
    have hnotinj : ¬ Function.Injective (Fin.append c₀ d ∘ finCongr hpq.symm) := by
      intro hinj
      apply hc₀
      intro r₁ r₂ hceq
      have hcancel : ∀ x : Fin (p + q), finCongr hpq.symm (finCongr hpq x) = x :=
        fun _ ↦ Fin.ext rfl
      have h1 := hinj (a₁ := finCongr hpq (finSumFinEquiv (Sum.inl r₁)))
        (a₂ := finCongr hpq (finSumFinEquiv (Sum.inl r₂)))
        (by simp only [Function.comp_apply, finSumFinEquiv_apply_left, hcancel,
          Fin.append_left, hceq])
      exact Sum.inl.inj (finSumFinEquiv.injective ((finCongr hpq).injective h1))
    rw [leviCivitaSign_of_not_injective hnotinj, zero_smul]

/-- `\eqref{hat*e^1e^n}`: `*̂(e¹ ∧ ⋯ ∧ eⁿ) = 1` on the spatial volume form `ω̂`. -/
theorem spatialHodgeStarAt_spatialVolumeForm {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V) :
    spatialHodgeStarAt e (add_zero n) (spatialVolumeForm e) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1 := by
  rw [spatialVolumeForm_def, spatialHodgeStarAt_spatialBasisWedge]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.constOfIsEmpty_apply, smul_eq_mul, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul]
  rw [Finset.sum_eq_single Fin.elim0]
  · have h_id : (Fin.append (id : Fin n → Fin n) Fin.elim0 ∘
        finCongr (add_zero n).symm) = id := by
      ext i
      obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr (add_zero n).symm i)
      rcases u with r | s
      · have hi : i = r := Fin.ext (by
          have h := congrArg Fin.val hu
          simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, finCongr_apply, Fin.val_cast] at h
          exact h.symm)
        subst hi
        have hcast : finCongr (add_zero n).symm i = Fin.castAdd 0 i := Fin.ext rfl
        simp only [Function.comp_apply, hcast, Fin.append_left, id_eq]
      · exact s.elim0
    have h0 : spatialBasisWedge e Fin.elim0 v = 1 := by
      rw [spatialBasisWedge_def, basisCovectorWedge_apply, Matrix.det_fin_zero]
    rw [h_id, leviCivitaSign_id, h0, mul_one]
  · intro d _ hd; exact absurd (Subsingleton.elim d Fin.elim0) hd
  · intro hd; exact absurd (Finset.mem_univ Fin.elim0) hd

/-- Dual extremal case of `*̂`: `*̂ 1 = e¹ ∧ ⋯ ∧ eⁿ = ω̂`. -/
theorem spatialHodgeStarAt_const {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V) :
    spatialHodgeStarAt e (zero_add n) (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1) =
      spatialVolumeForm e := by
  simp only [spatialHodgeStarAt_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    ContinuousAlternatingMap.constOfIsEmpty_apply, one_mul]
  rw [Finset.sum_eq_single Fin.elim0]
  · let S : Finset (Fin n → Fin n) := Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ ⇑σ)
    have hsub : (∑ d : Fin n → Fin n,
          leviCivitaSign (Fin.append Fin.elim0 d ∘ finCongr (zero_add n).symm) •
            spatialBasisWedge e d) =
        ∑ d ∈ S,
          leviCivitaSign (Fin.append Fin.elim0 d ∘ finCongr (zero_add n).symm) •
            spatialBasisWedge e d := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun d _ hdS ↦ ?_
      have hnotinj : ¬ Function.Injective d := by
        intro hinj
        apply hdS
        rw [Finset.mem_image]
        have hbij : Function.Bijective d :=
          (Fintype.bijective_iff_injective_and_card d).mpr ⟨hinj, rfl⟩
        exact ⟨Equiv.ofBijective d hbij, Finset.mem_univ _, rfl⟩
      rw [spatialBasisWedge_of_not_injective e hnotinj, smul_zero]
    rw [hsub, Finset.sum_image]
    · have hterm (σ : Equiv.Perm (Fin n)) :
          leviCivitaSign (Fin.append Fin.elim0 (⇑σ) ∘ finCongr (zero_add n).symm) •
            spatialBasisWedge e (⇑σ) = spatialVolumeForm e := by
        have h_eq : (Fin.append Fin.elim0 (⇑σ) ∘ finCongr (zero_add n).symm) = ⇑σ := by
          ext i
          obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr (zero_add n).symm i)
          rcases u with r | s
          · exact r.elim0
          · have hi : i = s := Fin.ext (by
              have h := congrArg Fin.val hu
              simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, zero_add, finCongr_apply,
                Fin.val_cast] at h
              exact h.symm)
            subst hi
            have hcast : finCongr (zero_add n).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
            simp only [Function.comp_apply, hcast, Fin.append_right]
        have h_perm : (⇑σ : Fin n → Fin n) = id ∘ σ := rfl
        rw [h_eq, leviCivitaSign_perm, h_perm, spatialBasisWedge_comp_perm, smul_smul]
        have hsq : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
        rw [hsq, one_smul]
        exact (spatialVolumeForm_def e).symm
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
    · intro σ₁ _ σ₂ _ h; exact Equiv.coe_inj.mp h
  · intro c _ hc; exact absurd (Subsingleton.elim c Fin.elim0) hc
  · intro hc; exact absurd (Finset.mem_univ Fin.elim0) hc

/-- Finite-sum linearity of `spatialHodgeStarAt`. -/
theorem spatialHodgeStarAt_sum {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (hpq : p + q = n)
    {ι : Type*} (s : Finset ι) (f : ι → V [⋀^Fin p]→L[ℝ] ℝ) :
    spatialHodgeStarAt e hpq (∑ i ∈ s, f i) = ∑ i ∈ s, spatialHodgeStarAt e hpq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, spatialHodgeStarAt_add, ih]

private def blockSwapMap (p q : ℕ) : Fin (q + p) → Fin (q + p) :=
  Fin.append (fun s : Fin q ↦ finCongr (add_comm p q) (Fin.natAdd p s))
    (fun r : Fin p ↦ finCongr (add_comm p q) (Fin.castAdd q r))

private lemma leviCivitaSign_blockSwapMap : ∀ (p q : ℕ),
    leviCivitaSign (blockSwapMap p q) = (-1 : ℝ) ^ (p * q)
  | 0, q => by
    have hid : blockSwapMap 0 q = id := by
      ext idx
      obtain ⟨u, hu⟩ := finSumFinEquiv.surjective idx
      rcases u with s | r
      · subst hu
        simp only [blockSwapMap, finSumFinEquiv_apply_left, Fin.append_left, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, zero_add, id_eq]
      · exact r.elim0
    rw [hid, leviCivitaSign_id, zero_mul, pow_zero]
  | m + 1, q => by
    let c : Fin q → Fin (q + m) := fun s ↦ finCongr (add_comm m q) (Fin.natAdd m s)
    let d : Fin m → Fin (q + m) := fun r ↦ finCongr (add_comm m q) (Fin.castAdd q r)
    have hstep :
        Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘
          finCongr (by omega : q + m + 1 = q + (m + 1)) = blockSwapMap (m + 1) q := by
      ext idx
      obtain ⟨u, hu⟩ :=
        finSumFinEquiv.surjective (finCongr (by omega : q + m + 1 = q + (m + 1)) idx)
      have hidx_lhs : finCongr (by omega : q + m + 1 = q + (m + 1)) idx = finSumFinEquiv u :=
        hu.symm
      have hidx_rhs : idx = finSumFinEquiv u := Fin.ext (by
        have h := congrArg Fin.val hu
        simp only [finCongr_apply, Fin.val_cast] at h
        exact h.symm)
      rw [Function.comp_apply, hidx_lhs]
      conv_rhs => rw [hidx_rhs]
      rcases u with s | r
      · simp only [Function.comp_apply, finSumFinEquiv_apply_left, Fin.append_left, blockSwapMap, c,
          Fin.val_succ, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        omega
      · refine Fin.cases ?_ (fun r' ↦ ?_) r
        · simp only [finSumFinEquiv_apply_right, Fin.append_right, blockSwapMap, Fin.cons_zero,
            Fin.val_zero, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        · simp only [Function.comp_apply, finSumFinEquiv_apply_right, Fin.append_right,
            blockSwapMap, d, Fin.cons_succ, Fin.val_succ, finCongr_apply, Fin.val_cast,
            Fin.val_castAdd]
    have hrec := leviCivitaSign_append_zero_mid c d
    rw [hstep, leviCivitaSign_cons_zero] at hrec
    change leviCivitaSign (blockSwapMap (m + 1) q) =
      (-1 : ℝ) ^ q * leviCivitaSign (blockSwapMap m q) at hrec
    rw [hrec, leviCivitaSign_blockSwapMap m q, ← pow_add]
    congr 1
    ring

/-- Standard `n`-dimensional Euclidean Hodge star involution: `*̂ *̂ β = (-1)^{p q} • β` for any
spatial `p`-form `β` (`p + q = n`). -/
theorem spatialHodgeStarAt_spatialHodgeStarAt {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n) {β : V [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSpatialForm e β) :
    spatialHodgeStarAt e (add_comm q p ▸ hpq) (spatialHodgeStarAt e hpq β) =
      ((-1 : ℝ) ^ (p * q)) • β := by
  conv_lhs => rw [eq_sum_spatialBasisWedge e hβ]
  conv_rhs => rw [eq_sum_spatialBasisWedge e hβ]
  rw [spatialHodgeStarAt_smul, spatialHodgeStarAt_smul, smul_comm]
  congr 1
  rw [spatialHodgeStarAt_sum (V := V) e hpq Finset.univ
      (fun c₀ ↦ β (e ∘ Fin.succ ∘ c₀) • spatialBasisWedge e c₀),
    spatialHodgeStarAt_sum (V := V) e _ Finset.univ
      (fun c₀ ↦ spatialHodgeStarAt e hpq (β (e ∘ Fin.succ ∘ c₀) • spatialBasisWedge e c₀))]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  rw [spatialHodgeStarAt_smul, spatialHodgeStarAt_smul, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, mul_left_comm ((-1 : ℝ) ^ (p * q))]
  congr 1
  suffices hbasis :
      spatialHodgeStarAt e (add_comm q p ▸ hpq)
          (spatialHodgeStarAt e hpq (spatialBasisWedge e c₀)) =
        ((-1 : ℝ) ^ (p * q)) • spatialBasisWedge e c₀ by
    rw [hbasis, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  by_cases hc₀ : Function.Injective c₀
  · rw [spatialHodgeStarAt_spatialBasisWedge, spatialHodgeStarAt_smul,
      spatialHodgeStarAt_sum (V := V) e (add_comm q p ▸ hpq) Finset.univ
        (fun d ↦ leviCivitaSign (Fin.append c₀ d ∘ finCongr hpq.symm) • spatialBasisWedge e d)]
    simp_rw [spatialHodgeStarAt_smul, spatialHodgeStarAt_spatialBasisWedge]
    have hcomp_exists : ∃ d₀ : Fin q → Fin n,
        Function.Injective d₀ ∧ ∀ (r : Fin p) (s : Fin q), c₀ r ≠ d₀ s := by
      let compSet : Finset (Fin n) := Finset.univ.filter fun x ↦ x ∉ Finset.univ.image c₀
      have hcard : compSet.card = q := by
        have hunion : Finset.univ.image c₀ ∪ compSet = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_univ, compSet, Finset.mem_filter, true_and,
            iff_true]
          exact Classical.em _
        have hdisj : Disjoint (Finset.univ.image c₀) compSet :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_filter.mp hx2).2 hx1
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hc₀, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      let emb : Fin q ↪o Fin n := compSet.orderEmbOfFin hcard
      refine ⟨emb, emb.injective, fun r s h ↦ ?_⟩
      have hmem : emb s ∈ compSet := Finset.orderEmbOfFin_mem compSet hcard s
      rw [← h] at hmem
      exact (Finset.mem_filter.mp hmem).2 (Finset.mem_image_of_mem c₀ (Finset.mem_univ r))
    obtain ⟨d₀, hd₀_inj, hdisj⟩ := hcomp_exists
    let S : Finset (Fin q → Fin n) :=
      Finset.univ.image (fun τ : Equiv.Perm (Fin q) ↦ d₀ ∘ τ)
    have hsum_d : (∑ d : Fin q → Fin n,
          leviCivitaSign (Fin.append c₀ d ∘ finCongr hpq.symm) •
            (((Nat.factorial p : ℝ)⁻¹) •
              ∑ c : Fin p → Fin n,
                leviCivitaSign (Fin.append d c ∘ finCongr (add_comm q p ▸ hpq).symm) •
                  spatialBasisWedge e c)) =
        ∑ d ∈ S,
          leviCivitaSign (Fin.append c₀ d ∘ finCongr hpq.symm) •
            (((Nat.factorial p : ℝ)⁻¹) •
              ∑ c : Fin p → Fin n,
                leviCivitaSign (Fin.append d c ∘ finCongr (add_comm q p ▸ hpq).symm) •
                  spatialBasisWedge e c) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun d _ hdS ↦ ?_
      have hnotinj : ¬ Function.Injective (Fin.append c₀ d ∘ finCongr hpq.symm) := by
        intro hinj
        apply hdS
        rw [Finset.mem_image]
        have hdinj : Function.Injective d := by
          intro s₁ s₂ hdeq
          have h1 := hinj (a₁ := finCongr hpq (finSumFinEquiv (Sum.inr s₁)))
            (a₂ := finCongr hpq (finSumFinEquiv (Sum.inr s₂))) (by simp [Fin.append, hdeq])
          simpa using h1
        have hrange_d : ∀ s : Fin q, ∃ t : Fin q, d s = d₀ t := by
          intro s
          have hnot_c : ∀ r : Fin p, d s ≠ c₀ r := by
            intro r hrc
            have h1 := hinj (a₁ := finCongr hpq (finSumFinEquiv (Sum.inr s)))
              (a₂ := finCongr hpq (finSumFinEquiv (Sum.inl r))) (by simp [Fin.append, hrc])
            have h2 := congrArg (finSumFinEquiv.symm ∘ finCongr hpq.symm) h1
            simp at h2
          let allFin : Finset (Fin n) :=
            Finset.univ.image c₀ ∪ Finset.univ.image d₀
          have hall_eq : allFin = Finset.univ := by
            apply Finset.eq_univ_of_card
            have hdisj' : Disjoint (Finset.univ.image c₀) (Finset.univ.image d₀) :=
              Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
                obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx1
                obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hx2
                exact hdisj r t ht.symm
            rw [Finset.card_union_of_disjoint hdisj', Finset.card_image_of_injective _ hc₀,
              Finset.card_image_of_injective _ hd₀_inj, Finset.card_univ, Finset.card_univ,
              Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hpq]
          have hmem : d s ∈ allFin := hall_eq ▸ Finset.mem_univ (d s)
          rcases Finset.mem_union.mp hmem with hc | hd'
          · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
            exact absurd hr.symm (hnot_c r)
          · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hd'
            exact ⟨t, ht.symm⟩
        let g : Fin q → Fin q := fun s ↦ (hrange_d s).choose
        have hginj : Function.Injective g := by
          intro s₁ s₂ hgeq
          apply hdinj
          have h1 : d₀ (g s₁) = d s₁ := (hrange_d s₁).choose_spec.symm
          have h2 : d₀ (g s₂) = d s₂ := (hrange_d s₂).choose_spec.symm
          rw [← h1, ← h2, hgeq]
        refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩),
          Finset.mem_univ _, ?_⟩
        funext s; exact (hrange_d s).choose_spec.symm
      rw [leviCivitaSign_of_not_injective hnotinj, zero_smul]
    rw [hsum_d, Finset.sum_image]
    · have hinner_tau (τ : Equiv.Perm (Fin q)) :
          leviCivitaSign (Fin.append c₀ (d₀ ∘ τ) ∘ finCongr hpq.symm) •
            (((Nat.factorial p : ℝ)⁻¹) •
              ∑ c : Fin p → Fin n,
                leviCivitaSign (Fin.append (d₀ ∘ τ) c ∘ finCongr (add_comm q p ▸ hpq).symm) •
                  spatialBasisWedge e c) =
            ((-1 : ℝ) ^ (p * q)) • spatialBasisWedge e c₀ := by
        let Sc : Finset (Fin p → Fin n) :=
          Finset.univ.image (fun σ : Equiv.Perm (Fin p) ↦ c₀ ∘ σ)
        have hsub_c : (∑ c : Fin p → Fin n,
              leviCivitaSign (Fin.append (d₀ ∘ τ) c ∘ finCongr (add_comm q p ▸ hpq).symm) •
                spatialBasisWedge e c) =
            ∑ c ∈ Sc,
              leviCivitaSign (Fin.append (d₀ ∘ τ) c ∘ finCongr (add_comm q p ▸ hpq).symm) •
                spatialBasisWedge e c := by
          symm
          refine Finset.sum_subset (Finset.subset_univ Sc) fun c _ hcSc ↦ ?_
          have hnotinj : ¬ Function.Injective
              (Fin.append (d₀ ∘ τ) c ∘ finCongr (add_comm q p ▸ hpq).symm) := by
            intro hinj
            apply hcSc
            rw [Finset.mem_image]
            have hcinj : Function.Injective c := by
              intro r₁ r₂ hceq
              have h1 := hinj (a₁ := finCongr (add_comm q p ▸ hpq) (finSumFinEquiv (Sum.inr r₁)))
                (a₂ := finCongr (add_comm q p ▸ hpq) (finSumFinEquiv (Sum.inr r₂)))
                (by simp [Fin.append, hceq])
              simpa using h1
            have hrange_c : ∀ r : Fin p, ∃ s : Fin p, c r = c₀ s := by
              intro r
              have hnot_d : ∀ t : Fin q, c r ≠ d₀ t := by
                intro t htd
                have h1 := hinj
                  (a₁ := finCongr (add_comm q p ▸ hpq) (finSumFinEquiv (Sum.inr r)))
                  (a₂ := finCongr (add_comm q p ▸ hpq) (finSumFinEquiv (Sum.inl (τ.symm t))))
                  (by simp [Fin.append, htd])
                have h2 := congrArg (finSumFinEquiv.symm ∘ finCongr (add_comm q p ▸ hpq).symm) h1
                simp at h2
              let allFin : Finset (Fin n) := Finset.univ.image c₀ ∪ Finset.univ.image d₀
              have hall_eq : allFin = Finset.univ := by
                apply Finset.eq_univ_of_card
                have hdisj' : Disjoint (Finset.univ.image c₀) (Finset.univ.image d₀) :=
                  Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
                    obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hx1
                    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hx2
                    exact hdisj r' t ht.symm
                rw [Finset.card_union_of_disjoint hdisj', Finset.card_image_of_injective _ hc₀,
                  Finset.card_image_of_injective _ hd₀_inj, Finset.card_univ, Finset.card_univ,
                  Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hpq]
              have hmem : c r ∈ allFin := hall_eq ▸ Finset.mem_univ (c r)
              rcases Finset.mem_union.mp hmem with hc | hd'
              · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hc
                exact ⟨s, hs.symm⟩
              · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hd'
                exact absurd ht.symm (hnot_d t)
            let g : Fin p → Fin p := fun r ↦ (hrange_c r).choose
            have hginj : Function.Injective g := by
              intro r₁ r₂ hgeq
              apply hcinj
              have h1 : c₀ (g r₁) = c r₁ := (hrange_c r₁).choose_spec.symm
              have h2 : c₀ (g r₂) = c r₂ := (hrange_c r₂).choose_spec.symm
              rw [← h1, ← h2, hgeq]
            refine ⟨Equiv.ofBijective g
                ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩),
              Finset.mem_univ _, ?_⟩
            funext r; exact (hrange_c r).choose_spec.symm
          rw [leviCivitaSign_of_not_injective hnotinj, zero_smul]
        rw [hsub_c, Finset.sum_image]
        · let flipPerm : Equiv.Perm (Fin n) :=
            (finCongr (add_comm q p ▸ hpq).symm).trans
              (finSumFinEquiv.symm.trans
                ((Equiv.sumComm (Fin q) (Fin p)).trans
                  (finSumFinEquiv.trans (finCongr hpq))))
          have hflip_eq : (⇑flipPerm : Fin n → Fin n) =
              (finCongr (add_comm q p ▸ hpq).symm).symm ∘ blockSwapMap p q ∘
                finCongr (add_comm q p ▸ hpq).symm := by
            ext idx
            obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr (add_comm q p ▸ hpq).symm idx)
            have hidx : finCongr (add_comm q p ▸ hpq).symm idx = finSumFinEquiv u := hu.symm
            rcases u with s | r
            · have h_inv : finSumFinEquiv.symm (Fin.castAdd p s) = Sum.inl s :=
                (Equiv.symm_apply_eq finSumFinEquiv).mpr (finSumFinEquiv_apply_left s).symm
              simp only [Function.comp_apply, Equiv.coe_trans, flipPerm, hidx, finCongr_apply,
                finCongr_symm, finSumFinEquiv_apply_left]
              rw [h_inv]
              simp only [Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right,
                blockSwapMap, Fin.append_left, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
            · have h_inv : finSumFinEquiv.symm (Fin.natAdd q r) = Sum.inr r :=
                (Equiv.symm_apply_eq finSumFinEquiv).mpr (finSumFinEquiv_apply_right r).symm
              simp only [Function.comp_apply, Equiv.coe_trans, flipPerm, hidx, finCongr_apply,
                finCongr_symm, finSumFinEquiv_apply_right]
              rw [h_inv]
              simp only [Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
                blockSwapMap, Fin.append_right, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
          have hflip_sign : (Equiv.Perm.sign flipPerm : ℝ) = (-1 : ℝ) ^ (p * q) := by
            rw [← leviCivitaSign_perm, hflip_eq, leviCivitaSign_conj_equiv,
              leviCivitaSign_blockSwapMap]
          have hterm_σ (σ : Equiv.Perm (Fin p)) :
              leviCivitaSign (Fin.append (d₀ ∘ τ) (c₀ ∘ σ) ∘ finCongr (add_comm q p ▸ hpq).symm) •
                spatialBasisWedge e (c₀ ∘ σ) =
              ((Equiv.Perm.sign τ : ℝ) * (-1 : ℝ) ^ (p * q) *
                leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm)) •
                spatialBasisWedge e c₀ := by
            let ρ : Equiv.Perm (Fin n) :=
              Equiv.permCongr (finSumFinEquiv.trans (finCongr hpq)) (σ.sumCongr τ)
            have hcomp_ρ :
                (Fin.append (d₀ ∘ τ) (c₀ ∘ σ) ∘ finCongr (add_comm q p ▸ hpq).symm) =
                  (Fin.append c₀ d₀ ∘ finCongr hpq.symm) ∘ (flipPerm.trans ρ) := by
              ext idx
              obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr (add_comm q p ▸ hpq).symm idx)
              have hidx : finCongr (add_comm q p ▸ hpq).symm idx = finSumFinEquiv u := hu.symm
              rcases u with s | r <;> simp [ρ, flipPerm, Fin.append, hidx]
            rw [hcomp_ρ, leviCivitaSign_comp_perm, Equiv.Perm.sign_trans,
              spatialBasisWedge_comp_perm, smul_smul, Units.val_mul, Int.cast_mul]
            have hsign_ρ : (Equiv.Perm.sign ρ : ℝ) =
                (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) := by
              dsimp only [ρ]
              rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
            rw [hflip_sign, hsign_ρ]
            have hsq_σ : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
              rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
            congr 1
            calc
              ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) * (-1 : ℝ) ^ (p * q) *
                  leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm) *
                    (Equiv.Perm.sign σ : ℝ)
                  = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) *
                      ((Equiv.Perm.sign τ : ℝ) * (-1 : ℝ) ^ (p * q) *
                        leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm)) := by ring
              _ = (Equiv.Perm.sign τ : ℝ) * (-1 : ℝ) ^ (p * q) *
                    leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm) := by rw [hsq_σ, one_mul]
          simp_rw [hterm_σ]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, smul_smul]
          congr 1
          rw [mul_assoc _ ((Nat.factorial p : ℝ)⁻¹),
            inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr (Nat.factorial_ne_zero p)), mul_one]
          let ρ₀ : Equiv.Perm (Fin n) :=
            Equiv.permCongr (finSumFinEquiv.trans (finCongr hpq))
              ((Equiv.refl (Fin p)).sumCongr τ)
          have hcomp_ρ₀ : (Fin.append c₀ (d₀ ∘ τ) ∘ finCongr hpq.symm) =
              (Fin.append c₀ d₀ ∘ finCongr hpq.symm) ∘ ρ₀ := by
            ext idx
            obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr hpq.symm idx)
            have hidx : finCongr hpq.symm idx = finSumFinEquiv u := hu.symm
            rcases u with r | s <;> simp [ρ₀, Fin.append, hidx]
          have hsign_ρ₀ : (Equiv.Perm.sign ρ₀ : ℝ) = (Equiv.Perm.sign τ : ℝ) := by
            simp [ρ₀, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl]
          rw [hcomp_ρ₀, leviCivitaSign_comp_perm, hsign_ρ₀]
          have hsq_τ : (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ) = 1 := by
            rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
          have hlc_bij : Function.Bijective (Fin.append c₀ d₀ ∘ finCongr hpq.symm) := by
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨?_, rfl⟩
            intro a₁ a₂ h
            obtain ⟨u₁, hu₁⟩ := finSumFinEquiv.surjective (finCongr hpq.symm a₁)
            obtain ⟨u₂, hu₂⟩ := finSumFinEquiv.surjective (finCongr hpq.symm a₂)
            have ha₁ : finCongr hpq.symm a₁ = finSumFinEquiv u₁ := hu₁.symm
            have ha₂ : finCongr hpq.symm a₂ = finSumFinEquiv u₂ := hu₂.symm
            have h' :
                Fin.append c₀ d₀ (finSumFinEquiv u₁) = Fin.append c₀ d₀ (finSumFinEquiv u₂) := by
              simpa [ha₁, ha₂] using h
            rcases u₁ with r₁ | s₁ <;> rcases u₂ with r₂ | s₂
            · simp only [finSumFinEquiv_apply_left, Fin.append_left] at h'
              have hu : (Sum.inl r₁ : Fin p ⊕ Fin q) = Sum.inl r₂ :=
                congrArg Sum.inl (hc₀ h')
              exact (finCongr hpq.symm).injective
                (ha₁.trans ((congrArg finSumFinEquiv hu).trans ha₂.symm))
            · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
                Fin.append_right] at h'
              exact absurd h' (hdisj r₁ s₂)
            · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
                Fin.append_right] at h'
              exact absurd h'.symm (hdisj r₂ s₁)
            · simp only [finSumFinEquiv_apply_right, Fin.append_right] at h'
              have hu : (Sum.inr s₁ : Fin p ⊕ Fin q) = Sum.inr s₂ :=
                congrArg Sum.inr (hd₀_inj h')
              exact (finCongr hpq.symm).injective
                (ha₁.trans ((congrArg finSumFinEquiv hu).trans ha₂.symm))
          let lcPerm := Equiv.ofBijective (Fin.append c₀ d₀ ∘ finCongr hpq.symm) hlc_bij
          have hlc_sq : leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm) *
              leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm) = 1 := by
            have hlc_eq : (Fin.append c₀ d₀ ∘ finCongr hpq.symm) = ⇑lcPerm := rfl
            rw [hlc_eq, leviCivitaSign_perm, ← Int.cast_mul, ← Units.val_mul,
              Int.units_mul_self, Units.val_one, Int.cast_one]
          have h_alg :
              (Equiv.Perm.sign τ : ℝ) * leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm) *
                ((Equiv.Perm.sign τ : ℝ) * (-1 : ℝ) ^ (p * q) *
                  leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm)) =
              ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
                (leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm) *
                  leviCivitaSign (Fin.append c₀ d₀ ∘ finCongr hpq.symm)) *
                (-1 : ℝ) ^ (p * q) := by ring
          rw [h_alg, hsq_τ, hlc_sq, one_mul, one_mul]
        · intro σ₁ _ σ₂ _ h; exact Equiv.ext fun r ↦ hc₀ (congrFun h r)
      simp_rw [hinner_tau]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr (Nat.factorial_ne_zero q)), one_smul]
    · intro τ₁ _ τ₂ _ h; exact Equiv.ext fun s ↦ hd₀_inj (congrFun h s)
  · rw [spatialBasisWedge_of_not_injective e hc₀, spatialHodgeStarAt_zero, spatialHodgeStarAt_zero,
      smul_zero]

end SpatialHodgeBasis

end Papers.arxiv_2206_09788
