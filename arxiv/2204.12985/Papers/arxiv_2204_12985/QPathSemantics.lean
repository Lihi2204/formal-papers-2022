module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12985.QPath
public import Papers.arxiv_2204_12985.FockPermanent

/-!
# Bosonic Semantics of $\mathbf{QPath}$ (Section 4)

This module constructs the $\mathbb{C}$-linear strong monoidal bosonic Fock interpretation
$\mathcal{B} : \mathbf{QPath} \to \mathbf{Vect}_\mathbb{C}$ (`main.tex`, lines 520–549) and
verifies the exact action on every generator and the soundness of
every axiom in Figure `path-quantum`. Examples 4.1–4.2 are formalized in `QPathExamples.lean`, and
Proposition 4.1, Theorem 4.1, and Example 4.3 are formalized in `QPathCompleteness.lean`.

## Main definitions

* `Papers.arxiv_2204_12985.bosonicKet1`, `bosonicKet1Hom`, `bosonicBra1Hom`: single-mode
  $n$-photon basis states $\ket{n}$ and effects $\bra{n}$ on `BosonicFock 1`.
* `Papers.arxiv_2204_12985.qpathNormBosonicInterp`, `qpathBosonicInterp`: strong monoidal
  $\mathbb{C}$-linear bosonic Fock functors out of `QPathNorm` and `QPath`.
* `Papers.arxiv_2204_12985.qpathBosonicScalar`: complex amplitude extracted from a closed
  `QPath` diagram $d : I \to I$.

## Main results

* `Papers.arxiv_2204_12985.bosonicFock_delta_apply`, `bosonicFock_mu_apply`,
  `bosonicFock_scalar_apply`, `bosonicFock_eta_eq`, `bosonicFock_epsilon_eq`,
  `bosonicFock_sigma_apply`: exact action of the bosonic Fock functor on the $\mathbf{Path}$
  generators (`main.tex:526-532`).
* `Papers.arxiv_2204_12985.qpathNormIdeal_le_ker_bosonic`, `qpathIdeal_le_ker_bosonic`:
  soundness of all normalisation, symmetry, branching, bone, and scalar axioms for $\mathcal{B}$.
* `Papers.arxiv_2204_12985.pathToQPathBosonicNatIso`: natural isomorphism intertwining
  `pathToQPath ⋙ qpathBosonicInterp` with `pathInterp ⋙ bosonicFockFunctor`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct Matrix

namespace Papers.arxiv_2204_12985

/-! ### 1. Explicit Action of `bosonicFockFunctor` on `Path` Generators (`main.tex:526-532`) -/

private lemma qpath_finsupp_sum_apply {α β : Type*} [AddCommMonoid β] {ι : Type*}
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

/-- Single-mode $n$-photon basis state $\ket{n} \in \mathcal{B}(1)$. -/
noncomputable def bosonicKet1 (n : ℕ) : BosonicFock 1 :=
  Finsupp.single (fun _ : Fin 1 ↦ n) 1

/-- Single-mode $n$-photon state morphism $\ket{n} : \mathbb{C} \to \mathcal{B}(1)$ in
`ModuleCat.{0} ℂ`. -/
noncomputable def bosonicKet1Hom (n : ℕ) :
    𝟙_ (ModuleCat.{0} ℂ) ⟶ bosonicFockFunctor.obj (MatPlus.mk 1) :=
  ModuleCat.ofHom (X := 𝟙_ (ModuleCat.{0} ℂ))
    (Y := bosonicFockFunctor.obj (MatPlus.mk 1))
    (LinearMap.toSpanSingleton ℂ (BosonicFock 1) (bosonicKet1 n))

/-- Single-mode $n$-photon effect morphism $\bra{n} : \mathcal{B}(1) \to \mathbb{C}$ in
`ModuleCat.{0} ℂ`. -/
noncomputable def bosonicBra1Hom (n : ℕ) :
    bosonicFockFunctor.obj (MatPlus.mk 1) ⟶ 𝟙_ (ModuleCat.{0} ℂ) :=
  ModuleCat.ofHom (X := bosonicFockFunctor.obj (MatPlus.mk 1))
    (Y := 𝟙_ (ModuleCat.{0} ℂ))
    (Finsupp.lapply (fun _ : Fin 1 ↦ n))

theorem bosonicKet1Hom_apply (n : ℕ) (c : ℂ) :
    bosonicKet1Hom n c = c • bosonicKet1 n := by
  unfold bosonicKet1Hom; rfl

theorem bosonicBra1Hom_apply (n : ℕ) (v : BosonicFock 1) :
    bosonicBra1Hom n v = v (fun _ : Fin 1 ↦ n) := by
  unfold bosonicBra1Hom; rfl

theorem bosonicBra1Hom_bosonicKet1 (m n : ℕ) :
    bosonicBra1Hom m (bosonicKet1 n) = if n = m then 1 else 0 := by
  rw [bosonicBra1Hom_apply, bosonicKet1, Finsupp.single_apply]
  by_cases h : n = m
  · subst h; simp
  · have hne : (fun _ : Fin 1 ↦ n) ≠ (fun _ : Fin 1 ↦ m) := fun heq ↦
      h (congrFun heq 0)
    simp [h, hne]

private lemma permanent_const_matrix (n : ℕ) (r : ℂ) :
    (Matrix.of (fun (_ _ : Fin n) ↦ r)).permanent = (n.factorial : ℂ) * r ^ n := by
  unfold Matrix.permanent
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (Matrix.of (fun (_ _ : Fin n) ↦ r)) (σ i) i = r ^ n := fun _ ↦ by
    simp [Finset.prod_const]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma occFactorial_fin1 (n : ℕ) : occFactorial (fun _ : Fin 1 ↦ n) = n.factorial := by
  rw [occFactorial_eq]
  simp

private lemma occFactorial_fin2 (s : Fin 2 → ℕ) :
    occFactorial s = (s 0).factorial * (s 1).factorial := by
  rw [occFactorial_eq, Fin.prod_univ_two]

private lemma bosonic_fin1_eq (s : Fin 1 → ℕ) : s = fun _ ↦ s 0 := by
  funext i; fin_cases i; rfl

private lemma bosonic_fin2_append (k l : ℕ) :
    Fin.append (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ l) =
      fun j : Fin 2 ↦ if j = 0 then k else l := by
  funext j
  fin_cases j
  · change Fin.append (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ l) (Fin.castAdd 1 0) = _
    rw [Fin.append_left]; simp
  · change Fin.append (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ l) (Fin.natAdd 1 0) = _
    rw [Fin.append_right]; simp

/-- Exact action of $\mathcal{B}(\delta)$ on $\ket{n}$ (`main.tex:526`):
$\mathcal{B}(\delta)\ket{n} = \sum_{k=0}^n \sqrt{\binom{n}{k}} \ket{k} \otimes \ket{n-k}$. -/
theorem bosonicFock_delta_apply (n : ℕ) :
    ((bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
      (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (bosonicKet1 n)) =
      ∑ k ∈ Finset.range (n + 1),
        (Real.sqrt (n.choose k : ℝ) : ℂ) • (bosonicKet1 k ⊗ₜ[ℂ] bosonicKet1 (n - k)) := by
  apply (bosonicTensorEquiv 1 1).injective
  rw [map_sum]
  change (bosonicTensorEquiv 1 1)
      ((bosonicTensorEquiv 1 1).symm (bosonicFockMap deltaMatrix (bosonicKet1 n))) = _
  rw [LinearEquiv.apply_symm_apply]
  ext t
  rw [bosonicKet1, bosonicFockMap_single_apply]
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (bosonicTensorEquiv 1 1)
        ((Real.sqrt (n.choose k : ℝ) : ℂ) • (bosonicKet1 k ⊗ₜ[ℂ] bosonicKet1 (n - k)))) t =
      ∑ k ∈ Finset.range (n + 1),
        (Real.sqrt (n.choose k : ℝ) : ℂ) *
          (Finsupp.single (Fin.append (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ n - k)) (1 : ℂ)) t := by
    rw [qpath_finsupp_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, bosonicKet1, bosonicKet1, bosonicTensorEquiv_single_tmul_single,
      Finsupp.smul_apply, smul_eq_mul]
  rw [hsum]
  have hsum1 : ∑ i : Fin 1, (fun _ : Fin 1 ↦ n) i = n := by simp
  have hsum2 : ∑ j : Fin 2, t j = t 0 + t 1 := Fin.sum_univ_two t
  by_cases ht : t 0 + t 1 = n
  · have hcond : ∑ j : Fin (1 + 1), t j = ∑ i : Fin 1, (fun _ : Fin 1 ↦ n) i := by
      simpa [hsum1, hsum2] using ht
    simp only [hcond, ↓reduceDIte]
    rw [bosonicFock_amplitude_eq_permanent]
    have hsub : submatrixOcc deltaMatrix ⟨fun _ ↦ n, rfl⟩ ⟨t, hcond⟩ =
        Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
      ext i j; change deltaMatrix _ _ = 1; exact deltaMatrix_apply _ _
    rw [hsub, permanent_const_matrix, one_pow, mul_one]
    dsimp only
    rw [hsum1, occFactorial_fin1, occFactorial_fin2]
    have ht0_mem : t 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (t 0)]
    · have ht_eq : Fin.append (fun _ : Fin 1 ↦ t 0) (fun _ : Fin 1 ↦ n - t 0) = t := by
        rw [bosonic_fin2_append]
        funext j; fin_cases j
        · simp
        · simp; omega
      rw [ht_eq, Finsupp.single_eq_same, mul_one]
      have hchoose : (n.choose (t 0) : ℝ) * ((t 0).factorial : ℝ) * ((n - t 0).factorial : ℝ) =
          (n.factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show t 0 ≤ n by omega)
        exact_mod_cast hnat
      have ht1 : n - t 0 = t 1 := by omega
      rw [ht1] at hchoose
      have hpos_den : (0 : ℝ) < Real.sqrt ((n.factorial : ℝ) *
          ((t 0).factorial * (t 1).factorial : ℝ)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hreal : (n.factorial : ℝ) /
          Real.sqrt ((n.factorial : ℝ) * ((t 0).factorial * (t 1).factorial : ℝ)) =
          Real.sqrt (n.choose (t 0) : ℝ) := by
        rw [div_eq_iff hpos_den.ne', ← Real.sqrt_mul (Nat.cast_nonneg _)]
        have hsq : (n.factorial : ℝ) = Real.sqrt ((n.factorial : ℝ) * (n.factorial : ℝ)) :=
          (Real.sqrt_mul_self (Nat.cast_nonneg _)).symm
        calc (n.factorial : ℝ)
            = Real.sqrt ((n.factorial : ℝ) * (n.factorial : ℝ)) := hsq
          _ = Real.sqrt ((n.choose (t 0) : ℝ) *
                ((n.factorial : ℝ) * ((t 0).factorial * (t 1).factorial : ℝ))) := by
              congr 1; nlinarith [hchoose]
      have hcast : ((n.factorial : ℂ) /
          ((Real.sqrt ((n.factorial : ℝ) * ((t 0).factorial * (t 1).factorial : ℝ)) : ℝ) : ℂ)) =
          (Real.sqrt (n.choose (t 0) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, hreal]
      simpa only [Nat.cast_mul] using hcast
    · intro k _ hk
      have hne : Fin.append (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ n - k) ≠ t := by
        intro heq
        have h0 := congrFun heq (Fin.castAdd 1 0)
        rw [Fin.append_left] at h0
        exact hk h0
      simp [hne]
    · intro hmem; exact (hmem ht0_mem).elim
  · have hcond : ¬ (∑ j : Fin (1 + 1), t j = ∑ i : Fin 1, (fun _ : Fin 1 ↦ n) i) := by
      simpa [hsum1, hsum2] using ht
    simp only [hcond, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : Fin.append (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ n - k) ≠ t := by
      intro heq
      have h0 : t 0 = k := by
        have := congrFun heq (Fin.castAdd 1 0); rw [Fin.append_left] at this; exact this.symm
      have h1 : t 1 = n - k := by
        have := congrFun heq (Fin.natAdd 1 0); rw [Fin.append_right] at this; exact this.symm
      omega
    simp [hne]

/-- Exact action of $\mathcal{B}(\mu)$ on $\ket{a} \otimes \ket{b}$ (`main.tex:527`):
$\mathcal{B}(\mu)(\ket{a} \otimes \ket{b}) = \sqrt{\binom{a+b}{a}} \ket{a+b}$. -/
theorem bosonicFock_mu_apply (a b : ℕ) :
    (((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
      bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1))
      (bosonicKet1 a ⊗ₜ[ℂ] bosonicKet1 b)) =
      (Real.sqrt ((a + b).choose a : ℝ) : ℂ) • bosonicKet1 (a + b) := by
  change bosonicFockMap muMatrix
      ((bosonicTensorEquiv 1 1) (bosonicKet1 a ⊗ₜ[ℂ] bosonicKet1 b)) = _
  rw [bosonicKet1, bosonicKet1, bosonicTensorEquiv_single_tmul_single]
  ext t
  rw [bosonicFockMap_single_apply, bosonicKet1, Finsupp.smul_apply, smul_eq_mul]
  have hs0 : Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) (0 : Fin 2) = a := by
    rw [bosonic_fin2_append]; simp
  have hs1 : Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) (1 : Fin 2) = b := by
    rw [bosonic_fin2_append]; simp
  have hsumS : ∑ i : Fin (1 + 1), Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) i = a + b := by
    rw [Fin.sum_univ_two, hs0, hs1]
  have hsumT : ∑ j : Fin 1, t j = t 0 := by simp
  by_cases ht : t 0 = a + b
  · have hcond : ∑ j : Fin 1, t j =
        ∑ i : Fin (1 + 1), Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) i := by
      rw [hsumT, hsumS, ht]
    simp only [hcond, ↓reduceDIte]
    rw [bosonicFock_amplitude_eq_permanent]
    have hsub : submatrixOcc muMatrix ⟨Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), rfl⟩
        ⟨t, hcond⟩ = Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
      ext i j; change muMatrix _ _ = 1; exact muMatrix_apply _ _
    have ht_eq : (fun _ : Fin 1 ↦ a + b) = t := by
      funext j; fin_cases j; exact ht.symm
    have hoccT : occFactorial t = (a + b).factorial := by rw [← ht_eq, occFactorial_fin1]
    rw [hsub, permanent_const_matrix, one_pow, mul_one]
    dsimp only
    rw [hsumS, occFactorial_fin2, hs0, hs1, hoccT, ← ht_eq, Finsupp.single_eq_same, mul_one]
    have hchoose : ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
        ((a + b).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat
    have hpos_den : (0 : ℝ) < Real.sqrt (((a.factorial * b.factorial : ℕ) : ℝ) *
        ((a + b).factorial : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hreal : ((a + b).factorial : ℝ) /
        Real.sqrt (((a.factorial * b.factorial : ℕ) : ℝ) * ((a + b).factorial : ℝ)) =
        Real.sqrt ((a + b).choose a : ℝ) := by
      rw [div_eq_iff hpos_den.ne', ← Real.sqrt_mul (Nat.cast_nonneg _)]
      have hsq : ((a + b).factorial : ℝ) =
          Real.sqrt (((a + b).factorial : ℝ) * ((a + b).factorial : ℝ)) :=
        (Real.sqrt_mul_self (Nat.cast_nonneg _)).symm
      calc ((a + b).factorial : ℝ)
          = Real.sqrt (((a + b).factorial : ℝ) * ((a + b).factorial : ℝ)) := hsq
        _ = Real.sqrt (((a + b).choose a : ℝ) *
              (((a.factorial * b.factorial : ℕ) : ℝ) * ((a + b).factorial : ℝ))) := by
            congr 1; push_cast; nlinarith [hchoose]
    have hcast : (((a + b).factorial : ℂ) /
        ((Real.sqrt (((a.factorial * b.factorial : ℕ) : ℝ) * ((a + b).factorial : ℝ)) : ℝ) : ℂ)) =
        (Real.sqrt ((a + b).choose a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, hreal]
    simpa only [Nat.cast_mul] using hcast
  · have hcond : ¬ (∑ j : Fin 1, t j =
        ∑ i : Fin (1 + 1), Fin.append (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) i) := by
      rw [hsumT, hsumS]; exact ht
    have hne : (fun _ : Fin 1 ↦ a + b) ≠ t := fun heq ↦ ht (congrFun heq 0).symm
    simp only [hcond, ↓reduceDIte]
    rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]

/-- Exact action of $\mathcal{B}(r)$ on $\ket{n}$ (`main.tex:530`):
$\mathcal{B}(r)\ket{n} = r^n \ket{n}$. -/
theorem bosonicFock_scalar_apply (r : ℂ) (n : ℕ) :
    bosonicFockFunctor.map (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) (bosonicKet1 n) =
      r ^ n • bosonicKet1 n := by
  change bosonicFockMap (scalarMatrix r) (Finsupp.single (fun _ : Fin 1 ↦ n) 1) = _
  ext t
  rw [bosonicFockMap_single_apply, bosonicKet1, Finsupp.smul_apply, smul_eq_mul]
  have hsum1 : ∑ i : Fin 1, (fun _ : Fin 1 ↦ n) i = n := by simp
  have hsumT : ∑ j : Fin 1, t j = t 0 := by simp
  by_cases ht : t 0 = n
  · have hcond : ∑ j : Fin 1, t j = ∑ i : Fin 1, (fun _ : Fin 1 ↦ n) i := by
      rw [hsumT, hsum1, ht]
    have ht_eq : (fun _ : Fin 1 ↦ n) = t := by funext j; fin_cases j; exact ht.symm
    have hoccT : occFactorial t = n.factorial := by rw [← ht_eq, occFactorial_fin1]
    simp only [hcond, ↓reduceDIte]
    rw [bosonicFock_amplitude_eq_permanent]
    have hsub : submatrixOcc (scalarMatrix r) ⟨fun _ ↦ n, rfl⟩ ⟨t, hcond⟩ =
        Matrix.of (fun _ _ ↦ r) := by
      ext i j; change scalarMatrix r _ _ = r; exact scalarMatrix_apply r _ _
    rw [hsub, permanent_const_matrix]
    dsimp only
    rw [hsum1, occFactorial_fin1, hoccT, ← ht_eq,
      Finsupp.single_eq_same, mul_one, Real.sqrt_mul_self (Nat.cast_nonneg _),
      Complex.ofReal_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  · have hcond : ¬ (∑ j : Fin 1, t j = ∑ i : Fin 1, (fun _ : Fin 1 ↦ n) i) := by
      rw [hsumT, hsum1]; exact ht
    have hne : (fun _ : Fin 1 ↦ n) ≠ t := fun heq ↦ ht (congrFun heq 0).symm
    simp only [hcond, ↓reduceDIte]
    rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]

/-- Exact action of $\mathcal{B}(\eta)$ (`main.tex:528`): $\mathcal{B}(\eta) = \ket{0}$. -/
theorem bosonicFock_eta_eq :
    bosonicFockCoreMonoidal.εIso.hom ≫
        bosonicFockFunctor.map (⟨etaMatrix⟩ : MatPlus.mk 0 ⟶ MatPlus.mk 1) =
      bosonicKet1Hom 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext_ring ?_
  change bosonicFockMap etaMatrix
      ((Finsupp.uniqueLinearEquiv ℂ ℂ (Fin.elim0 : Fin 0 → ℕ)).symm (1 : ℂ)) =
    bosonicKet1Hom 0 1
  rw [Finsupp.uniqueLinearEquiv_symm_apply, bosonicKet1Hom_apply, one_smul]
  ext t
  rw [bosonicFockMap_single_apply, bosonicKet1]
  have hsum0 : ∑ i : Fin 0, (Fin.elim0 : Fin 0 → ℕ) i = 0 := by simp
  have hsumT : ∑ j : Fin 1, t j = t 0 := by simp
  by_cases ht : t 0 = 0
  · have hcond : ∑ j : Fin 1, t j = ∑ i : Fin 0, (Fin.elim0 : Fin 0 → ℕ) i := by
      rw [hsumT, hsum0, ht]
    have ht_eq : (fun _ : Fin 1 ↦ 0) = t := by funext j; fin_cases j; exact ht.symm
    have hoccT : occFactorial t = 1 := by rw [← ht_eq, occFactorial_fin1]; simp
    simp only [hcond, ↓reduceDIte]
    rw [bosonicFock_amplitude_eq_permanent]
    have hperm : (submatrixOcc etaMatrix ⟨Fin.elim0, rfl⟩ ⟨t, hcond⟩).permanent = 1 := by
      unfold Matrix.permanent; simp
    rw [hperm]
    dsimp only
    rw [hoccT, occFactorial_eq, ← ht_eq, Finsupp.single_eq_same]; simp
  · have hcond : ¬ (∑ j : Fin 1, t j = ∑ i : Fin 0, (Fin.elim0 : Fin 0 → ℕ) i) := by
      rw [hsumT, hsum0]; exact ht
    have hne : (fun _ : Fin 1 ↦ 0) ≠ t := fun heq ↦ ht (congrFun heq 0).symm
    simp only [hcond, ↓reduceDIte]
    rw [Finsupp.single_eq_of_ne hne.symm]

/-- Exact action of $\mathcal{B}(\epsilon)$ (`main.tex:528`): $\mathcal{B}(\epsilon) = \bra{0}$. -/
theorem bosonicFock_epsilon_eq :
    bosonicFockFunctor.map (⟨epsilonMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 0) ≫
        bosonicFockCoreMonoidal.εIso.inv =
      bosonicBra1Hom 0 := by
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  change bosonicFockMap epsilonMatrix (Finsupp.single s 1) Fin.elim0 =
    (Finsupp.single s (1 : ℂ)) (fun _ : Fin 1 ↦ 0)
  rw [bosonicFockMap_single_apply]
  have hsum0 : ∑ j : Fin 0, (Fin.elim0 : Fin 0 → ℕ) j = 0 := by simp
  have hsumS : ∑ i : Fin 1, s i = s 0 := by simp
  by_cases hs : s 0 = 0
  · have hcond : ∑ j : Fin 0, (Fin.elim0 : Fin 0 → ℕ) j = ∑ i : Fin 1, s i := by
      rw [hsum0, hsumS, hs]
    have hs_eq : s = (fun _ : Fin 1 ↦ 0) := by funext i; fin_cases i; exact hs
    have hoccS : occFactorial s = 1 := by rw [hs_eq, occFactorial_fin1]; simp
    simp only [hcond, ↓reduceDIte]
    rw [bosonicFock_amplitude_eq_permanent]
    have hperm : (submatrixOcc epsilonMatrix ⟨s, rfl⟩ ⟨Fin.elim0, hcond⟩).permanent = 1 := by
      have h0 : ∑ i : Fin 1, s i = 0 := by rw [hsumS, hs]
      unfold Matrix.permanent
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (∑ i : Fin 1, s i)))]
      · refine Finset.prod_eq_one fun i _ ↦ (Fin.elim0 (i.cast h0))
      · intro σ _ hσ
        exfalso; apply hσ; ext i; exact Fin.elim0 (i.cast h0)
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hperm]
    dsimp only
    rw [hoccS, occFactorial_eq, hs_eq, Finsupp.single_eq_same]; simp
  · have hcond : ¬ (∑ j : Fin 0, (Fin.elim0 : Fin 0 → ℕ) j = ∑ i : Fin 1, s i) := by
      rw [hsum0, hsumS]; exact Ne.symm hs
    have hne : s ≠ (fun _ : Fin 1 ↦ 0) := fun heq ↦ hs (congrFun heq 0)
    simp only [hcond, ↓reduceDIte]
    rw [Finsupp.single_eq_of_ne hne.symm]

/-- Exact action of $\mathcal{B}(\sigma)$ on $\ket{a} \otimes \ket{b}$: it swaps tensor factors. -/
theorem bosonicFock_sigma_apply (a b : ℕ) :
    (((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
      bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
        MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
      (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (bosonicKet1 a ⊗ₜ[ℂ] bosonicKet1 b)) =
      bosonicKet1 b ⊗ₜ[ℂ] bosonicKet1 a := by
  apply (bosonicTensorEquiv 1 1).injective
  change (bosonicTensorEquiv 1 1)
      ((bosonicTensorEquiv 1 1).symm
        (bosonicFockMap swapMatrix
          ((bosonicTensorEquiv 1 1) (bosonicKet1 a ⊗ₜ[ℂ] bosonicKet1 b)))) =
    (bosonicTensorEquiv 1 1) (bosonicKet1 b ⊗ₜ[ℂ] bosonicKet1 a)
  rw [LinearEquiv.apply_symm_apply, bosonicKet1, bosonicKet1,
    bosonicTensorEquiv_single_tmul_single, bosonicTensorEquiv_single_tmul_single]
  have hsw : swapMatrix = reindexMatrix (Equiv.swap (0 : Fin 2) 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swapMatrix_apply, reindexMatrix_apply]
  rw [hsw, bosonicFockMap_reindexMatrix]
  congr 1
  rw [bosonic_fin2_append, bosonic_fin2_append]
  funext j; fin_cases j <;> simp

/-! ### 2. Bosonic Interpretation $\mathcal{B} : \mathbf{QPath} \to \mathbf{Vect}_\mathbb{C}$
(`main.tex:520-549`) -/

/-- Coupon interpretation of `qpathSig` into `ModuleCat.{0} ℂ` on the single-mode bosonic Fock
space `bosonicFockFunctor.obj ⟨1⟩`. -/
@[expose] noncomputable def qpathBosonicCoupon : (g : qpathSig.Coupon) →
    FreeMonoidalCategory.projectObj
        (fun _ : qpathSig.Obj ↦ bosonicFockFunctor.obj (MatPlus.mk 1)) (qpathSig.src g) ⟶
    FreeMonoidalCategory.projectObj
        (fun _ : qpathSig.Obj ↦ bosonicFockFunctor.obj (MatPlus.mk 1)) (qpathSig.tgt g)
  | .path .delta =>
      bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv
  | .path .epsilon =>
      bosonicFockFunctor.map (⟨epsilonMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 0) ≫
        bosonicFockCoreMonoidal.εIso.inv
  | .path .mu =>
      (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
        bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)
  | .path .eta =>
      bosonicFockCoreMonoidal.εIso.hom ≫
        bosonicFockFunctor.map (⟨etaMatrix⟩ : MatPlus.mk 0 ⟶ MatPlus.mk 1)
  | .path .sigma =>
      (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
        bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
          MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv
  | .path (.scalar r) =>
      bosonicFockFunctor.map (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1)
  | .ket n => bosonicKet1Hom n.1
  | .bra n => bosonicBra1Hom n.1

/-- Raw strong monoidal bosonic Fock functor `QPathRaw ⥤ ModuleCat.{0} ℂ`. -/
@[expose] noncomputable def qpathBosonicInterpRaw : QPathRaw ⥤ ModuleCat.{0} ℂ :=
  TauCeti.TensorSignature.FreeMonoidal.lift (S := qpathSig) (D := ModuleCat.{0} ℂ)
    (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1)) qpathBosonicCoupon

/-- Strong monoidal structure on `qpathBosonicInterpRaw`. -/
noncomputable instance instMonoidalQPathBosonicInterpRaw : qpathBosonicInterpRaw.Monoidal :=
  inferInstanceAs
    (TauCeti.TensorSignature.FreeMonoidal.lift (S := qpathSig) (D := ModuleCat.{0} ℂ)
      (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1)) qpathBosonicCoupon).Monoidal

private noncomputable def pathRawBosonicObjIso (x : pathSig.Obj) :
    (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw).obj (TauCeti.TensorSignature.FreeMonoidal.of x) ≅
      (toPath ⋙ pathInterp ⋙ bosonicFockFunctor).obj
        (TauCeti.TensorSignature.FreeMonoidal.of x) :=
  Iso.refl (bosonicFockFunctor.obj (MatPlus.mk 1))

/-- Monoidal natural isomorphism comparing the restriction of `qpathBosonicInterpRaw` to
`PathRaw` with `toPath ⋙ pathInterp ⋙ bosonicFockFunctor` (`main.tex:520-523`). -/
noncomputable def pathRawBosonicNatIso :
    pathRawToQPathRaw ⋙ qpathBosonicInterpRaw ≅ toPath ⋙ pathInterp ⋙ bosonicFockFunctor :=
  TauCeti.TensorSignature.FreeMonoidal.monoidalNatIso
    (F := pathRawToQPathRaw ⋙ qpathBosonicInterpRaw)
    (G := toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
    (e := pathRawBosonicObjIso)
    (fun g ↦ by
      have hw : TauCeti.TensorSignature.FreeMonoidal.wordIso
            (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw)
            (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
            pathRawBosonicObjIso pathRawMode.as = pathRawBosonicObjIso PUnit.unit :=
        TauCeti.TensorSignature.FreeMonoidal.wordIso_of (S := pathSig)
          (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw)
          (toPath ⋙ pathInterp ⋙ bosonicFockFunctor) pathRawBosonicObjIso PUnit.unit
      have hδ0 : Functor.OplaxMonoidal.δ (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw)
            pathRawMode pathRawMode =
          𝟙 (bosonicFockFunctor.obj ⟨1⟩ ⊗ bosonicFockFunctor.obj ⟨1⟩) := by
        rw [Functor.OplaxMonoidal.comp_δ]
        change qpathBosonicInterpRaw.map (𝟙 _) ≫ 𝟙 _ = _
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
        rfl
      have hη0 : Functor.OplaxMonoidal.η (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) =
          𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
        rw [Functor.OplaxMonoidal.comp_η]
        change qpathBosonicInterpRaw.map (𝟙 _) ≫ 𝟙 _ = _
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
        rfl
      have hμ0 : Functor.LaxMonoidal.μ (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
            pathRawMode pathRawMode =
          (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom := by
        rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
        change ((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
            bosonicFockFunctor.map (𝟙 (MatPlus.mk 1 ⊗ MatPlus.mk 1))) ≫
            (pathInterp ⋙ bosonicFockFunctor).map (𝟙 (pathMode ⊗ pathMode)) = _
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
        exact Category.comp_id _
      have hε0 : Functor.LaxMonoidal.ε (toPath ⋙ pathInterp ⋙ bosonicFockFunctor) =
          bosonicFockCoreMonoidal.εIso.hom := by
        rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
        change (bosonicFockCoreMonoidal.εIso.hom ≫ bosonicFockFunctor.map (𝟙 (𝟙_ MatPlus))) ≫
            (pathInterp ⋙ bosonicFockFunctor).map (𝟙 (𝟙_ Path)) = _
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
        exact Category.comp_id _
      cases g with
      | delta =>
        have hq : qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawDelta) =
            bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
              MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫ (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv := by
          rw [pathRawToQPathRaw_delta]
          exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
            (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
            qpathBosonicCoupon (.path .delta)
        have hδ : pathInterp.map pathDelta = (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
            MatPlus.mk 1 ⊗ MatPlus.mk 1) := MatPlus.hom_ext pathInterp_delta
        change qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawDelta) ≫
            (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso (pathRawMode ⊗ pathRawMode).as).hom =
          (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso pathRawMode.as).hom ≫
            bosonicFockFunctor.map (pathInterp.map pathDelta)
        rw [TauCeti.TensorSignature.FreeMonoidal.wordIso_tensor_hom, hw, hδ, hq, hδ0, hμ0]
        dsimp only [pathRawBosonicObjIso]
        change (bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
              MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫ (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) ≫
            (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom) =
          𝟙 _ ≫ bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
            MatPlus.mk 1 ⊗ MatPlus.mk 1)
        simp
      | epsilon =>
        have hq : qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawEpsilon) =
            bosonicFockFunctor.map (⟨epsilonMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 0) ≫
              bosonicFockCoreMonoidal.εIso.inv := by
          rw [pathRawToQPathRaw_epsilon]
          exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
            (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
            qpathBosonicCoupon (.path .epsilon)
        have hε : pathInterp.map pathEpsilon = (⟨epsilonMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 0) :=
          MatPlus.hom_ext pathInterp_epsilon
        change qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawEpsilon) ≫
            (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso (𝟙_ PathRaw).as).hom =
          (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso pathRawMode.as).hom ≫
            bosonicFockFunctor.map (pathInterp.map pathEpsilon)
        rw [TauCeti.TensorSignature.FreeMonoidal.wordIso_tensorUnit_hom, hw, hε, hq, hη0, hε0]
        dsimp only [pathRawBosonicObjIso]
        change (bosonicFockFunctor.map (⟨epsilonMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 0) ≫
              bosonicFockCoreMonoidal.εIso.inv) ≫ (𝟙 _ ≫ bosonicFockCoreMonoidal.εIso.hom) =
          𝟙 _ ≫ bosonicFockFunctor.map (⟨epsilonMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 0)
        simp
      | mu =>
        have hq : qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawMu) =
            (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
              bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
                MatPlus.mk 1) := by
          rw [pathRawToQPathRaw_mu]
          exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
            (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
            qpathBosonicCoupon (.path .mu)
        have hμ : pathInterp.map pathMu = (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
            MatPlus.mk 1) := MatPlus.hom_ext pathInterp_mu
        change qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawMu) ≫
            (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso pathRawMode.as).hom =
          (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso (pathRawMode ⊗ pathRawMode).as).hom ≫
            bosonicFockFunctor.map (pathInterp.map pathMu)
        rw [TauCeti.TensorSignature.FreeMonoidal.wordIso_tensor_hom, hw, hμ, hq, hδ0, hμ0]
        dsimp only [pathRawBosonicObjIso]
        change ((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
            bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)) ≫
            𝟙 _ =
          (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom) ≫
            bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)
        simp
      | eta =>
        have hq : qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawEta) =
            bosonicFockCoreMonoidal.εIso.hom ≫
              bosonicFockFunctor.map (⟨etaMatrix⟩ : MatPlus.mk 0 ⟶ MatPlus.mk 1) := by
          rw [pathRawToQPathRaw_eta]
          exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
            (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
            qpathBosonicCoupon (.path .eta)
        have hη : pathInterp.map pathEta = (⟨etaMatrix⟩ : MatPlus.mk 0 ⟶ MatPlus.mk 1) :=
          MatPlus.hom_ext pathInterp_eta
        change qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawEta) ≫
            (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso pathRawMode.as).hom =
          (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso (𝟙_ PathRaw).as).hom ≫
            bosonicFockFunctor.map (pathInterp.map pathEta)
        rw [TauCeti.TensorSignature.FreeMonoidal.wordIso_tensorUnit_hom, hw, hη, hq, hη0, hε0]
        dsimp only [pathRawBosonicObjIso]
        change (bosonicFockCoreMonoidal.εIso.hom ≫
            bosonicFockFunctor.map (⟨etaMatrix⟩ : MatPlus.mk 0 ⟶ MatPlus.mk 1)) ≫ 𝟙 _ =
          (𝟙 _ ≫ bosonicFockCoreMonoidal.εIso.hom) ≫
            bosonicFockFunctor.map (⟨etaMatrix⟩ : MatPlus.mk 0 ⟶ MatPlus.mk 1)
        simp
      | sigma =>
        have hq : qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawSigma) =
            (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
              bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
                MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
              (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv := by
          rw [pathRawToQPathRaw_sigma]
          exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
            (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
            qpathBosonicCoupon (.path .sigma)
        have hσ : pathInterp.map pathSigma = (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
            MatPlus.mk 1 ⊗ MatPlus.mk 1) := MatPlus.hom_ext pathInterp_sigma
        change qpathBosonicInterpRaw.map (pathRawToQPathRaw.map rawSigma) ≫
            (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso (pathRawMode ⊗ pathRawMode).as).hom =
          (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso (pathRawMode ⊗ pathRawMode).as).hom ≫
            bosonicFockFunctor.map (pathInterp.map pathSigma)
        rw [TauCeti.TensorSignature.FreeMonoidal.wordIso_tensor_hom, hw, hσ, hq, hδ0, hμ0]
        dsimp only [pathRawBosonicObjIso]
        change ((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
            bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
              MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
            (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) ≫
            (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom) =
          (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom) ≫
            bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
              MatPlus.mk 1 ⊗ MatPlus.mk 1)
        simp
      | scalar r =>
        have hq : qpathBosonicInterpRaw.map (pathRawToQPathRaw.map (rawScalar r)) =
            bosonicFockFunctor.map (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) := by
          rw [pathRawToQPathRaw_scalar]
          exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
            (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
            qpathBosonicCoupon (.path (.scalar r))
        have hr : pathInterp.map (pathScalar r) = (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶
            MatPlus.mk 1) := MatPlus.hom_ext (pathInterp_scalar r)
        change qpathBosonicInterpRaw.map (pathRawToQPathRaw.map (rawScalar r)) ≫
            (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso pathRawMode.as).hom =
          (TauCeti.TensorSignature.FreeMonoidal.wordIso
              (pathRawToQPathRaw ⋙ qpathBosonicInterpRaw) (toPath ⋙ pathInterp ⋙ bosonicFockFunctor)
              pathRawBosonicObjIso pathRawMode.as).hom ≫
            bosonicFockFunctor.map (pathInterp.map (pathScalar r))
        rw [hw, hr, hq]
        dsimp only [pathRawBosonicObjIso]
        change bosonicFockFunctor.map (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) ≫ 𝟙 _ =
          𝟙 _ ≫ bosonicFockFunctor.map (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1)
        simp)

/-- $\mathbb{C}$-linear extension of `qpathBosonicInterpRaw` to `QPathLin ⥤ ModuleCat.{0} ℂ`. -/
noncomputable abbrev qpathBosonicInterpLin : QPathLin ⥤ ModuleCat.{0} ℂ :=
  qpathLinLift qpathBosonicInterpRaw

theorem qpathBosonicInterpLin_coupon (g : qpathSig.Coupon) :
    qpathBosonicInterpLin.map (qpathRawToLin.map
      (TauCeti.TensorSignature.FreeMonoidal.coupon (S := qpathSig) g)) = qpathBosonicCoupon g := by
  rw [qpathLinLift_comp_raw]
  exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
    (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1)) qpathBosonicCoupon g

theorem qpathBosonicInterpLin_delta :
    qpathBosonicInterpLin.map qLinDelta =
      bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv :=
  qpathBosonicInterpLin_coupon (.path .delta)

theorem qpathBosonicInterpLin_epsilon :
    qpathBosonicInterpLin.map qLinEpsilon =
      bosonicFockFunctor.map (⟨epsilonMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 0) ≫
        bosonicFockCoreMonoidal.εIso.inv :=
  qpathBosonicInterpLin_coupon (.path .epsilon)

theorem qpathBosonicInterpLin_mu :
    qpathBosonicInterpLin.map qLinMu =
      (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
        bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1) :=
  qpathBosonicInterpLin_coupon (.path .mu)

theorem qpathBosonicInterpLin_eta :
    qpathBosonicInterpLin.map qLinEta =
      bosonicFockCoreMonoidal.εIso.hom ≫
        bosonicFockFunctor.map (⟨etaMatrix⟩ : MatPlus.mk 0 ⟶ MatPlus.mk 1) :=
  qpathBosonicInterpLin_coupon (.path .eta)

theorem qpathBosonicInterpLin_sigma :
    qpathBosonicInterpLin.map qLinSigma =
      (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
        bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
          MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv :=
  qpathBosonicInterpLin_coupon (.path .sigma)

theorem qpathBosonicInterpLin_scalar (r : ℂ) :
    qpathBosonicInterpLin.map (qLinScalar r) =
      bosonicFockFunctor.map (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) :=
  qpathBosonicInterpLin_coupon (.path (.scalar r))

theorem qpathBosonicInterpLin_ket (k : ℕ) (hk : 0 < k) :
    qpathBosonicInterpLin.map (qLinKet ⟨k, hk⟩) = bosonicKet1Hom k :=
  qpathBosonicInterpLin_coupon (.ket ⟨k, hk⟩)

theorem qpathBosonicInterpLin_ket_one :
    qpathBosonicInterpLin.map (qLinKet 1) = bosonicKet1Hom 1 :=
  qpathBosonicInterpLin_coupon (.ket 1)

theorem qpathBosonicInterpLin_bra (k : ℕ) (hk : 0 < k) :
    qpathBosonicInterpLin.map (qLinBra ⟨k, hk⟩) = bosonicBra1Hom k :=
  qpathBosonicInterpLin_coupon (.bra ⟨k, hk⟩)

theorem qpathBosonicInterpLin_bra_one :
    qpathBosonicInterpLin.map (qLinBra 1) = bosonicBra1Hom 1 :=
  qpathBosonicInterpLin_coupon (.bra 1)

theorem qpathBosonicInterpLin_tensorHom {X₁ Y₁ X₂ Y₂ : QPathRaw}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    qpathBosonicInterpLin.map (qpathRawToLin.map f ⊗ₘ qpathRawToLin.map g) =
      qpathBosonicInterpRaw.map f ⊗ₘ qpathBosonicInterpRaw.map g := by
  have h : qpathRawToLin.map f ⊗ₘ qpathRawToLin.map g = qpathRawToLin.map (f ⊗ₘ g) :=
    (qpathRawToLin_map_tensorHom f g).symm
  have h1 : qpathBosonicInterpLin.map (qpathRawToLin.map f ⊗ₘ qpathRawToLin.map g) =
      qpathBosonicInterpLin.map (qpathRawToLin.map (f ⊗ₘ g)) := congrArg _ h
  rw [h1]
  exact (qpathLinLift_comp_raw qpathBosonicInterpRaw (f ⊗ₘ g)).trans
    (TauCeti.TensorSignature.FreeMonoidal.lift_map_tensorHom (S := qpathSig)
      (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
      qpathBosonicCoupon f g)

/-- Soundness of all `QPathNormRel` relations for the bosonic Fock interpretation. -/
theorem qpathNormIdeal_le_ker_bosonic :
    qpathNormIdeal.toMorphismIdeal ≤ qpathBosonicInterpLin.kerIdeal := by
  refine mkQPathMonoidalIdeal_le_kerIdeal QPathNormRel qpathBosonicInterpLin fun X Y f hR ↦ ?_
  cases hR with
  | @pathAx X₀ Y₀ f₀ g₀ hax =>
    rw [Functor.map_sub, sub_eq_zero, qpathLinLift_comp_raw, qpathLinLift_comp_raw]
    have hto : toPath.map f₀ = toPath.map g₀ :=
      CategoryTheory.Quotient.sound _ (HomRel.MonoidalClosure.of hax)
    have hG : (toPath ⋙ pathInterp ⋙ bosonicFockFunctor).map f₀ =
        (toPath ⋙ pathInterp ⋙ bosonicFockFunctor).map g₀ := by
      change bosonicFockFunctor.map (pathInterp.map (toPath.map f₀)) =
        bosonicFockFunctor.map (pathInterp.map (toPath.map g₀))
      rw [hto]
    have h1 := pathRawBosonicNatIso.hom.naturality f₀
    have h2 := pathRawBosonicNatIso.hom.naturality g₀
    exact (cancel_mono (pathRawBosonicNatIso.hom.app Y₀)).mp
      (h1.trans ((congrArg (pathRawBosonicNatIso.hom.app X₀ ≫ ·) hG).trans h2.symm))
  | ket_norm n =>
    rcases n with ⟨k, hk⟩
    have hl : qpathBosonicInterpLin.map (λ_ (𝟙_ QPathLin)).inv =
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (λ_ (𝟙_ QPathRaw)).inv) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (𝟙_ QPathRaw)
    have hk1 : qpathBosonicInterpRaw.map (qpathRawKet 1) = bosonicKet1Hom 1 :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.ket 1)
    have hkn : qpathBosonicInterpRaw.map (qpathRawKet ⟨k, hk⟩) = bosonicKet1Hom k :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.ket ⟨k, hk⟩)
    have ht : qpathBosonicInterpLin.map (qLinKet 1 ⊗ₘ qLinKet ⟨k, hk⟩) =
        bosonicKet1Hom 1 ⊗ₘ bosonicKet1Hom k := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (qpathRawKet 1) ⊗ₘ qpathRawToLin.map (qpathRawKet ⟨k, hk⟩)) = _
      rw [qpathBosonicInterpLin_tensorHom, hk1, hkn]
      rfl
    rw [Functor.map_sub, sub_eq_zero, Functor.map_smul, Functor.map_comp, Functor.map_comp]
    have hR : qpathBosonicInterpLin.map (λ_ (𝟙_ QPathLin)).inv ≫
          qpathBosonicInterpLin.map (qLinKet 1 ⊗ₘ qLinKet ⟨k, hk⟩) ≫
          qpathBosonicInterpLin.map qLinMu =
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv ≫ (bosonicKet1Hom 1 ⊗ₘ bosonicKet1Hom k) ≫
          ((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
            bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)) := by
      rw [hl, ht, qpathBosonicInterpLin_mu]
      rfl
    rw [hR, qpathBosonicInterpLin_ket (k + 1) (Nat.succ_pos k)]
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change bosonicKet1Hom (k + 1) 1 =
      (Real.sqrt (k + 1 : ℝ) : ℂ)⁻¹ •
        (((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
          bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1))
          ((bosonicKet1Hom 1 ⊗ₘ bosonicKet1Hom k) ((λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv 1)))
    rw [bosonicKet1Hom_apply, one_smul, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, bosonicKet1Hom_apply, bosonicKet1Hom_apply,
      one_smul, one_smul, bosonicFock_mu_apply]
    change (bosonicKet1 (k + 1) : BosonicFock 1) =
      (Real.sqrt (k + 1 : ℝ) : ℂ)⁻¹ •
        ((Real.sqrt ((1 + k).choose 1 : ℝ) : ℂ) • bosonicKet1 (1 + k))
    rw [smul_smul, show 1 + k = k + 1 from Nat.add_comm 1 k, Nat.choose_one_right]
    have hne : (Real.sqrt (k + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < k + 1)).ne'
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast, inv_mul_cancel₀ hne, one_smul]
  | bra_norm n =>
    rcases n with ⟨k, hk⟩
    have hl : qpathBosonicInterpLin.map (λ_ (𝟙_ QPathLin)).hom =
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (λ_ (𝟙_ QPathRaw)).hom) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (𝟙_ QPathRaw)
    have hb1 : qpathBosonicInterpRaw.map (qpathRawBra 1) = bosonicBra1Hom 1 :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.bra 1)
    have hbn : qpathBosonicInterpRaw.map (qpathRawBra ⟨k, hk⟩) = bosonicBra1Hom k :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.bra ⟨k, hk⟩)
    have ht : qpathBosonicInterpLin.map (qLinBra 1 ⊗ₘ qLinBra ⟨k, hk⟩) =
        bosonicBra1Hom 1 ⊗ₘ bosonicBra1Hom k := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (qpathRawBra 1) ⊗ₘ qpathRawToLin.map (qpathRawBra ⟨k, hk⟩)) = _
      rw [qpathBosonicInterpLin_tensorHom, hb1, hbn]
      rfl
    rw [Functor.map_sub, sub_eq_zero, Functor.map_smul, Functor.map_comp, Functor.map_comp]
    have hR : qpathBosonicInterpLin.map qLinDelta ≫
          qpathBosonicInterpLin.map (qLinBra 1 ⊗ₘ qLinBra ⟨k, hk⟩) ≫
          qpathBosonicInterpLin.map (λ_ (𝟙_ QPathLin)).hom =
        (bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
            (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) ≫
          (bosonicBra1Hom 1 ⊗ₘ bosonicBra1Hom k) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
      rw [qpathBosonicInterpLin_delta, ht, hl]
      rfl
    rw [hR, qpathBosonicInterpLin_bra (k + 1) (Nat.succ_pos k)]
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
    rw [bosonic_fin1_eq s]
    set m := s 0
    let v (j : ℕ) : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 j
    have hδ : (bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
          MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (v m) =
        ∑ j ∈ Finset.range (m + 1),
          (Real.sqrt (m.choose j : ℝ) : ℂ) • (v j ⊗ₜ[ℂ] v (m - j)) :=
      bosonicFock_delta_apply m
    change bosonicBra1Hom (k + 1) (bosonicKet1 m) =
      (Real.sqrt (k + 1 : ℝ) : ℂ)⁻¹ *
        ((λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom
          ((bosonicBra1Hom 1 ⊗ₘ bosonicBra1Hom k)
            ((bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
                MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
              (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (v m))))
    rw [bosonicBra1Hom_bosonicKet1, hδ, map_sum, map_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom
          ((bosonicBra1Hom 1 ⊗ₘ bosonicBra1Hom k)
            ((Real.sqrt (m.choose j : ℝ) : ℂ) • (v j ⊗ₜ[ℂ] v (m - j)))) =
          (Real.sqrt (m.choose j : ℝ) : ℂ) *
            ((if j = 1 then (1 : ℂ) else 0) * (if m - j = k then 1 else 0)) := by
      intro j _
      rw [map_smul, map_smul, ModuleCat.MonoidalCategory.tensorHom_tmul,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul, smul_eq_mul]
      change (Real.sqrt (m.choose j : ℝ) : ℂ) *
          (bosonicBra1Hom 1 (bosonicKet1 j) * bosonicBra1Hom k (bosonicKet1 (m - j))) = _
      rw [bosonicBra1Hom_bosonicKet1, bosonicBra1Hom_bosonicKet1]
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m = k + 1
    · rw [hm]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single 1]
      · simp only [↓reduceIte, Nat.add_sub_cancel_right, mul_one, Nat.choose_one_right]
        have hne : (Real.sqrt (k + 1 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < k + 1)).ne'
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast, inv_mul_cancel₀ hne]
      · intro j _ hj; simp [hj]
      · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
    · simp only [hm, ↓reduceIte]
      have hzero : ∑ j ∈ Finset.range (m + 1),
          (Real.sqrt (m.choose j : ℝ) : ℂ) *
            ((if j = 1 then (1 : ℂ) else 0) * (if m - j = k then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = 1
        · subst hj
          have hsub : m - 1 ≠ k := by omega
          simp [hsub]
        · simp [hj]
      rw [hzero, mul_zero]
  | sigma_nat_ket n =>
    rcases n with ⟨k, hk⟩
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      qpathBosonicInterpLin_sigma]
    have h1 : qpathBosonicInterpLin.map (𝟙 qpathLinMode ⊗ₘ qLinKet ⟨k, hk⟩) =
        𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicKet1Hom k := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (𝟙 qpathRawMode) ⊗ₘ qpathRawToLin.map (qpathRawKet ⟨k, hk⟩)) = _
      rw [qpathBosonicInterpLin_tensorHom, CategoryTheory.Functor.map_id]
      congr 1
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.ket ⟨k, hk⟩)
    have h2 : qpathBosonicInterpLin.map (qLinKet ⟨k, hk⟩ ⊗ₘ 𝟙 qpathLinMode) =
        bosonicKet1Hom k ⊗ₘ 𝟙 (bosonicFockFunctor.obj ⟨1⟩) := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (qpathRawKet ⟨k, hk⟩) ⊗ₘ qpathRawToLin.map (𝟙 qpathRawMode)) = _
      rw [qpathBosonicInterpLin_tensorHom, CategoryTheory.Functor.map_id]
      congr 1
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.ket ⟨k, hk⟩)
    have hr : qpathBosonicInterpLin.map (ρ_ qpathLinMode).hom =
        (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (ρ_ qpathRawMode).hom) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon qpathRawMode
    have hl : qpathBosonicInterpLin.map (λ_ qpathLinMode).inv =
        (λ_ (bosonicFockFunctor.obj ⟨1⟩)).inv := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (λ_ qpathRawMode).inv) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon qpathRawMode
    rw [h1, h2, hr, hl]
    apply ModuleCat.hom_ext
    refine finsupp_right_scalar_tensor_ext fun s ↦ ?_
    rw [bosonic_fin1_eq s]
    set a := s 0
    let va : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 a
    change (((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
        bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
          MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv)
        ((𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicKet1Hom k) (va ⊗ₜ[ℂ] (1 : ℂ)))) =
      (bosonicKet1Hom k ⊗ₘ 𝟙 (bosonicFockFunctor.obj ⟨1⟩))
        ((λ_ (bosonicFockFunctor.obj ⟨1⟩)).inv
          ((ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom (va ⊗ₜ[ℂ] (1 : ℂ))))
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply]
    change (((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
        bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
          MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv)
        (bosonicKet1 a ⊗ₜ[ℂ] (bosonicKet1Hom k 1))) =
      (bosonicKet1Hom k 1) ⊗ₜ[ℂ] bosonicKet1 a
    rw [bosonicKet1Hom_apply, one_smul, bosonicFock_sigma_apply]
    rfl
  | sigma_nat_bra n =>
    rcases n with ⟨k, hk⟩
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      qpathBosonicInterpLin_sigma]
    have h1 : qpathBosonicInterpLin.map (qLinBra ⟨k, hk⟩ ⊗ₘ 𝟙 qpathLinMode) =
        bosonicBra1Hom k ⊗ₘ 𝟙 (bosonicFockFunctor.obj ⟨1⟩) := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (qpathRawBra ⟨k, hk⟩) ⊗ₘ qpathRawToLin.map (𝟙 qpathRawMode)) = _
      rw [qpathBosonicInterpLin_tensorHom, CategoryTheory.Functor.map_id]
      congr 1
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.bra ⟨k, hk⟩)
    have h2 : qpathBosonicInterpLin.map (𝟙 qpathLinMode ⊗ₘ qLinBra ⟨k, hk⟩) =
        𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicBra1Hom k := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (𝟙 qpathRawMode) ⊗ₘ qpathRawToLin.map (qpathRawBra ⟨k, hk⟩)) = _
      rw [qpathBosonicInterpLin_tensorHom, CategoryTheory.Functor.map_id]
      congr 1
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.bra ⟨k, hk⟩)
    have hr : qpathBosonicInterpLin.map (ρ_ qpathLinMode).hom =
        (ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (ρ_ qpathRawMode).hom) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon qpathRawMode
    have hl : qpathBosonicInterpLin.map (λ_ qpathLinMode).inv =
        (λ_ (bosonicFockFunctor.obj ⟨1⟩)).inv := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (λ_ qpathRawMode).inv) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon qpathRawMode
    rw [h1, h2, hr, hl]
    apply ModuleCat.hom_ext
    refine finsupp_tensor_linearMap_ext fun s₁ s₂ ↦ ?_
    rw [bosonic_fin1_eq s₁, bosonic_fin1_eq s₂]
    set a := s₁ 0
    set b := s₂ 0
    let va : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 a
    let vb : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 b
    have hsw : (((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
        bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
          MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (va ⊗ₜ[ℂ] vb)) = vb ⊗ₜ[ℂ] va :=
      bosonicFock_sigma_apply a b
    change (bosonicBra1Hom k ⊗ₘ 𝟙 (bosonicFockFunctor.obj ⟨1⟩))
        ((((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
          bosonicFockFunctor.map (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
            MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
          (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (va ⊗ₜ[ℂ] vb))) =
      (λ_ (bosonicFockFunctor.obj ⟨1⟩)).inv
        ((ρ_ (bosonicFockFunctor.obj ⟨1⟩)).hom
          ((𝟙 (bosonicFockFunctor.obj ⟨1⟩) ⊗ₘ bosonicBra1Hom k) (va ⊗ₜ[ℂ] vb)))
    rw [hsw, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- Soundness of ALL $\mathbf{QPath}$ axioms (Figure `path-quantum`, `main.tex:540-549`) for the
bosonic Fock interpretation. -/
theorem qpathIdeal_le_ker_bosonic :
    qpathIdeal.toMorphismIdeal ≤ qpathBosonicInterpLin.kerIdeal := by
  refine mkQPathMonoidalIdeal_le_kerIdeal QPathRel qpathBosonicInterpLin fun X Y f hR ↦ ?_
  cases hR with
  | ofNorm h =>
    exact (Functor.mem_kerIdeal_hom _).mp
      (TauCeti.MorphismIdeal.le_def.mp qpathNormIdeal_le_ker_bosonic f (QPathIdealClosure.of h))
  | ket_branch =>
    have hl : qpathBosonicInterpLin.map (λ_ (𝟙_ QPathLin)).inv =
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (λ_ (𝟙_ QPathRaw)).inv) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (𝟙_ QPathRaw)
    have hk1 : qpathBosonicInterpRaw.map (qpathRawKet 1) = bosonicKet1Hom 1 :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.ket 1)
    have heta : qpathBosonicInterpRaw.map qpathRawEta = bosonicKet1Hom 0 := by
      have h := TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.path .eta)
      exact h.trans bosonicFock_eta_eq
    have ht1 : qpathBosonicInterpLin.map (qLinKet 1 ⊗ₘ qLinEta) =
        bosonicKet1Hom 1 ⊗ₘ bosonicKet1Hom 0 := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (qpathRawKet 1) ⊗ₘ qpathRawToLin.map qpathRawEta) = _
      rw [qpathBosonicInterpLin_tensorHom, hk1, heta]
      rfl
    have ht2 : qpathBosonicInterpLin.map (qLinEta ⊗ₘ qLinKet 1) =
        bosonicKet1Hom 0 ⊗ₘ bosonicKet1Hom 1 := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map qpathRawEta ⊗ₘ qpathRawToLin.map (qpathRawKet 1)) = _
      rw [qpathBosonicInterpLin_tensorHom, hk1, heta]
      rfl
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp, Functor.map_add]
    have hL : qpathBosonicInterpLin.map (qLinKet 1) ≫ qpathBosonicInterpLin.map qLinDelta =
        bosonicKet1Hom 1 ≫
          (bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
              MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
            (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) := by
      rw [qpathBosonicInterpLin_ket_one, qpathBosonicInterpLin_delta]
      rfl
    have hR : qpathBosonicInterpLin.map (λ_ (𝟙_ QPathLin)).inv ≫
          (qpathBosonicInterpLin.map (qLinKet 1 ⊗ₘ qLinEta) +
            qpathBosonicInterpLin.map (qLinEta ⊗ₘ qLinKet 1)) =
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv ≫
          ((bosonicKet1Hom 1 ⊗ₘ bosonicKet1Hom 0) + (bosonicKet1Hom 0 ⊗ₘ bosonicKet1Hom 1)) := by
      rw [hl, ht1, ht2]
      rfl
    rw [hL, hR]
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    let v (j : ℕ) : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 j
    have hδ : (bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
          MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (v 1) =
        ∑ k ∈ Finset.range 2,
          (Real.sqrt ((1 : ℕ).choose k : ℝ) : ℂ) • (v k ⊗ₜ[ℂ] v (1 - k)) :=
      bosonicFock_delta_apply 1
    have hadd : ((bosonicKet1Hom 1 ⊗ₘ bosonicKet1Hom 0) +
          (bosonicKet1Hom 0 ⊗ₘ bosonicKet1Hom 1)) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
        (bosonicKet1Hom 1 ⊗ₘ bosonicKet1Hom 0) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) +
          (bosonicKet1Hom 0 ⊗ₘ bosonicKet1Hom 1) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := rfl
    change ((bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
        MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (bosonicKet1Hom 1 1)) =
      ((bosonicKet1Hom 1 ⊗ₘ bosonicKet1Hom 0) + (bosonicKet1Hom 0 ⊗ₘ bosonicKet1Hom 1))
        ((λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (1 : ℂ))
    rw [bosonicKet1Hom_apply, one_smul, ModuleCat.MonoidalCategory.leftUnitor_inv_apply, hadd,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul]
    change ((bosonicFockFunctor.map (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶
        MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).inv) (v 1)) = _
    rw [hδ]
    change (∑ k ∈ Finset.range 2,
        (Real.sqrt ((1 : ℕ).choose k : ℝ) : ℂ) • (bosonicKet1 k ⊗ₜ[ℂ] bosonicKet1 (1 - k)) :
          BosonicFock 1 ⊗[ℂ] BosonicFock 1) =
      bosonicKet1Hom 1 1 ⊗ₜ[ℂ] bosonicKet1Hom 0 1 + bosonicKet1Hom 0 1 ⊗ₜ[ℂ] bosonicKet1Hom 1 1
    rw [bosonicKet1Hom_apply, bosonicKet1Hom_apply, one_smul, one_smul,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    exact add_comm _ _
  | bra_branch =>
    have hl : qpathBosonicInterpLin.map (λ_ (𝟙_ QPathLin)).hom =
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
      change qpathBosonicInterpLin.map (qpathRawToLin.map (λ_ (𝟙_ QPathRaw)).hom) = _
      rw [qpathLinLift_comp_raw]
      exact TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (𝟙_ QPathRaw)
    have hb1 : qpathBosonicInterpRaw.map (qpathRawBra 1) = bosonicBra1Hom 1 :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.bra 1)
    have heps : qpathBosonicInterpRaw.map qpathRawEpsilon = bosonicBra1Hom 0 := by
      have h := TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := qpathSig)
        (D := ModuleCat.{0} ℂ) (fun _ ↦ bosonicFockFunctor.obj (MatPlus.mk 1))
        qpathBosonicCoupon (.path .epsilon)
      exact h.trans bosonicFock_epsilon_eq
    have ht1 : qpathBosonicInterpLin.map (qLinBra 1 ⊗ₘ qLinEpsilon) =
        bosonicBra1Hom 1 ⊗ₘ bosonicBra1Hom 0 := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map (qpathRawBra 1) ⊗ₘ qpathRawToLin.map qpathRawEpsilon) = _
      rw [qpathBosonicInterpLin_tensorHom, hb1, heps]
      rfl
    have ht2 : qpathBosonicInterpLin.map (qLinEpsilon ⊗ₘ qLinBra 1) =
        bosonicBra1Hom 0 ⊗ₘ bosonicBra1Hom 1 := by
      change qpathBosonicInterpLin.map
          (qpathRawToLin.map qpathRawEpsilon ⊗ₘ qpathRawToLin.map (qpathRawBra 1)) = _
      rw [qpathBosonicInterpLin_tensorHom, hb1, heps]
      rfl
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp, Functor.map_add]
    have hL : qpathBosonicInterpLin.map qLinMu ≫ qpathBosonicInterpLin.map (qLinBra 1) =
        ((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
          bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)) ≫
          bosonicBra1Hom 1 := by
      rw [qpathBosonicInterpLin_mu, qpathBosonicInterpLin_bra_one]
      rfl
    have hR : (qpathBosonicInterpLin.map (qLinBra 1 ⊗ₘ qLinEpsilon) +
            qpathBosonicInterpLin.map (qLinEpsilon ⊗ₘ qLinBra 1)) ≫
          qpathBosonicInterpLin.map (λ_ (𝟙_ QPathLin)).hom =
        ((bosonicBra1Hom 1 ⊗ₘ bosonicBra1Hom 0) + (bosonicBra1Hom 0 ⊗ₘ bosonicBra1Hom 1)) ≫
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
      rw [ht1, ht2, hl]
      rfl
    rw [hL, hR]
    apply ModuleCat.hom_ext
    refine finsupp_tensor_linearMap_ext fun s₁ s₂ ↦ ?_
    rw [bosonic_fin1_eq s₁, bosonic_fin1_eq s₂]
    set a := s₁ 0
    set b := s₂ 0
    let v (j : ℕ) : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 j
    have hμ : ((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
        bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1))
        (v a ⊗ₜ[ℂ] v b) =
        (Real.sqrt ((a + b).choose a : ℝ) : ℂ) • v (a + b) :=
      bosonicFock_mu_apply a b
    have hadd : ((bosonicBra1Hom 1 ⊗ₘ bosonicBra1Hom 0) +
          (bosonicBra1Hom 0 ⊗ₘ bosonicBra1Hom 1)) (v a ⊗ₜ[ℂ] v b) =
        (bosonicBra1Hom 1 ⊗ₘ bosonicBra1Hom 0) (v a ⊗ₜ[ℂ] v b) +
          (bosonicBra1Hom 0 ⊗ₘ bosonicBra1Hom 1) (v a ⊗ₜ[ℂ] v b) := rfl
    change bosonicBra1Hom 1
        (((bosonicFockCoreMonoidal.μIso ⟨1⟩ ⟨1⟩).hom ≫
          bosonicFockFunctor.map (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1))
          (v a ⊗ₜ[ℂ] v b)) =
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom
        (((bosonicBra1Hom 1 ⊗ₘ bosonicBra1Hom 0) + (bosonicBra1Hom 0 ⊗ₘ bosonicBra1Hom 1))
          (v a ⊗ₜ[ℂ] v b))
    rw [hμ, map_smul, hadd, map_add,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    change (Real.sqrt ((a + b).choose a : ℝ) : ℂ) * bosonicBra1Hom 1 (bosonicKet1 (a + b)) =
      bosonicBra1Hom 1 (bosonicKet1 a) * bosonicBra1Hom 0 (bosonicKet1 b) +
        bosonicBra1Hom 0 (bosonicKet1 a) * bosonicBra1Hom 1 (bosonicKet1 b)
    rw [bosonicBra1Hom_bosonicKet1, bosonicBra1Hom_bosonicKet1, bosonicBra1Hom_bosonicKet1,
      bosonicBra1Hom_bosonicKet1, bosonicBra1Hom_bosonicKet1]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · rw [ha, hb]; simp
    · by_cases hb1 : b = 1
      · rw [ha, hb1]; simp
      · rw [ha]; simp [hb, hb1]
    · by_cases ha1 : a = 1
      · rw [ha1, hb]; simp
      · rw [hb]; simp [ha, ha1]
    · have hne : a + b ≠ 1 := by omega
      simp [ha, hb, hne]
  | ket_epsilon =>
    rw [Functor.map_comp, qpathBosonicInterpLin_ket_one, qpathBosonicInterpLin_epsilon]
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change (bosonicFockFunctor.map (⟨epsilonMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 0) ≫
        bosonicFockCoreMonoidal.εIso.inv) (bosonicKet1Hom 1 1) = 0
    rw [bosonicKet1Hom_apply, one_smul, bosonicFock_epsilon_eq, bosonicBra1Hom_bosonicKet1]
    simp
  | eta_bra =>
    rw [Functor.map_comp, qpathBosonicInterpLin_eta, qpathBosonicInterpLin_bra_one]
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change bosonicBra1Hom 1 ((bosonicFockCoreMonoidal.εIso.hom ≫
        bosonicFockFunctor.map (⟨etaMatrix⟩ : MatPlus.mk 0 ⟶ MatPlus.mk 1)) (1 : ℂ)) = 0
    rw [bosonicFock_eta_eq, bosonicKet1Hom_apply, one_smul, bosonicBra1Hom_bosonicKet1]
    simp
  | ket_bra =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id,
      qpathBosonicInterpLin_ket_one, qpathBosonicInterpLin_bra_one]
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change bosonicBra1Hom 1 (bosonicKet1Hom 1 1) = (1 : ℂ)
    rw [bosonicKet1Hom_apply, one_smul, bosonicBra1Hom_bosonicKet1]
    simp
  | ket_scalar r =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_smul,
      qpathBosonicInterpLin_ket_one, qpathBosonicInterpLin_scalar r]
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change bosonicFockFunctor.map (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1)
        (bosonicKet1Hom 1 1) = r • bosonicKet1Hom 1 1
    rw [bosonicKet1Hom_apply, one_smul, bosonicFock_scalar_apply, pow_one]
    rfl
  | scalar_bra r =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_smul,
      qpathBosonicInterpLin_scalar r, qpathBosonicInterpLin_bra_one]
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
    rw [bosonic_fin1_eq s]
    set n := s 0
    let vn : bosonicFockFunctor.obj ⟨1⟩ := bosonicKet1 n
    have hsc : bosonicFockFunctor.map (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) vn =
        r ^ n • vn := bosonicFock_scalar_apply r n
    change bosonicBra1Hom 1
        (bosonicFockFunctor.map (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) vn) =
      r * bosonicBra1Hom 1 vn
    rw [hsc, map_smul, smul_eq_mul]
    change r ^ n * bosonicBra1Hom 1 (bosonicKet1 n) = r * bosonicBra1Hom 1 (bosonicKet1 n)
    rw [bosonicBra1Hom_bosonicKet1]
    by_cases hn : n = 1
    · rw [hn]; simp
    · simp [hn]

/-- Strong monoidal $\mathbb{C}$-linear bosonic interpretation on `QPathNorm`. -/
noncomputable abbrev qpathNormBosonicInterp : QPathNorm ⥤ ModuleCat.{0} ℂ :=
  qpathNormIdeal.toMorphismIdeal.lift qpathBosonicInterpLin qpathNormIdeal_le_ker_bosonic

/-- **Bosonic Fock interpretation $\mathcal{B} : \mathbf{QPath} \to \mathbf{Vect}_\mathbb{C}$**
(`main.tex:520-549`): strong monoidal $\mathbb{C}$-linear functor extending
$\mathcal{C} \mathbin{;} \mathcal{B}$ on `Path` and sending $\ket{n}, \bra{n}$ to single-mode
$n$-photon states and effects. -/
noncomputable abbrev qpathBosonicInterp : QPath ⥤ ModuleCat.{0} ℂ :=
  qpathIdeal.toMorphismIdeal.lift qpathBosonicInterpLin qpathIdeal_le_ker_bosonic

/-- Complex scalar extracted from a closed $\mathbf{QPath}$ diagram $d : I \to I$ via
$\mathcal{B}(d)(1) \in \mathbb{C}$. -/
noncomputable def qpathBosonicScalar (d : 𝟙_ QPath ⟶ 𝟙_ QPath) : ℂ :=
  (qpathBosonicInterp.map d) (1 : ℂ)

theorem qpathBosonicScalar_id : qpathBosonicScalar (𝟙 (𝟙_ QPath)) = 1 := by
  unfold qpathBosonicScalar
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem qpathBosonicScalar_smul (c : ℂ) (d : 𝟙_ QPath ⟶ 𝟙_ QPath) :
    qpathBosonicScalar (c • d) = c * qpathBosonicScalar d := by
  unfold qpathBosonicScalar
  rw [Functor.map_smul]
  rfl

theorem qpathBosonicScalar_add (d₁ d₂ : 𝟙_ QPath ⟶ 𝟙_ QPath) :
    qpathBosonicScalar (d₁ + d₂) = qpathBosonicScalar d₁ + qpathBosonicScalar d₂ := by
  unfold qpathBosonicScalar
  rw [Functor.map_add]
  rfl

theorem qpathBosonicInterp_map_closed_eq_iff (d₁ d₂ : 𝟙_ QPath ⟶ 𝟙_ QPath) :
    qpathBosonicInterp.map d₁ = qpathBosonicInterp.map d₂ ↔
      qpathBosonicScalar d₁ = qpathBosonicScalar d₂ := by
  constructor
  · intro h; unfold qpathBosonicScalar; rw [h]
  · intro h
    apply ModuleCat.hom_ext
    exact LinearMap.ext_ring h

/-- Monoidal natural isomorphism intertwining `pathToQPath ⋙ qpathBosonicInterp` with
`pathInterp ⋙ bosonicFockFunctor` (`main.tex:520-523`). -/
noncomputable def pathToQPathBosonicNatIso :
    pathToQPath ⋙ qpathBosonicInterp ≅ pathInterp ⋙ bosonicFockFunctor :=
  NatIso.ofComponents (fun X ↦ pathRawBosonicNatIso.app X.as) (fun {X Y} f ↦ by
    obtain ⟨fraw, rfl⟩ := toPath.map_surjective f
    change qpathBosonicInterpLin.map (qpathRawToLin.map (pathRawToQPathRaw.map fraw)) ≫
        pathRawBosonicNatIso.hom.app Y.as =
      pathRawBosonicNatIso.hom.app X.as ≫ (toPath ⋙ pathInterp ⋙ bosonicFockFunctor).map fraw
    rw [qpathLinLift_comp_raw]
    exact pathRawBosonicNatIso.hom.naturality fraw)

end Papers.arxiv_2204_12985
