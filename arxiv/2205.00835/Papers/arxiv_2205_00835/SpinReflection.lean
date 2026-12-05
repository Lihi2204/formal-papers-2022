module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "$\pi$ Flux Phase and
   Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields", arXiv:2205.00835
   (v1), https://arxiv.org/abs/2205.00835. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00835.FermionReflection

/-!
# Spin-Space Reflection Positivity and Partition Function Upper Bound

This module formalizes Section 4 of Tohru Koma, *$\pi$ Flux Phase and Superconductivity for
Lattice Fermions Coupled to Classical Gauge Fields* (`arXiv:2205.00835v1`), constructing the
spin-space reflection map $\vartheta_{\mathrm{spin}}$, the odd-sublattice $\pi/2$ unitary
transformation $U_{\mathrm{odd},\pi/2}^{(\Lambda)}$, the transformed Hamiltonians
$\check{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$ and
$\check{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$, and proving the spin-space reflection
positivity upper bound (`main.tex` `\label{Zbound}`):
$$
\bigl(Z_\beta^{(\Lambda)}(\tilde{A})\bigr)^2 \le
\mathrm{Tr}\exp\bigl(-\beta \acute{H}^{(\Lambda)}(\tilde{A})\bigr)\,
\mathrm{Tr}\exp\bigl(-\beta \acute{H}^{(\Lambda)}(-\tilde{A})\bigr).
$$

## Main declarations

* `Papers.arxiv_2205_00835.spinFlipMode`, `Papers.arxiv_2205_00835.spinUpModes`,
  `Papers.arxiv_2205_00835.spinReflection`: spin-flip involution, spin-up mode set, and
  anti-linear spin-space reflection automorphism $\vartheta_{\mathrm{spin}}$.
* `Papers.arxiv_2205_00835.oddPiHalfUnitary`,
  `Papers.arxiv_2205_00835.oddPiHalfUnitary_eq_prod_exp`: odd-sublattice $\pi/2$ unitary
  $U_{\mathrm{odd},\pi/2}^{(\Lambda)}$ and its product-of-exponentials representation.
* `Papers.arxiv_2205_00835.checkHopSpinStep`,
  `Papers.arxiv_2205_00835.checkHopSpinHamiltonian`,
  `Papers.arxiv_2205_00835.checkHopHamiltonian`,
  `Papers.arxiv_2205_00835.checkIntHamiltonian`: $U_{\mathrm{odd},\pi/2}^{(\Lambda)}$-conjugated
  hopping and interaction Hamiltonians and their spin-reflection decompositions.
* `Papers.arxiv_2205_00835.partitionFun_sq_le_acuteHamiltonian`,
  `Papers.arxiv_2205_00835.gibbsTrace_acuteHamiltonian_pos`: Section 4 partition function bound
  (`main.tex` `\label{Zbound}`) and strict positivity of the auxiliary Gibbs trace.

## Source correspondence

* `main.tex` (`arXiv:2205.00835v1`), Section 4 (Equations
  (4.1)–(4.20)).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_00835

open scoped Matrix
open Complex NormedSpace

/-! ### Spin-space reflection map $\vartheta_{\mathrm{spin}}$ -/

/-- Single-particle mode involution flipping spin $\uparrow \leftrightarrow \downarrow$ at fixed
lattice site. -/
def spinFlipMode (L d : ℕ) : Mode L d ≃ Mode L d :=
  Equiv.prodCongr (Equiv.refl _) Spin.flipEquiv

theorem spinFlipMode_def (L d : ℕ) :
    spinFlipMode L d = Equiv.prodCongr (Equiv.refl _) Spin.flipEquiv := by rfl

@[simp]
theorem spinFlipMode_apply (L d : ℕ) (m : Mode L d) :
    spinFlipMode L d m = (m.1, m.2.flip) := by
  rw [spinFlipMode_def]
  exact Prod.ext rfl (Spin.flipEquiv_apply m.2)

theorem spinFlipMode_involutive (L d : ℕ) (m : Mode L d) :
    spinFlipMode L d (spinFlipMode L d m) = m := by
  simp [spinFlipMode_apply]

/-- Set of spin-up single-particle modes $(x, \uparrow) \in \Lambda \times \{\uparrow\}$. -/
def spinUpModes (L d : ℕ) : Set (Mode L d) :=
  { m : Mode L d | m.2 = .up }

theorem spinUpModes_def (L d : ℕ) :
    spinUpModes L d = { m : Mode L d | m.2 = .up } := by rfl

@[simp]
theorem mem_spinUpModes_iff (L d : ℕ) (m : Mode L d) :
    m ∈ spinUpModes L d ↔ m.2 = .up := by rfl

theorem mem_spinUpModes_iff_not_spinFlipMode (L d : ℕ) (m : Mode L d) :
    m ∈ spinUpModes L d ↔ spinFlipMode L d m ∉ spinUpModes L d := by
  cases hσ : m.2 <;> simp [hσ]

/-- Anti-linear spin-space reflection automorphism $\vartheta_{\mathrm{spin}}$ on
$\mathrm{End}(\mathcal{F}(\Lambda))$ (`main.tex` Equations (4.1)–(4.2)). -/
noncomputable def spinReflection (L d : ℕ) [NeZero L] (X : FockOp L d) : FockOp L d :=
  fockReflection L d (spinFlipMode L d) X

theorem spinReflection_def (L d : ℕ) [NeZero L] (X : FockOp L d) :
    spinReflection L d X = fockReflection L d (spinFlipMode L d) X := by rfl

section SpinReflectionAPI

variable (L d : ℕ) [NeZero L]

@[simp]
theorem spinReflection_zero : spinReflection L d 0 = 0 :=
  fockReflection_zero L d (spinFlipMode L d)

@[simp]
theorem spinReflection_one : spinReflection L d 1 = 1 :=
  fockReflection_one L d (spinFlipMode L d)

theorem spinReflection_add (X Y : FockOp L d) :
    spinReflection L d (X + Y) = spinReflection L d X + spinReflection L d Y :=
  fockReflection_add L d (spinFlipMode L d) X Y

theorem spinReflection_neg (X : FockOp L d) :
    spinReflection L d (-X) = -spinReflection L d X :=
  fockReflection_neg L d (spinFlipMode L d) X

theorem spinReflection_sub (X Y : FockOp L d) :
    spinReflection L d (X - Y) = spinReflection L d X - spinReflection L d Y :=
  fockReflection_sub L d (spinFlipMode L d) X Y

theorem spinReflection_sum {ι : Type*} (s : Finset ι) (f : ι → FockOp L d) :
    spinReflection L d (∑ i ∈ s, f i) = ∑ i ∈ s, spinReflection L d (f i) :=
  fockReflection_sum L d (spinFlipMode L d) s f

@[simp]
theorem spinReflection_smul (c : ℂ) (X : FockOp L d) :
    spinReflection L d (c • X) = star c • spinReflection L d X :=
  fockReflection_smul L d (spinFlipMode L d) c X

theorem spinReflection_real_smul (r : ℝ) (X : FockOp L d) :
    spinReflection L d (r • X) = r • spinReflection L d X :=
  fockReflection_real_smul L d (spinFlipMode L d) r X

@[simp]
theorem spinReflection_mul (X Y : FockOp L d) :
    spinReflection L d (X * Y) = spinReflection L d X * spinReflection L d Y :=
  fockReflection_mul L d (spinFlipMode L d) X Y

theorem spinReflection_pow (X : FockOp L d) (k : ℕ) :
    spinReflection L d (X ^ k) = (spinReflection L d X) ^ k :=
  fockReflection_pow L d (spinFlipMode L d) X k

@[simp]
theorem spinReflection_conjTranspose (X : FockOp L d) :
    (spinReflection L d X)ᴴ = spinReflection L d Xᴴ :=
  fockReflection_conjTranspose L d (spinFlipMode L d) X

@[simp]
theorem spinReflection_involutive (X : FockOp L d) :
    spinReflection L d (spinReflection L d X) = X :=
  fockReflection_involutive L d (spinFlipMode_involutive L d) X

@[simp]
theorem spinReflection_exp (X : FockOp L d) :
    spinReflection L d (NormedSpace.exp X) = NormedSpace.exp (spinReflection L d X) :=
  fockReflection_exp L d (spinFlipMode L d) X

@[simp]
theorem spinReflection_createOp (x : Site L d) (σ : Spin) :
    spinReflection L d (createOp L d x σ) = createOp L d x σ.flip := by
  rw [spinReflection_def, fockReflection_createOp, spinFlipMode_apply]

@[simp]
theorem spinReflection_annihilateOp (x : Site L d) (σ : Spin) :
    spinReflection L d (annihilateOp L d x σ) = annihilateOp L d x σ.flip := by
  rw [spinReflection_def, fockReflection_annihilateOp, spinFlipMode_apply]

@[simp]
theorem spinReflection_numberOp (x : Site L d) (σ : Spin) :
    spinReflection L d (numberOp L d x σ) = numberOp L d x σ.flip := by
  rw [spinReflection_def, fockReflection_numberOp, spinFlipMode_apply]

end SpinReflectionAPI

theorem isEvenFockOp_spinReflection {L d : ℕ} [NeZero L] {X : FockOp L d}
    (hX : IsEvenFockOp X) : IsEvenFockOp (spinReflection L d X) :=
  hX.fockReflection (spinFlipMode L d)

theorem inModeAlg_compl_spinReflection {L d : ℕ} [NeZero L] {X : FockOp L d}
    (hX : InModeAlg L d (spinUpModes L d) X) :
    InModeAlg L d (spinUpModes L d)ᶜ (spinReflection L d X) :=
  hX.fockReflection (spinFlipMode L d) fun m hm ↦
    (mem_spinUpModes_iff_not_spinFlipMode L d m).mp hm

theorem inModeAlg_spinReflection_compl {L d : ℕ} [NeZero L] {X : FockOp L d}
    (hX : InModeAlg L d (spinUpModes L d)ᶜ X) :
    InModeAlg L d (spinUpModes L d) (spinReflection L d X) :=
  hX.fockReflection_of_mapsTo (spinFlipMode L d) fun m hm ↦ by
    simp only [Set.mem_compl_iff, mem_spinUpModes_iff, spinFlipMode_apply] at hm ⊢
    cases hσ : m.2 <;> simp_all

/-- Spin-space Jaffe–Pedrocchi positivity (`main.tex` Equation (4.17)):
$\mathrm{Tr}\bigl(\mathcal{A}\,\vartheta_{\mathrm{spin}}(\mathcal{A})\bigr) \ge 0$ for
$\mathcal{A} \in \mathfrak{A}_\uparrow$. -/
theorem trace_mul_spinReflection_self_nonneg {L d : ℕ} [NeZero L] {A : FockOp L d}
    (hA : InModeAlg L d (spinUpModes L d) A) :
    0 ≤ RCLike.re (A * spinReflection L d A).trace ∧
      RCLike.im (A * spinReflection L d A).trace = 0 :=
  trace_mul_fockReflection_self_nonneg (spinFlipMode L d)
    (fun m hm ↦ (mem_spinUpModes_iff_not_spinFlipMode L d m).mp hm) hA

/-- Spin-space Schwarz inequality (`main.tex` Equation (4.19)). -/
theorem norm_sum_trace_mul_spinReflection_sq_le {L d : ℕ} [NeZero L] {ι : Type*} [Fintype ι]
    (A B : ι → FockOp L d) (hA : ∀ j, InModeAlg L d (spinUpModes L d) (A j))
    (hB : ∀ j, InModeAlg L d (spinUpModes L d) (B j)) :
    ‖∑ j : ι, (A j * spinReflection L d (B j)).trace‖ ^ 2 ≤
      (∑ j : ι, RCLike.re (A j * spinReflection L d (A j)).trace) *
        (∑ j : ι, RCLike.re (B j * spinReflection L d (B j)).trace) :=
  norm_sum_trace_mul_fockReflection_sq_le (spinFlipMode L d)
    (fun m hm ↦ (mem_spinUpModes_iff_not_spinFlipMode L d m).mp hm) A B hA hB

/-! ### Odd-sublattice $\pi/2$ unitary $U_{\mathrm{odd},\pi/2}^{(\Lambda)}$ -/

/-- Odd-sublattice $\pi/2$ phase unitary
$U_{\mathrm{odd},\pi/2}^{(\Lambda)} := \prod_{\sigma,\; x \in \Lambda_{\mathrm{odd}}}
\exp\bigl((i\pi/2) n_{x,\sigma}\bigr)$ (`main.tex` Equation (4.3)). -/
noncomputable def oddPiHalfUnitary (L d : ℕ) : FockOp L d :=
  Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, if IsOddSite L d m.1 then I else 1)

theorem oddPiHalfUnitary_def (L d : ℕ) :
    oddPiHalfUnitary L d =
      Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, if IsOddSite L d m.1 then I else 1) := by
  rfl

@[simp]
theorem oddPiHalfUnitary_apply (L d : ℕ) (s t : FockState L d) :
    oddPiHalfUnitary L d s t =
      if s = t then ∏ m ∈ s, (if IsOddSite L d m.1 then I else 1) else 0 :=
  Matrix.diagonal_apply _ s t

private theorem oddPiHalfFactor_star_mul (L d : ℕ) (m : Mode L d) :
    star (if IsOddSite L d m.1 then I else (1 : ℂ)) *
        (if IsOddSite L d m.1 then I else (1 : ℂ)) = 1 := by
  split_ifs <;> simp

private theorem oddPiHalfDiag_star_mul (L d : ℕ) (s : FockState L d) :
    star (∏ m ∈ s, if IsOddSite L d m.1 then I else (1 : ℂ)) *
        (∏ m ∈ s, if IsOddSite L d m.1 then I else (1 : ℂ)) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    rw [Finset.prod_insert hm, star_mul]
    calc (star (∏ k ∈ s, if IsOddSite L d k.1 then I else (1 : ℂ)) *
            star (if IsOddSite L d m.1 then I else (1 : ℂ))) *
            ((if IsOddSite L d m.1 then I else (1 : ℂ)) *
            (∏ k ∈ s, if IsOddSite L d k.1 then I else (1 : ℂ)))
        = star (∏ k ∈ s, if IsOddSite L d k.1 then I else (1 : ℂ)) *
            (star (if IsOddSite L d m.1 then I else (1 : ℂ)) *
            (if IsOddSite L d m.1 then I else (1 : ℂ))) *
            (∏ k ∈ s, if IsOddSite L d k.1 then I else (1 : ℂ)) := by ring
      _ = 1 := by rw [oddPiHalfFactor_star_mul, mul_one, ih]

@[simp]
theorem oddPiHalfUnitary_mul_conjTranspose (L d : ℕ) [NeZero L] :
    oddPiHalfUnitary L d * (oddPiHalfUnitary L d)ᴴ = 1 := by
  rw [oddPiHalfUnitary_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext s
  rw [mul_comm]
  exact oddPiHalfDiag_star_mul L d s

@[simp]
theorem conjTranspose_mul_oddPiHalfUnitary (L d : ℕ) [NeZero L] :
    (oddPiHalfUnitary L d)ᴴ * oddPiHalfUnitary L d = 1 := by
  rw [oddPiHalfUnitary_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext s
  exact oddPiHalfDiag_star_mul L d s

private theorem smul_diagonal {n R : Type*} [DecidableEq n] [CommRing R]
    (c : R) (f : n → R) :
    c • Matrix.diagonal f = Matrix.diagonal (fun s ↦ c * f s) := by
  ext s t
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem exp_diagonal_complex {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun s ↦ Complex.exp (v s)) := by
  ext s t
  have h := Matrix.exp_series_hasSum_exp_apply (Matrix.diagonal v) s t
  by_cases hst : s = t
  · subst hst
    have h1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • v s ^ k) (Complex.exp (v s)) := by
      rw [Complex.exp_eq_exp_ℂ]
      refine (NormedSpace.expSeries_div_hasSum_exp (v s)).congr_fun fun k ↦ ?_
      rw [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul, Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul]
    have h2 : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Matrix.diagonal v ^ k) s s) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • v s ^ k := by
      ext k; rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq]; rfl
    rw [h2] at h
    simpa [Matrix.diagonal_apply_eq] using h.unique h1
  · have h0 : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (Matrix.diagonal v ^ k) s t) = fun _ ↦ 0 := by
      ext k; rw [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hst, smul_zero]
    rw [h0] at h
    simpa [Matrix.diagonal_apply_ne _ hst] using h.unique hasSum_zero

private theorem exp_pi_half_smul_numberOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    NormedSpace.exp ((I * ((Real.pi / 2 : ℝ) : ℂ)) • numberOp L d x σ) =
      Matrix.diagonal (fun s : FockState L d ↦ if (x, σ) ∈ s then I else 1) := by
  rw [numberOp_eq_diagonal, smul_diagonal, exp_diagonal_complex]
  congr 1
  ext s
  split_ifs with hmem
  · rw [mul_one, mul_comm]; push_cast; rw [Complex.exp_pi_div_two_mul_I]
  · simp

private theorem commute_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (f g : n → R) : Commute (Matrix.diagonal f) (Matrix.diagonal g) := by
  change Matrix.diagonal f * Matrix.diagonal g = Matrix.diagonal g * Matrix.diagonal f
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext s; exact mul_comm _ _

private theorem noncommProd_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {ι : Type*} (t : Finset ι) (f : ι → n → R)
    (hcomm : (↑t : Set ι).Pairwise (Function.onFun Commute fun i ↦ Matrix.diagonal (f i))) :
    t.noncommProd (fun i ↦ Matrix.diagonal (f i)) hcomm =
      Matrix.diagonal (fun s ↦ ∏ i ∈ t, f i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Matrix.diagonal_one]
  | @insert a t ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih, Matrix.diagonal_mul_diagonal]
    congr 1; ext s; rw [Finset.prod_insert ha]

theorem commute_exp_pi_half_numberOp (L d : ℕ) [NeZero L]
    (x y : Site L d) (σ τ : Spin) :
    Commute
      (NormedSpace.exp ((I * ((Real.pi / 2 : ℝ) : ℂ)) • numberOp L d x σ))
      (NormedSpace.exp ((I * ((Real.pi / 2 : ℝ) : ℂ)) • numberOp L d y τ)) :=
  (((commute_numberOp L d x y σ τ).smul_left _).smul_right _).exp_right.exp_left

/-- Product-of-exponentials formula for $U_{\mathrm{odd},\pi/2}^{(\Lambda)}$
(`main.tex` Equation (4.3)). -/
theorem oddPiHalfUnitary_eq_prod_exp (L d : ℕ) [NeZero L] :
    oddPiHalfUnitary L d =
      (Finset.univ : Finset Spin).noncommProd
        (fun σ ↦
          (oddSublattice L d).noncommProd
            (fun x ↦ NormedSpace.exp ((I * ((Real.pi / 2 : ℝ) : ℂ)) • numberOp L d x σ))
            (fun _ _ _ _ _ ↦ commute_exp_pi_half_numberOp L d _ _ σ σ))
        (fun σ _ τ _ _ ↦
          Finset.noncommProd_commute _ _ _ _ fun y _ ↦
            (Finset.noncommProd_commute _ _ _ _ fun x _ ↦
              (commute_exp_pi_half_numberOp L d x y σ τ).symm).symm) := by
  classical
  let diagInner : Spin → FockOp L d := fun σ ↦
    Matrix.diagonal (fun s : FockState L d ↦
      ∏ x ∈ oddSublattice L d, if (x, σ) ∈ s then I else (1 : ℂ))
  have hinner : ∀ σ : Spin,
      (oddSublattice L d).noncommProd
          (fun x ↦ NormedSpace.exp ((I * ((Real.pi / 2 : ℝ) : ℂ)) • numberOp L d x σ))
          (fun _ _ _ _ _ ↦ commute_exp_pi_half_numberOp L d _ _ σ σ) =
        diagInner σ := fun σ ↦ by
    have hcomm : (↑(oddSublattice L d) : Set (Site L d)).Pairwise
        (Function.onFun Commute fun x ↦
          Matrix.diagonal (fun s : FockState L d ↦ if (x, σ) ∈ s then I else (1 : ℂ))) :=
      fun _ _ _ _ _ ↦ commute_diagonal _ _
    dsimp only [diagInner]
    rw [← noncommProd_diagonal (oddSublattice L d) _ hcomm]
    exact Finset.noncommProd_congr rfl (fun x _ ↦ exp_pi_half_smul_numberOp L d x σ) _
  have hcomm_out : (↑(Finset.univ : Finset Spin) : Set Spin).Pairwise
      (Function.onFun Commute diagInner) :=
    fun _ _ _ _ _ ↦ commute_diagonal _ _
  have hprod :
      (Finset.univ : Finset Spin).noncommProd
          (fun σ ↦
            (oddSublattice L d).noncommProd
              (fun x ↦ NormedSpace.exp ((I * ((Real.pi / 2 : ℝ) : ℂ)) • numberOp L d x σ))
              (fun _ _ _ _ _ ↦ commute_exp_pi_half_numberOp L d _ _ σ σ))
          (fun σ _ τ _ _ ↦
            Finset.noncommProd_commute _ _ _ _ fun y _ ↦
              (Finset.noncommProd_commute _ _ _ _ fun x _ ↦
                (commute_exp_pi_half_numberOp L d x y σ τ).symm).symm) =
        (Finset.univ : Finset Spin).noncommProd diagInner hcomm_out :=
    Finset.noncommProd_congr rfl (fun σ _ ↦ hinner σ) _
  rw [hprod, noncommProd_diagonal, oddPiHalfUnitary_def]
  congr 1
  ext s
  have h1 : (∏ σ : Spin, ∏ x ∈ oddSublattice L d, if (x, σ) ∈ s then I else (1 : ℂ)) =
      ∏ m ∈ s.filter (fun m ↦ IsOddSite L d m.1), I := by
    rw [Finset.prod_comm]
    have hpair :
        (∏ x ∈ oddSublattice L d, ∏ σ : Spin, if (x, σ) ∈ s then I else (1 : ℂ)) =
          ∏ m ∈ oddSublattice L d ×ˢ (Finset.univ : Finset Spin),
            if m ∈ s then I else (1 : ℂ) := by
      rw [Finset.prod_product]
    rw [hpair]
    have hset : oddSublattice L d ×ˢ (Finset.univ : Finset Spin) =
        Finset.univ.filter (fun m : Mode L d ↦ IsOddSite L d m.1) := by
      ext ⟨x, σ⟩
      simp [mem_oddSublattice_iff]
    rw [hset, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ.filter _)
      (p := fun m ↦ m ∈ s)]
    have htrue : (Finset.univ.filter (fun m : Mode L d ↦ IsOddSite L d m.1)).filter (· ∈ s) =
        s.filter (fun m ↦ IsOddSite L d m.1) := by
      ext m; simp [and_comm]
    have hprod1 : ∏ m ∈ (Finset.univ.filter (fun m : Mode L d ↦ IsOddSite L d m.1)).filter
        (· ∉ s), (if m ∈ s then I else (1 : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      exact ite_eq_right hm.2
    have hprod2 : ∏ m ∈ s.filter (fun m ↦ IsOddSite L d m.1),
        (if m ∈ s then I else (1 : ℂ)) =
        ∏ _m ∈ s.filter (fun m ↦ IsOddSite L d m.1), I := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      exact ite_eq_left hm.1
    rw [htrue, hprod1, mul_one, hprod2]
  have h2 : (∏ m ∈ s, if IsOddSite L d m.1 then I else (1 : ℂ)) =
      ∏ m ∈ s.filter (fun m ↦ IsOddSite L d m.1), I := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun m ↦ IsOddSite L d m.1)]
    have hprod_ev : ∏ m ∈ s.filter (fun m ↦ ¬ IsOddSite L d m.1),
        (if IsOddSite L d m.1 then I else (1 : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      exact ite_eq_right hm.2
    have hprod_od : ∏ m ∈ s.filter (fun m ↦ IsOddSite L d m.1),
        (if IsOddSite L d m.1 then I else (1 : ℂ)) =
        ∏ _m ∈ s.filter (fun m ↦ IsOddSite L d m.1), I := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      exact ite_eq_left hm.2
    rw [hprod_ev, mul_one, hprod_od]
  exact h2.trans h1.symm

private theorem mem_fockStateFinEquiv_iff {L d : ℕ} [NeZero L]
    (m : Mode L d) (s : FockState L d) :
    modeFinEquiv L d m ∈ fockStateFinEquiv L d s ↔ m ∈ s := by
  have h1 : numberOp L d m.1 m.2 s s = if m ∈ s then 1 else 0 := by
    rw [numberOp_eq_diagonal, Matrix.diagonal_apply_eq]
  have h2 : numberOp L d m.1 m.2 s s =
      if modeFinEquiv L d m ∈ fockStateFinEquiv L d s then 1 else 0 := by
    rw [numberOp_def, createOp_def, annihilateOp_def, ← map_mul, fockEndAlgEquiv_apply_entry,
      Module.Basis.exteriorCreation_mul_exteriorContraction_self_apply, Pi.single_eq_same]
  rw [h1] at h2
  by_cases hm : m ∈ s <;>
    by_cases hfin : modeFinEquiv L d m ∈ fockStateFinEquiv L d s <;> simp_all

private theorem createOp_apply_eq_zero_of_not_insert {L d : ℕ} [NeZero L]
    (x : Site L d) (σ : Spin) {s t : FockState L d}
    (h : ¬ ((x, σ) ∈ s ∧ s.erase (x, σ) = t)) :
    createOp L d x σ s t = 0 := by
  classical
  rw [createOp_def, fockEndAlgEquiv_apply_entry, Module.Basis.exteriorCreation_apply]
  split_ifs with hmem
  · have hmem' : (x, σ) ∈ s := (mem_fockStateFinEquiv_iff (x, σ) s).mp hmem
    have hne : (fockStateFinEquiv L d s).erase (modeFinEquiv L d (x, σ)) ≠
        fockStateFinEquiv L d t := by
      intro heq
      apply h ⟨hmem', ?_⟩
      apply (fockStateFinEquiv L d).injective
      rw [← heq]
      ext k
      obtain ⟨m, rfl⟩ := (modeFinEquiv L d).surjective k
      simp only [Finset.mem_erase, mem_fockStateFinEquiv_iff, ne_eq,
        (modeFinEquiv L d).apply_eq_iff_eq]
    simp [hne]
  · rfl

theorem conj_oddPiHalfUnitary_createOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    (oddPiHalfUnitary L d)ᴴ * createOp L d x σ * oddPiHalfUnitary L d =
      (if IsOddSite L d x then -I else 1) • createOp L d x σ := by
  have hU : oddPiHalfUnitary L d =
      Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, if IsOddSite L d m.1 then I else 1) :=
    oddPiHalfUnitary_def L d
  ext s t
  rw [hU, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  dsimp only [Pi.star_apply]
  by_cases hcond : (x, σ) ∈ s ∧ s.erase (x, σ) = t
  · rcases hcond with ⟨hmem, rfl⟩
    have hs : (∏ m ∈ s, if IsOddSite L d m.1 then I else (1 : ℂ)) =
        (if IsOddSite L d x then I else 1) *
          (∏ m ∈ s.erase (x, σ), if IsOddSite L d m.1 then I else 1) := by
      classical
      rw [← Finset.mul_prod_erase s _ hmem]
    have hstar_self :
        star (∏ m ∈ s.erase (x, σ), if IsOddSite L d m.1 then I else (1 : ℂ)) *
            (∏ m ∈ s.erase (x, σ), if IsOddSite L d m.1 then I else (1 : ℂ)) = 1 :=
      oddPiHalfDiag_star_mul L d (s.erase (x, σ))
    have hstar_x :
        star (if IsOddSite L d x then I else (1 : ℂ)) =
          if IsOddSite L d x then -I else 1 := by
      split_ifs <;> simp
    rw [hs, star_mul, hstar_x]
    calc (star (∏ m ∈ s.erase (x, σ), if IsOddSite L d m.1 then I else (1 : ℂ)) *
            (if IsOddSite L d x then -I else 1)) *
            createOp L d x σ s (s.erase (x, σ)) *
            (∏ m ∈ s.erase (x, σ), if IsOddSite L d m.1 then I else (1 : ℂ))
        = (if IsOddSite L d x then -I else 1) *
            (star (∏ m ∈ s.erase (x, σ), if IsOddSite L d m.1 then I else (1 : ℂ)) *
            (∏ m ∈ s.erase (x, σ), if IsOddSite L d m.1 then I else (1 : ℂ))) *
            createOp L d x σ s (s.erase (x, σ)) := by ring
      _ = (if IsOddSite L d x then -I else 1) * createOp L d x σ s (s.erase (x, σ)) := by
          rw [hstar_self, mul_one]
  · rw [createOp_apply_eq_zero_of_not_insert x σ hcond, mul_zero, zero_mul, mul_zero]

theorem conj_oddPiHalfUnitary_annihilateOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    (oddPiHalfUnitary L d)ᴴ * annihilateOp L d x σ * oddPiHalfUnitary L d =
      (if IsOddSite L d x then I else 1) • annihilateOp L d x σ := by
  have h := congrArg Matrix.conjTranspose (conj_oddPiHalfUnitary_createOp L d x σ)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_createOp, Matrix.conjTranspose_smul, ← Matrix.mul_assoc] at h
  have hstar : star (if IsOddSite L d x then -I else (1 : ℂ)) =
      if IsOddSite L d x then I else 1 := by
    split_ifs <;> simp
  rwa [hstar] at h

private theorem conj_oddPiHalfUnitary_mul {L d : ℕ} [NeZero L] (X Y : FockOp L d) :
    (oddPiHalfUnitary L d)ᴴ * (X * Y) * oddPiHalfUnitary L d =
      ((oddPiHalfUnitary L d)ᴴ * X * oddPiHalfUnitary L d) *
        ((oddPiHalfUnitary L d)ᴴ * Y * oddPiHalfUnitary L d) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (oddPiHalfUnitary L d) (oddPiHalfUnitary L d)ᴴ,
    oddPiHalfUnitary_mul_conjTranspose, Matrix.one_mul]

private theorem conj_oddPiHalfUnitary_add {L d : ℕ} [NeZero L] (X Y : FockOp L d) :
    (oddPiHalfUnitary L d)ᴴ * (X + Y) * oddPiHalfUnitary L d =
      (oddPiHalfUnitary L d)ᴴ * X * oddPiHalfUnitary L d +
        (oddPiHalfUnitary L d)ᴴ * Y * oddPiHalfUnitary L d := by
  rw [Matrix.mul_add, Matrix.add_mul]

private theorem conj_oddPiHalfUnitary_sub {L d : ℕ} [NeZero L] (X Y : FockOp L d) :
    (oddPiHalfUnitary L d)ᴴ * (X - Y) * oddPiHalfUnitary L d =
      (oddPiHalfUnitary L d)ᴴ * X * oddPiHalfUnitary L d -
        (oddPiHalfUnitary L d)ᴴ * Y * oddPiHalfUnitary L d := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

private theorem conj_oddPiHalfUnitary_smul {L d : ℕ} [NeZero L] (c : ℂ) (X : FockOp L d) :
    (oddPiHalfUnitary L d)ᴴ * (c • X) * oddPiHalfUnitary L d =
      c • ((oddPiHalfUnitary L d)ᴴ * X * oddPiHalfUnitary L d) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem conj_oddPiHalfUnitary_real_smul {L d : ℕ} [NeZero L] (r : ℝ) (X : FockOp L d) :
    (oddPiHalfUnitary L d)ᴴ * (r • X) * oddPiHalfUnitary L d =
      r • ((oddPiHalfUnitary L d)ᴴ * X * oddPiHalfUnitary L d) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem conj_oddPiHalfUnitary_sum {L d : ℕ} [NeZero L] {ι : Type*}
    (s : Finset ι) (f : ι → FockOp L d) :
    (oddPiHalfUnitary L d)ᴴ * (∑ i ∈ s, f i) * oddPiHalfUnitary L d =
      ∑ i ∈ s, (oddPiHalfUnitary L d)ᴴ * f i * oddPiHalfUnitary L d := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

/-! ### Conjugated Hamiltonians $\check{H}_{\mathrm{hop}}^{(\Lambda)}$ and
$\check{H}_{\mathrm{int}}^{(\Lambda)}$ -/

/-- Single-spin, single-direction part of $\check{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$
(`main.tex` Equations (4.5)–(4.6)). -/
noncomputable def checkHopSpinStep (L d : ℕ) [NeZero L] (κ : ℝ) (σ : Spin) (i : Fin d)
    (tildeA : GaugeField L d) : FockOp L d :=
  (κ : ℂ) • ∑ x : Site L d,
    (-sublatticeSign L d x * (-1 : ℝ) ^ thetaPhase L d i x) •
      (Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) •
          (createOp L d x σ * annihilateOp L d (x + unitVec L d i) σ) +
        Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) •
          (createOp L d (x + unitVec L d i) σ * annihilateOp L d x σ))

theorem checkHopSpinStep_def (L d : ℕ) [NeZero L] (κ : ℝ) (σ : Spin) (i : Fin d)
    (tildeA : GaugeField L d) :
    checkHopSpinStep L d κ σ i tildeA =
      (κ : ℂ) • ∑ x : Site L d,
        (-sublatticeSign L d x * (-1 : ℝ) ^ thetaPhase L d i x) •
          (Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) •
              (createOp L d x σ * annihilateOp L d (x + unitVec L d i) σ) +
            Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) •
              (createOp L d (x + unitVec L d i) σ * annihilateOp L d x σ)) := by rfl

/-- Spin-$\sigma$ part $\check{H}_{\mathrm{hop},\sigma}^{(\Lambda)}(\tilde{A})$ of the
$U_{\mathrm{odd},\pi/2}^{(\Lambda)}$-conjugated hopping Hamiltonian (`main.tex` Eq. (4.7)). -/
noncomputable def checkHopSpinHamiltonian (L d : ℕ) [NeZero L] (κ : ℝ) (σ : Spin)
    (tildeA : GaugeField L d) : FockOp L d :=
  ∑ i : Fin d, checkHopSpinStep L d κ σ i tildeA

theorem checkHopSpinHamiltonian_def (L d : ℕ) [NeZero L] (κ : ℝ) (σ : Spin)
    (tildeA : GaugeField L d) :
    checkHopSpinHamiltonian L d κ σ tildeA =
      ∑ i : Fin d, checkHopSpinStep L d κ σ i tildeA := by rfl

/-- $U_{\mathrm{odd},\pi/2}^{(\Lambda)}$-conjugated hopping Hamiltonian
$\check{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$ (`main.tex` `\label{checkHhop}`). -/
noncomputable def checkHopHamiltonian (L d : ℕ) [NeZero L] (κ : ℝ)
    (tildeA : GaugeField L d) : FockOp L d :=
  ∑ σ : Spin, checkHopSpinHamiltonian L d κ σ tildeA

theorem checkHopHamiltonian_def (L d : ℕ) [NeZero L] (κ : ℝ) (tildeA : GaugeField L d) :
    checkHopHamiltonian L d κ tildeA =
      ∑ σ : Spin, checkHopSpinHamiltonian L d κ σ tildeA := by rfl

/-- $U_{\mathrm{odd},\pi/2}^{(\Lambda)}$-conjugated interaction Hamiltonian
$\check{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$ (`main.tex` `\label{checkHint}`). -/
noncomputable def checkIntHamiltonian (L d : ℕ) [NeZero L] (g : ℝ)
    (tildeA : GaugeField L d) : FockOp L d :=
  (-(g : ℂ)) • ∑ b ∈ nearestNeighborBonds L d, intBondOp tildeA b

theorem checkIntHamiltonian_def (L d : ℕ) [NeZero L] (g : ℝ) (tildeA : GaugeField L d) :
    checkIntHamiltonian L d g tildeA =
      (-(g : ℂ)) • ∑ b ∈ nearestNeighborBonds L d, intBondOp tildeA b := by rfl

theorem conj_oddPiHalfUnitary_barHopSpinStep (L d : ℕ) [NeZero L] (κ : ℝ) (σ : Spin)
    (i : Fin d) (tildeA : GaugeField L d) :
    (oddPiHalfUnitary L d)ᴴ * barHopSpinStep L d κ σ i tildeA * oddPiHalfUnitary L d =
      checkHopSpinStep L d κ σ i tildeA := by
  rw [barHopSpinStep_def, checkHopSpinStep_def, conj_oddPiHalfUnitary_smul,
    conj_oddPiHalfUnitary_sum, show I * (κ : ℂ) = (κ : ℂ) * I by ring, ← smul_smul,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set y : Site L d := x + unitVec L d i
  have hodd : IsOddSite L d y ↔ ¬ IsOddSite L d x := isOddSite_add_unitVec_iff L d x i
  rw [conj_oddPiHalfUnitary_smul, conj_oddPiHalfUnitary_sub, conj_oddPiHalfUnitary_smul,
    conj_oddPiHalfUnitary_smul, conj_oddPiHalfUnitary_mul, conj_oddPiHalfUnitary_mul,
    conj_oddPiHalfUnitary_createOp, conj_oddPiHalfUnitary_annihilateOp,
    conj_oddPiHalfUnitary_createOp, conj_oddPiHalfUnitary_annihilateOp, smul_comm I]
  have hθ : ((-1 : ℂ) ^ thetaPhase L d i x) =
      (((-1 : ℝ) ^ thetaPhase L d i x : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hθ]
  have hreal : ∀ (r : ℝ) (Z : FockOp L d),
      r • Z = (r : ℂ) • Z := fun r Z ↦ by
    rw [← smul_one_smul ℂ r Z, Complex.real_smul, mul_one]
  rw [hreal (-sublatticeSign L d x * (-1 : ℝ) ^ thetaPhase L d i x),
    mul_comm (-sublatticeSign L d x), Complex.ofReal_mul, mul_smul]
  congr 1
  by_cases hx : IsOddSite L d x
  · have hy : ¬ IsOddSite L d y := fun hy' ↦ (hodd.mp hy') hx
    have hsign : ((-sublatticeSign L d x : ℝ) : ℂ) = 1 := by
      rw [sublatticeSign_eq_ite, ite_eq_left hx]; norm_num
    simp only [hx, hy, ↓reduceIte, one_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hsign, smul_sub]
    have hI1 : I * (Complex.exp (I * (tildeA x y : ℂ)) * -I) =
        Complex.exp (I * (tildeA x y : ℂ)) := by
      calc I * (Complex.exp (I * (tildeA x y : ℂ)) * -I)
          = -(I * I) * Complex.exp (I * (tildeA x y : ℂ)) := by ring
        _ = Complex.exp (I * (tildeA x y : ℂ)) := by simp
    have hI2 : I * (Complex.exp (-I * (tildeA x y : ℂ)) * I) =
        -Complex.exp (-I * (tildeA x y : ℂ)) := by
      calc I * (Complex.exp (-I * (tildeA x y : ℂ)) * I)
          = (I * I) * Complex.exp (-I * (tildeA x y : ℂ)) := by ring
        _ = -Complex.exp (-I * (tildeA x y : ℂ)) := by simp
    rw [hI1, hI2, neg_smul, sub_neg_eq_add]
  · have hy : IsOddSite L d y := hodd.mpr hx
    have hsign : ((-sublatticeSign L d x : ℝ) : ℂ) = -1 := by
      rw [sublatticeSign_eq_ite, ite_eq_right hx]; norm_num
    simp only [hx, hy, ↓reduceIte, one_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hsign, neg_one_smul, smul_sub]
    have hI1 : I * (Complex.exp (I * (tildeA x y : ℂ)) * I) =
        -Complex.exp (I * (tildeA x y : ℂ)) := by
      calc I * (Complex.exp (I * (tildeA x y : ℂ)) * I)
          = (I * I) * Complex.exp (I * (tildeA x y : ℂ)) := by ring
        _ = -Complex.exp (I * (tildeA x y : ℂ)) := by simp
    have hI2 : I * (Complex.exp (-I * (tildeA x y : ℂ)) * -I) =
        Complex.exp (-I * (tildeA x y : ℂ)) := by
      calc I * (Complex.exp (-I * (tildeA x y : ℂ)) * -I)
          = -(I * I) * Complex.exp (-I * (tildeA x y : ℂ)) := by ring
        _ = Complex.exp (-I * (tildeA x y : ℂ)) := by simp
    rw [hI1, hI2, neg_smul, sub_eq_add_neg, ← neg_add]

theorem conj_oddPiHalfUnitary_barHopSpinHamiltonian (L d : ℕ) [NeZero L]
    (κ : ℝ) (σ : Spin) (tildeA : GaugeField L d) :
    (oddPiHalfUnitary L d)ᴴ * barHopSpinHamiltonian L d κ σ tildeA * oddPiHalfUnitary L d =
      checkHopSpinHamiltonian L d κ σ tildeA := by
  rw [barHopSpinHamiltonian_def, checkHopSpinHamiltonian_def, conj_oddPiHalfUnitary_sum]
  exact Finset.sum_congr rfl fun i _ ↦ conj_oddPiHalfUnitary_barHopSpinStep L d κ σ i tildeA

/-- Conjugation of $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$ by
$U_{\mathrm{odd},\pi/2}^{(\Lambda)}$ (`main.tex` `\label{checkHhop}`). -/
theorem conj_oddPiHalfUnitary_barHopHamiltonian (L d : ℕ) [NeZero L]
    (κ : ℝ) (tildeA : GaugeField L d) :
    (oddPiHalfUnitary L d)ᴴ * barHopHamiltonian L d κ tildeA * oddPiHalfUnitary L d =
      checkHopHamiltonian L d κ tildeA := by
  rw [barHopHamiltonian_def, checkHopHamiltonian_def, conj_oddPiHalfUnitary_sum]
  exact Finset.sum_congr rfl fun σ _ ↦
    conj_oddPiHalfUnitary_barHopSpinHamiltonian L d κ σ tildeA

theorem spinReflection_checkHopSpinStep_up (L d : ℕ) [NeZero L]
    (κ : ℝ) (i : Fin d) (tildeA : GaugeField L d) :
    spinReflection L d (checkHopSpinStep L d κ .up i (-tildeA)) =
      checkHopSpinStep L d κ .down i tildeA := by
  rw [checkHopSpinStep_def, checkHopSpinStep_def, spinReflection_smul, Complex.star_def,
    Complex.conj_ofReal, spinReflection_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [spinReflection_real_smul, spinReflection_add, spinReflection_smul, spinReflection_smul,
    spinReflection_mul, spinReflection_mul, spinReflection_createOp, spinReflection_annihilateOp,
    spinReflection_createOp, spinReflection_annihilateOp, Spin.flip_up]
  have h1 : star (Complex.exp (I * (((-tildeA) x (x + unitVec L d i) : ℝ) : ℂ))) =
      Complex.exp (I * (tildeA x (x + unitVec L d i) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, GaugeField.neg_apply]
    congr 1
    simp [Complex.conj_ofReal]
  have h2 : star (Complex.exp (-I * (((-tildeA) x (x + unitVec L d i) : ℝ) : ℂ))) =
      Complex.exp (-I * (tildeA x (x + unitVec L d i) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, GaugeField.neg_apply]
    congr 1
    simp [Complex.conj_ofReal]
  rw [h1, h2]

theorem checkHopSpinHamiltonian_down_eq_spinReflection (L d : ℕ) [NeZero L]
    (κ : ℝ) (tildeA : GaugeField L d) :
    checkHopSpinHamiltonian L d κ .down tildeA =
      spinReflection L d (checkHopSpinHamiltonian L d κ .up (-tildeA)) := by
  rw [checkHopSpinHamiltonian_def, checkHopSpinHamiltonian_def, spinReflection_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (spinReflection_checkHopSpinStep_up L d κ i tildeA).symm

/-- Spin-reflection decomposition of $\check{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$
(`main.tex` `\label{vheckHhop}`). -/
theorem checkHopHamiltonian_eq_add_spinReflection (L d : ℕ) [NeZero L]
    (κ : ℝ) (tildeA : GaugeField L d) :
    checkHopHamiltonian L d κ tildeA =
      checkHopSpinHamiltonian L d κ .up tildeA +
        spinReflection L d (checkHopSpinHamiltonian L d κ .up (-tildeA)) := by
  rw [checkHopHamiltonian_def, sum_spin, checkHopSpinHamiltonian_down_eq_spinReflection]

private theorem conj_oddPiHalfUnitary_cooperPairOp (L d : ℕ) [NeZero L] (x : Site L d) :
    (oddPiHalfUnitary L d)ᴴ * cooperPairOp L d x * oddPiHalfUnitary L d =
      (sublatticeSign L d x : ℂ) • cooperPairOp L d x := by
  rw [cooperPairOp_def, conj_oddPiHalfUnitary_mul, conj_oddPiHalfUnitary_annihilateOp,
    conj_oddPiHalfUnitary_annihilateOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sublatticeSign_eq_ite]
  by_cases hx : IsOddSite L d x
  · rw [ite_eq_left hx, ite_eq_left hx, I_mul_I, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul]
  · rw [ite_eq_right hx, ite_eq_right hx, one_mul, Complex.ofReal_one, one_smul]

private theorem conj_oddPiHalfUnitary_cooperPairOp_adj (L d : ℕ) [NeZero L] (x : Site L d) :
    (oddPiHalfUnitary L d)ᴴ * (cooperPairOp L d x)ᴴ * oddPiHalfUnitary L d =
      (sublatticeSign L d x : ℂ) • (cooperPairOp L d x)ᴴ := by
  have h := congrArg Matrix.conjTranspose (conj_oddPiHalfUnitary_cooperPairOp L d x)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← Matrix.mul_assoc] at h
  exact h

private theorem conj_oddPiHalfUnitary_intBondOp_of_mem {L d : ℕ} [NeZero L]
    (tildeA : GaugeField L d) {b : Sym2 (Site L d)} (hb : b ∈ nearestNeighborBonds L d) :
    (oddPiHalfUnitary L d)ᴴ * intBondOp tildeA b * oddPiHalfUnitary L d =
      -intBondOp tildeA b := by
  rw [mem_nearestNeighborBonds_iff] at hb
  induction b using Sym2.ind with
  | _ x y =>
    rw [isNearestNeighborBond_mk, isNearestNeighbor_iff] at hb
    have hsign : sublatticeSign L d x * sublatticeSign L d y = -1 := by
      rcases hb with ⟨i, rfl | rfl⟩
      · rw [sublatticeSign_add_unitVec, mul_neg, ← sq, sublatticeSign_sq]
      · rw [sublatticeSign_add_unitVec, neg_mul, ← sq, sublatticeSign_sq]
    have hprod : ∀ u v : Site L d, sublatticeSign L d u * sublatticeSign L d v = -1 →
        (oddPiHalfUnitary L d)ᴴ * ((cooperPairOp L d u)ᴴ * cooperPairOp L d v) *
            oddPiHalfUnitary L d =
          -((cooperPairOp L d u)ᴴ * cooperPairOp L d v) := fun u v huv ↦ by
      rw [conj_oddPiHalfUnitary_mul, conj_oddPiHalfUnitary_cooperPairOp_adj,
        conj_oddPiHalfUnitary_cooperPairOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Complex.ofReal_mul, huv, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
    rw [intBondOp_mk, conj_oddPiHalfUnitary_add, conj_oddPiHalfUnitary_smul,
      conj_oddPiHalfUnitary_smul, hprod x y hsign,
      hprod y x (by rw [mul_comm]; exact hsign), smul_neg, smul_neg, ← neg_add]

/-- Conjugation of $\bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$ by
$U_{\mathrm{odd},\pi/2}^{(\Lambda)}$ (`main.tex` `\label{checkHint}`). -/
theorem conj_oddPiHalfUnitary_barIntHamiltonian (L d : ℕ) [NeZero L]
    (g : ℝ) (tildeA : GaugeField L d) :
    (oddPiHalfUnitary L d)ᴴ * barIntHamiltonian L d g tildeA * oddPiHalfUnitary L d =
      checkIntHamiltonian L d g tildeA := by
  rw [barIntHamiltonian_def, checkIntHamiltonian_def, conj_oddPiHalfUnitary_smul,
    conj_oddPiHalfUnitary_sum]
  have hsum :
      ∑ b ∈ nearestNeighborBonds L d,
          (oddPiHalfUnitary L d)ᴴ * intBondOp tildeA b * oddPiHalfUnitary L d =
        -∑ b ∈ nearestNeighborBonds L d, intBondOp tildeA b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    exact conj_oddPiHalfUnitary_intBondOp_of_mem tildeA hb
  rw [hsum, smul_neg, neg_smul]

theorem cooperPairOp_adj_mul_cooperPairOp_eq_spinReflection (L d : ℕ) [NeZero L]
    (x y : Site L d) :
    (cooperPairOp L d x)ᴴ * cooperPairOp L d y =
      (createOp L d x .up * annihilateOp L d y .up) *
        spinReflection L d (createOp L d x .up * annihilateOp L d y .up) := by
  have hne : (y, Spin.up) ≠ (x, Spin.down) := fun h ↦ by cases congrArg Prod.snd h
  have h1 : annihilateOp L d y .up * createOp L d x .down =
      -(createOp L d x .down * annihilateOp L d y .up) :=
    annihilateOp_mul_createOp_of_ne L d hne
  have h2 : annihilateOp L d y .up * annihilateOp L d y .down =
      -(annihilateOp L d y .down * annihilateOp L d y .up) :=
    annihilateOp_comm_neg L d y y .up .down
  rw [spinReflection_mul, spinReflection_createOp, spinReflection_annihilateOp,
    Spin.flip_up, conjTranspose_cooperPairOp, cooperPairOp_def]
  calc createOp L d x .up * createOp L d x .down *
          (annihilateOp L d y .down * annihilateOp L d y .up)
      = createOp L d x .up *
          (-(createOp L d x .down * (-(annihilateOp L d y .down * annihilateOp L d y .up)))) := by
          simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = createOp L d x .up *
          ((-(createOp L d x .down * annihilateOp L d y .up)) * annihilateOp L d y .down) := by
          rw [← h2]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = (createOp L d x .up * annihilateOp L d y .up) *
          (createOp L d x .down * annihilateOp L d y .down) := by
          rw [← h1]; simp only [Matrix.mul_assoc]

theorem intBondOp_mk_eq_spinReflection (L d : ℕ) [NeZero L]
    (tildeA : GaugeField L d) (x y : Site L d) :
    intBondOp tildeA s(x, y) =
      Complex.exp (I * ((2 * tildeA x y : ℝ) : ℂ)) •
          ((createOp L d x .up * annihilateOp L d y .up) *
            spinReflection L d (createOp L d x .up * annihilateOp L d y .up)) +
        Complex.exp (I * ((2 * tildeA y x : ℝ) : ℂ)) •
          ((createOp L d y .up * annihilateOp L d x .up) *
            spinReflection L d (createOp L d y .up * annihilateOp L d x .up)) := by
  rw [intBondOp_mk, cooperPairOp_adj_mul_cooperPairOp_eq_spinReflection,
    cooperPairOp_adj_mul_cooperPairOp_eq_spinReflection, tildeA.map_swap x y]
  have hpos : 2 * I * (tildeA x y : ℂ) = I * ((2 * tildeA x y : ℝ) : ℂ) := by
    push_cast; ring
  have hneg : -2 * I * (tildeA x y : ℂ) = I * ((2 * -tildeA x y : ℝ) : ℂ) := by
    push_cast; ring
  rw [hpos, hneg]

/-- Spin-reflection decomposition of $\check{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$
(`main.tex` `\label{checkHint}`). -/
theorem checkIntHamiltonian_eq_spinReflection_sum (L d : ℕ) [NeZero L]
    (g : ℝ) (tildeA : GaugeField L d) :
    checkIntHamiltonian L d g tildeA =
      (-(g : ℂ)) • ∑ b ∈ nearestNeighborBonds L d,
        (Complex.exp (I * ((2 * tildeA (Quot.out b).1 (Quot.out b).2 : ℝ) : ℂ)) •
            ((createOp L d (Quot.out b).1 .up * annihilateOp L d (Quot.out b).2 .up) *
              spinReflection L d
                (createOp L d (Quot.out b).1 .up * annihilateOp L d (Quot.out b).2 .up)) +
          Complex.exp (I * ((2 * tildeA (Quot.out b).2 (Quot.out b).1 : ℝ) : ℂ)) •
            ((createOp L d (Quot.out b).2 .up * annihilateOp L d (Quot.out b).1 .up) *
              spinReflection L d
                (createOp L d (Quot.out b).2 .up * annihilateOp L d (Quot.out b).1 .up))) := by
  rw [checkIntHamiltonian_def]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hb : b = s((Quot.out b).1, (Quot.out b).2) := (Quot.out_eq b).symm
  conv_lhs => rw [hb]
  exact intBondOp_mk_eq_spinReflection L d tildeA (Quot.out b).1 (Quot.out b).2

/-! ### Section 4 spin-space reflection positivity bound -/

private theorem isEvenFockOp_create_mul_annihilate {L d : ℕ} [NeZero L]
    (x y : Site L d) (σ τ : Spin) :
    IsEvenFockOp (createOp L d x σ * annihilateOp L d y τ) :=
  (isOddFockOp_createOp L d x σ).mul_odd (isOddFockOp_annihilateOp L d y τ)

private theorem isEvenFockOp_checkHopSpinStep {L d : ℕ} [NeZero L]
    (κ : ℝ) (σ : Spin) (i : Fin d) (tildeA : GaugeField L d) :
    IsEvenFockOp (checkHopSpinStep L d κ σ i tildeA) := by
  rw [checkHopSpinStep_def]
  refine (IsEvenFockOp.sum _ _ fun x _ ↦ ?_).smul _
  exact (((isEvenFockOp_create_mul_annihilate x (x + unitVec L d i) σ σ).smul _).add
    ((isEvenFockOp_create_mul_annihilate (x + unitVec L d i) x σ σ).smul _)).smul _

private theorem isEvenFockOp_checkHopSpinHamiltonian {L d : ℕ} [NeZero L]
    (κ : ℝ) (σ : Spin) (tildeA : GaugeField L d) :
    IsEvenFockOp (checkHopSpinHamiltonian L d κ σ tildeA) := by
  rw [checkHopSpinHamiltonian_def]
  exact IsEvenFockOp.sum _ _ fun i _ ↦ isEvenFockOp_checkHopSpinStep κ σ i tildeA

private theorem inModeAlg_checkHopSpinStep_up {L d : ℕ} [NeZero L]
    (κ : ℝ) (i : Fin d) (tildeA : GaugeField L d) :
    InModeAlg L d (spinUpModes L d) (checkHopSpinStep L d κ .up i tildeA) := by
  rw [checkHopSpinStep_def]
  refine (InModeAlg.sum _ _ fun x _ ↦ ?_).smul _
  have h1 : InModeAlg L d (spinUpModes L d)
      (createOp L d x .up * annihilateOp L d (x + unitVec L d i) .up) :=
    (inModeAlg_createOp rfl).mul (inModeAlg_annihilateOp rfl)
  have h2 : InModeAlg L d (spinUpModes L d)
      (createOp L d (x + unitVec L d i) .up * annihilateOp L d x .up) :=
    (inModeAlg_createOp rfl).mul (inModeAlg_annihilateOp rfl)
  exact ((h1.smul _).add (h2.smul _)).smul _

private theorem inModeAlg_checkHopSpinHamiltonian_up {L d : ℕ} [NeZero L]
    (κ : ℝ) (tildeA : GaugeField L d) :
    InModeAlg L d (spinUpModes L d) (checkHopSpinHamiltonian L d κ .up tildeA) := by
  rw [checkHopSpinHamiltonian_def]
  exact InModeAlg.sum _ _ fun i _ ↦ inModeAlg_checkHopSpinStep_up κ i tildeA

private theorem trace_exp_conj_oddPiHalfUnitary {L d : ℕ} [NeZero L] (M : FockOp L d) :
    (NormedSpace.exp ((oddPiHalfUnitary L d)ᴴ * M * oddPiHalfUnitary L d)).trace =
      (NormedSpace.exp M).trace := by
  let u : (FockOp L d)ˣ :=
    ⟨oddPiHalfUnitary L d, (oddPiHalfUnitary L d)ᴴ,
      oddPiHalfUnitary_mul_conjTranspose L d, conjTranspose_mul_oddPiHalfUnitary L d⟩
  change (NormedSpace.exp (↑u⁻¹ * M * ↑u)).trace = (NormedSpace.exp M).trace
  rw [Matrix.exp_units_conj', Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  change (oddPiHalfUnitary L d * (oddPiHalfUnitary L d)ᴴ * NormedSpace.exp M).trace = _
  rw [oddPiHalfUnitary_mul_conjTranspose, Matrix.one_mul]

/-- Section 4 spin-space reflection positivity bound on the partition function
(`main.tex` `\label{Zbound}`):
$$
\bigl(Z_\beta^{(\Lambda)}(\tilde{A})\bigr)^2 \le
\mathrm{Tr}\exp\bigl(-\beta \acute{H}^{(\Lambda)}(\tilde{A})\bigr)\,
\mathrm{Tr}\exp\bigl(-\beta \acute{H}^{(\Lambda)}(-\tilde{A})\bigr).
$$ -/
theorem partitionFun_sq_le_acuteHamiltonian (L d : ℕ) [NeZero L]
    (κ g β : ℝ) (hg : 0 ≤ g) (hβ : 0 ≤ β) (tildeA : GaugeField L d) :
    (partitionFun L d κ g β tildeA) ^ 2 ≤
      gibbsTrace β (acuteHamiltonian L d κ g tildeA) *
        gibbsTrace β (acuteHamiltonian L d κ g (-tildeA)) := by
  let ιE := { b : Sym2 (Site L d) // b ∈ nearestNeighborBonds L d } × Bool
  let endL : ιE → Site L d := fun j ↦
    if j.2 then (Quot.out j.1.1).2 else (Quot.out j.1.1).1
  let endR : ιE → Site L d := fun j ↦
    if j.2 then (Quot.out j.1.1).1 else (Quot.out j.1.1).2
  let E : ιE → FockOp L d := fun j ↦ createOp L d (endL j) .up * annihilateOp L d (endR j) .up
  let wE : ιE → ℝ := fun _ ↦ β * g
  let φE : ιE → ℝ := fun j ↦ 2 * tildeA (endL j) (endR j)
  let O : Empty → FockOp L d := Empty.elim
  let φO : Empty → ℝ := Empty.elim
  let X_L : FockOp L d := (-β : ℝ) • checkHopSpinHamiltonian L d κ .up tildeA
  let X_R : FockOp L d := (-β : ℝ) • checkHopSpinHamiltonian L d κ .down tildeA
  have hXL_alg : InModeAlg L d (spinUpModes L d) X_L :=
    (inModeAlg_checkHopSpinHamiltonian_up κ tildeA).smul (-β : ℝ)
  have hXL_even : IsEvenFockOp X_L :=
    (isEvenFockOp_checkHopSpinHamiltonian κ .up tildeA).smul (-β : ℝ)
  have hXR_eq :
      X_R = (-β : ℝ) • spinReflection L d (checkHopSpinHamiltonian L d κ .up (-tildeA)) := by
    dsimp only [X_R]
    rw [checkHopSpinHamiltonian_down_eq_spinReflection]
  have hXR_alg : InModeAlg L d (spinUpModes L d)ᶜ X_R := by
    rw [hXR_eq]
    exact (inModeAlg_compl_spinReflection (inModeAlg_checkHopSpinHamiltonian_up κ (-tildeA))).smul
      (-β : ℝ)
  have hXR_even : IsEvenFockOp X_R :=
    (isEvenFockOp_checkHopSpinHamiltonian κ .down tildeA).smul (-β : ℝ)
  have hwE : ∀ j, 0 ≤ wE j := fun _ ↦ mul_nonneg hβ hg
  have hE_alg : ∀ j, InModeAlg L d (spinUpModes L d) (E j) :=
    fun j ↦ (inModeAlg_createOp rfl).mul (inModeAlg_annihilateOp rfl)
  have hE_even : ∀ j, IsEvenFockOp (E j) :=
    fun j ↦ isEvenFockOp_create_mul_annihilate (endL j) (endR j) .up .up
  have hmain := norm_trace_exp_sq_le_of_fermion_reflection (spinFlipMode L d)
    (spinFlipMode_involutive L d) (spinUpModes L d) (mem_spinUpModes_iff_not_spinFlipMode L d)
    X_L X_R hXL_alg hXL_even hXR_alg hXR_even wE φE E hwE hE_alg hE_even (0 : ℝ) φO O
    (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r)
  dsimp only at hmain
  have hC_eq : ∀ (A : GaugeField L d),
      (∑ j : ιE, ((wE j : ℂ) * Complex.exp (I * ((2 * A (endL j) (endR j) : ℝ) : ℂ))) •
          (E j * fockReflection L d (spinFlipMode L d) (E j))) +
          ∑ r : Empty, ((-I * ((0 : ℝ) : ℂ)) * Complex.exp (I * (φO r : ℂ))) •
            (O r * fockReflection L d (spinFlipMode L d) (O r)) =
        (-β : ℝ) • checkIntHamiltonian L d g A := fun A ↦ by
    rw [Fintype.sum_eq_zero _ (fun r : Empty ↦ r.elim), add_zero,
      checkIntHamiltonian_eq_spinReflection_sum, ← smul_one_smul ℂ (-β : ℝ), smul_smul,
      show ((-β : ℝ) • (1 : ℂ)) * -(g : ℂ) = ((β * g : ℝ) : ℂ) by
        rw [Complex.real_smul]; push_cast; ring,
      Finset.smul_sum, Fintype.sum_prod_type]
    dsimp only [wE, endL, endR, E]
    trans ∑ b ∈ nearestNeighborBonds L d,
        ∑ y : Bool,
          (((β * g : ℝ) : ℂ) *
              Complex.exp (I * ((2 * A (if y then (Quot.out b).2 else (Quot.out b).1)
                (if y then (Quot.out b).1 else (Quot.out b).2) : ℝ) : ℂ))) •
            ((createOp L d (if y then (Quot.out b).2 else (Quot.out b).1) .up *
                annihilateOp L d (if y then (Quot.out b).1 else (Quot.out b).2) .up) *
              fockReflection L d (spinFlipMode L d)
                (createOp L d (if y then (Quot.out b).2 else (Quot.out b).1) .up *
                  annihilateOp L d (if y then (Quot.out b).1 else (Quot.out b).2) .up))
    · convert Finset.sum_coe_sort (nearestNeighborBonds L d) _
      rfl
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_bool, add_comm, smul_add]
    simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, ← spinReflection_def]
  have hC_zero :
      (∑ j : ιE, ((wE j : ℂ) * Complex.exp (I * ((0 : ιE → ℝ) j : ℂ))) •
          (E j * fockReflection L d (spinFlipMode L d) (E j))) +
          ∑ r : Empty, ((-I * ((0 : ℝ) : ℂ)) * Complex.exp (I * ((0 : Empty → ℝ) r : ℂ))) •
            (O r * fockReflection L d (spinFlipMode L d) (O r)) =
        (-β : ℝ) • checkIntHamiltonian L d g 0 := by
    simpa [endL, endR] using hC_eq 0
  have hC_A :
      (∑ j : ιE, ((wE j : ℂ) * Complex.exp (I * (φE j : ℂ))) •
          (E j * fockReflection L d (spinFlipMode L d) (E j))) +
          ∑ r : Empty, ((-I * ((0 : ℝ) : ℂ)) * Complex.exp (I * (φO r : ℂ))) •
            (O r * fockReflection L d (spinFlipMode L d) (O r)) =
        (-β : ℝ) • checkIntHamiltonian L d g tildeA := by
    simpa [φE] using hC_eq tildeA
  rw [hC_A, hC_zero] at hmain
  have hLHS_exp :
      X_L + X_R + (-β : ℝ) • checkIntHamiltonian L d g tildeA =
        (oddPiHalfUnitary L d)ᴴ *
          ((-β : ℝ) • (barHopHamiltonian L d κ tildeA + barIntHamiltonian L d g tildeA)) *
          oddPiHalfUnitary L d := by
    have hhop : X_L + X_R = (-β : ℝ) • checkHopHamiltonian L d κ tildeA := by
      dsimp only [X_L, X_R]
      rw [← smul_add, checkHopHamiltonian_def, sum_spin]
    rw [hhop, ← smul_add, ← conj_oddPiHalfUnitary_barHopHamiltonian,
      ← conj_oddPiHalfUnitary_barIntHamiltonian, ← conj_oddPiHalfUnitary_add,
      ← conj_oddPiHalfUnitary_real_smul]
  have hRHS1_exp :
      X_L + fockReflection L d (spinFlipMode L d) X_L + (-β : ℝ) • checkIntHamiltonian L d g 0 =
        (oddPiHalfUnitary L d)ᴴ * ((-β : ℝ) • acuteHamiltonian L d κ g tildeA) *
          oddPiHalfUnitary L d := by
    have hrefl : fockReflection L d (spinFlipMode L d) X_L =
        (-β : ℝ) • checkHopSpinHamiltonian L d κ .down (-tildeA) := by
      dsimp only [X_L]
      rw [fockReflection_real_smul, ← spinReflection_def,
        checkHopSpinHamiltonian_down_eq_spinReflection, neg_neg]
    rw [hrefl]
    dsimp only [X_L]
    rw [← smul_add, ← smul_add, acuteHamiltonian_def,
      conj_oddPiHalfUnitary_real_smul, conj_oddPiHalfUnitary_add, conj_oddPiHalfUnitary_add,
      conj_oddPiHalfUnitary_barHopSpinHamiltonian, conj_oddPiHalfUnitary_barHopSpinHamiltonian,
      conj_oddPiHalfUnitary_barIntHamiltonian]
  have hRHS2_exp :
      fockReflection L d (spinFlipMode L d) X_R + X_R + (-β : ℝ) • checkIntHamiltonian L d g 0 =
        (oddPiHalfUnitary L d)ᴴ * ((-β : ℝ) • acuteHamiltonian L d κ g (-tildeA)) *
          oddPiHalfUnitary L d := by
    have hrefl : fockReflection L d (spinFlipMode L d) X_R =
        (-β : ℝ) • checkHopSpinHamiltonian L d κ .up (-tildeA) := by
      rw [hXR_eq, fockReflection_real_smul, ← spinReflection_def, spinReflection_involutive]
    rw [hrefl]
    dsimp only [X_R]
    rw [← smul_add, ← smul_add, acuteHamiltonian_def, neg_neg,
      conj_oddPiHalfUnitary_real_smul, conj_oddPiHalfUnitary_add, conj_oddPiHalfUnitary_add,
      conj_oddPiHalfUnitary_barHopSpinHamiltonian, conj_oddPiHalfUnitary_barHopSpinHamiltonian,
      conj_oddPiHalfUnitary_barIntHamiltonian]
  rw [hLHS_exp, hRHS1_exp, hRHS2_exp, trace_exp_conj_oddPiHalfUnitary,
    trace_exp_conj_oddPiHalfUnitary, trace_exp_conj_oddPiHalfUnitary] at hmain
  rw [← ofReal_partitionFun L d κ g β tildeA, Complex.norm_real, Real.norm_of_nonneg
    (partitionFun_pos L d κ g β tildeA).le, ← gibbsTrace_def, ← gibbsTrace_def] at hmain
  exact hmain

/-- Strict positivity of $\mathrm{Tr}\exp\bigl(-\beta \acute{H}^{(\Lambda)}(\tilde{A})\bigr)$
(`main.tex` `\label{Zbound}`). -/
theorem gibbsTrace_acuteHamiltonian_pos (L d : ℕ) [NeZero L]
    (κ g β : ℝ) (tildeA : GaugeField L d) :
    0 < gibbsTrace β (acuteHamiltonian L d κ g tildeA) :=
  gibbsTrace_pos (isHermitian_acuteHamiltonian L d κ g tildeA) β

end Papers.arxiv_2205_00835
