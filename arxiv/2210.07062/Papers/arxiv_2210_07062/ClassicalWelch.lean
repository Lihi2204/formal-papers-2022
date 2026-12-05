module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture",
   arXiv:2210.07062 (v1), https://arxiv.org/abs/2210.07062. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.ComplexEquiangular
public import Mathlib.Analysis.RCLike.Basic

import PaperLib.LinearAlgebra.SymmetricPower.Pairing
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Classical Welch Bounds, Gerzon's Bound, and Frame Lower Bounds (`arXiv:2210.07062v1`)

This module formalizes the classical Euclidean/unitary background results stated in Sections 1
and 3 of K. Mahesh Krishna, *"Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture"*
(`arXiv:2210.07062v1`):

1. **Classical Welch Bounds (Theorem 1.1, `\label{WELCHTHEOREM}`, `WELCH.tex:106-123`)**:
   For $n > d$ and unit vectors $\tau_1, \dots, \tau_n \in \mathbb{C}^d$, we prove all four
   classical bounds:
   - `classical_welch_sum_bound`:
     $\sum_{j,k=1}^n |\langle \tau_j, \tau_k \rangle|^{2m} \ge \frac{n^2}{\binom{d+m-1}{m}}$
     for every $m \in \mathbb{N}$ (via symmetric-monomial embedding into
     $\mathrm{Sym}^m(\mathbb{C}^d)$ and `Projectivization.welch_first_bound`),
   - `classical_welch_first_sum_bound`:
     $\sum_{j,k=1}^n |\langle \tau_j, \tau_k \rangle|^2 \ge \frac{n^2}{d}$,
   - `classical_welch_higher_order_bound`:
     $\max_{j \neq k} |\langle \tau_j, \tau_k \rangle|^{2m} \ge
     \frac{1}{n-1}\left[\frac{n}{\binom{d+m-1}{m}} - 1\right]$ for every $m \in \mathbb{N}$,
   - `classical_welch_first_order_bound`:
     $\max_{j \neq k} |\langle \tau_j, \tau_k \rangle|^2 \ge \frac{n-d}{d(n-1)}$.
2. **Gerzon's Bound and Classical Frame Lower Bound Formulas (Definition 3.3 & Theorem 3.4,
   `\label{LEVENSTEINBOUND}`, `WELCH.tex:246-276`)**:
   `gerzonBound` formalizes $\mathcal{Z}(d, \mathbb{K})$ ($d^2$ for $\mathbb{C}$ and $d(d+1)/2$ for
   $\mathbb{R}$), and `bukhCoxLowerBound`, `levensteinLowerBound`, and `exponentialLowerBound`
   define the lower-bound expressions proved unconditionally in `ClassicalFrameBounds` and
   `ClassicalExponentialBound`.

## Main declarations

- `Papers.arxiv_2210_07062.offDiagMax`
- `Papers.arxiv_2210_07062.classical_welch_sum_bound`
- `Papers.arxiv_2210_07062.classical_welch_first_sum_bound`
- `Papers.arxiv_2210_07062.classical_welch_higher_order_bound`
- `Papers.arxiv_2210_07062.classical_welch_first_order_bound`
- `Papers.arxiv_2210_07062.gerzonBound`
- `Papers.arxiv_2210_07062.gerzonBound_def`
- `Papers.arxiv_2210_07062.gerzonBound_real`
- `Papers.arxiv_2210_07062.gerzonBound_complex`
- `Papers.arxiv_2210_07062.one_le_gerzonBound`
- `Papers.arxiv_2210_07062.bukhCoxLowerBound`
- `Papers.arxiv_2210_07062.bukhCoxLowerBound_def`
- `Papers.arxiv_2210_07062.levensteinLowerBound`
- `Papers.arxiv_2210_07062.levensteinLowerBound_def`
- `Papers.arxiv_2210_07062.exponentialLowerBound`
- `Papers.arxiv_2210_07062.exponentialLowerBound_def`

## Source correspondence

- Theorem 1.1 (`\label{WELCHTHEOREM}`, `WELCH.tex:106-123`):
  `Papers.arxiv_2210_07062.classical_welch_sum_bound`,
  `Papers.arxiv_2210_07062.classical_welch_first_sum_bound`,
  `Papers.arxiv_2210_07062.classical_welch_higher_order_bound`,
  `Papers.arxiv_2210_07062.classical_welch_first_order_bound`.
- Definition 3.3 (`WELCH.tex:246-255`):
  `Papers.arxiv_2210_07062.gerzonBound`, `Papers.arxiv_2210_07062.gerzonBound_real`,
  `Papers.arxiv_2210_07062.gerzonBound_complex`, `Papers.arxiv_2210_07062.one_le_gerzonBound`.
- Theorem 3.4 (`\label{LEVENSTEINBOUND}`, `WELCH.tex:256-276`, formulas):
  `Papers.arxiv_2210_07062.bukhCoxLowerBound`,
  `Papers.arxiv_2210_07062.levensteinLowerBound`,
  `Papers.arxiv_2210_07062.exponentialLowerBound`.
-/

@[expose] public section

namespace Papers.arxiv_2210_07062

/-! ### 1. Off-Diagonal Maximum for $n \ge 2$ -/

section OffDiagMax

/-- The off-diagonal maximum $\max_{1 \le j, k \le n, j \neq k} f(j, k)$ for $n \ge 2$. -/
noncomputable def offDiagMax {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n → ℝ) : ℝ :=
  ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image fun p ↦ f p.1 p.2).max'
    (Finset.Nonempty.image
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩ _)

/-- Every off-diagonal entry ($j \neq k$) is bounded above by `offDiagMax`. -/
theorem le_offDiagMax {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n → ℝ)
    {j k : Fin n} (hjk : j ≠ k) :
    f j k ≤ offDiagMax hn f :=
  Finset.le_max'
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image
      fun p : Fin n × Fin n ↦ f p.1 p.2)
    (f j k)
    (Finset.mem_image.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩)

/-- Upper-bound characterization of `offDiagMax`. -/
theorem offDiagMax_le_iff {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n → ℝ) {M : ℝ} :
    offDiagMax hn f ≤ M ↔ ∀ j k : Fin n, j ≠ k → f j k ≤ M := by
  constructor
  · intro h j k hjk
    exact (le_offDiagMax hn f hjk).trans h
  · intro h
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨⟨j, k⟩, hjk, rfl⟩
    exact h j k (Finset.mem_filter.mp hjk).2

end OffDiagMax

/-! ### 2. Classical Complex Welch Bounds (Theorem 1.1) -/

section ClassicalWelch

private lemma card_fiber_ofFn_mul_multiplicityFactorial {d m : ℕ} (s : Sym (Fin d) m) :
    (Finset.univ.filter fun g : Fin m → Fin d ↦ Sym.ofFn g = s).card *
      s.multiplicityFactorial = m.factorial := by
  classical
  obtain ⟨g₀, rfl⟩ := Sym.ofFn_surjective s
  let action : MulAction (Equiv.Perm (Fin m)) (Fin m → Fin d) :=
    { smul := fun σ g ↦ g ∘ (σ⁻¹ : Equiv.Perm (Fin m))
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have horbit :
      (Finset.univ.filter fun g : Fin m → Fin d ↦ Sym.ofFn g = Sym.ofFn g₀) =
        (MulAction.orbit (Equiv.Perm (Fin m)) g₀).toFinset := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      MulAction.mem_orbit_iff, Sym.ofFn_eq_ofFn_iff]
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      funext i
      change g₀ (σ⁻¹ i) = g i
      have hi : g (σ (σ⁻¹ i)) = g₀ (σ⁻¹ i) := congrFun hσ (σ⁻¹ i)
      simp at hi
      exact hi.symm
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      funext i
      have hi : g₀ (σ⁻¹ (σ i)) = g (σ i) := congrFun hσ (σ i)
      simpa using hi.symm
  have hstab_eq :
      (MulAction.stabilizer (Equiv.Perm (Fin m)) g₀ : Set (Equiv.Perm (Fin m))) =
        {σ : Equiv.Perm (Fin m) | g₀ ∘ σ = g₀} := by
    ext σ
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      funext i
      have hi : g₀ (σ⁻¹ (σ i)) = g₀ (σ i) := congrFun h (σ i)
      simpa using hi.symm
    · intro h
      funext i
      change g₀ (σ⁻¹ i) = g₀ i
      have hi : g₀ (σ (σ⁻¹ i)) = g₀ (σ⁻¹ i) := congrFun h (σ⁻¹ i)
      simp at hi
      exact hi.symm
  have hstab_card :
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin m)) g₀) =
        (Sym.ofFn g₀).multiplicityFactorial := by
    have hcoe : (↥(MulAction.stabilizer (Equiv.Perm (Fin m)) g₀)) =
        (↥({σ : Equiv.Perm (Fin m) | g₀ ∘ σ = g₀})) := congrArg Set.Elem hstab_eq
    rw [← Nat.card_eq_fintype_card, hcoe]
    exact Sym.natCard_stabilizer_ofFn g₀
  have horb_stab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (Equiv.Perm (Fin m)) g₀
  rw [Fintype.card_perm, Fintype.card_fin, hstab_card, ← Set.toFinset_card] at horb_stab
  rw [horbit]
  exact horb_stab

private lemma prod_list_ofFn_eq_prod {m : ℕ} (h : Fin m → ℂ) :
    (List.ofFn h).prod = ∏ i : Fin m, h i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.ofFn_succ, Fin.prod_univ_succ, ih]

private lemma sum_pow_eq_sum_sym {d : ℕ} (f : Fin d → ℂ) (m : ℕ) :
    (∑ a : Fin d, f a) ^ m =
      ∑ s : Sym (Fin d) m,
        ((m.factorial : ℂ) / (s.multiplicityFactorial : ℂ)) *
          ((s : Multiset (Fin d)).map f).prod := by
  classical
  have hpow : (∑ a : Fin d, f a) ^ m = ∑ g : Fin m → Fin d, ∏ i : Fin m, f (g i) := by
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Fintype.prod_sum (fun _ : Fin m ↦ f)
  rw [hpow, ← Finset.sum_fiberwise_of_maps_to (g := Sym.ofFn) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm : ∀ g ∈ Finset.univ.filter (fun g : Fin m → Fin d ↦ Sym.ofFn g = s),
      (∏ i : Fin m, f (g i)) = ((s : Multiset (Fin d)).map f).prod := by
    intro g hg
    have hgs : Sym.ofFn g = s := (Finset.mem_filter.mp hg).2
    subst hgs
    simp only [Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
    exact (prod_list_ofFn_eq_prod (f ∘ g)).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      ((Finset.univ.filter fun g : Fin m → Fin d ↦ Sym.ofFn g = s).card : ℂ) =
        (m.factorial : ℂ) / (s.multiplicityFactorial : ℂ) := by
    have hnat := card_fiber_ofFn_mul_multiplicityFactorial s
    have hmul :
        ((Finset.univ.filter fun g : Fin m → Fin d ↦ Sym.ofFn g = s).card : ℂ) *
          (s.multiplicityFactorial : ℂ) = (m.factorial : ℂ) := by
      exact_mod_cast hnat
    have hnz : (s.multiplicityFactorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr s.multiplicityFactorial_ne_zero
    exact eq_div_of_mul_eq hnz hmul
  rw [hcard]

private noncomputable def symMonomialLift {d m : ℕ}
    (x : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin (Fintype.card (Sym (Fin d) m))) :=
  WithLp.toLp 2 fun idx ↦
    let s := (Fintype.equivFin (Sym (Fin d) m)).symm idx
    ((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ) *
      ((s : Multiset (Fin d)).map (fun a ↦ x a)).prod

private lemma inner_symMonomialLift {d m : ℕ}
    (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (symMonomialLift (m := m) x) (symMonomialLift (m := m) y) =
      (inner ℂ x y) ^ m := by
  let e := Fintype.equivFin (Sym (Fin d) m)
  rw [PiLp.inner_apply, ← Equiv.sum_comp e
    (fun idx ↦ inner ℂ ((symMonomialLift (m := m) x) idx) ((symMonomialLift (m := m) y) idx))]
  simp only [symMonomialLift, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hterm : ∀ s : Sym (Fin d) m,
      ((s : Multiset (Fin d)).map (fun a ↦ y a)).prod *
        (((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ) *
          star ((s : Multiset (Fin d)).map (fun a ↦ x a)).prod) *
        ((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ) =
      ((m.factorial : ℂ) / (s.multiplicityFactorial : ℂ)) *
        ((s : Multiset (Fin d)).map (fun a ↦ star (x a) * y a)).prod := by
    intro s
    have hnn : 0 ≤ (m.factorial : ℝ) / (s.multiplicityFactorial : ℝ) := by positivity
    have hsqrt :
        (((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ)) =
          ((m.factorial : ℂ) / (s.multiplicityFactorial : ℂ)) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hprod :
        star ((s : Multiset (Fin d)).map (fun a ↦ x a)).prod *
          ((s : Multiset (Fin d)).map (fun a ↦ y a)).prod =
          ((s : Multiset (Fin d)).map (fun a ↦ star (x a) * y a)).prod := by
      induction (s : Multiset (Fin d)) using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, star_mul']
        calc
          (star (x a) * star (t.map fun b ↦ x b).prod) * (y a * (t.map fun b ↦ y b).prod) =
              (star (x a) * y a) * (star (t.map fun b ↦ x b).prod * (t.map fun b ↦ y b).prod) := by
                ring
          _ = (star (x a) * y a) * (t.map fun b ↦ star (x b) * y b).prod := by rw [ih]
    calc
      ((s : Multiset (Fin d)).map (fun a ↦ y a)).prod *
          (((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ) *
            star ((s : Multiset (Fin d)).map (fun a ↦ x a)).prod) *
          ((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ) =
        (((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ)) *
          (star ((s : Multiset (Fin d)).map (fun a ↦ x a)).prod *
            ((s : Multiset (Fin d)).map (fun a ↦ y a)).prod) := by ring
      _ = ((m.factorial : ℂ) / (s.multiplicityFactorial : ℂ)) *
          ((s : Multiset (Fin d)).map (fun a ↦ star (x a) * y a)).prod := by
            rw [hsqrt, hprod]
  dsimp only [e]
  simp only [Equiv.symm_apply_apply, starRingEnd_apply]
  have hsum_eq :
      (∑ s : Sym (Fin d) m,
        ((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ) *
          ((s : Multiset (Fin d)).map (fun a ↦ y a)).prod *
          (((Real.sqrt ((m.factorial : ℝ) / (s.multiplicityFactorial : ℝ)) : ℝ) : ℂ) *
            star ((s : Multiset (Fin d)).map (fun a ↦ x a)).prod)) =
      ∑ s : Sym (Fin d) m,
        ((m.factorial : ℂ) / (s.multiplicityFactorial : ℂ)) *
          ((s : Multiset (Fin d)).map (fun a ↦ star (x a) * y a)).prod := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← hterm s]
    ring
  rw [hsum_eq, ← sum_pow_eq_sum_sym (fun a ↦ star (x a) * y a) m]
  congr 1
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [RCLike.inner_apply, mul_comm]; rfl

private lemma norm_symMonomialLift_eq_one {d m : ℕ}
    {x : EuclideanSpace ℂ (Fin d)} (hx : ‖x‖ = 1) :
    ‖symMonomialLift (m := m) x‖ = 1 := by
  have hsq : ‖symMonomialLift (m := m) x‖ ^ 2 = 1 := by
    have hre : ((‖symMonomialLift (m := m) x‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (symMonomialLift (m := m) x) (symMonomialLift (m := m) x) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [inner_symMonomialLift, inner_self_eq_norm_sq_to_K, hx] at hre
    have h1 : ((‖symMonomialLift (m := m) x‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa using hre
    exact Complex.ofReal_inj.mp h1
  nlinarith [norm_nonneg (symMonomialLift (m := m) x)]

private lemma dim_pos_of_unit_vectors {d n : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j : Fin n, ‖τ j‖ = 1) :
    0 < d := by
  by_contra hd0
  have hd_eq : d = 0 := by omega
  subst hd_eq
  have h0 := hτ ⟨0, by omega⟩
  have hsub : τ ⟨0, by omega⟩ = 0 := Subsingleton.elim _ _
  rw [hsub, norm_zero] at h0
  exact zero_ne_one h0

/-- **Classical Higher-Order Welch Sum Bound (Theorem 1.1, Part 1)**:
for $n > d$ and any unit vectors $\tau_1, \dots, \tau_n \in \mathbb{C}^d$,
$\sum_{j,k=1}^n |\langle \tau_j, \tau_k \rangle|^{2m} \ge \frac{n^2}{\binom{d+m-1}{m}}$
for all $m \in \mathbb{N}$. -/
theorem classical_welch_sum_bound {d n : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j : Fin n, ‖τ j‖ = 1) (m : ℕ) :
    ((n : ℝ) ^ 2) / (((d + m - 1).choose m : ℕ) : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m) := by
  have hd_pos : 0 < d := dim_pos_of_unit_vectors hdn hτ
  have hD_eq : Fintype.card (Sym (Fin d) m) = (d + m - 1).choose m := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  have hD_pos : 0 < Fintype.card (Sym (Fin d) m) := by
    rw [hD_eq]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · exact Nat.choose_pos (by omega)
  have hw := Projectivization.welch_first_bound hD_pos
    (fun j : Fin n ↦ norm_symMonomialLift_eq_one (m := m) (hτ j))
  have hcast :
      ((n : ℝ) ^ 2) / (((d + m - 1).choose m : ℕ) : ℝ) =
        ((n : ℝ) ^ 2) / (Fintype.card (Sym (Fin d) m) : ℝ) := by
    rw [hD_eq]
  rw [hcast]
  refine hw.trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_symMonomialLift, norm_pow, ← pow_mul, mul_comm m 2]

/-- **Classical First-Order Welch Sum Bound (Theorem 1.1, Part 2)**:
for $n > d$ and unit vectors $\tau_1, \dots, \tau_n \in \mathbb{C}^d$,
$\sum_{j,k=1}^n |\langle \tau_j, \tau_k \rangle|^2 \ge \frac{n^2}{d}$. -/
theorem classical_welch_first_sum_bound {d n : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j : Fin n, ‖τ j‖ = 1) :
    ((n : ℝ) ^ 2) / (d : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (τ j) (τ k)‖ ^ 2 :=
  Projectivization.welch_first_bound (dim_pos_of_unit_vectors hdn hτ) hτ

/-- **Classical Higher-Order Welch Off-Diagonal Bound (Theorem 1.1, Part 3)**:
for $n > d$ and unit vectors $\tau_1, \dots, \tau_n \in \mathbb{C}^d$,
$\max_{1 \le j,k \le n, j \neq k} |\langle \tau_j, \tau_k \rangle|^{2m} \ge
\frac{1}{n-1}\left[\frac{n}{\binom{d+m-1}{m}} - 1\right]$ for all $m \in \mathbb{N}$. -/
theorem classical_welch_higher_order_bound {d n : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j : Fin n, ‖τ j‖ = 1) (m : ℕ) :
    (1 / ((n : ℝ) - 1)) * ((n : ℝ) / (((d + m - 1).choose m : ℕ) : ℝ) - 1) ≤
      offDiagMax (by have := dim_pos_of_unit_vectors hdn hτ; omega : 2 ≤ n)
        (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m)) := by
  have hd_pos : 0 < d := dim_pos_of_unit_vectors hdn hτ
  have hn2 : 2 ≤ n := by omega
  have hsum := classical_welch_sum_bound hdn hτ m
  have hprod :
      (∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m)) =
        ∑ p : Fin n × Fin n, ‖inner ℂ (τ p.1) (τ p.2)‖ ^ (2 * m) :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ ‖inner ℂ (τ p.1) (τ p.2)‖ ^ (2 * m))).symm
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin n × Fin n ↦ p.1 = p.2)] at hsum
  have hdiag :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
        ‖inner ℂ (τ p.1) (τ p.2)‖ ^ (2 * m)) = (n : ℝ) := by
    have hbij :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
          ‖inner ℂ (τ p.1) (τ p.2)‖ ^ (2 * m)) =
          ∑ j : Fin n, ‖inner ℂ (τ j) (τ j)‖ ^ (2 * m) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h12 ↦ Prod.ext h12
          ((Finset.mem_filter.mp hp₁).2.symm.trans (h12.trans (Finset.mem_filter.mp hp₂).2)))
        (fun j _ ↦ ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2])
    rw [hbij]
    have hself : ∀ j : Fin n, ‖inner ℂ (τ j) (τ j)‖ = 1 := fun j ↦ by
      rw [inner_self_eq_norm_sq_to_K, hτ j]
      simp
    simp only [hself, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  set M := offDiagMax hn2 (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m))
  have hoff_card :
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card = n * (n - 1) := by
    have htot := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n)))
      (p := fun p : Fin n × Fin n ↦ p.1 = p.2) (fun _ ↦ (1 : ℕ))
    have hdiag_card : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)).card = n := by
      trans (Finset.univ : Finset (Fin n)).card
      · refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h12 ↦ Prod.ext h12
            ((Finset.mem_filter.mp hp₁).2.symm.trans (h12.trans (Finset.mem_filter.mp hp₂).2)))
          (fun j _ ↦ ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      · simp
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hdiag_card] at htot
    have hmul : n + n * (n - 1) = n * n := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.mul_succ]; ring
    linarith
  have hoff_le :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        ‖inner ℂ (τ p.1) (τ p.2)‖ ^ (2 * m)) ≤ (n : ℝ) * ((n : ℝ) - 1) * M := by
    refine (Finset.sum_le_sum fun p hp ↦
      le_offDiagMax hn2 (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m))
        (Finset.mem_filter.mp hp).2).trans_eq ?_
    rw [Finset.sum_const, hoff_card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
  rw [hdiag] at hsum
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have h1 : (n : ℝ) * ((n : ℝ) / (((d + m - 1).choose m : ℕ) : ℝ) - 1) =
      ((n : ℝ) ^ 2) / (((d + m - 1).choose m : ℕ) : ℝ) - (n : ℝ) := by ring
  have h2 : (n : ℝ) * ((n : ℝ) / (((d + m - 1).choose m : ℕ) : ℝ) - 1) ≤
      (n : ℝ) * (((n : ℝ) - 1) * M) := by linarith
  have h3 : (n : ℝ) / (((d + m - 1).choose m : ℕ) : ℝ) - 1 ≤ ((n : ℝ) - 1) * M :=
    le_of_mul_le_mul_left h2 hn_pos
  calc
    (1 / ((n : ℝ) - 1)) * ((n : ℝ) / (((d + m - 1).choose m : ℕ) : ℝ) - 1) ≤
        (1 / ((n : ℝ) - 1)) * (((n : ℝ) - 1) * M) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = M := by field_simp [hn1_pos.ne']

/-- **Classical First-Order Welch Off-Diagonal Bound (Theorem 1.1, Part 4)**:
for $n > d$ and unit vectors $\tau_1, \dots, \tau_n \in \mathbb{C}^d$,
$\max_{1 \le j,k \le n, j \neq k} |\langle \tau_j, \tau_k \rangle|^2 \ge \frac{n-d}{d(n-1)}$. -/
theorem classical_welch_first_order_bound {d n : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j : Fin n, ‖τ j‖ = 1) :
    ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤
      offDiagMax (by have := dim_pos_of_unit_vectors hdn hτ; omega : 2 ≤ n)
        (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ 2) := by
  have hd_pos_nat : 0 < d := dim_pos_of_unit_vectors hdn hτ
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos_nat
  have hn2 : 2 ≤ n := by omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have h := classical_welch_higher_order_bound hdn hτ 1
  simp only [Nat.add_sub_cancel, Nat.choose_one_right, mul_one] at h
  refine h.trans_eq' ?_
  field_simp [hd_pos.ne', hn1_pos.ne']

end ClassicalWelch

/-! ### 3. Gerzon's Bound and Classical Frame Lower Bounds (Definition 3.3 & Theorem 3.4) -/

section GerzonAndClassicalBounds

/-- **Gerzon's bound** $\mathcal{Z}(d, \mathbb{K})$ (`WELCH.tex:246-255`):
$d^2$ when $\mathbb{K} = \mathbb{C}$ ($\dim_{\mathbb{R}} \mathbb{K} = 2$) and
$d(d+1)/2$ when $\mathbb{K} = \mathbb{R}$ ($\dim_{\mathbb{R}} \mathbb{K} = 1$). -/
noncomputable def gerzonBound (K : Type*) [RCLike K] (d : ℕ) : ℕ :=
  if Module.finrank ℝ K = 1 then d * (d + 1) / 2 else d ^ 2

/-- Definitional unfolding of `gerzonBound`. -/
theorem gerzonBound_def (K : Type*) [RCLike K] (d : ℕ) :
    gerzonBound K d = if Module.finrank ℝ K = 1 then d * (d + 1) / 2 else d ^ 2 := rfl

/-- Specialization of `gerzonBound` to $\mathbb{R}$: $\mathcal{Z}(d, \mathbb{R}) = d(d+1)/2$. -/
@[simp]
theorem gerzonBound_real (d : ℕ) : gerzonBound ℝ d = d * (d + 1) / 2 := by
  simp [gerzonBound]

/-- Specialization of `gerzonBound` to $\mathbb{C}$: $\mathcal{Z}(d, \mathbb{C}) = d^2$. -/
@[simp]
theorem gerzonBound_complex (d : ℕ) : gerzonBound ℂ d = d ^ 2 := by
  have hne : Module.finrank ℝ ℂ ≠ 1 := by
    have hli : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hre := congrArg Complex.re hg
      have him := congrArg Complex.im hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.add_im, Complex.mul_im, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero,
        zero_add, Complex.zero_re, Complex.zero_im] at hre him
      fin_cases i <;> assumption
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  simp [gerzonBound, hne]

/-- The Bukh–Cox lower bound formula (`WELCH.tex:261`) for $m = \dim_{\mathbb{R}}(\mathbb{K})/2$
and $z = \mathcal{Z}(n - d, \mathbb{K})$. -/
noncomputable def bukhCoxLowerBound (m : ℝ) (d n z : ℕ) : ℝ :=
  (z : ℝ) / ((n : ℝ) * (1 + m * ((n : ℝ) - (d : ℝ) - 1) *
    Real.sqrt (m⁻¹ + (n : ℝ) - (d : ℝ))) - (z : ℝ))

/-- Definitional unfolding of `bukhCoxLowerBound`. -/
theorem bukhCoxLowerBound_def (m : ℝ) (d n z : ℕ) :
    bukhCoxLowerBound m d n z =
      (z : ℝ) / ((n : ℝ) * (1 + m * ((n : ℝ) - (d : ℝ) - 1) *
        Real.sqrt (m⁻¹ + (n : ℝ) - (d : ℝ))) - (z : ℝ)) := rfl

/-- The Levenstein lower bound formula (`WELCH.tex:269`) for
$m = \dim_{\mathbb{R}}(\mathbb{K})/2$. -/
noncomputable def levensteinLowerBound (m : ℝ) (d n : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
    (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1)))

/-- Definitional unfolding of `levensteinLowerBound`. -/
theorem levensteinLowerBound_def (m : ℝ) (d n : ℕ) :
    levensteinLowerBound m d n =
      Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
        (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1))) := rfl

/-- The exponential lower bound formula (`WELCH.tex:273`). -/
noncomputable def exponentialLowerBound (d n : ℕ) : ℝ :=
  1 - 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1))

/-- Definitional unfolding of `exponentialLowerBound`. -/
theorem exponentialLowerBound_def (d n : ℕ) :
    exponentialLowerBound d n = 1 - 2 * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := rfl

/-- For $d \ge 1$ and $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, Gerzon's bound satisfies
$1 \le \mathcal{Z}(d, \mathbb{K})$. -/
theorem one_le_gerzonBound (K : Type*) [RCLike K] {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ gerzonBound K d := by
  rw [gerzonBound_def]
  rcases d with _ | d
  · omega
  · split_ifs
    · have : 2 ≤ (d + 1) * (d + 1 + 1) := by nlinarith
      omega
    · nlinarith

end GerzonAndClassicalBounds

end Papers.arxiv_2210_07062
