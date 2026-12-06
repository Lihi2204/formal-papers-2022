module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.NonAssociative.Leibniz.TripleRepresentation
public import PaperLib.Algebra.Lie.Frobenius.Deformation
public import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Formal Power Series Base-Change Carriers for Leibniz Triple Systems

Formal power series infrastructure `V[[t]]` over `R⟦X⟧` for Section 5.1 of
*Deformations of relative Rota-Baxter operators on Leibniz Triple Systems* (`arXiv:2210.04589v1`),
rebased onto `FormalSeriesModule`:

- **Antidiagonal reindexing helpers**: `sum_antidiagonal_swap_fn`,
  `sum_antidiagonal_assoc_right`, `sum_antidiagonal_assoc_left`, `sum4_interchange`,
  `sum6_split_triple`.
- **Formal-series module helpers**: `inl_add`, `inl_smul_C`, `coeff_C_smul`,
  `coeff_X_pow_smul`, `eq_X_smul_shift_of_coeff_zero`, `coeff_trilinear_eq_zero_of_inl`,
  `coeff_seriesLinearMap_of_vanish`, `coeff_seriesLinearMap_comp`.
- **Base-change formal-series constructions**: `liftTri`, `formalLTS`, `formalRep`, and
  `extendFormal` (aliasing `FormalSeriesModule.seriesLinearMap`), together with coefficient
  vanishing and representation projection formulas.

## Main declarations

- `Papers.arxiv_2210_04589.liftTri`, `Papers.arxiv_2210_04589.coeff_liftTri`,
  `Papers.arxiv_2210_04589.formalLTS`, `Papers.arxiv_2210_04589.formalRep`,
  `Papers.arxiv_2210_04589.extendFormal`.

## Source correspondence

- `main.tex`, Section 5.1, Eqs. (5.3)–(5.5):
  `FormalSeriesModule`, `formalLTS`, `formalRep`, `extendFormal`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2210_04589

open LeibnizTriple hiding Algebra
open LeibnizTriple.Algebra Finset
open scoped PowerSeries Pointwise

/-! ### Antidiagonal reindexing helpers -/

section Antidiagonal

/-- Swap indices in an antidiagonal sum `∑_{i+j=n} f i j = ∑_{i+j=n} f j i`. -/
theorem sum_antidiagonal_swap_fn {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    (∑ x ∈ antidiagonal n, f x.1 x.2) = ∑ x ∈ antidiagonal n, f x.2 x.1 :=
  (Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun x : ℕ × ℕ ↦ f x.1 x.2)).symm

/-- Reassociate a double antidiagonal sum `((a + b) + c = n) ↔ (a + (b + c) = n)`. -/
theorem sum_antidiagonal_assoc_right {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, f y.1 y.2 x.2) =
      ∑ x ∈ antidiagonal n, ∑ z ∈ antidiagonal x.2, f x.1 z.1 z.2 :=
  Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n f

/-- Left-reassociate a double antidiagonal sum `(a + (b + c) = n) ↔ ((a + b) + c = n)`. -/
theorem sum_antidiagonal_assoc_left {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ x ∈ antidiagonal n, ∑ z ∈ antidiagonal x.2, f x.1 z.1 z.2) =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, f y.1 y.2 x.2 :=
  (Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n f).symm

/-- Four-variable middle-swap helper for nested antidiagonal sums. -/
theorem sum4_interchange {M : Type*} [AddCommMonoid M]
    (h : ℕ → ℕ → ℕ → ℕ → M) (m : ℕ) :
    (∑ y ∈ antidiagonal m, ∑ p ∈ antidiagonal y.1, ∑ q ∈ antidiagonal y.2, h p.1 p.2 q.1 q.2) =
      ∑ ab ∈ antidiagonal m, ∑ ij ∈ antidiagonal ab.1, ∑ pq ∈ antidiagonal ab.2,
        h ij.1 pq.1 ij.2 pq.2 := by
  rw [sum_antidiagonal_assoc_right (fun a b y2 ↦ ∑ q ∈ antidiagonal y2, h a b q.1 q.2) m]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
    (sum_antidiagonal_assoc_left (fun a c bd ↦ ∑ pq ∈ antidiagonal bd, h a pq.1 c pq.2) m)
  rw [sum_antidiagonal_assoc_left (fun b c d ↦ h x.1 b c d) x.2]
  rw [Finset.sum_congr rfl fun u _ ↦ sum_antidiagonal_swap_fn (fun b c ↦ h x.1 b c u.2) u.1]
  exact sum_antidiagonal_assoc_right (fun c b d ↦ h x.1 b c d) x.2

/-- Six-variable triple convolution decomposition for `(s + u + w) + (a + b + c) = n`. -/
theorem sum6_split_triple {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1,
        ∑ p ∈ antidiagonal y.1, ∑ q ∈ antidiagonal y.2, ∑ r ∈ antidiagonal x.2,
          g p.1 q.1 r.1 p.2 q.2 r.2) =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, ∑ z ∈ antidiagonal y.1,
        ∑ u ∈ antidiagonal x.2, ∑ v ∈ antidiagonal u.1,
          g v.1 v.2 u.2 z.1 z.2 y.2 := by
  have h1 :
      (∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1,
          ∑ p ∈ antidiagonal y.1, ∑ q ∈ antidiagonal y.2, ∑ r ∈ antidiagonal x.2,
            g p.1 q.1 r.1 p.2 q.2 r.2) =
        ∑ w ∈ antidiagonal n, ∑ p ∈ antidiagonal w.1, ∑ r ∈ antidiagonal w.2,
          ∑ v ∈ antidiagonal p.1, ∑ z ∈ antidiagonal p.2,
            g v.1 v.2 r.1 z.1 z.2 r.2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum4_interchange (fun a s b u ↦ ∑ r ∈ antidiagonal x.2, g a b r.1 s u r.2) x.1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have h2 :
      (∑ w ∈ antidiagonal n, ∑ p ∈ antidiagonal w.1, ∑ r ∈ antidiagonal w.2,
          ∑ v ∈ antidiagonal p.1, ∑ z ∈ antidiagonal p.2,
            g v.1 v.2 r.1 z.1 z.2 r.2) =
        ∑ x ∈ antidiagonal n, ∑ u ∈ antidiagonal x.1, ∑ y ∈ antidiagonal x.2,
          ∑ v ∈ antidiagonal u.1, ∑ z ∈ antidiagonal y.1,
            g v.1 v.2 u.2 z.1 z.2 y.2 :=
    sum4_interchange
      (fun ab su c w' ↦ ∑ v ∈ antidiagonal ab, ∑ z ∈ antidiagonal su,
        g v.1 v.2 c z.1 z.2 w') n
  refine h1.trans (h2.trans ?_)
  rw [sum_antidiagonal_swap_fn
    (fun abc suw ↦ ∑ u ∈ antidiagonal abc, ∑ y ∈ antidiagonal suw,
      ∑ v ∈ antidiagonal u.1, ∑ z ∈ antidiagonal y.1, g v.1 v.2 u.2 z.1 z.2 y.2) n]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

end Antidiagonal

/-! ### `FormalSeriesModule` helper lemmas -/

section FormalSeriesHelpers

variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Additivity of the constant-term embedding `FormalSeriesModule.inl`. -/
theorem inl_add (a b : A) :
    FormalSeriesModule.inl (R := R) (a + b) =
      FormalSeriesModule.inl a + FormalSeriesModule.inl b :=
  map_add FormalSeriesModule.inl a b

/-- Scalar compatibility between `R`-scaling and `PowerSeries.C` scaling on `inl`. -/
theorem inl_smul_C (c : R) (a : A) :
    FormalSeriesModule.inl (R := R) (c • a) =
      PowerSeries.C c • FormalSeriesModule.inl a := by
  rw [map_smul, ← IsScalarTower.algebraMap_smul R⟦X⟧ c, PowerSeries.algebraMap_eq]

/-- Coefficient of scalar multiplication by a constant power series `PowerSeries.C c`. -/
theorem coeff_C_smul (c : R) (f : FormalSeriesModule R A) (n : ℕ) :
    (PowerSeries.C c • f).coeff n = c • f.coeff n := by
  rw [← PowerSeries.algebraMap_eq, IsScalarTower.algebraMap_smul,
    FormalSeriesModule.coeff_smul_base]

/-- Coefficient of scalar multiplication by `X ^ k` in `FormalSeriesModule R A`. -/
theorem coeff_X_pow_smul (k : ℕ) (f : FormalSeriesModule R A) (n : ℕ) :
    (((PowerSeries.X : R⟦X⟧) ^ k) • f).coeff n = if k ≤ n then f.coeff (n - k) else 0 := by
  rw [FormalSeriesModule.coeff_smul]
  split_ifs with hk
  · refine (Finset.sum_eq_single_of_mem (k, n - k)
      (HasAntidiagonal.mem_antidiagonal.mpr (by omega)) ?_).trans
      (by simp [PowerSeries.coeff_X_pow])
    rintro ⟨i, j⟩ hij hne
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have hi : i ≠ k := fun h0 ↦ hne (Prod.ext h0 (by omega))
    simp [PowerSeries.coeff_X_pow, hi]
  · refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have hi : i ≠ k := by omega
    simp [PowerSeries.coeff_X_pow, hi]

/-- A formal series with vanishing constant term factors as `X` times the shifted series. -/
theorem eq_X_smul_shift_of_coeff_zero {g : FormalSeriesModule R A} (hg0 : g.coeff 0 = 0) :
    g = (PowerSeries.X : R⟦X⟧) • (⟨fun k ↦ g.coeff (k + 1)⟩ : FormalSeriesModule R A) := by
  ext k
  have h1 := coeff_X_pow_smul (R := R) 1 ⟨fun j ↦ g.coeff (j + 1)⟩ k
  rw [pow_one] at h1
  rw [h1]
  cases k with
  | zero => simpa using hg0
  | succ m => simp

private theorem formalSeriesModule_split_trunc (a : FormalSeriesModule R A) (s : ℕ) :
    a = FormalSeriesModule.trunc s a +
      ((PowerSeries.X : R⟦X⟧) ^ (s + 1)) •
        (⟨fun m ↦ a.coeff (m + (s + 1))⟩ : FormalSeriesModule R A) := by
  ext n
  rw [FormalSeriesModule.coeff_add, coeff_X_pow_smul]
  by_cases hn : n ≤ s
  · rw [FormalSeriesModule.coeff_trunc_of_le hn, ite_eq_right_iff.mpr (by omega), add_zero]
  · have hns : s + 1 ≤ n := by omega
    have htr : (FormalSeriesModule.trunc s a).coeff n = 0 := by
      rw [FormalSeriesModule.trunc_def, FormalSeriesModule.coeff_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [FormalSeriesModule.coeff_smul_inl, PowerSeries.coeff_X_pow]
      have hnk : n ≠ k := by rw [Finset.mem_range] at hk; omega
      simp [hnk]
    rw [htr, zero_add, ite_eq_left_iff.mpr (fun h ↦ (h hns).elim)]
    exact congrArg a.coeff (Nat.sub_add_cancel hns).symm

/-- Any `R⟦X⟧`-trilinear map vanishing up to degree `s` on triples of constant series vanishes
at degree `s` on arbitrary formal series. -/
theorem coeff_trilinear_eq_zero_of_inl {C D : Type*}
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (Φ : FormalSeriesModule R A →ₗ[R⟦X⟧] FormalSeriesModule R B →ₗ[R⟦X⟧]
      FormalSeriesModule R C →ₗ[R⟦X⟧] FormalSeriesModule R D)
    {s : ℕ}
    (hconst : ∀ (u : A) (v : B) (w : C) (k : ℕ), k ≤ s →
      (Φ (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
        (FormalSeriesModule.inl (R := R) w)).coeff k = 0)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) (c : FormalSeriesModule R C) :
    (Φ a b c).coeff s = 0 := by
  have hrem : ∀ (f : FormalSeriesModule R D),
      (((PowerSeries.X : R⟦X⟧) ^ (s + 1)) • f).coeff s = 0 := fun f ↦ by
    rw [coeff_X_pow_smul, ite_eq_right_iff.mpr (by omega)]
  have h1 : (Φ a b c).coeff s = (Φ (FormalSeriesModule.trunc s a) b c).coeff s := by
    conv_lhs => rw [formalSeriesModule_split_trunc a s]
    simp [FormalSeriesModule.coeff_add, hrem]
  have h2 : (Φ (FormalSeriesModule.trunc s a) b c).coeff s =
      (Φ (FormalSeriesModule.trunc s a) (FormalSeriesModule.trunc s b) c).coeff s := by
    conv_lhs => rw [formalSeriesModule_split_trunc b s]
    simp [FormalSeriesModule.coeff_add, hrem]
  have h3 : (Φ (FormalSeriesModule.trunc s a) (FormalSeriesModule.trunc s b) c).coeff s =
      (Φ (FormalSeriesModule.trunc s a) (FormalSeriesModule.trunc s b)
        (FormalSeriesModule.trunc s c)).coeff s := by
    conv_lhs => rw [formalSeriesModule_split_trunc c s]
    simp [FormalSeriesModule.coeff_add, hrem]
  rw [h1, h2, h3]
  simp only [FormalSeriesModule.trunc_def, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, FormalSeriesModule.coeff_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [coeff_X_pow_smul]
  split_ifs with hk'
  · rw [FormalSeriesModule.coeff_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [coeff_X_pow_smul]
    split_ifs with hj'
    · rw [FormalSeriesModule.coeff_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [coeff_X_pow_smul]
      split_ifs with hi'
      · exact hconst _ _ _ _ (by omega)
      · rfl
    · rfl
  · rfl

/-- Coefficient `(n + 1)` of `FormalSeriesModule.seriesLinearMap` when `f` vanishes through
degree `n`. -/
theorem coeff_seriesLinearMap_of_vanish (Tseq : ℕ → (A →ₗ[R] B)) (n : ℕ)
    (f : FormalSeriesModule R A) (hf : ∀ k ≤ n, f.coeff k = 0) :
    (FormalSeriesModule.seriesLinearMap Tseq f).coeff (n + 1) = Tseq 0 (f.coeff (n + 1)) := by
  rw [FormalSeriesModule.coeff_seriesLinearMap]
  refine Finset.sum_eq_single_of_mem (0, n + 1)
    (HasAntidiagonal.mem_antidiagonal.mpr (zero_add (n + 1))) fun ⟨i, j⟩ hij hne ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  have hj : j ≤ n := by by_contra hlt; exact hne (Prod.ext (by omega) (by omega))
  simp [hf j hj]

/-- Coefficient formula for the composition of two `FormalSeriesModule.seriesLinearMap`s on a
constant series `FormalSeriesModule.inl v`. -/
theorem coeff_seriesLinearMap_comp {C : Type*} [AddCommGroup C] [Module R C]
    (S : ℕ → (B →ₗ[R] C)) (T : ℕ → (A →ₗ[R] B)) (v : A) (n : ℕ) :
    (FormalSeriesModule.seriesLinearMap S
        (FormalSeriesModule.seriesLinearMap T (FormalSeriesModule.inl (R := R) v))).coeff n =
      ∑ x ∈ antidiagonal n, S x.1 (T x.2 v) := by
  rw [FormalSeriesModule.coeff_seriesLinearMap]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [FormalSeriesModule.coeff_seriesLinearMap_inl]

end FormalSeriesHelpers

/-! ### Base-change `liftTri`, `formalLTS`, `formalRep`, and `extendFormal` -/

section BaseChange

variable {R : Type u} [CommRing R]

private noncomputable def tripleConv {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (f : FormalSeriesModule R A)
    (g : FormalSeriesModule R B) (h : FormalSeriesModule R C) :
    FormalSeriesModule R D :=
  ⟨fun n ↦ ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1,
    F (f.coeff y.1) (g.coeff y.2) (h.coeff x.2)⟩

private theorem sum_four_assoc_smul {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, ∑ z ∈ antidiagonal y.1, g z.1 z.2 y.2 x.2) =
      ∑ w ∈ antidiagonal n, ∑ u ∈ antidiagonal w.2, ∑ v ∈ antidiagonal u.1,
        g w.1 v.1 v.2 u.2 := by
  rw [Finset.sum_congr rfl fun x _ ↦
    sum_antidiagonal_assoc_right (fun a b c ↦ g a b c x.2) x.1]
  exact sum_antidiagonal_assoc_right (fun a b c ↦ ∑ s ∈ antidiagonal b, g a s.1 s.2 c) n

private theorem tripleConv_smul_left {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (p : R⟦X⟧)
    (f : FormalSeriesModule R A) (g : FormalSeriesModule R B) (h : FormalSeriesModule R C) :
    tripleConv F (p • f) g h = p • tripleConv F f g h := by
  ext n
  simp only [tripleConv, FormalSeriesModule.coeff_smul, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, Finset.smul_sum]
  exact sum_four_assoc_smul
    (fun a b c d ↦ (PowerSeries.coeff a p) • F (f.coeff b) (g.coeff c) (h.coeff d)) n

private theorem tripleConv_smul_mid {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (p : R⟦X⟧)
    (f : FormalSeriesModule R A) (g : FormalSeriesModule R B) (h : FormalSeriesModule R C) :
    tripleConv F f (p • g) h = p • tripleConv F f g h := by
  ext n
  simp only [tripleConv, FormalSeriesModule.coeff_smul, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, Finset.smul_sum]
  have hswap1 :
      (∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, ∑ z ∈ antidiagonal y.2,
          (PowerSeries.coeff z.1 p) • F (f.coeff y.1) (g.coeff z.2) (h.coeff x.2)) =
        ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, ∑ z ∈ antidiagonal y.1,
          (PowerSeries.coeff z.1 p) • F (f.coeff z.2) (g.coeff y.2) (h.coeff x.2) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_antidiagonal_assoc_left
      (fun a b c ↦ (PowerSeries.coeff b p) • F (f.coeff a) (g.coeff c) (h.coeff x.2)) x.1]
    exact Finset.sum_congr rfl fun y _ ↦ sum_antidiagonal_swap_fn (fun a b ↦
      (PowerSeries.coeff b p) • F (f.coeff a) (g.coeff y.2) (h.coeff x.2)) y.1
  rw [hswap1]
  exact sum_four_assoc_smul
    (fun a b c d ↦ (PowerSeries.coeff a p) • F (f.coeff b) (g.coeff c) (h.coeff d)) n

private theorem tripleConv_smul_right {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (p : R⟦X⟧)
    (f : FormalSeriesModule R A) (g : FormalSeriesModule R B) (h : FormalSeriesModule R C) :
    tripleConv F f g (p • h) = p • tripleConv F f g h := by
  ext n
  simp only [tripleConv, FormalSeriesModule.coeff_smul, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  rw [sum_antidiagonal_swap_fn (fun a b ↦ ∑ z ∈ antidiagonal b, ∑ y ∈ antidiagonal a,
    (PowerSeries.coeff z.1 p) • F (f.coeff y.1) (g.coeff y.2) (h.coeff z.2)) n]
  rw [sum_antidiagonal_assoc_right (fun i k c ↦ ∑ y ∈ antidiagonal c,
    (PowerSeries.coeff i p) • F (f.coeff y.1) (g.coeff y.2) (h.coeff k)) n]
  exact Finset.sum_congr rfl fun w _ ↦ sum_antidiagonal_swap_fn (fun c k ↦
    ∑ y ∈ antidiagonal k, (PowerSeries.coeff w.1 p) •
      F (f.coeff y.1) (g.coeff y.2) (h.coeff c)) w.2

/-- Promote any `R`-trilinear map `F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D` to an `R⟦X⟧`-trilinear map on
`FormalSeriesModule` via triple Cauchy convolution. -/
noncomputable def liftTri {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) :
    FormalSeriesModule R A →ₗ[R⟦X⟧] FormalSeriesModule R B →ₗ[R⟦X⟧]
      FormalSeriesModule R C →ₗ[R⟦X⟧] FormalSeriesModule R D where
  toFun f :=
    { toFun := fun g ↦
        { toFun := fun h ↦ tripleConv F f g h
          map_add' := fun h₁ h₂ ↦ by
            ext n; simp [tripleConv, map_add, Finset.sum_add_distrib]
          map_smul' := fun p h ↦ tripleConv_smul_right F p f g h }
      map_add' := fun g₁ g₂ ↦ LinearMap.ext fun h ↦ by
        ext n; simp [tripleConv, map_add, Finset.sum_add_distrib]
      map_smul' := fun p g ↦ LinearMap.ext fun h ↦ tripleConv_smul_mid F p f g h }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ LinearMap.ext fun h ↦ by
    ext n; simp [tripleConv, map_add, Finset.sum_add_distrib]
  map_smul' p f := LinearMap.ext fun g ↦ LinearMap.ext fun h ↦
    tripleConv_smul_left F p f g h

@[simp]
theorem coeff_liftTri {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (f : FormalSeriesModule R A)
    (g : FormalSeriesModule R B) (h : FormalSeriesModule R C) (n : ℕ) :
    (liftTri F f g h).coeff n =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1,
        F (f.coeff y.1) (g.coeff y.2) (h.coeff x.2) := by
  rfl

/-- Degree-`(n + 1)` evaluation of `liftTri` when the right factor vanishes through degree `n`. -/
theorem coeff_liftTri_of_vanish_right {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) (c : FormalSeriesModule R C)
    (hc : ∀ k ≤ n, c.coeff k = 0) :
    (liftTri F a b c).coeff (n + 1) = F (a.coeff 0) (b.coeff 0) (c.coeff (n + 1)) := by
  rw [coeff_liftTri]
  refine (Finset.sum_eq_single_of_mem (0, n + 1)
    (HasAntidiagonal.mem_antidiagonal.mpr (zero_add (n + 1))) fun ⟨i, j⟩ hij hne ↦ ?_).trans
    (by simp)
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  have hj : j ≤ n := by by_contra hlt; exact hne (Prod.ext (by omega) (by omega))
  simp [hc j hj]

/-- Degree-`(n + 1)` evaluation of `liftTri` when the middle factor vanishes through degree `n`. -/
theorem coeff_liftTri_of_vanish_mid {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) (c : FormalSeriesModule R C)
    (hb : ∀ k ≤ n, b.coeff k = 0) :
    (liftTri F a b c).coeff (n + 1) = F (a.coeff 0) (b.coeff (n + 1)) (c.coeff 0) := by
  rw [coeff_liftTri]
  refine (Finset.sum_eq_single_of_mem (n + 1, 0)
    (HasAntidiagonal.mem_antidiagonal.mpr (add_zero (n + 1))) ?_).trans ?_
  · rintro ⟨i, j⟩ hij hne
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hy
    have hj_pos : 0 < j := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
    simp [hb y.2 (by omega)]
  · refine Finset.sum_eq_single_of_mem (0, n + 1)
      (HasAntidiagonal.mem_antidiagonal.mpr (zero_add (n + 1))) fun ⟨i, j⟩ hij hne ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have hj : j ≤ n := by by_contra hlt; exact hne (Prod.ext (by omega) (by omega))
    simp [hb j hj]

/-- Degree-`(n + 1)` evaluation of `liftTri` when the left factor vanishes through degree `n`. -/
theorem coeff_liftTri_of_vanish_left {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) (c : FormalSeriesModule R C)
    (ha : ∀ k ≤ n, a.coeff k = 0) :
    (liftTri F a b c).coeff (n + 1) = F (a.coeff (n + 1)) (b.coeff 0) (c.coeff 0) := by
  rw [coeff_liftTri]
  refine (Finset.sum_eq_single_of_mem (n + 1, 0)
    (HasAntidiagonal.mem_antidiagonal.mpr (add_zero (n + 1))) ?_).trans ?_
  · rintro ⟨i, j⟩ hij hne
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hy
    have hj_pos : 0 < j := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
    simp [ha y.1 (by omega)]
  · refine Finset.sum_eq_single_of_mem (n + 1, 0)
      (HasAntidiagonal.mem_antidiagonal.mpr (add_zero (n + 1))) fun ⟨i, j⟩ hij hne ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have hi : i ≤ n := by by_contra hlt; exact hne (Prod.ext (by omega) (by omega))
    simp [ha i hi]

private theorem sum5_swap34 {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, ∑ r ∈ antidiagonal q.1,
        ∑ s ∈ antidiagonal r.1, f s.1 s.2 r.2 q.2 p.2) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, ∑ r ∈ antidiagonal q.1,
        ∑ s ∈ antidiagonal r.1, f s.1 s.2 q.2 r.2 p.2 := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_antidiagonal_assoc_right (fun ab c d ↦ ∑ s ∈ antidiagonal ab, f s.1 s.2 c d p.2) p.1]
  rw [Finset.sum_congr rfl fun ab _ ↦
    sum_antidiagonal_swap_fn (fun c d ↦ ∑ s ∈ antidiagonal ab.1, f s.1 s.2 c d p.2) ab.2]
  exact sum_antidiagonal_assoc_left (fun ab d c ↦ ∑ s ∈ antidiagonal ab, f s.1 s.2 c d p.2) p.1

private theorem sum5_swap45 {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, ∑ r ∈ antidiagonal q.1,
        ∑ s ∈ antidiagonal r.1, f s.1 s.2 r.2 q.2 p.2) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, ∑ r ∈ antidiagonal q.1,
        ∑ s ∈ antidiagonal r.1, f s.1 s.2 r.2 p.2 q.2 := by
  rw [sum_antidiagonal_assoc_right
    (fun abc d e ↦ ∑ r ∈ antidiagonal abc, ∑ s ∈ antidiagonal r.1, f s.1 s.2 r.2 d e) n]
  rw [Finset.sum_congr rfl fun abc _ ↦ sum_antidiagonal_swap_fn
    (fun d e ↦ ∑ r ∈ antidiagonal abc.1, ∑ s ∈ antidiagonal r.1, f s.1 s.2 r.2 d e) abc.2]
  exact sum_antidiagonal_assoc_left
    (fun abc e d ↦ ∑ r ∈ antidiagonal abc, ∑ s ∈ antidiagonal r.1, f s.1 s.2 r.2 d e) n

private theorem sum5_swap23 {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, ∑ r ∈ antidiagonal q.1,
        ∑ s ∈ antidiagonal r.1, f s.1 s.2 r.2 q.2 p.2) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, ∑ r ∈ antidiagonal q.1,
        ∑ s ∈ antidiagonal r.1, f s.1 r.2 s.2 q.2 p.2 := by
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [sum_antidiagonal_assoc_right (fun a b c ↦ f a b c q.2 p.2) q.1]
  rw [Finset.sum_congr rfl fun a _ ↦
    sum_antidiagonal_swap_fn (fun b c ↦ f a.1 b c q.2 p.2) a.2]
  exact sum_antidiagonal_assoc_left (fun a c b ↦ f a b c q.2 p.2) q.1

private theorem coeff_nested_right {A B C D E W X : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
    (F : A →ₗ[R] B →ₗ[R] W →ₗ[R] X) (G : C →ₗ[R] D →ₗ[R] E →ₗ[R] W)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) (c : FormalSeriesModule R C)
    (d : FormalSeriesModule R D) (e : FormalSeriesModule R E) (n : ℕ) :
    (liftTri F a b (liftTri G c d e)).coeff n =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, ∑ r ∈ antidiagonal q.1,
        ∑ s ∈ antidiagonal r.1,
        F (a.coeff s.1) (b.coeff s.2) (G (c.coeff r.2) (d.coeff q.2) (e.coeff p.2)) := by
  simp only [coeff_liftTri, map_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)]
  rw [sum_antidiagonal_assoc_left (fun ab cd i5 ↦ ∑ w ∈ antidiagonal cd,
    ∑ y ∈ antidiagonal ab, F (a.coeff y.1) (b.coeff y.2)
      (G (c.coeff w.1) (d.coeff w.2) (e.coeff i5))) n]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact sum_antidiagonal_assoc_left (fun ab c' d' ↦ ∑ y ∈ antidiagonal ab,
    F (a.coeff y.1) (b.coeff y.2) (G (c.coeff c') (d.coeff d') (e.coeff p.2))) p.1

private theorem coeff_nested_mid {A B C D E W X : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
    (F : A →ₗ[R] W →ₗ[R] E →ₗ[R] X) (G : B →ₗ[R] C →ₗ[R] D →ₗ[R] W)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) (c : FormalSeriesModule R C)
    (d : FormalSeriesModule R D) (e : FormalSeriesModule R E) (n : ℕ) :
    (liftTri F a (liftTri G b c d) e).coeff n =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, ∑ r ∈ antidiagonal q.1,
        ∑ s ∈ antidiagonal r.1,
        F (a.coeff s.1) (G (b.coeff s.2) (c.coeff r.2) (d.coeff q.2)) (e.coeff p.2) := by
  simp only [coeff_liftTri, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_antidiagonal_assoc_left (fun i1 bc i4 ↦ ∑ w ∈ antidiagonal bc,
    F (a.coeff i1) (G (b.coeff w.1) (c.coeff w.2) (d.coeff i4)) (e.coeff p.2)) p.1]
  exact Finset.sum_congr rfl fun q _ ↦ sum_antidiagonal_assoc_left (fun i1 i2 i3 ↦
    F (a.coeff i1) (G (b.coeff i2) (c.coeff i3) (d.coeff q.2)) (e.coeff p.2)) q.1

private theorem coeff_nested_left {A B C D E W X : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
    (F : W →ₗ[R] D →ₗ[R] E →ₗ[R] X) (G : A →ₗ[R] B →ₗ[R] C →ₗ[R] W)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) (c : FormalSeriesModule R C)
    (d : FormalSeriesModule R D) (e : FormalSeriesModule R E) (n : ℕ) :
    (liftTri F (liftTri G a b c) d e).coeff n =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, ∑ r ∈ antidiagonal q.1,
        ∑ s ∈ antidiagonal r.1,
        F (G (a.coeff s.1) (b.coeff s.2) (c.coeff r.2)) (d.coeff q.2) (e.coeff p.2) := by
  simp only [coeff_liftTri, map_sum, LinearMap.sum_apply]

/-- Base-change Leibniz triple system structure on `FormalSeriesModule R L` over `R⟦X⟧`. -/
noncomputable def formalLTS {L : Type v} [AddCommGroup L] [Module R L]
    (𝒯 : LeibnizTriple.Algebra R L) :
    LeibnizTriple.Algebra R⟦X⟧ (FormalSeriesModule R L) where
  triple := liftTri 𝒯.triple
  triple_right a b c d e := by
    ext n
    simp only [FormalSeriesModule.coeff_add, FormalSeriesModule.coeff_sub]
    rw [coeff_nested_right, coeff_nested_left, coeff_nested_left, coeff_nested_left,
      coeff_nested_left]
    rw [sum5_swap34 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (b.coeff i2) (d.coeff i3))
          (c.coeff i4) (e.coeff i5)) n,
      sum5_swap34 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (b.coeff i2) (e.coeff i3))
          (c.coeff i4) (d.coeff i5)) n,
      sum5_swap45 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (b.coeff i2) (e.coeff i4))
          (c.coeff i3) (d.coeff i5)) n,
      sum5_swap45 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (b.coeff i2) (e.coeff i3))
          (d.coeff i4) (c.coeff i5)) n,
      sum5_swap34 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (b.coeff i2) (e.coeff i3))
          (d.coeff i5) (c.coeff i4)) n,
      sum5_swap45 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (b.coeff i2) (e.coeff i4))
          (d.coeff i5) (c.coeff i3)) n]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    exact 𝒯.triple_right (a.coeff s.1) (b.coeff s.2) (c.coeff r.2) (d.coeff q.2) (e.coeff p.2)
  triple_mid a b c d e := by
    ext n
    simp only [FormalSeriesModule.coeff_add, FormalSeriesModule.coeff_sub]
    rw [coeff_nested_mid, coeff_nested_left, coeff_nested_left, coeff_nested_left,
      coeff_nested_left]
    rw [sum5_swap23 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (c.coeff i2) (b.coeff i3))
          (d.coeff i4) (e.coeff i5)) n,
      sum5_swap23 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (d.coeff i2) (b.coeff i3))
          (c.coeff i4) (e.coeff i5)) n,
      sum5_swap34 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (d.coeff i3) (b.coeff i2))
          (c.coeff i4) (e.coeff i5)) n,
      sum5_swap34 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (d.coeff i2) (c.coeff i3))
          (b.coeff i4) (e.coeff i5)) n,
      sum5_swap23 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (d.coeff i2) (c.coeff i4))
          (b.coeff i3) (e.coeff i5)) n,
      sum5_swap34 (fun i1 i2 i3 i4 i5 ↦
        𝒯.triple (𝒯.triple (a.coeff i1) (d.coeff i3) (c.coeff i4))
          (b.coeff i2) (e.coeff i5)) n]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    exact 𝒯.triple_mid (a.coeff s.1) (b.coeff s.2) (c.coeff r.2) (d.coeff q.2) (e.coeff p.2)

/-- Definitional equality `(formalLTS 𝒯).triple = liftTri 𝒯.triple`. -/
theorem formalLTS_triple_def {L : Type v} [AddCommGroup L] [Module R L]
    (𝒯 : LeibnizTriple.Algebra R L) :
    (formalLTS 𝒯).triple = liftTri 𝒯.triple := by
  rfl

@[simp]
theorem formalLTS_triple_coeff {L : Type v} [AddCommGroup L] [Module R L]
    (𝒯 : LeibnizTriple.Algebra R L) (a b c : FormalSeriesModule R L) (n : ℕ) :
    ((formalLTS 𝒯).triple a b c).coeff n =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1,
        𝒯.triple (a.coeff y.1) (b.coeff y.2) (c.coeff x.2) := by
  rfl

/-- Base-change representation of `formalLTS 𝒯` on `FormalSeriesModule R V` over `R⟦X⟧`. -/
noncomputable def formalRep {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) :
    (formalLTS 𝒯).Rep (FormalSeriesModule R V) :=
  let 𝒮 := formalLTS ρ.semidirect
  let pairTo : FormalSeriesModule R L × FormalSeriesModule R V →
      FormalSeriesModule R (L × V) :=
    fun p ↦ ⟨fun n ↦ (p.1.coeff n, p.2.coeff n)⟩
  let hbr : ∀ p q s : FormalSeriesModule R L × FormalSeriesModule R V,
      pairTo (semidirectTriple (formalLTS 𝒯) (liftTri ρ.l) (liftTri ρ.m) (liftTri ρ.r)
        p q s) =
      𝒮.triple (pairTo p) (pairTo q) (pairTo s) := by
    intro p q s
    ext n
    · dsimp only [pairTo]
      rw [semidirectTriple_fst, formalLTS_triple_coeff, formalLTS_triple_coeff]
      simp only [Prod.fst_sum, Rep.semidirect_triple_fst]
    · dsimp only [pairTo]
      rw [semidirectTriple_snd, FormalSeriesModule.coeff_add, FormalSeriesModule.coeff_add,
        coeff_liftTri, coeff_liftTri, coeff_liftTri, formalLTS_triple_coeff]
      simp only [Prod.snd_sum, Rep.semidirect_triple_snd, Finset.sum_add_distrib]
      congr 1
      · congr 1
        rw [sum_antidiagonal_assoc_right
          (fun i1 i3 i2 ↦ ρ.m (p.1.coeff i1) (s.1.coeff i3) (q.2.coeff i2)) n]
        rw [Finset.sum_congr rfl fun x _ ↦ sum_antidiagonal_swap_fn
          (fun i3 i2 ↦ ρ.m (p.1.coeff x.1) (s.1.coeff i3) (q.2.coeff i2)) x.2]
        exact sum_antidiagonal_assoc_left
          (fun i1 i2 i3 ↦ ρ.m (p.1.coeff i1) (s.1.coeff i3) (q.2.coeff i2)) n
      · rw [sum_antidiagonal_swap_fn (fun bc a ↦ ∑ y ∈ antidiagonal bc,
          ρ.r (q.1.coeff y.1) (s.1.coeff y.2) (p.2.coeff a)) n]
        exact sum_antidiagonal_assoc_left
          (fun i1 i2 i3 ↦ ρ.r (q.1.coeff i2) (s.1.coeff i3) (p.2.coeff i1)) n
  let hpinj : Function.Injective pairTo := fun p q hpq ↦ by
    ext n
    · exact congrArg Prod.fst (congrFun (congrArg FormalSeriesModule.coeff hpq) n)
    · exact congrArg Prod.snd (congrFun (congrArg FormalSeriesModule.coeff hpq) n)
  Rep.ofSemidirect (liftTri ρ.l) (liftTri ρ.m) (liftTri ρ.r)
    (fun a b c d e ↦ hpinj <| by
      simp only [hbr, show ∀ p q, pairTo (p + q) = pairTo p + pairTo q from fun _ _ ↦ rfl,
        show ∀ p q, pairTo (p - q) = pairTo p - pairTo q from fun _ _ ↦ rfl]
      exact 𝒮.triple_right (pairTo a) (pairTo b) (pairTo c) (pairTo d) (pairTo e))
    (fun a b c d e ↦ hpinj <| by
      simp only [hbr, show ∀ p q, pairTo (p + q) = pairTo p + pairTo q from fun _ _ ↦ rfl,
        show ∀ p q, pairTo (p - q) = pairTo p - pairTo q from fun _ _ ↦ rfl]
      exact 𝒮.triple_mid (pairTo a) (pairTo b) (pairTo c) (pairTo d) (pairTo e))

/-- Left action of `formalRep ρ` equals `liftTri ρ.l`. -/
theorem formalRep_l_eq_liftTri {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) :
    (formalRep ρ).l = liftTri ρ.l := by
  exact Rep.ofSemidirect_l _ _ _ _ _

/-- Middle action of `formalRep ρ` equals `liftTri ρ.m`. -/
theorem formalRep_m_eq_liftTri {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) :
    (formalRep ρ).m = liftTri ρ.m := by
  exact Rep.ofSemidirect_m _ _ _ _ _

/-- Right action of `formalRep ρ` equals `liftTri ρ.r`. -/
theorem formalRep_r_eq_liftTri {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) :
    (formalRep ρ).r = liftTri ρ.r := by
  exact Rep.ofSemidirect_r _ _ _ _ _

@[simp]
theorem formalRep_l_coeff {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (a b : FormalSeriesModule R L) (v : FormalSeriesModule R V) (n : ℕ) :
    ((formalRep ρ).l a b v).coeff n =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1,
        ρ.l (a.coeff y.1) (b.coeff y.2) (v.coeff x.2) := by
  rw [formalRep_l_eq_liftTri, coeff_liftTri]

@[simp]
theorem formalRep_m_coeff {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (a b : FormalSeriesModule R L) (v : FormalSeriesModule R V) (n : ℕ) :
    ((formalRep ρ).m a b v).coeff n =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1,
        ρ.m (a.coeff y.1) (b.coeff y.2) (v.coeff x.2) := by
  rw [formalRep_m_eq_liftTri, coeff_liftTri]

@[simp]
theorem formalRep_r_coeff {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (a b : FormalSeriesModule R L) (v : FormalSeriesModule R V) (n : ℕ) :
    ((formalRep ρ).r a b v).coeff n =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1,
        ρ.r (a.coeff y.1) (b.coeff y.2) (v.coeff x.2) := by
  rw [formalRep_r_eq_liftTri, coeff_liftTri]

/-- Extend a sequence `T : ℕ → (A →ₗ[R] B)` of `R`-linear maps to an `R⟦X⟧`-linear map
`FormalSeriesModule R A →ₗ[R⟦X⟧] FormalSeriesModule R B` via Cauchy convolution. -/
noncomputable abbrev extendFormal {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (T : ℕ → (A →ₗ[R] B)) :
    FormalSeriesModule R A →ₗ[R⟦X⟧] FormalSeriesModule R B :=
  FormalSeriesModule.seriesLinearMap T

/-- Coefficient formula for `extendFormal T v`. -/
theorem coeff_extendFormal {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (T : ℕ → (A →ₗ[R] B)) (v : FormalSeriesModule R A) (n : ℕ) :
    (extendFormal T v).coeff n = ∑ x ∈ antidiagonal n, T x.1 (v.coeff x.2) :=
  FormalSeriesModule.coeff_seriesLinearMap T v n

/-- Coefficient formula for `extendFormal T` evaluated on a constant series `inl v`. -/
theorem coeff_extendFormal_inl {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (T : ℕ → (A →ₗ[R] B)) (v : A) (n : ℕ) :
    (extendFormal T (FormalSeriesModule.inl (R := R) v)).coeff n = T n v :=
  FormalSeriesModule.coeff_seriesLinearMap_inl T v n

/-- Composition of formal series of linear maps on a constant series `inl v`. -/
theorem coeff_extendFormal_comp {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (S : ℕ → (B →ₗ[R] C)) (T : ℕ → (A →ₗ[R] B)) (v : A) (n : ℕ) :
    (extendFormal S (extendFormal T (FormalSeriesModule.inl (R := R) v))).coeff n =
      ∑ x ∈ antidiagonal n, S x.1 (T x.2 v) :=
  coeff_seriesLinearMap_comp S T v n

/-- Degree-`(n + 1)` evaluation of `extendFormal Tseq f` when `f` vanishes through degree `n`. -/
theorem coeff_extendFormal_of_vanish {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (Tseq : ℕ → (A →ₗ[R] B)) (n : ℕ)
    (f : FormalSeriesModule R A) (hf : ∀ k ≤ n, f.coeff k = 0) :
    (extendFormal Tseq f).coeff (n + 1) = Tseq 0 (f.coeff (n + 1)) :=
  coeff_seriesLinearMap_of_vanish Tseq n f hf

end BaseChange

attribute [nolint defsWithUnderscore]
  extendFormal formalLTS formalRep liftTri

end Papers.arxiv_2210_04589
