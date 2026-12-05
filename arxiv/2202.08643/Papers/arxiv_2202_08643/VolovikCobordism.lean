module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
public import Papers.arxiv_2202_08643.VolovikBoxCalculus
public import Papers.arxiv_2202_08643.VolovikChernSimons
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Four-Dimensional Box Cobordism Invariance and Face Vanishing

Formalization of cobordism invariance over partitioned 4D boxes, large-$|\lambda|$ face
vanishing, and boundary periodicity/stationarity vanishing lemmas for the resolvent Chern-Simons
current from Section VI of S. A. R. Horsley, *Tutorial:
Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `boxFlux4D_split2_x1`, `boxFlux4D_split2_x3`, `boxFlux4D_cobordism_eq`.
* `boxFace0_resolventChernSimonsCurrent_tendsto_zero`,
  `boxFace2_eq_zero_of_periodic_kx`, `boxFace3_eq_zero_of_periodic_k`,
  `boxFace1_eq_zero_of_deriv_k_eq_zero`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VI:
* , :
  `boxFlux4D_cobordism_eq`, `boxFace0_resolventChernSimonsCurrent_tendsto_zero`,
  `boxFace2_eq_zero_of_periodic_kx`, `boxFace3_eq_zero_of_periodic_k`,
  `boxFace1_eq_zero_of_deriv_k_eq_zero`.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter Electromagnetism
open scoped Matrix Topology

/-! ### Cobordism Splitting and Invariance for 4D Box Boundary Fluxes -/

/-- Additive splitting of `boxFlux4D` along coordinate $x_1$ at two intermediate points
$m_1, m_2$. -/
lemma boxFlux4D_split2_x1 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ m₁ m₂ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (h0a : ∀ c ∈ ({a₀, b₀} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
      ((Set.uIcc a₁ m₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃))
    (h0b : ∀ c ∈ ({a₀, b₀} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
      ((Set.uIcc m₁ m₂ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃))
    (h0c : ∀ c ∈ ({a₀, b₀} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
      ((Set.uIcc m₂ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃))
    (h2a : ∀ c ∈ ({a₂, b₂} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ m₁) ×ˢ Set.uIcc a₃ b₃))
    (h2b : ∀ c ∈ ({a₂, b₂} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc m₁ m₂) ×ˢ Set.uIcc a₃ b₃))
    (h2c : ∀ c ∈ ({a₂, b₂} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc m₂ b₁) ×ˢ Set.uIcc a₃ b₃))
    (h3a : ∀ c ∈ ({a₃, b₃} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 3 ![p.1.1, p.1.2, p.2, c])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ m₁) ×ˢ Set.uIcc a₂ b₂))
    (h3b : ∀ c ∈ ({a₃, b₃} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 3 ![p.1.1, p.1.2, p.2, c])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc m₁ m₂) ×ˢ Set.uIcc a₂ b₂))
    (h3c : ∀ c ∈ ({a₃, b₃} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 3 ![p.1.1, p.1.2, p.2, c])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc m₂ b₁) ×ˢ Set.uIcc a₂ b₂)) :
    boxFlux4D J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      boxFlux4D J a₀ b₀ a₁ m₁ a₂ b₂ a₃ b₃ +
      boxFlux4D J a₀ b₀ m₁ m₂ a₂ b₂ a₃ b₃ +
      boxFlux4D J a₀ b₀ m₂ b₁ a₂ b₂ a₃ b₃ := by
  have hb : ∀ c ∈ ({a₀, b₀} : Set ℝ),
      (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![c, x₁, x₂, x₃]) =
        (∫ x₁ in a₁..m₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![c, x₁, x₂, x₃]) +
        (∫ x₁ in m₁..m₂, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![c, x₁, x₂, x₃]) +
        (∫ x₁ in m₂..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![c, x₁, x₂, x₃]) :=
    fun c hc ↦ integral3_split2_1 (h0a c hc) (h0b c hc) (h0c c hc)
  have hc2 : ∀ c ∈ ({a₂, b₂} : Set ℝ),
      (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₃ in a₃..b₃, J 2 ![x₀, x₁, c, x₃]) =
        (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..m₁, ∫ x₃ in a₃..b₃, J 2 ![x₀, x₁, c, x₃]) +
        (∫ x₀ in a₀..b₀, ∫ x₁ in m₁..m₂, ∫ x₃ in a₃..b₃, J 2 ![x₀, x₁, c, x₃]) +
        (∫ x₀ in a₀..b₀, ∫ x₁ in m₂..b₁, ∫ x₃ in a₃..b₃, J 2 ![x₀, x₁, c, x₃]) :=
    fun c hc ↦ integral3_split2_2 (h2a c hc) (h2b c hc) (h2c c hc)
  have hc3 : ∀ c ∈ ({a₃, b₃} : Set ℝ),
      (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, J 3 ![x₀, x₁, x₂, c]) =
        (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..m₁, ∫ x₂ in a₂..b₂, J 3 ![x₀, x₁, x₂, c]) +
        (∫ x₀ in a₀..b₀, ∫ x₁ in m₁..m₂, ∫ x₂ in a₂..b₂, J 3 ![x₀, x₁, x₂, c]) +
        (∫ x₀ in a₀..b₀, ∫ x₁ in m₂..b₁, ∫ x₂ in a₂..b₂, J 3 ![x₀, x₁, x₂, c]) :=
    fun c hc ↦ integral3_split2_2 (h3a c hc) (h3b c hc) (h3c c hc)
  simp only [boxFlux4D_apply, boxFace0_apply, boxFace1_apply, boxFace2_apply, boxFace3_apply]
  rw [hb b₀ (Set.mem_insert_of_mem _ rfl), hb a₀ (Set.mem_insert _ _),
    hc2 b₂ (Set.mem_insert_of_mem _ rfl), hc2 a₂ (Set.mem_insert _ _),
    hc3 b₃ (Set.mem_insert_of_mem _ rfl), hc3 a₃ (Set.mem_insert _ _)]
  ring

/-- Additive splitting of `boxFlux4D` along coordinate $x_3$ at two intermediate points
$m_1, m_2$. -/
lemma boxFlux4D_split2_x3 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ m₁ m₂ b₃ : ℝ)
    (h0a : ∀ c ∈ ({a₀, b₀} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
      ((Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ m₁))
    (h0b : ∀ c ∈ ({a₀, b₀} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
      ((Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc m₁ m₂))
    (h0c : ∀ c ∈ ({a₀, b₀} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
      ((Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc m₂ b₃))
    (h1a : ∀ c ∈ ({a₁, b₁} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 1 ![p.1.1, c, p.1.2, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ m₁))
    (h1b : ∀ c ∈ ({a₁, b₁} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 1 ![p.1.1, c, p.1.2, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc m₁ m₂))
    (h1c : ∀ c ∈ ({a₁, b₁} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 1 ![p.1.1, c, p.1.2, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc m₂ b₃))
    (h2a : ∀ c ∈ ({a₂, b₂} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₃ m₁))
    (h2b : ∀ c ∈ ({a₂, b₂} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc m₁ m₂))
    (h2c : ∀ c ∈ ({a₂, b₂} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc m₂ b₃)) :
    boxFlux4D J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      boxFlux4D J a₀ b₀ a₁ b₁ a₂ b₂ a₃ m₁ +
      boxFlux4D J a₀ b₀ a₁ b₁ a₂ b₂ m₁ m₂ +
      boxFlux4D J a₀ b₀ a₁ b₁ a₂ b₂ m₂ b₃ := by
  have hc0 : ∀ c ∈ ({a₀, b₀} : Set ℝ),
      (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![c, x₁, x₂, x₃]) =
        (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..m₁, J 0 ![c, x₁, x₂, x₃]) +
        (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in m₁..m₂, J 0 ![c, x₁, x₂, x₃]) +
        (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in m₂..b₃, J 0 ![c, x₁, x₂, x₃]) :=
    fun c hc ↦ integral3_split2_3 (h0a c hc) (h0b c hc) (h0c c hc)
  have hc1 : ∀ c ∈ ({a₁, b₁} : Set ℝ),
      (∫ x₀ in a₀..b₀, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 1 ![x₀, c, x₂, x₃]) =
        (∫ x₀ in a₀..b₀, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..m₁, J 1 ![x₀, c, x₂, x₃]) +
        (∫ x₀ in a₀..b₀, ∫ x₂ in a₂..b₂, ∫ x₃ in m₁..m₂, J 1 ![x₀, c, x₂, x₃]) +
        (∫ x₀ in a₀..b₀, ∫ x₂ in a₂..b₂, ∫ x₃ in m₂..b₃, J 1 ![x₀, c, x₂, x₃]) :=
    fun c hc ↦ integral3_split2_3 (h1a c hc) (h1b c hc) (h1c c hc)
  have hc2 : ∀ c ∈ ({a₂, b₂} : Set ℝ),
      (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₃ in a₃..b₃, J 2 ![x₀, x₁, c, x₃]) =
        (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₃ in a₃..m₁, J 2 ![x₀, x₁, c, x₃]) +
        (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₃ in m₁..m₂, J 2 ![x₀, x₁, c, x₃]) +
        (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₃ in m₂..b₃, J 2 ![x₀, x₁, c, x₃]) :=
    fun c hc ↦ integral3_split2_3 (h2a c hc) (h2b c hc) (h2c c hc)
  simp only [boxFlux4D_apply, boxFace0_apply, boxFace1_apply, boxFace2_apply, boxFace3_apply]
  rw [hc0 b₀ (Set.mem_insert_of_mem _ rfl), hc0 a₀ (Set.mem_insert _ _),
    hc1 b₁ (Set.mem_insert_of_mem _ rfl), hc1 a₁ (Set.mem_insert _ _),
    hc2 b₂ (Set.mem_insert_of_mem _ rfl), hc2 a₂ (Set.mem_insert _ _)]
  ring

/-- Cobordism invariance of the 4D box boundary flux: if `J` is $C^1$ and divergence-free on the
four outer cobordism boxes ($X \in [X_-, X_{A'}], [X_A, X_+]$ with $k \in [-K, K]$ and
$k \in [k_0, -K], [K, k_1]$ with $X \in [X_{A'}, X_A]$) and continuous on the remaining inner
$\lambda = \pm \Lambda$ and $k_x = k_{x0}, k_{x1}$ walls of the core box, then
`boxFlux4D J` over $B_k$ equals `boxFlux4D J` over $B_X$. -/
theorem boxFlux4D_cobordism_eq (J : Fin 4 → Vec4R → ℝ)
    (Λ X_minus X_A' X_A X_plus kx₀ kx₁ k₀ K k₁ : ℝ)
    (h1 : ∀ i : Fin 4, ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc X_minus X_A' →
      x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc (-K) K → ContDiffAt ℝ 1 (J i) x)
    (hd1 : ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc X_minus X_A' →
      x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc (-K) K → ∑ i : Fin 4, coordDeriv i (J i) x = 0)
    (h2 : ∀ i : Fin 4, ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc X_A X_plus →
      x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc (-K) K → ContDiffAt ℝ 1 (J i) x)
    (hd2 : ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc X_A X_plus →
      x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc (-K) K → ∑ i : Fin 4, coordDeriv i (J i) x = 0)
    (h3 : ∀ i : Fin 4, ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc X_A' X_A →
      x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc k₀ (-K) → ContDiffAt ℝ 1 (J i) x)
    (hd3 : ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc X_A' X_A →
      x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc k₀ (-K) → ∑ i : Fin 4, coordDeriv i (J i) x = 0)
    (h4 : ∀ i : Fin 4, ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc X_A' X_A →
      x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc K k₁ → ContDiffAt ℝ 1 (J i) x)
    (hd4 : ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc X_A' X_A →
      x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc K k₁ → ∑ i : Fin 4, coordDeriv i (J i) x = 0)
    (hm0 : ∀ c ∈ ({-Λ, Λ} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
      ((Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K))
    (hm2 : ∀ c ∈ ({kx₀, kx₁} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
      ((Set.uIcc (-Λ) Λ ×ˢ Set.uIcc X_A' X_A) ×ˢ Set.uIcc (-K) K)) :
    boxFlux4D J (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K =
      boxFlux4D J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁ := by
  have hc_x1 : ∀ u v, (∀ i : Fin 4, ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ →
        x 1 ∈ Set.uIcc u v → x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc (-K) K →
        ContDiffAt ℝ 1 (J i) x) →
      (∀ c ∈ ({-Λ, Λ} : Set ℝ), ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
        ((Set.uIcc u v ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K)) ∧
      (∀ c ∈ ({kx₀, kx₁} : Set ℝ), ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
        ((Set.uIcc (-Λ) Λ ×ˢ Set.uIcc u v) ×ˢ Set.uIcc (-K) K)) ∧
      (∀ c ∈ ({-K, K} : Set ℝ), ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ J 3 ![p.1.1, p.1.2, p.2, c])
        ((Set.uIcc (-Λ) Λ ×ˢ Set.uIcc u v) ×ˢ Set.uIcc kx₀ kx₁)) := fun u v h ↦ by
    refine ⟨fun c hc p hp ↦ ?_, fun c hc p hp ↦ ?_, fun c hc p hp ↦ ?_⟩
    · have hp11 : p.1.1 ∈ Set.uIcc u v := hp.1.1
      have hp12 : p.1.2 ∈ Set.uIcc kx₀ kx₁ := hp.1.2
      have hp2 : p.2 ∈ Set.uIcc (-K) K := hp.2
      have hc0 : c ∈ Set.uIcc (-Λ) Λ :=
        hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![c, q.1.1, q.1.2, q.2]) :=
        continuous_pi fun m ↦ by
          fin_cases m
          · exact continuous_const
          · exact continuous_fst.fst
          · exact continuous_fst.snd
          · exact continuous_snd
      exact ((h 0 _ hc0 hp11 hp12 hp2).continuousAt.comp hm.continuousAt).continuousWithinAt
    · have hp11 : p.1.1 ∈ Set.uIcc (-Λ) Λ := hp.1.1
      have hp12 : p.1.2 ∈ Set.uIcc u v := hp.1.2
      have hp2 : p.2 ∈ Set.uIcc (-K) K := hp.2
      have hc2 : c ∈ Set.uIcc kx₀ kx₁ :=
        hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, c, q.2]) :=
        continuous_pi fun m ↦ by
          fin_cases m
          · exact continuous_fst.fst
          · exact continuous_fst.snd
          · exact continuous_const
          · exact continuous_snd
      exact ((h 2 _ hp11 hp12 hc2 hp2).continuousAt.comp hm.continuousAt).continuousWithinAt
    · have hp11 : p.1.1 ∈ Set.uIcc (-Λ) Λ := hp.1.1
      have hp12 : p.1.2 ∈ Set.uIcc u v := hp.1.2
      have hp2 : p.2 ∈ Set.uIcc kx₀ kx₁ := hp.2
      have hc3 : c ∈ Set.uIcc (-K) K :=
        hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, q.2, c]) :=
        continuous_pi fun m ↦ by
          fin_cases m
          · exact continuous_fst.fst
          · exact continuous_fst.snd
          · exact continuous_snd
          · exact continuous_const
      exact ((h 3 _ hp11 hp12 hp2 hc3).continuousAt.comp hm.continuousAt).continuousWithinAt
  have hc_x3 : ∀ u v, (∀ i : Fin 4, ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ →
        x 1 ∈ Set.uIcc X_A' X_A → x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc u v →
        ContDiffAt ℝ 1 (J i) x) →
      (∀ c ∈ ({-Λ, Λ} : Set ℝ), ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
        ((Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc u v)) ∧
      (∀ c ∈ ({X_A', X_A} : Set ℝ), ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ J 1 ![p.1.1, c, p.1.2, p.2])
        ((Set.uIcc (-Λ) Λ ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc u v)) ∧
      (∀ c ∈ ({kx₀, kx₁} : Set ℝ), ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
        ((Set.uIcc (-Λ) Λ ×ˢ Set.uIcc X_A' X_A) ×ˢ Set.uIcc u v)) := fun u v h ↦ by
    refine ⟨fun c hc p hp ↦ ?_, fun c hc p hp ↦ ?_, fun c hc p hp ↦ ?_⟩
    · have hp11 : p.1.1 ∈ Set.uIcc X_A' X_A := hp.1.1
      have hp12 : p.1.2 ∈ Set.uIcc kx₀ kx₁ := hp.1.2
      have hp2 : p.2 ∈ Set.uIcc u v := hp.2
      have hc0 : c ∈ Set.uIcc (-Λ) Λ :=
        hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![c, q.1.1, q.1.2, q.2]) :=
        continuous_pi fun m ↦ by
          fin_cases m
          · exact continuous_const
          · exact continuous_fst.fst
          · exact continuous_fst.snd
          · exact continuous_snd
      exact ((h 0 _ hc0 hp11 hp12 hp2).continuousAt.comp hm.continuousAt).continuousWithinAt
    · have hp11 : p.1.1 ∈ Set.uIcc (-Λ) Λ := hp.1.1
      have hp12 : p.1.2 ∈ Set.uIcc kx₀ kx₁ := hp.1.2
      have hp2 : p.2 ∈ Set.uIcc u v := hp.2
      have hc1 : c ∈ Set.uIcc X_A' X_A :=
        hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, c, q.1.2, q.2]) :=
        continuous_pi fun m ↦ by
          fin_cases m
          · exact continuous_fst.fst
          · exact continuous_const
          · exact continuous_fst.snd
          · exact continuous_snd
      exact ((h 1 _ hp11 hc1 hp12 hp2).continuousAt.comp hm.continuousAt).continuousWithinAt
    · have hp11 : p.1.1 ∈ Set.uIcc (-Λ) Λ := hp.1.1
      have hp12 : p.1.2 ∈ Set.uIcc X_A' X_A := hp.1.2
      have hp2 : p.2 ∈ Set.uIcc u v := hp.2
      have hc2 : c ∈ Set.uIcc kx₀ kx₁ :=
        hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, c, q.2]) :=
        continuous_pi fun m ↦ by
          fin_cases m
          · exact continuous_fst.fst
          · exact continuous_fst.snd
          · exact continuous_const
          · exact continuous_snd
      exact ((h 2 _ hp11 hp12 hc2 hp2).continuousAt.comp hm.continuousAt).continuousWithinAt
  have ha := hc_x1 X_minus X_A' h1
  have hb := hc_x1 X_A X_plus h2
  have hc := hc_x3 k₀ (-K) h3
  have hd := hc_x3 K k₁ h4
  have hm3 : ∀ c ∈ ({-K, K} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 3 ![p.1.1, p.1.2, p.2, c])
      ((Set.uIcc (-Λ) Λ ×ˢ Set.uIcc X_A' X_A) ×ˢ Set.uIcc kx₀ kx₁) := fun c hmem p hp ↦ by
    have hp11 : p.1.1 ∈ Set.uIcc (-Λ) Λ := hp.1.1
    have hp12 : p.1.2 ∈ Set.uIcc X_A' X_A := hp.1.2
    have hp2 : p.2 ∈ Set.uIcc kx₀ kx₁ := hp.2
    have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, q.2, c]) :=
      continuous_pi fun m ↦ by
        fin_cases m
        · exact continuous_fst.fst
        · exact continuous_fst.snd
        · exact continuous_snd
        · exact continuous_const
    rcases hmem with rfl | rfl
    · exact ((h3 3 _ hp11 hp12 hp2 Set.right_mem_uIcc).continuousAt.comp
        hm.continuousAt).continuousWithinAt
    · exact ((h4 3 _ hp11 hp12 hp2 Set.left_mem_uIcc).continuousAt.comp
        hm.continuousAt).continuousWithinAt
  have hm1 : ∀ c ∈ ({X_A', X_A} : Set ℝ), ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ J 1 ![p.1.1, c, p.1.2, p.2])
      ((Set.uIcc (-Λ) Λ ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K) := fun c hmem p hp ↦ by
    have hp11 : p.1.1 ∈ Set.uIcc (-Λ) Λ := hp.1.1
    have hp12 : p.1.2 ∈ Set.uIcc kx₀ kx₁ := hp.1.2
    have hp2 : p.2 ∈ Set.uIcc (-K) K := hp.2
    have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, c, q.1.2, q.2]) :=
      continuous_pi fun m ↦ by
        fin_cases m
        · exact continuous_fst.fst
        · exact continuous_const
        · exact continuous_fst.snd
        · exact continuous_snd
    rcases hmem with rfl | rfl
    · exact ((h1 1 _ hp11 Set.right_mem_uIcc hp12 hp2).continuousAt.comp
        hm.continuousAt).continuousWithinAt
    · exact ((h2 1 _ hp11 Set.left_mem_uIcc hp12 hp2).continuousAt.comp
        hm.continuousAt).continuousWithinAt
  have hBk := boxFlux4D_split2_x1 J (-Λ) Λ X_minus X_A' X_A X_plus kx₀ kx₁ (-K) K
    ha.1 hm0 hb.1 ha.2.1 hm2 hb.2.1 ha.2.2 hm3 hb.2.2
  have hBx := boxFlux4D_split2_x3 J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ (-K) K k₁
    hc.1 hm0 hd.1 hc.2.1 hm1 hd.2.1 hc.2.2 hm2 hd.2.2
  have hr1 : boxFlux4D J (-Λ) Λ X_minus X_A' kx₀ kx₁ (-K) K = 0 :=
    boxFlux4D_eq_zero_of_div_eq_zero J (-Λ) Λ X_minus X_A' kx₀ kx₁ (-K) K h1 hd1
  have hr2 : boxFlux4D J (-Λ) Λ X_A X_plus kx₀ kx₁ (-K) K = 0 :=
    boxFlux4D_eq_zero_of_div_eq_zero J (-Λ) Λ X_A X_plus kx₀ kx₁ (-K) K h2 hd2
  have hr3 : boxFlux4D J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ (-K) = 0 :=
    boxFlux4D_eq_zero_of_div_eq_zero J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ (-K) h3 hd3
  have hr4 : boxFlux4D J (-Λ) Λ X_A' X_A kx₀ kx₁ K k₁ = 0 :=
    boxFlux4D_eq_zero_of_div_eq_zero J (-Λ) Λ X_A' X_A kx₀ kx₁ K k₁ h4 hd4
  rw [hBk, hBx, hr1, hr2, hr3, hr4, zero_add, add_zero]

/-! ### Face Vanishing Lemmas for the Resolvent Chern-Simons Current -/

/-- The $\lambda = \pm\Lambda$ boundary faces of the resolvent Chern-Simons current vanish as
$\Lambda \to \infty$ whenever $L$ is entrywise $C^1$ and Hermitian on the spatial box. -/
theorem boxFace0_resolventChernSimonsCurrent_tendsto_zero {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hL : ∀ p ∈ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2])
    (hH : ∀ p ∈ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃,
      (L ![p.1.1, p.1.2, p.2]).IsHermitian) :
    Tendsto (fun Λ : ℝ ↦ boxFace0
      (resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹)) (-Λ) Λ a₁ b₁ a₂ b₂ a₃ b₃)
      atTop (𝓝 0) := by
  let J := resolventChernSimonsCurrent (operatorResolventInv L)
    (fun y ↦ (operatorResolventInv L y)⁻¹)
  obtain ⟨C, hC_nn, htail⟩ :=
    resolventChernSimonsCurrent_inv_bound_tail L a₁ b₁ a₂ b₂ a₃ b₃ hL hH 0
  let M : ℝ := 2 * |b₁ - a₁| * |b₂ - a₂| * |b₃ - a₃| * C
  have hlim : Tendsto (fun Λ : ℝ ↦ M * (Λ⁻¹ ^ 3)) atTop (𝓝 0) := by
    simpa [M] using (tendsto_inv_atTop_zero.pow 3).const_mul M
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ hΛ
  have hface_bound : ∀ c : ℝ, |c| = Λ →
      ‖∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![c, x₁, x₂, x₃]‖ ≤
        |b₁ - a₁| * |b₂ - a₂| * |b₃ - a₃| * (C * Λ⁻¹ ^ 3) := fun c hc ↦ by
    have hc1 : 1 ≤ |c| := hc ▸ hΛ
    have hpt : ∀ x₁ ∈ Set.uIcc a₁ b₁, ∀ x₂ ∈ Set.uIcc a₂ b₂, ∀ x₃ ∈ Set.uIcc a₃ b₃,
        ‖J 0 ![c, x₁, x₂, x₃]‖ ≤ C * Λ⁻¹ ^ 3 := fun x₁ h1 x₂ h2 x₃ h3 ↦ by
      rw [Real.norm_eq_abs, ← hc]
      exact htail c hc1 ((x₁, x₂), x₃) ⟨⟨h1, h2⟩, h3⟩
    have h3 : ∀ x₁ ∈ Set.uIcc a₁ b₁, ∀ x₂ ∈ Set.uIcc a₂ b₂,
        ‖∫ x₃ in a₃..b₃, J 0 ![c, x₁, x₂, x₃]‖ ≤ C * Λ⁻¹ ^ 3 * |b₃ - a₃| := fun x₁ h1 x₂ h2 ↦
      intervalIntegral.norm_integral_le_of_norm_le_const fun x₃ hx₃ ↦
        hpt x₁ h1 x₂ h2 x₃ (Set.uIoc_subset_uIcc hx₃)
    have h2 : ∀ x₁ ∈ Set.uIcc a₁ b₁,
        ‖∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![c, x₁, x₂, x₃]‖ ≤
          (C * Λ⁻¹ ^ 3 * |b₃ - a₃|) * |b₂ - a₂| := fun x₁ h1 ↦
      intervalIntegral.norm_integral_le_of_norm_le_const fun x₂ hx₂ ↦
        h3 x₁ h1 x₂ (Set.uIoc_subset_uIcc hx₂)
    have h1 : ‖∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![c, x₁, x₂, x₃]‖ ≤
        ((C * Λ⁻¹ ^ 3 * |b₃ - a₃|) * |b₂ - a₂|) * |b₁ - a₁| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x₁ hx₁ ↦
        h2 x₁ (Set.uIoc_subset_uIcc hx₁)
    exact h1.trans_eq (by ring)
  have hpos : |Λ| = Λ := abs_of_nonneg (zero_le_one.trans hΛ)
  have hneg : |-Λ| = Λ := by rw [abs_neg]; exact hpos
  rw [boxFace0_apply]
  calc ‖(∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![Λ, x₁, x₂, x₃]) -
          (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![-Λ, x₁, x₂, x₃])‖
      ≤ ‖∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![Λ, x₁, x₂, x₃]‖ +
          ‖∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![-Λ, x₁, x₂, x₃]‖ :=
        norm_sub_le _ _
    _ ≤ |b₁ - a₁| * |b₂ - a₂| * |b₃ - a₃| * (C * Λ⁻¹ ^ 3) +
          |b₁ - a₁| * |b₂ - a₂| * |b₃ - a₃| * (C * Λ⁻¹ ^ 3) :=
        add_le_add (hface_bound Λ hpos) (hface_bound (-Λ) hneg)
    _ = M * Λ⁻¹ ^ 3 := by simp only [M]; ring

private lemma resolventChernSimonsCurrent_eq_of_shift_nhds {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) {v3 : Vec3R} {q : Vec3R}
    (hper : (fun r : Vec3R ↦ L (r + v3)) =ᶠ[𝓝 q] L) (x₀ : ℝ) (i : Fin 4) :
    resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹) i ![x₀, (q + v3) 0, (q + v3) 1, (q + v3) 2] =
    resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹) i ![x₀, q 0, q 1, q 2] := by
  let x : Vec4R := ![x₀, q 0, q 1, q 2]
  let v4 : Vec4R := ![0, v3 0, v3 1, v3 2]
  have hxv : x + v4 = ![x₀, (q + v3) 0, (q + v3) 1, (q + v3) 2] := by
    ext m; fin_cases m <;> simp [x, v4]
  let π : Vec4R → Vec3R := fun y ↦ ![y 1, y 2, y 3]
  have hπ_cont : Continuous π := continuous_pi fun m ↦ by
    fin_cases m <;> exact continuous_apply _
  have hπ_eq : π x = q := by ext m; fin_cases m <;> rfl
  have hpull : (fun y : Vec4R ↦ L (π y + v3)) =ᶠ[𝓝 x] fun y ↦ L (π y) :=
    hper.comp_tendsto (hπ_eq ▸ hπ_cont.continuousAt.tendsto)
  have hM_eq : (fun y : Vec4R ↦ operatorResolventInv L (y + v4)) =ᶠ[𝓝 x]
      operatorResolventInv L := by
    refine hpull.mono fun y hy ↦ ?_
    dsimp only at hy
    have hπv : ![((y + v4) 1), ((y + v4) 2), ((y + v4) 3)] = π y + v3 := by
      ext m; fin_cases m <;> simp [π, v4]
    have hy0 : (y + v4) 0 = y 0 := by simp [v4]
    simp only [operatorResolventInv_apply, hπv, hy0]
    change L (π y + v3) - _ = L (π y) - _
    rw [hy]
  have hG_eq : (operatorResolventInv L (x + v4))⁻¹ = (operatorResolventInv L x)⁻¹ := by
    rw [hM_eq.eq_of_nhds]
  have hdM_eq : ∀ j : Fin 4,
      matCoordDeriv j (operatorResolventInv L) (x + v4) =
        matCoordDeriv j (operatorResolventInv L) x := fun j ↦ by
    ext a b
    simp only [matCoordDeriv_apply, coordDeriv_apply]
    have he : (fun y ↦ operatorResolventInv L (y + v4) a b) =ᶠ[𝓝 x]
        fun y ↦ operatorResolventInv L y a b :=
      hM_eq.mono fun y hy ↦ congr_fun (congr_fun hy a) b
    rw [← fderiv_comp_add_right (x := x) v4, he.fderiv_eq]
  rw [← hxv]
  simp only [resolventChernSimonsCurrent_apply, hG_eq, hdM_eq]
  dsimp only [x]

/-- Vanishing of `boxFace2` (the $k_x$-face flux) for the inverted resolvent Chern-Simons
current when $L(X, k_x, k)$ is locally periodic in $k_x$ with period $b_2 - a_2$ near
$k_x = a_2$. -/
theorem boxFace2_eq_zero_of_periodic_kx {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hper : ∀ X ∈ Set.uIcc a₁ b₁, ∀ k ∈ Set.uIcc a₃ b₃,
      (fun q : Vec3R ↦ L (q + ![0, b₂ - a₂, 0])) =ᶠ[𝓝 ![X, a₂, k]] L) :
    boxFace2 (resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹)) a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ = 0 := by
  rw [boxFace2_apply]
  have hcongr : ∀ x₀ ∈ Set.uIcc a₀ b₀, ∀ X ∈ Set.uIcc a₁ b₁, ∀ k ∈ Set.uIcc a₃ b₃,
      resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹) 2 ![x₀, X, b₂, k] =
      resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹) 2 ![x₀, X, a₂, k] :=
    fun x₀ _ X hX k hk ↦ by
      have h := resolventChernSimonsCurrent_eq_of_shift_nhds L (hper X hX k hk) x₀ 2
      have hq : ![X, a₂, k] + ![0, b₂ - a₂, 0] = ![X, b₂, k] := by
        ext m; fin_cases m <;> simp
      simpa [hq] using h
  rw [intervalIntegral.integral_congr fun x₀ hx₀ ↦ intervalIntegral.integral_congr fun X hX ↦
    intervalIntegral.integral_congr fun k hk ↦ hcongr x₀ hx₀ X hX k hk, sub_self]

/-- Vanishing of `boxFace3` (the $k$-face flux) for the inverted resolvent Chern-Simons
current when $L(X, k_x, k)$ is locally periodic in $k$ with period $b_3 - a_3$ near
$k = a_3$. -/
theorem boxFace3_eq_zero_of_periodic_k {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hper : ∀ X ∈ Set.uIcc a₁ b₁, ∀ kx ∈ Set.uIcc a₂ b₂,
      (fun q : Vec3R ↦ L (q + ![0, 0, b₃ - a₃])) =ᶠ[𝓝 ![X, kx, a₃]] L) :
    boxFace3 (resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹)) a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ = 0 := by
  rw [boxFace3_apply]
  have hcongr : ∀ x₀ ∈ Set.uIcc a₀ b₀, ∀ X ∈ Set.uIcc a₁ b₁, ∀ kx ∈ Set.uIcc a₂ b₂,
      resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹) 3 ![x₀, X, kx, b₃] =
      resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹) 3 ![x₀, X, kx, a₃] :=
    fun x₀ _ X hX kx hkx ↦ by
      have h := resolventChernSimonsCurrent_eq_of_shift_nhds L (hper X hX kx hkx) x₀ 3
      have hq : ![X, kx, a₃] + ![0, 0, b₃ - a₃] = ![X, kx, b₃] := by
        ext m; fin_cases m <;> simp
      simpa [hq] using h
  rw [intervalIntegral.integral_congr fun x₀ hx₀ ↦ intervalIntegral.integral_congr fun X hX ↦
    intervalIntegral.integral_congr fun kx hkx ↦ hcongr x₀ hx₀ X hX kx hkx, sub_self]

/-- Vanishing of `boxFace1` (the $X$-face flux) for the inverted resolvent Chern-Simons
current when $L(X, k_x, k)$ is differentiable and has $\partial_k L = 0$ on the boundary walls
$X \in \{a_1, b_1\}$. -/
theorem boxFace1_eq_zero_of_deriv_k_eq_zero {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hzero : ∀ c ∈ ({a₁, b₁} : Set ℝ), ∀ kx ∈ Set.uIcc a₂ b₂, ∀ k ∈ Set.uIcc a₃ b₃,
      (∀ a b, DifferentiableAt ℝ (fun q ↦ L q a b) ![c, kx, k]) ∧
        matCoordDeriv 2 L ![c, kx, k] = 0) :
    boxFace1 (resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹)) a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ = 0 := by
  have hface_zero : ∀ c ∈ ({a₁, b₁} : Set ℝ),
      (∫ x₀ in a₀..b₀, ∫ kx in a₂..b₂, ∫ k in a₃..b₃,
        resolventChernSimonsCurrent (operatorResolventInv L)
          (fun y ↦ (operatorResolventInv L y)⁻¹) 1 ![x₀, c, kx, k]) = 0 := fun c hc ↦ by
    have hpt : ∀ x₀ ∈ Set.uIcc a₀ b₀, ∀ kx ∈ Set.uIcc a₂ b₂, ∀ k ∈ Set.uIcc a₃ b₃,
        resolventChernSimonsCurrent (operatorResolventInv L)
          (fun y ↦ (operatorResolventInv L y)⁻¹) 1 ![x₀, c, kx, k] = 0 :=
      fun x₀ _ kx hkx k hk ↦ by
        obtain ⟨hdiff, hd2⟩ := hzero c hc kx hkx k hk
        let x : Vec4R := ![x₀, c, kx, k]
        have hqx : ![x 1, x 2, x 3] = ![c, kx, k] := by ext m; fin_cases m <;> rfl
        have hd3 : matCoordDeriv 3 (operatorResolventInv L) x = 0 := by
          have hm := (matCoordDeriv_operatorResolventInv (hqx.symm ▸ hdiff : _)).2.2.2
          rw [hqx] at hm
          exact hm.trans hd2
        let A : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun m ↦
          resolventConnection ((operatorResolventInv L x)⁻¹)
            (matCoordDeriv m (operatorResolventInv L) x)
        have hA3 : A 3 = 0 := by
          dsimp only [A]
          rw [hd3, resolventConnection_apply, Matrix.mul_zero, smul_zero]
        rw [resolventChernSimonsCurrent_apply]
        have hsum : (∑ j : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
            (leviCivita4 1 j m l : ℂ) * (A j * A m * A l).trace) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦
            Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hj : j = 3
          · subst hj; rw [hA3, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
          · by_cases hm : m = 3
            · subst hm; rw [hA3, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
            · by_cases hl : l = 3
              · subst hl; rw [hA3, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
              · have hns : ¬ Function.Surjective ![(1 : Fin 4), j, m, l] := fun hs ↦ by
                  obtain ⟨p, hp⟩ := hs 3
                  fin_cases p <;> simp_all
                have hni : ¬ Function.Injective ![(1 : Fin 4), j, m, l] := fun hi ↦
                  hns (Finite.injective_iff_surjective.mp hi)
                simp [leviCivita4_def, hni]
        rw [hsum, Complex.zero_im, mul_zero]
    rw [intervalIntegral.integral_congr fun x₀ hx₀ ↦ intervalIntegral.integral_congr fun kx hkx ↦
      by rw [intervalIntegral.integral_congr fun k hk ↦ hpt x₀ hx₀ kx hkx k hk,
        intervalIntegral.integral_zero]]
    simp
  rw [boxFace1_apply, hface_zero b₁ (Set.mem_insert_of_mem _ rfl),
    hface_zero a₁ (Set.mem_insert _ _), sub_zero]

end Papers.arxiv_2202_08643
