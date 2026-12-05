module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.FactorialIntegrals

/-!
# Iterated Malliavin Derivatives of Multiple Wiener–Itô Integrals

Formalizes the action of the first-order (`diffOne`) and iterated (`iterDiff`) Malliavin difference
operators on multiple Wiener–Itô integrals (`wienerItoIntTM`) from Section 2.2.2 of Hillairet and
Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972`), both for general
symmetric kernels and specialized to symmetric tensor powers $h^{\otimes j}$.

## Main declarations

- `Papers.«arxiv-2209.01972».diffOne_wienerItoIntTM`,
  `Papers.«arxiv-2209.01972».iterDiff_wienerItoIntTM_le`,
  `Papers.«arxiv-2209.01972».iterDiff_wienerItoIntTM_gt`.
- `Papers.«arxiv-2209.01972».diffOne_wienerItoIntTM_tensorPow`,
  `Papers.«arxiv-2209.01972».iterDiff_wienerItoIntTM_tensorPow_le`,
  `Papers.«arxiv-2209.01972».iterDiff_wienerItoIntTM_tensorPow_gt`.

## Source correspondence

- `main.tex` (`\label{prop:derinIj}`):
  - `diffOne_wienerItoIntTM`, `iterDiff_wienerItoIntTM_le`, `iterDiff_wienerItoIntTM_gt`,
    `diffOne_wienerItoIntTM_tensorPow`, `iterDiff_wienerItoIntTM_tensorPow_le`,
    `iterDiff_wienerItoIntTM_tensorPow_gt`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2209_01972

private lemma mem_range_card_succ {j : ℕ} (J : Finset (Fin j)) :
    J.card ∈ Finset.range (j + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ J) (by simp)))

private lemma factorialIntTM_finCongr {T M : ℝ≥0} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (g : (Fin m₁ → SpaceX) → ℝ) (ω : ConfigX) :
    factorialIntTM T M m₁ g ω = factorialIntTM T M m₂ (fun x ↦ g (x ∘ Fin.cast h)) ω := by
  subst h; rfl

private lemma rectMeasureTM_integral_finCongr {T M : ℝ≥0} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (φ : (Fin m₁ → SpaceX) → ℝ) : (∫ y : Fin m₁ → SpaceX, φ y ∂rectMeasureTM T M m₁) =
      ∫ y : Fin m₂ → SpaceX, φ (y ∘ Fin.cast h) ∂rectMeasureTM T M m₂ := by
  subst h; rfl

private def finCastEquiv {m n : ℕ} (h : m = n) : Fin m ≃ Fin n := (Fin.castOrderIso h).toEquiv

private lemma comp_equiv_of_eq_comp {α β γ : Type*} {f : β → γ} {g : α → γ} (e : α ≃ β)
    (h : f ∘ e = g) : f = g ∘ e.symm := funext fun x ↦ by simpa using congrFun h (e.symm x)

private lemma mergeTuple_perm_left {j : ℕ} (J : Finset (Fin j)) (σ : Equiv.Perm (Fin J.card))
    (x : Fin J.card → SpaceX) (y : Fin (j - J.card) → SpaceX) :
    ∃ τ : Equiv.Perm (Fin j), mergeTuple J (x ∘ σ) y = (mergeTuple J x y) ∘ τ := by
  refine ⟨(mergeEquiv J).symm.trans ((Equiv.sumCongr σ (Equiv.refl _)).trans (mergeEquiv J)), ?_⟩
  funext i; simp only [mergeTuple_eq_elim, Function.comp_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  cases (mergeEquiv J).symm i <;> rfl

private lemma snoc_eq_elim {n : ℕ} (w : Fin n → SpaceX) (z : SpaceX) :
    Fin.snoc w z = Sum.elim w (fun _ : Fin 1 ↦ z) ∘ finSumFinEquiv.symm := by
  funext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp

private lemma append_eq_elim {m n : ℕ} (a : Fin m → SpaceX) (b : Fin n → SpaceX) :
    Fin.append a b = Sum.elim a b ∘ finSumFinEquiv.symm := by
  funext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

private lemma mergeTuple_snoc_perm {d k : ℕ} (z : SpaceX)
    (J : Finset (Fin (d + 1))) (hJ : J.card = k + 1)
    (K : Finset (Fin d)) (hK : K.card = k) (x : Fin k → SpaceX) (y : Fin (d - k) → SpaceX) :
    ∃ τ : Equiv.Perm (Fin (d + 1)),
      mergeTuple J ((Fin.snoc x z) ∘ Fin.cast hJ)
          (y ∘ Fin.cast (by omega : d + 1 - J.card = d - k)) =
        (Fin.snoc (mergeTuple K (x ∘ Fin.cast hK)
          (y ∘ Fin.cast (by omega : d - K.card = d - k))) z) ∘ τ := by
  have hJ' : d + 1 - J.card = d - k := by omega
  have hK' : d - K.card = d - k := by omega
  let eL : (Fin k ⊕ Fin (d - k)) ⊕ Fin 1 ≃ Fin (d + 1) :=
    ((((finCastEquiv hK.symm).sumCongr (finCastEquiv hK'.symm)).trans
      (mergeEquiv K)).sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv
  let eR : (Fin k ⊕ Fin (d - k)) ⊕ Fin 1 ≃ Fin (d + 1) :=
    (((Equiv.sumAssoc (Fin k) (Fin (d - k)) (Fin 1)).trans
      ((Equiv.refl (Fin k)).sumCongr (Equiv.sumComm (Fin (d - k)) (Fin 1)))).trans
      (Equiv.sumAssoc (Fin k) (Fin 1) (Fin (d - k))).symm).trans
    (((finSumFinEquiv.trans (finCastEquiv hJ.symm)).sumCongr (finCastEquiv hJ'.symm)).trans
      (mergeEquiv J))
  let v : (Fin k ⊕ Fin (d - k)) ⊕ Fin 1 → SpaceX := Sum.elim (Sum.elim x y) (fun _ ↦ z)
  have h1 : mergeTuple J ((Fin.snoc x z) ∘ Fin.cast hJ) (y ∘ Fin.cast hJ') = v ∘ eR.symm :=
    comp_equiv_of_eq_comp eR (funext fun s ↦ by
      rw [mergeTuple_eq_elim, snoc_eq_elim]
      rcases s with (a | b) | c <;> simp [eR, v, finCastEquiv, Fin.eq_zero])
  have h2 : Fin.snoc (mergeTuple K (x ∘ Fin.cast hK) (y ∘ Fin.cast hK')) z = v ∘ eL.symm :=
    comp_equiv_of_eq_comp eL (funext fun s ↦ by
      rw [snoc_eq_elim, mergeTuple_eq_elim]
      rcases s with (a | b) | c <;> simp [eL, v, finCastEquiv, Fin.eq_zero])
  refine ⟨eR.symm.trans eL, ?_⟩; rw [h1, h2]; funext i; simp

private lemma diffOne_factorialIntTM_mergeTuple {T M : ℝ≥0} {z : SpaceX} (hz : z ∈ rectTM T M)
    {ω : ConfigX} (hzω : z ∉ ω.pts) {d : ℕ} {f : (Fin (d + 1) → SpaceX) → ℝ}
    (hf : IsSymmetricFun f) (J : Finset (Fin (d + 1))) {k : ℕ} (hJ : J.card = k + 1)
    (K : Finset (Fin d)) (hK : K.card = k) :
    diffOne z (factorialIntTM T M J.card
      (fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (d + 1 - J.card))) ω =
    ((k + 1 : ℕ) : ℝ) * factorialIntTM T M K.card
      (fun x ↦ ∫ y, f (Fin.snoc (mergeTuple K x y) z) ∂rectMeasureTM T M (d - K.card)) ω := by
  let φ : (Fin J.card → SpaceX) → ℝ :=
    fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (d + 1 - J.card)
  have hsymm : IsSymmetricFun (fun x : Fin (k + 1) → SpaceX ↦ φ (x ∘ Fin.cast hJ)) := by
    rw [isSymmetricFun_iff]; intro σ x
    let σ' : Equiv.Perm (Fin J.card) :=
      { toFun := fun i ↦ (σ (i.cast hJ)).cast hJ.symm
        invFun := fun i ↦ (σ.symm (i.cast hJ)).cast hJ.symm
        left_inv := fun i ↦ by ext; simp
        right_inv := fun i ↦ by ext; simp }
    dsimp only [φ]
    rw [show (x ∘ σ) ∘ Fin.cast hJ = (x ∘ Fin.cast hJ) ∘ σ' from funext fun _ ↦ rfl]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    obtain ⟨τ, hτ⟩ := mergeTuple_perm_left J σ' (x ∘ Fin.cast hJ) y
    rw [hτ]; exact (isSymmetricFun_iff.mp hf) τ _
  rw [diffOne_def, factorialIntTM_finCongr hJ φ, factorialIntTM_finCongr hJ φ, ← diffOne_def,
    diffOne_factorialIntTM hz hzω (k + 1) _ hsymm]; dsimp only; congr 1
  rw [factorialIntTM_finCongr hK
    (fun x ↦ ∫ y, f (Fin.snoc (mergeTuple K x y) z) ∂rectMeasureTM T M (d - K.card)) ω]
  congr 1; funext x; dsimp only [φ]
  rw [rectMeasureTM_integral_finCongr (by omega : d + 1 - J.card = d - k),
    rectMeasureTM_integral_finCongr (by omega : d - K.card = d - k)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
  obtain ⟨τ, hτ⟩ := mergeTuple_snoc_perm z J hJ K hK x y
  change f (mergeTuple J ((Fin.snoc x z) ∘ Fin.cast hJ)
    (y ∘ Fin.cast (by omega : d + 1 - J.card = d - k))) =
    f (Fin.snoc (mergeTuple K (x ∘ Fin.cast hK)
      (y ∘ Fin.cast (by omega : d - K.card = d - k))) z)
  rw [hτ]; exact (isSymmetricFun_iff.mp hf) τ _

private lemma card_filter_lt_eq {d k : ℕ} (hkd : k ≤ d) :
    (Finset.univ.filter (fun i : Fin d ↦ i.1 < k)).card = k := by
  rw [show Finset.univ.filter (fun i : Fin d ↦ i.1 < k) = Finset.univ.image (Fin.castLE hkd) from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩,
    Finset.card_image_of_injective _ (Fin.castLE_injective hkd), Finset.card_univ, Fintype.card_fin]

private lemma mergeTuple_perm_K {d k : ℕ} (z : SpaceX)
    (K₁ K₂ : Finset (Fin d)) (hK₁ : K₁.card = k) (hK₂ : K₂.card = k)
    (x : Fin k → SpaceX) (y : Fin (d - k) → SpaceX) :
    ∃ τ : Equiv.Perm (Fin (d + 1)),
      Fin.snoc (mergeTuple K₁ (x ∘ Fin.cast hK₁)
          (y ∘ Fin.cast (by omega : d - K₁.card = d - k))) z =
        (Fin.snoc (mergeTuple K₂ (x ∘ Fin.cast hK₂)
          (y ∘ Fin.cast (by omega : d - K₂.card = d - k))) z) ∘ τ := by
  let J₀ : Finset (Fin (d + 1)) := Finset.univ.filter (fun i : Fin (d + 1) ↦ i.1 < k + 1)
  have hJ₀ : J₀.card = k + 1 := card_filter_lt_eq (by
    have := Finset.card_le_univ K₁; simp only [Fintype.card_fin, hK₁] at this; omega)
  obtain ⟨τ₁, hτ₁⟩ := mergeTuple_snoc_perm z J₀ hJ₀ K₁ hK₁ x y
  obtain ⟨τ₂, hτ₂⟩ := mergeTuple_snoc_perm z J₀ hJ₀ K₂ hK₂ x y
  refine ⟨τ₁.symm.trans τ₂, ?_⟩
  have h1 := congrArg (fun g ↦ g ∘ τ₁.symm) hτ₁
  dsimp only [Function.comp_assoc] at h1
  rw [Equiv.self_comp_symm, Function.comp_id] at h1; rw [← h1, hτ₂]; funext i; simp

/-- **First-order Malliavin derivative of $I_j^{T,M}(f)$** for any symmetric kernel `f`:
for $z \in [0,T]\times[0,M]$ with $z \notin \omega$,
$D_z I_j^{T,M}(f)(\omega) = j \, I_{j-1}^{T,M}(f(\cdot, z))(\omega)$ for $j \ge 1$ and $0$ for
$j = 0$. -/
theorem diffOne_wienerItoIntTM {T M : ℝ≥0} {z : SpaceX} (hz : z ∈ rectTM T M)
    {ω : ConfigX} (hzω : z ∉ ω.pts) :
    ∀ (j : ℕ) (f : (Fin j → SpaceX) → ℝ), IsSymmetricFun f →
      diffOne z (wienerItoIntTM T M j f) ω = match j with
        | 0 => 0
        | d + 1 => ((d + 1 : ℕ) : ℝ) * wienerItoIntTM T M d (fun y ↦ f (Fin.snoc y z)) ω
  | 0, _, _ => by simp [diffOne_def]
  | d + 1, f, hf => by
    rw [diffOne_def, wienerItoIntTM_def, wienerItoIntTM_def]; dsimp only
    rw [wienerItoIntTM_def, ← Finset.sum_sub_distrib]
    let φ (J : Finset (Fin (d + 1))) (x : Fin J.card → SpaceX) : ℝ :=
      ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (d + 1 - J.card)
    simp_rw [show ∀ J : Finset (Fin (d + 1)),
        (fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (d + 1 - J.card)) = φ J from
        fun _ ↦ rfl,
      show ∀ J : Finset (Fin (d + 1)),
          (-1 : ℝ) ^ (d + 1 - J.card) * factorialIntTM T M J.card (φ J) (addOnePoint z ω) -
            (-1 : ℝ) ^ (d + 1 - J.card) * factorialIntTM T M J.card (φ J) ω =
          (-1 : ℝ) ^ (d + 1 - J.card) * diffOne z (factorialIntTM T M J.card (φ J)) ω from
        fun J ↦ by rw [diffOne_def]; ring]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (d + 2))
        (fun J _ ↦ mem_range_card_succ J), Finset.sum_range_succ']
    have hzero : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (d + 1)) ↦ J.card = 0),
        (-1 : ℝ) ^ (d + 1 - J.card) * diffOne z (factorialIntTM T M J.card (φ J)) ω) = 0 :=
      Finset.sum_eq_zero fun J hJ ↦ by
        have hc0 : J.card = 0 := (Finset.mem_filter.mp hJ).2
        have hc : ∀ η, factorialIntTM T M J.card (φ J) η = factorialIntTM T M J.card (φ J) ω :=
          fun η ↦ by rw [factorialIntTM_finCongr hc0, factorialIntTM_finCongr hc0,
            factorialIntTM_zero, factorialIntTM_zero]
        rw [diffOne_def, hc (addOnePoint z ω), sub_self, mul_zero]
    rw [hzero, add_zero, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.range (d + 1)) (fun K _ ↦ mem_range_card_succ K), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    let K₀ : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 < k)
    have hK₀ : K₀.card = k := card_filter_lt_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    let ψ (K : Finset (Fin d)) (x : Fin K.card → SpaceX) : ℝ :=
      ∫ y, f (Fin.snoc (mergeTuple K x y) z) ∂rectMeasureTM T M (d - K.card)
    let I_k : ℝ := factorialIntTM T M K₀.card (ψ K₀) ω
    let sJ := Finset.univ.filter (fun J : Finset (Fin (d + 1)) ↦ J.card = k + 1)
    let sK := Finset.univ.filter (fun K : Finset (Fin d) ↦ K.card = k)
    have hLHS_k : (∑ J ∈ sJ,
        (-1 : ℝ) ^ (d + 1 - J.card) * diffOne z (factorialIntTM T M J.card (φ J)) ω) =
        ((d + 1).choose (k + 1) : ℝ) * ((-1 : ℝ) ^ (d - k) * ((k + 1 : ℕ) : ℝ) * I_k) := by
      have hc : (∑ J ∈ sJ,
          (-1 : ℝ) ^ (d + 1 - J.card) * diffOne z (factorialIntTM T M J.card (φ J)) ω) =
          ∑ _J ∈ sJ, (-1 : ℝ) ^ (d - k) * ((k + 1 : ℕ) : ℝ) * I_k :=
        Finset.sum_congr rfl fun J hJ ↦ by
          have hcJ : J.card = k + 1 := (Finset.mem_filter.mp hJ).2
          rw [diffOne_factorialIntTM_mergeTuple hz hzω hf J hcJ K₀ hK₀, hcJ, Nat.succ_sub_succ]
          ring
      rw [hc, Finset.sum_const, show sJ.card = (d + 1).choose (k + 1) by simp [sJ], nsmul_eq_mul]
    have hRHS_k : (∑ K ∈ sK, (-1 : ℝ) ^ (d - K.card) * factorialIntTM T M K.card (ψ K) ω) =
        (d.choose k : ℝ) * ((-1 : ℝ) ^ (d - k) * I_k) := by
      have hc : (∑ K ∈ sK, (-1 : ℝ) ^ (d - K.card) * factorialIntTM T M K.card (ψ K) ω) =
          ∑ _K ∈ sK, (-1 : ℝ) ^ (d - k) * I_k := Finset.sum_congr rfl fun K hK ↦ by
        have hcK : K.card = k := (Finset.mem_filter.mp hK).2
        have hIK : factorialIntTM T M K.card (ψ K) ω = I_k := by
          dsimp only [I_k, ψ]
          rw [factorialIntTM_finCongr hcK, factorialIntTM_finCongr hK₀]; congr 1; funext x
          rw [rectMeasureTM_integral_finCongr (by omega : d - K.card = d - k),
            rectMeasureTM_integral_finCongr (by omega : d - K₀.card = d - k)]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
          obtain ⟨τ, hτ⟩ := mergeTuple_perm_K z K K₀ hcK hK₀ x y
          change f (Fin.snoc (mergeTuple K (x ∘ Fin.cast hcK)
            (y ∘ Fin.cast (by omega : d - K.card = d - k))) z) =
            f (Fin.snoc (mergeTuple K₀ (x ∘ Fin.cast hK₀)
              (y ∘ Fin.cast (by omega : d - K₀.card = d - k))) z)
          rw [hτ]; exact (isSymmetricFun_iff.mp hf) τ _
        rw [hIK, hcK]
      rw [hc, Finset.sum_const, show sK.card = d.choose k by simp [sK], nsmul_eq_mul]
    rw [hLHS_k, hRHS_k]
    have hchoose : ((d + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((d + 1 : ℕ) : ℝ) * (d.choose k : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq d k).symm
    calc ((d + 1).choose (k + 1) : ℝ) * ((-1 : ℝ) ^ (d - k) * ((k + 1 : ℕ) : ℝ) * I_k)
        = (((d + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ (d - k) * I_k) := by
          ring
      _ = ((d + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((-1 : ℝ) ^ (d - k) * I_k)) := by
          rw [hchoose]; ring

/-- **First-order Malliavin derivative of $I_j^{T,M}(h^{\otimes j})$**:
for $z \in [0,T]\times[0,M]$ with $z \notin \omega$,
$D_z I_j^{T,M}(h^{\otimes j})(\omega) = j \, h(z) \, I_{j-1}^{T,M}(h^{\otimes (j-1)})(\omega)$
for $j \ge 1$ and $0$ for $j = 0$. -/
theorem diffOne_wienerItoIntTM_tensorPow {T M : ℝ≥0} {z : SpaceX} (hz : z ∈ rectTM T M)
    {ω : ConfigX} (hzω : z ∉ ω.pts) (h : SpaceX → ℝ) :
    ∀ j : ℕ, diffOne z (wienerItoIntTM T M j (tensorPow h j)) ω = match j with
      | 0 => 0
      | d + 1 => ((d + 1 : ℕ) : ℝ) * h z * wienerItoIntTM T M d (tensorPow h d) ω
  | 0 => diffOne_wienerItoIntTM hz hzω 0 _ (isSymmetricFun_tensorPow h 0)
  | d + 1 => by
    rw [diffOne_wienerItoIntTM hz hzω (d + 1) _ (isSymmetricFun_tensorPow h (d + 1))]; dsimp only
    rw [show (fun y : Fin d → SpaceX ↦ tensorPow h (d + 1) (Fin.snoc y z)) =
        fun y ↦ h z * tensorPow h d y from funext fun y ↦ by
      simp only [tensorPow_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring,
      wienerItoIntTM_const_mul, mul_assoc]

private lemma iterDiff_finCongr {m n : ℕ} (h : m = n) (x : Fin n → SpaceX) (F : ConfigX → ℝ)
    (ω : ConfigX) : iterDiff (x ∘ Fin.cast h) F ω = iterDiff x F ω := by subst h; rfl

private lemma iterDiff_succ_eq_iterDiff_tail {k : ℕ} (x : Fin (k + 1) → SpaceX)
    (hx_inj : Function.Injective x) {ω : ConfigX} (hxω : ∀ i, x i ∉ ω.pts)
    {F G : ConfigX → ℝ} (hFG : ∀ {η : ConfigX}, x 0 ∉ η.pts → diffOne (x 0) F η = G η) :
    iterDiff x F ω = iterDiff (Fin.tail x) G ω := by
  have hcast : x ∘ Fin.cast (Nat.add_comm 1 k) = Fin.append (fun _ : Fin 1 ↦ x 0) (Fin.tail x) := by
    funext ⟨i, hi⟩; rcases i with _ | j
    · change x ⟨0, _⟩ = Fin.append (fun _ : Fin 1 ↦ x 0) (Fin.tail x) (Fin.castAdd k 0)
      rw [Fin.append_left]; rfl
    · have h1 : (⟨j + 1, hi⟩ : Fin (1 + k)) = Fin.natAdd 1 ⟨j, by omega⟩ := by
        ext; simp [Nat.add_comm]
      change x ((⟨j + 1, hi⟩ : Fin (1 + k)).cast (Nat.add_comm 1 k)) =
        Fin.append (fun _ : Fin 1 ↦ x 0) (Fin.tail x) ⟨j + 1, hi⟩
      rw [h1, Fin.append_right]; exact congrArg x (Fin.ext (Nat.add_comm 1 j))
  rw [← iterDiff_finCongr (Nat.add_comm 1 k) x F ω, hcast, iterDiff_append,
    iterDiff_eq_sum_powerset, iterDiff_eq_sum_powerset]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hnot : x 0 ∉ (addFinset (Fin.tail x) J ω).pts := by
    simp only [addFinset_def, PointConfig.pts_union, Set.mem_union, Finset.coe_image,
      Set.mem_image, Finset.mem_coe]
    rintro (hω | ⟨j, _, hj⟩)
    · exact hxω 0 hω
    · exact Fin.succ_ne_zero j (hx_inj (by simpa [Fin.tail] using hj))
  rw [iterDiff_succ, show iterDiff (Fin.init (fun _ : Fin 1 ↦ x 0)) F = F from
    funext fun η ↦ iterDiff_zero _ F η, hFG hnot]

private lemma isSymmetricFun_snoc {d : ℕ} {f : (Fin (d + 1) → SpaceX) → ℝ}
    (hf : IsSymmetricFun f) (z : SpaceX) :
    IsSymmetricFun (fun y : Fin d → SpaceX ↦ f (Fin.snoc y z)) := by
  rw [isSymmetricFun_iff]; intro σ y
  let fPerm : Fin (d + 1) → Fin (d + 1) :=
    Fin.snoc (fun i : Fin d ↦ (σ i).castSucc) (Fin.last d)
  have hf_inj : Function.Injective fPerm := by
    intro i j hij; rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [fPerm, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (σ.injective (Fin.castSucc_injective d hij))
    · simp only [fPerm, Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact False.elim (Fin.castSucc_ne_last _ hij)
    · simp only [fPerm, Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact False.elim (Fin.castSucc_ne_last _ hij.symm)
    · rfl
  let τ := Equiv.ofBijective fPerm
    ((Fintype.bijective_iff_injective_and_card fPerm).mpr ⟨hf_inj, rfl⟩)
  have hsnoc : Fin.snoc (y ∘ σ) z = (Fin.snoc y z) ∘ τ := by
    funext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;> simp [τ, fPerm]
  rw [hsnoc]; exact (isSymmetricFun_iff.mp hf) τ (Fin.snoc y z)

private lemma isSymmetricFun_append_tail_snoc {d k : ℕ} (hkd : k ≤ d)
    {f : (Fin (d + 1) → SpaceX) → ℝ} (hf : IsSymmetricFun f)
    (x : Fin (k + 1) → SpaceX) (y : Fin (d - k) → SpaceX) :
    f (Fin.snoc (Fin.append (Fin.tail x) y ∘ Fin.cast (Nat.add_sub_of_le hkd).symm) (x 0)) =
      f (Fin.append x y ∘ Fin.cast (show d + 1 = k + 1 + (d - k) by omega)) := by
  have hkd' : k + (d - k) = d := Nat.add_sub_of_le hkd
  have hkd1 : k + 1 + (d - k) = d + 1 := by omega
  let e1 : (Fin k ⊕ Fin (d - k)) ⊕ Fin 1 ≃ Fin (d + 1) :=
    ((finSumFinEquiv.trans (finCastEquiv hkd')).sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv
  let eTail : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
    finSumFinEquiv.trans (finCastEquiv (Nat.add_comm 1 k))
  let e2 : (Fin k ⊕ Fin (d - k)) ⊕ Fin 1 ≃ Fin (d + 1) :=
    (((Equiv.sumAssoc (Fin k) (Fin (d - k)) (Fin 1)).trans
      ((Equiv.refl (Fin k)).sumCongr (Equiv.sumComm (Fin (d - k)) (Fin 1)))).trans
      (Equiv.sumAssoc (Fin k) (Fin 1) (Fin (d - k))).symm).trans
    ((((Equiv.sumComm (Fin k) (Fin 1)).trans eTail).sumCongr (Equiv.refl (Fin (d - k)))).trans
      (finSumFinEquiv.trans (finCastEquiv hkd1)))
  let v : (Fin k ⊕ Fin (d - k)) ⊕ Fin 1 → SpaceX :=
    Sum.elim (Sum.elim (Fin.tail x) y) (fun _ ↦ x 0)
  have hx_elim : x = Sum.elim (fun _ : Fin 1 ↦ x 0) (Fin.tail x) ∘ eTail.symm :=
    comp_equiv_of_eq_comp eTail (funext fun s ↦ by
      rcases s with a | b
      · simp [eTail, finCastEquiv, Fin.eq_zero a]; rfl
      · simp only [Function.comp_apply, eTail, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finCastEquiv, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Sum.elim_inr, Fin.tail]
        congr 1; ext; simp)
  have hL : Fin.snoc (Fin.append (Fin.tail x) y ∘ Fin.cast hkd'.symm) (x 0) = v ∘ e1.symm :=
    comp_equiv_of_eq_comp e1 (funext fun s ↦ by
      rw [snoc_eq_elim, append_eq_elim]
      rcases s with (a | b) | c <;> simp [e1, v, finCastEquiv, Fin.eq_zero])
  have hR : Fin.append x y ∘ Fin.cast hkd1.symm = v ∘ e2.symm :=
    comp_equiv_of_eq_comp e2 (funext fun s ↦ by
      rw [append_eq_elim, hx_elim]
      rcases s with (a | b) | c <;> simp [e2, v, finCastEquiv, Fin.eq_zero])
  rw [hL, hR, show v ∘ e1.symm = (v ∘ e2.symm) ∘ (e1.symm.trans e2) from funext fun _ ↦ by simp]
  exact (isSymmetricFun_iff.mp hf) (e1.symm.trans e2) (v ∘ e2.symm)

private lemma wienerItoIntTM_finCongr {T M : ℝ≥0} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (f : (Fin m₁ → SpaceX) → ℝ) (ω : ConfigX) :
    wienerItoIntTM T M m₁ f ω = wienerItoIntTM T M m₂ (fun y ↦ f (y ∘ Fin.cast h)) ω := by
  subst h; rfl

/-- **Iterated Malliavin derivative of $I_j^{T,M}(f)$ for $k \le j$** on general symmetric kernels:
for distinct $(x_1, \dots, x_k) \in ([0, T] \times [0, M])^k$ disjoint from $\omega$,
$$D^k_{(x_1,\dots,x_k)} I_j^{T,M}(f)(\omega) =
\frac{j!}{(j-k)!} I_{j-k}^{T,M}(f(x_1,\dots,x_k,\cdot))(\omega).$$ -/
theorem iterDiff_wienerItoIntTM_le {T M : ℝ≥0} :
    ∀ {j k : ℕ} (hkj : k ≤ j) {f : (Fin j → SpaceX) → ℝ}, IsSymmetricFun f →
      ∀ (x : Fin k → SpaceX), Function.Injective x → (∀ i, x i ∈ rectTM T M) →
      ∀ {ω : ConfigX}, (∀ i, x i ∉ ω.pts) →
        iterDiff x (wienerItoIntTM T M j f) ω =
          ((Nat.factorial j / Nat.factorial (j - k) : ℕ) : ℝ) * wienerItoIntTM T M (j - k)
            (fun y ↦ f (Fin.append x y ∘ Fin.cast (Nat.add_sub_of_le hkj).symm)) ω
  | j, 0, hkj, f, _, x, _, _, ω, _ => by
    rw [iterDiff_zero, show Nat.factorial j / Nat.factorial (j - 0) = 1 from by
        rw [Nat.sub_zero, Nat.div_self (Nat.factorial_pos j)],
      Nat.cast_one, one_mul, wienerItoIntTM_finCongr (Nat.sub_zero j).symm f ω]
    congr 1; funext y; congr 1; funext ⟨m, hm⟩
    have hcast : (⟨m, hm⟩ : Fin j).cast (Nat.add_sub_of_le hkj).symm =
        Fin.natAdd 0 ⟨m, by omega⟩ := by ext; simp
    change y ((⟨m, hm⟩ : Fin (j - 0)).cast (Nat.sub_zero j).symm |> fun i ↦
      ⟨i.1, by omega⟩) = Fin.append x y ((⟨m, hm⟩ : Fin j).cast (Nat.add_sub_of_le hkj).symm)
    rw [hcast, Fin.append_right]; rfl
  | j, k + 1, hkj, f, hf, x, hx_inj, hxR, ω, hxω => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨d, rfl⟩
    have hkd : k ≤ d := Nat.le_of_succ_le_succ hkj
    rw [iterDiff_succ_eq_iterDiff_tail x hx_inj hxω
      (F := wienerItoIntTM T M (d + 1) f)
      (G := fun η ↦ ((d + 1 : ℕ) : ℝ) * wienerItoIntTM T M d (fun w ↦ f (Fin.snoc w (x 0))) η)
      (fun {η} h0 ↦ diffOne_wienerItoIntTM (hxR 0) h0 (d + 1) f hf), iterDiff_const_mul,
      iterDiff_wienerItoIntTM_le hkd (isSymmetricFun_snoc hf (x 0)) (Fin.tail x)
        (hx_inj.comp (Fin.succ_injective k)) (fun i ↦ hxR i.succ) (fun i ↦ hxω i.succ),
      ← mul_assoc]
    have hfac : ((d + 1 : ℕ) : ℝ) * ((Nat.factorial d / Nat.factorial (d - k) : ℕ) : ℝ) =
        ((Nat.factorial (d + 1) / Nat.factorial (d + 1 - (k + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [← Nat.mul_div_assoc (d + 1) (Nat.factorial_dvd_factorial (by omega)),
        ← Nat.factorial_succ, Nat.succ_sub_succ])
    rw [hfac]; congr 1; have hsub : d - k = d + 1 - (k + 1) := (Nat.succ_sub_succ d k).symm
    rw [wienerItoIntTM_finCongr hsub _ ω]; congr 1; funext y
    refine (isSymmetricFun_append_tail_snoc hkd hf x (y ∘ Fin.cast hsub)).trans ?_
    congr 1; funext i; dsimp only [Function.comp_apply]; by_cases hi : i.1 < k + 1
    · rw [show i.cast (by omega : d + 1 = k + 1 + (d - k)) = Fin.castAdd (d - k) ⟨i.1, hi⟩ from rfl,
        show i.cast (by omega : d + 1 = k + 1 + (d + 1 - (k + 1))) =
          Fin.castAdd (d + 1 - (k + 1)) ⟨i.1, hi⟩ from rfl, Fin.append_left, Fin.append_left]
    · rw [show i.cast (by omega : d + 1 = k + 1 + (d - k)) =
          Fin.natAdd (k + 1) ⟨i.1 - (k + 1), by omega⟩ from by ext; simp; omega,
        show i.cast (by omega : d + 1 = k + 1 + (d + 1 - (k + 1))) =
          Fin.natAdd (k + 1) ⟨i.1 - (k + 1), by omega⟩ from by ext; simp; omega,
        Fin.append_right, Fin.append_right]
      exact congrArg y (Fin.ext rfl)

/-- **Iterated Malliavin derivative of $I_j^{T,M}(f)$ for $k > j$**:
$D^k_{(x_1,\dots,x_k)} I_j^{T,M}(f) = 0$ for any symmetric kernel `f`. -/
theorem iterDiff_wienerItoIntTM_gt {T M : ℝ≥0} :
    ∀ {j k : ℕ}, j < k → ∀ {f : (Fin j → SpaceX) → ℝ}, IsSymmetricFun f →
      ∀ (x : Fin k → SpaceX), Function.Injective x → (∀ i, x i ∈ rectTM T M) →
      ∀ {ω : ConfigX}, (∀ i, x i ∉ ω.pts) → iterDiff x (wienerItoIntTM T M j f) ω = 0
  | 0, k, hk, f, _, x, _, _, ω, _ => by
    rw [show wienerItoIntTM T M 0 f = fun _ ↦ f Fin.elim0 from funext fun _ ↦ by simp]
    exact iterDiff_const hk x (f Fin.elim0) ω
  | j + 1, k, hjk, f, hf, x, hx_inj, hxR, ω, hxω => by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    rw [iterDiff_succ_eq_iterDiff_tail x hx_inj hxω
      (F := wienerItoIntTM T M (j + 1) f)
      (G := fun η ↦ ((j + 1 : ℕ) : ℝ) * wienerItoIntTM T M j (fun w ↦ f (Fin.snoc w (x 0))) η)
      (fun {η} h0 ↦ diffOne_wienerItoIntTM (hxR 0) h0 (j + 1) f hf),
      iterDiff_const_mul,
      iterDiff_wienerItoIntTM_gt (by omega : j < k') (isSymmetricFun_snoc hf (x 0))
        (Fin.tail x) (hx_inj.comp (Fin.succ_injective k')) (fun i ↦ hxR i.succ)
        (fun i ↦ hxω i.succ), mul_zero]

/-- **Iterated Malliavin derivative of $I_j^{T,M}(h^{\otimes j})$ for $k \le j$**:
for distinct $(x_1, \dots, x_k) \in ([0, T] \times [0, M])^k$ disjoint from $\omega$,
$$D^k_{(x_1,\dots,x_k)} I_j^{T,M}(h^{\otimes j})(\omega) =
\frac{j!}{(j-k)!} I_{j-k}^{T,M}(h^{\otimes (j-k)})(\omega) \prod_{i=1}^k h(x_i).$$ -/
theorem iterDiff_wienerItoIntTM_tensorPow_le {T M : ℝ≥0} (h : SpaceX → ℝ)
    {j k : ℕ} (hkj : k ≤ j) (x : Fin k → SpaceX) (hx_inj : Function.Injective x)
    (hxR : ∀ i, x i ∈ rectTM T M) {ω : ConfigX} (hxω : ∀ i, x i ∉ ω.pts) :
    iterDiff x (wienerItoIntTM T M j (tensorPow h j)) ω =
      ((Nat.factorial j / Nat.factorial (j - k) : ℕ) : ℝ) *
        wienerItoIntTM T M (j - k) (tensorPow h (j - k)) ω * ∏ i : Fin k, h (x i) := by
  rw [iterDiff_wienerItoIntTM_le hkj (isSymmetricFun_tensorPow h j) x hx_inj hxR hxω]
  have hfac : (fun y : Fin (j - k) → SpaceX ↦
      tensorPow h j (Fin.append x y ∘ Fin.cast (Nat.add_sub_of_le hkj).symm)) =
      fun y ↦ (∏ i : Fin k, h (x i)) * tensorPow h (j - k) y := funext fun y ↦ by
    rw [tensorPow_apply]; simp_rw [Function.comp_apply]
    rw [Fintype.prod_equiv (finCastEquiv (Nat.add_sub_of_le hkj).symm)
      (fun i ↦ h (Fin.append x y (i.cast (Nat.add_sub_of_le hkj).symm)))
      (fun i ↦ h (Fin.append x y i)) (fun _ ↦ rfl)]
    simp [Fin.prod_univ_add]
  rw [hfac, wienerItoIntTM_const_mul]; ring

/-- **Iterated Malliavin derivative of $I_j^{T,M}(h^{\otimes j})$ for $k > j$**:
for distinct $(x_1, \dots, x_k) \in ([0, T] \times [0, M])^k$ disjoint from $\omega$,
$D^k_{(x_1,\dots,x_k)} I_j^{T,M}(h^{\otimes j})(\omega) = 0$. -/
theorem iterDiff_wienerItoIntTM_tensorPow_gt {T M : ℝ≥0} (h : SpaceX → ℝ)
    {j k : ℕ} (hjk : j < k) (x : Fin k → SpaceX) (hx_inj : Function.Injective x)
    (hxR : ∀ i, x i ∈ rectTM T M) {ω : ConfigX} (hxω : ∀ i, x i ∉ ω.pts) :
    iterDiff x (wienerItoIntTM T M j (tensorPow h j)) ω = 0 :=
  iterDiff_wienerItoIntTM_gt hjk (isSymmetricFun_tensorPow h j) x hx_inj hxR hxω

end Papers.arxiv_2209_01972
