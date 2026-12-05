module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kay Barshad, Aviv Gibali, and Simeon Reich, "Unrestricted Douglas-Rachford algorithms for solving
convex feasibility problems in Hilbert space", arXiv:2204.00275 (staged source arXiv051122.tex),
https://arxiv.org/abs/2204.00275. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Defs
public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.DouglasRachford
public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Opial
public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.UnrestrictedProduct

/-!
# Preliminaries from Section 1 and Section 2 of Barshad–Gibali–Reich

This module connects the operator-theoretic and fixed-point preliminaries cited in Sections 1 and 2
of Barshad–Gibali–Reich (`arXiv:2204.00275`, `arXiv051122.tex`) to
their underlying `PaperLib.Analysis.StronglyNonexpansive.*` formalizations.

## Main declarations

- `UnrestrictedDouglasRachford.fixedPoints_relaxation_eq`: $\mathrm{Fix}(T_\lambda) =
  \mathrm{Fix}(T)$ for $\lambda \in (0, 2]$.
- `UnrestrictedDouglasRachford.nonexpansive_comp`,
  `UnrestrictedDouglasRachford.nonexpansive_finComp`: closure of nonexpansive operators under
  binary and finite composition.
- `UnrestrictedDouglasRachford.quasiNonexpansive_of_nonexpansive`: nonexpansive operators with a
  fixed point are quasi-nonexpansive.
- `UnrestrictedDouglasRachford.firmlyNonexpansive_tfae`: three-way characterization of firm
  nonexpansiveness.
- `UnrestrictedDouglasRachford.relaxedFirmlyNonexpansive_iff_averaged`: equivalence between
  $\lambda$-relaxed firm nonexpansiveness and $(2^{-1}\lambda)$-averagedness for
  $\lambda \in (0, 2)$.
- `UnrestrictedDouglasRachford.finComp_relaxedFirmlyNonexpansive`,
  `UnrestrictedDouglasRachford.finComp_averaged`: finite-composition closure and common fixed-point
  preservation for relaxed firmly nonexpansive and averaged operators.
- `UnrestrictedDouglasRachford.hilbertProjection_firmlyNonexpansive`,
  `UnrestrictedDouglasRachford.hilbertProjection_averaged`: firm nonexpansiveness and
  $(1/2)$-averagedness of metric projections onto nonempty closed convex sets.
- `UnrestrictedDouglasRachford.stronglyNonexpansive_relaxation_of_firmlyNonexpansive`,
  `UnrestrictedDouglasRachford.stronglyNonexpansive_of_averaged`,
  `UnrestrictedDouglasRachford.asymptoticallyRegular_of_stronglyNonexpansive`: strong
  nonexpansiveness of relaxations of firmly nonexpansive maps and averaged maps, and asymptotic
  regularity when a fixed point exists.
- `UnrestrictedDouglasRachford.weaklyRegular_of_nonexpansive`,
  `UnrestrictedDouglasRachford.generalizedOpial_weakConvergence`,
  `UnrestrictedDouglasRachford.opial_weakConvergence`: weak regularity of nonexpansive operators,
  generalized Opial convergence, and Opial's weak convergence theorem.
- `UnrestrictedDouglasRachford.fixedPoints_rSetDR_eq_iInter`,
  `UnrestrictedDouglasRachford.dyeReich_two_weakConvergence`,
  `UnrestrictedDouglasRachford.dyeReich_quasiPeriodic_weakConvergence`,
  `UnrestrictedDouglasRachford.dyeReich_lemma1_fixedPt`,
  `UnrestrictedDouglasRachford.dyeReich_lemma3_uniqueCluster`: Censor–Mansour fixed-point identity
  for the $r$-set Douglas–Rachford operator and Dye–Reich unrestricted-product results.

## Source correspondence

Anchored to `arXiv051122.tex`:
- Section 1:
  - : `fixedPoints_relaxation_eq`.
  - : `nonexpansive_comp`, `nonexpansive_finComp`.
  - : `quasiNonexpansive_of_nonexpansive`.
  - : `firmlyNonexpansive_tfae`.
  - : `relaxedFirmlyNonexpansive_iff_averaged`.
  - : `finComp_relaxedFirmlyNonexpansive`.
  - : `finComp_averaged`.
  - : `hilbertProjection_firmlyNonexpansive`, `hilbertProjection_averaged`.
  - : `stronglyNonexpansive_relaxation_of_firmlyNonexpansive`.
  - : `stronglyNonexpansive_of_averaged`.
  - :
    `asymptoticallyRegular_of_stronglyNonexpansive`.
  - : `weaklyRegular_of_nonexpansive`.
  - : `generalizedOpial_weakConvergence`.
  - : `opial_weakConvergence`.
- Section 2:
  - : `fixedPoints_rSetDR_eq_iInter`.
  - : `dyeReich_two_weakConvergence`.
  - : `dyeReich_quasiPeriodic_weakConvergence`.
  - : `dyeReich_lemma1_fixedPt`.
  - : `dyeReich_lemma3_uniqueCluster`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

open Filter Topology PaperLib.StronglyNonexpansive

namespace UnrestrictedDouglasRachford

section Section1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fixed points of a $\lambda$-relaxation $T_\lambda = (1-\lambda)\mathrm{Id} + \lambda T$
coincide with fixed points of $T$ whenever $\lambda \in (0, 2]$. -/
theorem fixedPoints_relaxation_eq {T : E → E} {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 2) :
    Function.fixedPoints (krasnoselskiiAvg lam T) = Function.fixedPoints T :=
  fixedPoints_krasnoselskiiAvg hlam.1.ne' T

omit [InnerProductSpace ℝ E] in
/-- Composition of two nonexpansive ($1$-Lipschitz) operators is nonexpansive. -/
theorem nonexpansive_comp {T₁ T₂ : E → E} (hT₂ : LipschitzWith 1 T₂) (hT₁ : LipschitzWith 1 T₁) :
    LipschitzWith 1 (T₂ ∘ T₁) := by
  simpa only [mul_one] using hT₂.comp hT₁

omit [InnerProductSpace ℝ E] in
/-- Finite composition of nonexpansive ($1$-Lipschitz) operators is nonexpansive. -/
theorem nonexpansive_finComp (n : ℕ) (T : Fin n → E → E) (hT : ∀ i : Fin n, LipschitzWith 1 (T i)) :
    LipschitzWith 1 (finComp n T) :=
  lipschitzWith_one_finComp n T hT

omit [InnerProductSpace ℝ E] in
/-- Every nonexpansive operator with at least one fixed point is quasi-nonexpansive. -/
theorem quasiNonexpansive_of_nonexpansive {T : E → E} (hT : LipschitzWith 1 T)
    (hfix : (Function.fixedPoints T).Nonempty) :
    IsQuasiNonexpansiveOn Set.univ T := by
  refine ⟨(fixedPointsOn_univ T).symm ▸ hfix, fun x _ z hz ↦ ?_⟩
  have hd := hT.dist_le_mul x z
  rw [hz.2.eq, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hd
  exact hd

/-- Three-way characterization of firm nonexpansiveness on a real inner product space:
(i) $T$ is firmly nonexpansive, (ii) every $\lambda$-relaxation $T_\lambda$ ($\lambda \in [0, 2]$)
is nonexpansive, (iii) $T = \frac{1}{2}(\mathrm{Id} + N)$ for some nonexpansive $N$. -/
theorem firmlyNonexpansive_tfae (T : E → E) :
    List.TFAE [
      IsFirmlyNonexpansive T,
      ∀ lam ∈ Set.Icc (0 : ℝ) 2, LipschitzWith 1 (krasnoselskiiAvg lam T),
      ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 / 2 : ℝ) • (x + N x)
    ] :=
  isFirmlyNonexpansive_tfae_relaxation T

/-- For $\lambda \in (0, 2)$, an operator is $\lambda$-relaxed firmly nonexpansive if and only
if it is $(2^{-1}\lambda)$-averaged. -/
theorem relaxedFirmlyNonexpansive_iff_averaged {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (T : E → E) :
    (∃ U : E → E, IsFirmlyNonexpansive U ∧ T = krasnoselskiiAvg lam U) ↔
      IsAveraged (2⁻¹ * lam) T := by
  simpa only [inv_mul_eq_div] using (isAveraged_half_mul_iff hlam T).symm

/-- Finite composition of $n \ge 1$ operators that are $\lambda_i$-relaxed firmly nonexpansive
($\lambda_i \in (0, 2)$) is $\lambda$-relaxed firmly nonexpansive for some $\lambda \in (0, 2)$,
and preserves nonempty common fixed-point sets. -/
theorem finComp_relaxedFirmlyNonexpansive {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (hlam : ∀ i : Fin n, lam i ∈ Set.Ioo (0 : ℝ) 2) (T : Fin n → E → E)
    (hT : ∀ i : Fin n, ∃ U : E → E, IsFirmlyNonexpansive U ∧ T i = krasnoselskiiAvg (lam i) U) :
    (∃ l ∈ Set.Ioo (0 : ℝ) 2, ∃ U : E → E,
      IsFirmlyNonexpansive U ∧ finComp n T = krasnoselskiiAvg l U) ∧
    ((⋂ i : Fin n, Function.fixedPoints (T i)).Nonempty →
      Function.fixedPoints (finComp n T) = ⋂ i : Fin n, Function.fixedPoints (T i)) :=
  ⟨isRelaxedFNE_finComp hn lam hlam T hT,
    fun hne ↦ fixedPoints_finComp_of_relaxedFNE hn lam hlam T hT hne⟩

/-- Finite composition of $n \ge 1$ operators that are $\alpha_i$-averaged ($\alpha_i \in (0, 1)$)
is $\alpha$-averaged for some $\alpha \in (0, 1)$, and preserves nonempty common fixed-point
sets. -/
theorem finComp_averaged {n : ℕ} (hn : 0 < n) (alpha : Fin n → ℝ) (T : Fin n → E → E)
    (hT : ∀ i : Fin n, IsAveraged (alpha i) (T i)) :
    (∃ a ∈ Set.Ioo (0 : ℝ) 1, IsAveraged a (finComp n T)) ∧
    ((⋂ i : Fin n, Function.fixedPoints (T i)).Nonempty →
      Function.fixedPoints (finComp n T) = ⋂ i : Fin n, Function.fixedPoints (T i)) :=
  ⟨isAveraged_finComp hn alpha T hT, fun hne ↦ fixedPoints_finComp hn alpha T hT hne⟩

/-- The metric projection $P_C$ onto a nonempty closed convex subset $C$ of a real Hilbert space
is firmly nonexpansive. -/
theorem hilbertProjection_firmlyNonexpansive [CompleteSpace E] {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) :
    IsFirmlyNonexpansive (GameTheory.hilbertProjection C hne hcl.isComplete hconv) :=
  GameTheory.isFirmlyNonexpansive_hilbertProjection C hne hcl.isComplete hconv

/-- The metric projection $P_C$ onto a nonempty closed convex subset $C$ of a real Hilbert space
is $(1/2)$-averaged (and hence averaged). -/
theorem hilbertProjection_averaged [CompleteSpace E] {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) :
    IsAveraged (1 / 2 : ℝ) (GameTheory.hilbertProjection C hne hcl.isComplete hconv) :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mp
    (hilbertProjection_firmlyNonexpansive hne hcl hconv)

/-- Every $\lambda$-relaxation ($\lambda \in (0, 2)$) of a firmly nonexpansive operator is
strongly nonexpansive. -/
theorem stronglyNonexpansive_relaxation_of_firmlyNonexpansive {T : E → E}
    (hT : IsFirmlyNonexpansive T) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) :
    IsStronglyNonexpansive (krasnoselskiiAvg lam T) :=
  isStronglyNonexpansive_krasnoselskiiAvg_of_isFirmlyNonexpansive hT hlam

/-- Every averaged operator on a real inner product space is strongly nonexpansive. -/
theorem stronglyNonexpansive_of_averaged {alpha : ℝ} {T : E → E} (hT : IsAveraged alpha T) :
    IsStronglyNonexpansive T :=
  hT.isStronglyNonexpansive

omit [InnerProductSpace ℝ E] in
/-- Every strongly nonexpansive operator with a fixed point is asymptotically regular. -/
theorem asymptoticallyRegular_of_stronglyNonexpansive {T : E → E} (hT : IsStronglyNonexpansive T)
    (hfix : (Function.fixedPoints T).Nonempty) :
    IsAsymptoticallyRegularOn Set.univ T :=
  hT.isAsymptoticallyRegularOn hfix

/-- Every nonexpansive ($1$-Lipschitz) operator $T : E \to E$ is weakly regular (satisfies Opial's
demiclosedness principle). -/
theorem weaklyRegular_of_nonexpansive {T : E → E} (hT : LipschitzWith 1 T) :
    IsWeaklyRegularOn Set.univ (fun x : ↥(Set.univ : Set E) ↦ T (x : E)) :=
  lipschitzWith_one_isWeaklyRegularOn_univ hT

/-- **Generalized Opial convergence**: on a subset $C$ of a real Hilbert space $E$, if
$S : C \to E$ is weakly regular with $\mathrm{Fix}(S) \ne \emptyset$, $(T_n)_{n \ge 0}$ are
quasi-nonexpansive self-maps of $C$ satisfying $\mathrm{Fix}(S) \subseteq \bigcap_n
\mathrm{Fix}(T_n)$, and $x_{n+1} = T_n(x_n)$ satisfies $\|S(x_n) - x_n\| \to 0$, then $(x_n)$
converges weakly to a unique $x_* \in \mathrm{Fix}(S)$. -/
theorem generalizedOpial_weakConvergence [CompleteSpace E] {C : Set E}
    {S : ↥C → E} (hS : IsWeaklyRegularOn C S) (hS_fix : {z : ↥C | S z = (z : E)}.Nonempty)
    (T : ℕ → ↥C → ↥C)
    (hT_qne : ∀ n : ℕ, (Function.fixedPoints (T n)).Nonempty ∧
      ∀ x z : ↥C, z ∈ Function.fixedPoints (T n) →
        ‖(T n x : E) - (z : E)‖ ≤ ‖(x : E) - (z : E)‖)
    (hfix_sub : ∀ z : ↥C, S z = (z : E) → ∀ n : ℕ, T n z = z)
    (x₀ : ↥C)
    (hres : Tendsto (fun n ↦ ‖S (stepSeq x₀ T n) - (stepSeq x₀ T n).1‖) atTop (𝓝 0)) :
    ∃! x_star : ↥C, S x_star = (x_star : E) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (stepSeq x₀ T n).1) atTop
        (𝓝 (toWeakSpace ℝ E (x_star : E))) :=
  genOpial_tendsto_toWeakSpace hS hS_fix T hT_qne hfix_sub x₀ hres

/-- **Opial's theorem**: on a nonempty closed convex subset $C$ of a real Hilbert space $E$, if
$T : C \to C$ is nonexpansive and asymptotically regular with $\mathrm{Fix}(T) \ne \emptyset$, then
$(T^n(x_0))$ converges weakly to a unique fixed point $x_* \in \mathrm{Fix}(T)$. -/
theorem opial_weakConvergence [CompleteSpace E] {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    {T : ↥C → ↥C} (hT_ne : LipschitzWith 1 (fun x : ↥C ↦ (T x : E)))
    (hT_areg : ∀ x : ↥C, Tendsto (fun n ↦ ‖(T^[n + 1] x : E) - (T^[n] x : E)‖) atTop (𝓝 0))
    (hT_fix : (Function.fixedPoints T).Nonempty) (x₀ : ↥C) :
    ∃! x_star : ↥C, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀ : E)) atTop
        (𝓝 (toWeakSpace ℝ E (x_star : E))) :=
  opial_tendsto_toWeakSpace hne hcl hconv hT_ne hT_areg hT_fix x₀

end Section1

section Section2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Censor–Mansour fixed-point identity**: for a finite family $\{C_i\}_{i=0}^{r-1}$ of nonempty
closed convex subsets of a real Hilbert space with $\mathrm{int}(\bigcap_i C_i) \ne \emptyset$,
$\mathrm{Fix}(\mathcal{T}_{\{C_i\}}) = \bigcap_i C_i$. -/
theorem fixedPoints_rSetDR_eq_iInter [CompleteSpace E] (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hint : (interior (⋂ i : Fin r, C i)).Nonempty) :
    Function.fixedPoints (rSetDouglasRachford r C hne hcl hconv) = ⋂ i : Fin r, C i :=
  fixedPoints_rSetDouglasRachford_eq_iInter r C hne hcl hconv hint

/-- **Dye–Reich two-operator convergence**: for two strongly nonexpansive operators on a real
Hilbert space with a common fixed point and an infinite-visitation schedule
$h : \mathbb{N} \to \mathrm{Fin}\, 2$, $(P_n x)$ converges weakly to a unique common fixed
point. -/
theorem dyeReich_two_weakConvergence [CompleteSpace E]
    (T : Fin 2 → E → E) (hT : ∀ i : Fin 2, IsStronglyNonexpansive (T i))
    (hfix : (⋂ i : Fin 2, Function.fixedPoints (T i)).Nonempty)
    {h : ℕ → Fin 2} (hinf : ∀ i : Fin 2, (h ⁻¹' {i}).Infinite)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin 2, Function.fixedPoints (T i) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) :=
  tendsto_toWeakSpace_unrestrictedProd_two T hT hfix hinf x

/-- **Dye–Reich $M$-quasi-periodic convergence**: for a finite family of strongly nonexpansive
operators on a real Hilbert space with a common fixed point and an $M$-quasi-periodic schedule onto
$\mathrm{Fin}\, m$, $(P_n x)$ converges weakly to a unique common fixed point. -/
theorem dyeReich_quasiPeriodic_weakConvergence [CompleteSpace E] {m M : ℕ}
    (T : Fin m → E → E) (hT : ∀ i : Fin m, IsStronglyNonexpansive (T i))
    (hfix : (⋂ i : Fin m, Function.fixedPoints (T i)).Nonempty)
    {h : ℕ → Fin m} (hqp : IsQuasiPeriodic M h) (honto : Function.Surjective h)
    (x : E) :
    ∃! x_star : E, x_star ∈ ⋂ i : Fin m, Function.fixedPoints (T i) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (unrestrictedProd T h n x)) atTop
        (𝓝 (toWeakSpace ℝ E x_star)) :=
  tendsto_toWeakSpace_unrestrictedProd_of_isQuasiPeriodic T hT hfix hqp honto x

/-- **Weak fixed-point criterion for nonexpansive operators**: if $T$ is nonexpansive on a real
inner product space, $v_n \rightharpoonup v$, $T(v_n) \rightharpoonup v$, and
$\|v_n\| - \|T(v_n)\| \to 0$, then $T(v) = v$. -/
theorem dyeReich_lemma1_fixedPt {T : E → E}
    (hT : LipschitzWith 1 T) {v : ℕ → E} {v_star : E}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E v_star)))
    (hTv : Tendsto (fun n ↦ toWeakSpace ℝ E (T (v n))) atTop (𝓝 (toWeakSpace ℝ E v_star)))
    (hnorm : Tendsto (fun n ↦ ‖v n‖ - ‖T (v n)‖) atTop (𝓝 0)) :
    v_star ∈ Function.fixedPoints T :=
  isFixedPt_of_tendsto_toWeakSpace_of_tendsto_norm_sub hT hv hTv hnorm

/-- **Uniqueness of common fixed-point weak cluster limits**: on a real inner product space, any
two weak subsequential limits of $(P_n x)$ lying in $\bigcap_{\alpha} \mathrm{Fix}(T_\alpha)$ must
coincide. -/
theorem dyeReich_lemma3_uniqueCluster {ι : Type*}
    (T : ι → E → E) (hT : ∀ α : ι, LipschitzWith 1 (T α)) (h : ℕ → ι) (x : E)
    {n₁ n₂ : ℕ → ℕ} (hn₁ : StrictMono n₁) (hn₂ : StrictMono n₂)
    {x₁ x₂ : E}
    (hx₁ : x₁ ∈ ⋂ α : ι, Function.fixedPoints (T α))
    (hx₂ : x₂ ∈ ⋂ α : ι, Function.fixedPoints (T α))
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ E (unrestrictedProd T h (n₁ k) x)) atTop
      (𝓝 (toWeakSpace ℝ E x₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ E (unrestrictedProd T h (n₂ k) x)) atTop
      (𝓝 (toWeakSpace ℝ E x₂))) :
    x₁ = x₂ :=
  eq_of_tendsto_subseq_toWeakSpace_unrestrictedProd T hT h x hn₁ hn₂ hx₁ hx₂ hlim₁ hlim₂

end Section2

end UnrestrictedDouglasRachford
