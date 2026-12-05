module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.KnowHowInqEquiv

/-!
# Hilbert Proof System $\mathsf{SDELKh}$ and Soundness (`arXiv:2203.12253`, Section 4)

The Hilbert-style proof system $\mathsf{SDELKh}$ (`SDELKhProves`) over $\mathbf{DELKh}$,
propositional tautology checking (`propEval`, `IsTaut`), soundness over all information models,
admissible replacement of equals outside $\mathsf{Kh}$ (`rRE`) and
knowing-how implication introduction (`rKhI`), and derived $\mathsf{S5}_{\mathsf{K}}$ /
$\mathsf{S4}_{\Box}$ modal rules.

## Main declarations

- `Papers.arxiv_2203_12253.DELKhFormula.propEval`,
  `Papers.arxiv_2203_12253.DELKhFormula.IsTaut`,
  `Papers.arxiv_2203_12253.DELKhFormula.isTaut_ofIntFormula_iff`.
- `Papers.arxiv_2203_12253.SDELKhProves`,
  `Papers.arxiv_2203_12253.SDELKhProves.valid`,
  `Papers.arxiv_2203_12253.SDELKhProves.valid_univ`,
  `Papers.arxiv_2203_12253.SDELKhProves.rRE`,
  `Papers.arxiv_2203_12253.SDELKhProves.rKhI`.
- Propositional and modal derived rules on `SDELKhProves`: `imp_refl`, `imp_trans`, `and_intro`,
  `and_left`, `and_right`, `or_inl`, `or_inr`, `or_elim`, `biimp_intro`, `biimp_mp`, `biimp_mpr`,
  `biimp_refl`, `biimp_symm`, `biimp_trans`, `k_mono`, `box_mono`, `kHat_mono`, `dia_mono`,
  `k_and_biimp`, `box_and_biimp`, `k_or_dist`, `box_or_dist`, `s5_k_or_k`, `s5_k_kHat`,
  `s5_kHat_imp_k_kHat`.

## Source correspondence

Corresponds to Section 4 (, L1338–1397) of
`main.tex`:
- System $\mathsf{SDELKh}$ (L1338–1375): `DELKhFormula.IsTaut`, `SDELKhProves`.
- Soundness (, L1384–1389): `SDELKhProves.valid`, `SDELKhProves.valid_univ`.
- Admissible rules $\mathsf{rRE}$ and $\mathsf{RKh}\to$ (L1392–1396): `SDELKhProves.rRE`,
  `SDELKhProves.rKhI`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### Propositional Tautologies over `DELKhFormula` -/

namespace DELKhFormula

section Tautologies

variable {P : Type u} {W : Type w}

/-- Propositional Boolean valuation of `DELKhFormula P` treating non-Boolean modal formulas
(`var`, `k`, `kh`, `box`) as propositional atoms (`L1343`, `L1392`). -/
def propEval (v : DELKhFormula P → Bool) : DELKhFormula P → Bool
  | .bot => false
  | .and φ ψ => propEval v φ && propEval v ψ
  | .or φ ψ => propEval v φ || propEval v ψ
  | .imp φ ψ => !(propEval v φ) || propEval v ψ
  | φ => v φ

@[simp, grind =]
lemma propEval_var (v : DELKhFormula P → Bool) (p : P) : propEval v (.var p) = v (.var p) := rfl

@[simp, grind =]
lemma propEval_bot (v : DELKhFormula P → Bool) : propEval v (.bot : DELKhFormula P) = false := rfl

@[simp, grind =]
lemma propEval_and (v : DELKhFormula P → Bool) (φ ψ : DELKhFormula P) :
    propEval v (φ.and ψ) = (propEval v φ && propEval v ψ) := rfl

@[simp, grind =]
lemma propEval_or (v : DELKhFormula P → Bool) (φ ψ : DELKhFormula P) :
    propEval v (φ.or ψ) = (propEval v φ || propEval v ψ) := rfl

@[simp, grind =]
lemma propEval_imp (v : DELKhFormula P → Bool) (φ ψ : DELKhFormula P) :
    propEval v (φ.imp ψ) = (!(propEval v φ) || propEval v ψ) := rfl

@[simp, grind =]
lemma propEval_k (v : DELKhFormula P → Bool) (φ : DELKhFormula P) :
    propEval v (.k φ) = v (.k φ) := rfl

@[simp, grind =]
lemma propEval_kh (v : DELKhFormula P → Bool) (α : IntFormula P) :
    propEval v (.kh α) = v (.kh α) := rfl

@[simp, grind =]
lemma propEval_box (v : DELKhFormula P → Bool) (φ : DELKhFormula P) :
    propEval v (.box φ) = v (.box φ) := rfl

@[simp, grind =]
lemma propEval_top (v : DELKhFormula P → Bool) : propEval v (.top : DELKhFormula P) = true := rfl

@[simp, grind =]
lemma propEval_neg (v : DELKhFormula P → Bool) (φ : DELKhFormula P) :
    propEval v φ.neg = !(propEval v φ) := by
  simp [neg_def]

@[simp, grind =]
lemma propEval_biimp (v : DELKhFormula P → Bool) (φ ψ : DELKhFormula P) :
    propEval v (φ.biimp ψ) = (propEval v φ == propEval v ψ) := by
  rw [biimp_def, propEval_and, propEval_imp, propEval_imp]
  cases propEval v φ <;> cases propEval v ψ <;> decide

@[simp, grind =]
lemma propEval_listOr (v : DELKhFormula P → Bool) (l : List (DELKhFormula P)) :
    propEval v (listOr l) = true ↔ ∃ φ ∈ l, propEval v φ = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma propEval_listAnd (v : DELKhFormula P → Bool) (l : List (DELKhFormula P)) :
    propEval v (listAnd l) = true ↔ ∀ φ ∈ l, propEval v φ = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma propEval_finOr (v : DELKhFormula P → Bool) {n : ℕ} (f : Fin n → DELKhFormula P) :
    propEval v (finOr f) = true ↔ ∃ i : Fin n, propEval v (f i) = true := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Fin.exists_fin_succ]

@[simp, grind =]
lemma propEval_finAnd (v : DELKhFormula P → Bool) {n : ℕ} (f : Fin n → DELKhFormula P) :
    propEval v (finAnd f) = true ↔ ∀ i : Fin n, propEval v (f i) = true := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Fin.forall_fin_succ]

/-- `propEval v (ofIntFormula α)` agrees with Boolean evaluation `α.eval (fun p ↦ v (.var p))`. -/
@[simp, grind =]
theorem propEval_ofIntFormula (v : DELKhFormula P → Bool) (α : IntFormula P) :
    propEval v (ofIntFormula α) = α.eval (fun p ↦ v (.var p)) := by
  induction α with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp α β ih₁ ih₂ =>
    rw [ofIntFormula_imp, propEval_imp, IntFormula.eval_imp, ih₁, ih₂]
    cases α.eval (fun p ↦ v (.var p)) <;> cases β.eval (fun p ↦ v (.var p)) <;> decide

/-- A `DELKhFormula P` is a classical propositional tautology (`IsTaut`) if every Boolean
assignment to its atomic and modal subformulas evaluates it to `true`. -/
def IsTaut (φ : DELKhFormula P) : Prop :=
  ∀ v : DELKhFormula P → Bool, propEval v φ = true

lemma isTaut_def (φ : DELKhFormula P) :
    φ.IsTaut = ∀ v : DELKhFormula P → Bool, propEval v φ = true := rfl

@[simp, grind =]
lemma isTaut_iff {φ : DELKhFormula P} :
    φ.IsTaut ↔ ∀ v : DELKhFormula P → Bool, propEval v φ = true := Iff.rfl

/-- An embedded propositional formula `ofIntFormula α` is a tautology iff `α` evaluates to `true`
under every propositional assignment `PropAssignment P`. -/
theorem isTaut_ofIntFormula_iff (α : IntFormula P) :
    (ofIntFormula α).IsTaut ↔ ∀ v : PropAssignment P, α.eval v = true := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (fun | .var p => v p | _ => false)
    rwa [propEval_ofIntFormula] at hv
  · rw [propEval_ofIntFormula]
    exact h fun p ↦ v (.var p)

/-- Propositional evaluation under `fun ψ ↦ decide (ψ.Satisfies M w)` coincides with
`φ.Satisfies M w`. -/
theorem propEval_decide_satisfies_iff (M : InfoModel P W) (w : W) (φ : DELKhFormula P) :
    propEval (fun ψ ↦ by classical exact decide (ψ.Satisfies M w)) φ = true ↔
      φ.Satisfies M w := by
  classical
  induction φ with
  | var p => simp
  | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    rw [propEval_imp, satisfies_imp, ← ih₁, ← ih₂]
    cases propEval (fun ψ ↦ decide (Satisfies M w ψ)) φ <;>
      cases propEval (fun ψ ↦ decide (Satisfies M w ψ)) ψ <;> simp
  | k φ => simp
  | kh α => simp
  | box φ => simp

end Tautologies

end DELKhFormula

/-! ### Proof System $\mathsf{SDELKh}$ and Soundness -/

section SystemSDELKh

variable {P : Type u}

/-- Hilbert-style proof system $\mathsf{SDELKh}$ (`Section 4`, L1338–1375) over `DELKhFormula P`. -/
inductive SDELKhProves : DELKhFormula P → Prop where
  /-- Propositional tautologies (`TAUT`). -/
  | taut {φ : DELKhFormula P} (h : φ.IsTaut) : SDELKhProves φ
  /-- K-distribution (`DIST_K`): `K (φ → ψ) → K φ → K ψ`. -/
  | distK (φ ψ : DELKhFormula P) :
      SDELKhProves ((DELKhFormula.k (φ.imp ψ)).imp ((DELKhFormula.k φ).imp (.k ψ)))
  /-- Veridicality (`T_K`): `K φ → φ`. -/
  | tK (φ : DELKhFormula P) : SDELKhProves ((DELKhFormula.k φ).imp φ)
  /-- Positive introspection (`4_K`): `K φ → K K φ`. -/
  | fourK (φ : DELKhFormula P) : SDELKhProves ((DELKhFormula.k φ).imp (.k (.k φ)))
  /-- Negative introspection (`5_K`): `¬ K φ → K ¬ K φ`. -/
  | fiveK (φ : DELKhFormula P) :
      SDELKhProves ((DELKhFormula.k φ).neg.imp (.k (DELKhFormula.k φ).neg))
  /-- Dynamic box distribution (`DIST_□`): `□ (φ → ψ) → □ φ → □ ψ`. -/
  | distBox (φ ψ : DELKhFormula P) :
      SDELKhProves ((DELKhFormula.box (φ.imp ψ)).imp ((DELKhFormula.box φ).imp (.box ψ)))
  /-- Dynamic reflexivity (`T_□`): `□ φ → φ`. -/
  | tBox (φ : DELKhFormula P) : SDELKhProves ((DELKhFormula.box φ).imp φ)
  /-- Dynamic transitivity (`4_□`): `□ φ → □ □ φ`. -/
  | fourBox (φ : DELKhFormula P) : SDELKhProves ((DELKhFormula.box φ).imp (.box (.box φ)))
  /-- Perfect recall (`PR`): `K □ φ → □ K φ`. -/
  | pr (φ : DELKhFormula P) : SDELKhProves ((DELKhFormula.k (.box φ)).imp (.box (.k φ)))
  /-- Valuation persistence (`Per`): `α → □ α`. -/
  | per (α : IntFormula P) :
      SDELKhProves ((DELKhFormula.ofIntFormula α).imp (.box (.ofIntFormula α)))
  /-- Eventual verifiability (`Ver`): `α → ◇ Kh α`. -/
  | ver (α : IntFormula P) :
      SDELKhProves ((DELKhFormula.ofIntFormula α).imp (.dia (.kh α)))
  /-- Know-how implies know-that (`KhK`): `Kh α → K α`. -/
  | khK (α : IntFormula P) :
      SDELKhProves ((DELKhFormula.kh α).imp (.k (.ofIntFormula α)))
  /-- Atomic know-that implies know-how (`KKhp`): `K p → Kh p`. -/
  | kKhp (p : P) : SDELKhProves ((DELKhFormula.k (.var p)).imp (.kh (.var p)))
  /-- Falsum know-how (`Kh⊥`): `Kh ⊥ ↔ ⊥`. -/
  | khBot : SDELKhProves ((DELKhFormula.kh (.bot : IntFormula P)).biimp .bot)
  /-- Disjunction know-how (`Kh∨`): `Kh (α ∨ β) ↔ Kh α ∨ Kh β`. -/
  | khOr (α β : IntFormula P) :
      SDELKhProves ((DELKhFormula.kh (α.or β)).biimp ((DELKhFormula.kh α).or (DELKhFormula.kh β)))
  /-- Conjunction know-how (`Kh∧`): `Kh (α ∧ β) ↔ Kh α ∧ Kh β`. -/
  | khAnd (α β : IntFormula P) :
      SDELKhProves ((DELKhFormula.kh (α.and β)).biimp ((DELKhFormula.kh α).and (DELKhFormula.kh β)))
  /-- Implication know-how (`Kh→`): `Kh (α → β) ↔ K □ (Kh α → Kh β)`. -/
  | khImp (α β : IntFormula P) :
      SDELKhProves ((DELKhFormula.kh (α.imp β)).biimp (.k (.box ((DELKhFormula.kh α).imp (.kh β)))))
  /-- Positive introspection for know-how (`4_Kh`): `Kh α → K Kh α`. -/
  | fourKh (α : IntFormula P) : SDELKhProves ((DELKhFormula.kh α).imp (.k (.kh α)))
  /-- Negative introspection for know-how (`5_Kh`): `¬ Kh α → K ¬ Kh α`. -/
  | fiveKh (α : IntFormula P) :
      SDELKhProves ((DELKhFormula.kh α).neg.imp (.k (DELKhFormula.kh α).neg))
  /-- Finite submodel witness axiom schema `EU_k` for all `k : ℕ`. -/
  | eu (k : ℕ) (α : IntFormula P) (αs : Fin k → IntFormula P) :
      SDELKhProves (((DELKhFormula.ofIntFormula α).and
        (DELKhFormula.finAnd fun i ↦ .kHat (.ofIntFormula (α.and (αs i))))).imp
          (.dia ((DELKhFormula.k (.ofIntFormula α)).and
            (.finAnd fun i ↦ .kHat (.ofIntFormula (αs i))))))
  /-- Modus ponens (`MP`). -/
  | mp {φ ψ : DELKhFormula P} :
      SDELKhProves (φ.imp ψ) → SDELKhProves φ → SDELKhProves ψ
  /-- Epistemic necessitation (`NEC_K`). -/
  | necK {φ : DELKhFormula P} : SDELKhProves φ → SDELKhProves (.k φ)
  /-- Dynamic necessitation (`NEC_□`). -/
  | necBox {φ : DELKhFormula P} : SDELKhProves φ → SDELKhProves (.box φ)

/-- **Theorem**: Every theorem of $\mathsf{SDELKh}$ is valid over all
information models (`φ.Valid`). -/
theorem SDELKhProves.valid {φ : DELKhFormula P} (h : SDELKhProves φ) : φ.Valid := by
  classical
  rw [DELKhFormula.valid_iff]
  induction h with
  | taut h =>
    intro W M w _
    exact (DELKhFormula.propEval_decide_satisfies_iff M w _).mp (h _)
  | distK φ ψ =>
    intro W M w _
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_imp,
      DELKhFormula.satisfies_k, DELKhFormula.satisfies_k, DELKhFormula.satisfies_k]
    intro h1 h2 v hv
    exact (DELKhFormula.satisfies_imp _ _ _ _).mp (h1 v hv) (h2 v hv)
  | tK φ =>
    intro W M w hw
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_k]
    exact fun h ↦ h w hw
  | fourK φ =>
    intro W M w _
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_k, DELKhFormula.satisfies_k]
    exact fun h _ _ v hv ↦ h v hv
  | fiveK φ =>
    intro W M w hw
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_neg, DELKhFormula.satisfies_k,
      DELKhFormula.satisfies_k]
    intro hn v _
    rw [DELKhFormula.satisfies_neg, DELKhFormula.satisfies_k]
    exact hn
  | distBox φ ψ =>
    intro W M w _
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_imp,
      DELKhFormula.satisfies_box, DELKhFormula.satisfies_box, DELKhFormula.satisfies_box]
    intro h1 h2 M' hsub hw'
    exact (DELKhFormula.satisfies_imp _ _ _ _).mp (h1 M' hsub hw') (h2 M' hsub hw')
  | tBox φ =>
    intro W M w hw
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_box]
    exact fun h ↦ h M (InfoModel.IsSubmodel.refl M) hw
  | fourBox φ =>
    intro W M w _
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_box, DELKhFormula.satisfies_box]
    exact fun h M' hsub' hw' M'' hsub'' hw'' ↦ h M'' (hsub''.trans hsub') hw''
  | pr φ =>
    intro W M w _
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_k, DELKhFormula.satisfies_box]
    intro h M' hsub _
    rw [DELKhFormula.satisfies_k]
    intro v hv'
    have hvM : v ∈ M.worlds := (InfoModel.isSubmodel_iff.mp hsub).1 hv'
    exact (DELKhFormula.satisfies_box _ _ _).mp (h v hvM) M' hsub hv'
  | per α =>
    intro W M w _
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_box]
    intro h M' hsub hw'
    have hval := (InfoModel.isSubmodel_iff.mp hsub).2 w hw'
    have har : (M'.actualRes w α).Nonempty := by
      have hne := (satisfies_ofIntFormula_iff_nonempty_actualRes M w α).mp h
      rwa [actualRes_eq_of_val_eq hval α]
    exact (satisfies_ofIntFormula_iff_nonempty_actualRes M' w α).mpr har
  | ver α =>
    intro W M w hw
    have hv := DELKhFormula.valid_univ (valid_ofIntFormula_biimp_dia_kh α) W M w hw
    rw [DELKhFormula.satisfies_biimp] at hv
    rw [DELKhFormula.satisfies_imp]
    exact hv.mp
  | khK α => exact fun W M w hw ↦ DELKhFormula.valid_univ (valid_kh_imp_k α) W M w hw
  | kKhp p =>
    intro W M w hw
    have hv := DELKhFormula.valid_univ (valid_kh_var_biimp_k_var p) W M w hw
    rw [DELKhFormula.satisfies_biimp] at hv
    rw [DELKhFormula.satisfies_imp]
    exact hv.mpr
  | khBot => exact fun W M w hw ↦ DELKhFormula.valid_univ valid_kh_bot_biimp_bot W M w hw
  | khOr α β =>
    exact fun W M w hw ↦ DELKhFormula.valid_univ (valid_kh_or_biimp_kh_or_kh α β) W M w hw
  | khAnd α β =>
    exact fun W M w hw ↦ DELKhFormula.valid_univ (valid_kh_and_biimp_kh_and_kh α β) W M w hw
  | khImp α β =>
    exact fun W M w hw ↦ DELKhFormula.valid_univ (valid_kh_imp_biimp_k_box_imp α β) W M w hw
  | fourKh α =>
    intro W M w hw
    have hv := DELKhFormula.valid_univ (valid_kh_biimp_k_kh α) W M w hw
    rw [DELKhFormula.satisfies_biimp] at hv
    rw [DELKhFormula.satisfies_imp]
    exact hv.mp
  | fiveKh α =>
    intro W M w hw
    have hv := DELKhFormula.valid_univ (valid_neg_kh_biimp_k_neg_kh α) W M w hw
    rw [DELKhFormula.satisfies_biimp] at hv
    rw [DELKhFormula.satisfies_imp]
    exact hv.mp
  | eu k α αs =>
    intro W M w hw
    rw [DELKhFormula.satisfies_imp, DELKhFormula.satisfies_and, DELKhFormula.satisfies_finAnd,
      DELKhFormula.satisfies_dia]
    rintro ⟨hα, hks⟩
    have hex : ∀ i : Fin k, ∃ v ∈ M.worlds,
        (DELKhFormula.ofIntFormula (α.and (αs i))).Satisfies M v := fun i ↦
      (DELKhFormula.satisfies_kHat M w _).mp (hks i)
    let vs : Fin k → W := fun i ↦ Classical.choose (hex i)
    have hvs_mem : ∀ i, vs i ∈ M.worlds := fun i ↦ (Classical.choose_spec (hex i)).1
    have hvs_sat : ∀ i, (DELKhFormula.ofIntFormula (α.and (αs i))).Satisfies M (vs i) :=
      fun i ↦ (Classical.choose_spec (hex i)).2
    let s : Set W := insert w (Set.range vs)
    have hsM : s ⊆ M.worlds := by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | ⟨i, rfl⟩
      · exact hw
      · exact hvs_mem i
    have hws : w ∈ s := Set.mem_insert w _
    let M' : InfoModel P W := M.restrict s ⟨w, hws⟩
    refine ⟨M', InfoModel.isSubmodel_restrict hsM ⟨w, hws⟩, hws, ?_⟩
    rw [DELKhFormula.satisfies_and, DELKhFormula.satisfies_k, DELKhFormula.satisfies_finAnd]
    have htr : ∀ (u : W) (γ : IntFormula P),
        (DELKhFormula.ofIntFormula γ).Satisfies M u →
          (DELKhFormula.ofIntFormula γ).Satisfies M' u := fun u γ hγ ↦ by
      rw [satisfies_ofIntFormula_iff_nonempty_actualRes] at hγ ⊢
      have heq : M'.val u = M.val u := rfl
      rwa [actualRes_eq_of_val_eq heq γ]
    refine ⟨fun u hu ↦ ?_, fun i ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp hu with huw | ⟨i, rfl⟩
      · rw [huw]
        exact htr w α hα
      · have hand := hvs_sat i
        rw [DELKhFormula.ofIntFormula_and, DELKhFormula.satisfies_and] at hand
        exact htr (vs i) α hand.1
    · rw [DELKhFormula.satisfies_kHat]
      refine ⟨vs i, Set.mem_insert_of_mem w ⟨i, rfl⟩, ?_⟩
      have hand := hvs_sat i
      rw [DELKhFormula.ofIntFormula_and, DELKhFormula.satisfies_and] at hand
      exact htr (vs i) (αs i) hand.2
  | mp _ _ ih₁ ih₂ =>
    intro W M w hw
    exact (DELKhFormula.satisfies_imp _ _ _ _).mp (ih₁ W M w hw) (ih₂ W M w hw)
  | necK _ ih =>
    intro W M _ _
    rw [DELKhFormula.satisfies_k]
    intro v hv
    exact ih W M v hv
  | necBox _ ih =>
    intro W M w _
    rw [DELKhFormula.satisfies_box]
    intro M' hsub hw'
    exact ih W M' w hw'

/-- Universe-polymorphic soundness of $\mathsf{SDELKh}$ over models on any `Type w`. -/
theorem SDELKhProves.valid_univ {φ : DELKhFormula P} (h : SDELKhProves φ)
    (W : Type w) (M : InfoModel P W) (w : W) (hw : w ∈ M.worlds) : φ.Satisfies M w :=
  DELKhFormula.valid_univ h.valid W M w hw

end SystemSDELKh

/-! ### Derived Propositional/Modal Rules and Admissible Rules (`\rRE`, `\RKhI`) -/

namespace SDELKhProves

section DerivedRules

variable {P : Type u}

/-- Propositional tautology shortcut tactic helper: reflexivity `φ → φ`. -/
theorem imp_refl (φ : DELKhFormula P) : SDELKhProves (φ.imp φ) :=
  .taut fun v ↦ by simp

/-- Transitivity of implication (`(φ → ψ) → (ψ → χ) → φ → χ`). -/
theorem imp_trans {φ ψ χ : DELKhFormula P} (h₁ : SDELKhProves (φ.imp ψ))
    (h₂ : SDELKhProves (ψ.imp χ)) : SDELKhProves (φ.imp χ) :=
  .mp (.mp (.taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;>
      cases DELKhFormula.propEval v χ <;> decide) h₁) h₂

/-- Conjunction introduction. -/
theorem and_intro {φ ψ : DELKhFormula P} (h₁ : SDELKhProves φ) (h₂ : SDELKhProves ψ) :
    SDELKhProves (φ.and ψ) :=
  .mp (.mp (.taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide) h₁) h₂

/-- Left conjunction elimination. -/
theorem and_left {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.and ψ)) : SDELKhProves φ :=
  .mp (.taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide) h

/-- Right conjunction elimination. -/
theorem and_right {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.and ψ)) : SDELKhProves ψ :=
  .mp (.taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide) h

/-- Left disjunction introduction. -/
theorem or_inl {φ ψ : DELKhFormula P} (h : SDELKhProves φ) : SDELKhProves (φ.or ψ) :=
  .mp (.taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide) h

/-- Right disjunction introduction. -/
theorem or_inr {φ ψ : DELKhFormula P} (h : SDELKhProves ψ) : SDELKhProves (φ.or ψ) :=
  .mp (.taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide) h

/-- Disjunction elimination into an implication. -/
theorem or_elim {φ ψ χ : DELKhFormula P} (h₁ : SDELKhProves (φ.imp χ))
    (h₂ : SDELKhProves (ψ.imp χ)) : SDELKhProves ((φ.or ψ).imp χ) :=
  .mp (.mp (.taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;>
      cases DELKhFormula.propEval v χ <;> decide) h₁) h₂

/-- Contraposition (`(φ → ψ) → (¬ψ → ¬φ)`). -/
theorem contrapose {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.imp ψ)) :
    SDELKhProves (ψ.neg.imp φ.neg) :=
  .mp (.taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_neg]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide) h

/-- Biconditional introduction. -/
theorem biimp_intro {φ ψ : DELKhFormula P} (h₁ : SDELKhProves (φ.imp ψ))
    (h₂ : SDELKhProves (ψ.imp φ)) : SDELKhProves (φ.biimp ψ) :=
  and_intro h₁ h₂

/-- Forward direction of a biconditional. -/
theorem biimp_mp {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.biimp ψ)) :
    SDELKhProves (φ.imp ψ) :=
  and_left h

/-- Backward direction of a biconditional. -/
theorem biimp_mpr {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.biimp ψ)) :
    SDELKhProves (ψ.imp φ) :=
  and_right h

/-- Reflexivity of biconditional. -/
theorem biimp_refl (φ : DELKhFormula P) : SDELKhProves (φ.biimp φ) :=
  biimp_intro (imp_refl φ) (imp_refl φ)

/-- Symmetry of biconditional. -/
theorem biimp_symm {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.biimp ψ)) :
    SDELKhProves (ψ.biimp φ) :=
  biimp_intro (biimp_mpr h) (biimp_mp h)

/-- Transitivity of biconditional. -/
theorem biimp_trans {φ ψ χ : DELKhFormula P} (h₁ : SDELKhProves (φ.biimp ψ))
    (h₂ : SDELKhProves (ψ.biimp χ)) : SDELKhProves (φ.biimp χ) :=
  biimp_intro (imp_trans (biimp_mp h₁) (biimp_mp h₂)) (imp_trans (biimp_mpr h₂) (biimp_mpr h₁))

/-- Monotonicity of `K`: `⊢ φ → ψ` implies `⊢ K φ → K ψ`. -/
theorem k_mono {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.imp ψ)) :
    SDELKhProves ((DELKhFormula.k φ).imp (.k ψ)) :=
  .mp (.distK φ ψ) (.necK h)

/-- Monotonicity of `□`: `⊢ φ → ψ` implies `⊢ □ φ → □ ψ`. -/
theorem box_mono {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.imp ψ)) :
    SDELKhProves ((DELKhFormula.box φ).imp (.box ψ)) :=
  .mp (.distBox φ ψ) (.necBox h)

/-- Congruence of `K` under biconditional. -/
theorem k_congr {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.biimp ψ)) :
    SDELKhProves ((DELKhFormula.k φ).biimp (.k ψ)) :=
  biimp_intro (k_mono (biimp_mp h)) (k_mono (biimp_mpr h))

/-- Congruence of `□` under biconditional. -/
theorem box_congr {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.biimp ψ)) :
    SDELKhProves ((DELKhFormula.box φ).biimp (.box ψ)) :=
  biimp_intro (box_mono (biimp_mp h)) (box_mono (biimp_mpr h))

/-- Monotonicity of `K̂`: `⊢ φ → ψ` implies `⊢ K̂ φ → K̂ ψ`. -/
theorem kHat_mono {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.imp ψ)) :
    SDELKhProves (φ.kHat.imp ψ.kHat) :=
  contrapose (k_mono (contrapose h))

/-- Monotonicity of `◇`: `⊢ φ → ψ` implies `⊢ ◇ φ → ◇ ψ`. -/
theorem dia_mono {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.imp ψ)) :
    SDELKhProves (φ.dia.imp ψ.dia) :=
  contrapose (box_mono (contrapose h))

/-- **Admissible rule $\mathsf{rRE}$ (L1392)**: replacement of equals by equals in any context
outside $\mathsf{Kh}$. -/
theorem rRE (C : DELKhContext P) {φ ψ : DELKhFormula P} (h : SDELKhProves (φ.biimp ψ)) :
    SDELKhProves ((C.plug φ).biimp (C.plug ψ)) := by
  induction C with
  | hole => exact h
  | andL _ χ ih =>
    exact .mp (.taut fun v ↦ by
      simp only [DELKhContext.plug_andL, DELKhFormula.propEval_imp, DELKhFormula.propEval_biimp,
        DELKhFormula.propEval_and]
      cases DELKhFormula.propEval v _ <;> cases DELKhFormula.propEval v _ <;>
        cases DELKhFormula.propEval v χ <;> decide) ih
  | andR χ _ ih =>
    exact .mp (.taut fun v ↦ by
      simp only [DELKhContext.plug_andR, DELKhFormula.propEval_imp, DELKhFormula.propEval_biimp,
        DELKhFormula.propEval_and]
      cases DELKhFormula.propEval v χ <;> cases DELKhFormula.propEval v _ <;>
        cases DELKhFormula.propEval v _ <;> decide) ih
  | orL _ χ ih =>
    exact .mp (.taut fun v ↦ by
      simp only [DELKhContext.plug_orL, DELKhFormula.propEval_imp, DELKhFormula.propEval_biimp,
        DELKhFormula.propEval_or]
      cases DELKhFormula.propEval v _ <;> cases DELKhFormula.propEval v _ <;>
        cases DELKhFormula.propEval v χ <;> decide) ih
  | orR χ _ ih =>
    exact .mp (.taut fun v ↦ by
      simp only [DELKhContext.plug_orR, DELKhFormula.propEval_imp, DELKhFormula.propEval_biimp,
        DELKhFormula.propEval_or]
      cases DELKhFormula.propEval v χ <;> cases DELKhFormula.propEval v _ <;>
        cases DELKhFormula.propEval v _ <;> decide) ih
  | impL _ χ ih =>
    exact .mp (.taut fun v ↦ by
      simp only [DELKhContext.plug_impL, DELKhFormula.propEval_imp, DELKhFormula.propEval_biimp]
      cases DELKhFormula.propEval v _ <;> cases DELKhFormula.propEval v _ <;>
        cases DELKhFormula.propEval v χ <;> decide) ih
  | impR χ _ ih =>
    exact .mp (.taut fun v ↦ by
      simp only [DELKhContext.plug_impR, DELKhFormula.propEval_imp, DELKhFormula.propEval_biimp]
      cases DELKhFormula.propEval v χ <;> cases DELKhFormula.propEval v _ <;>
        cases DELKhFormula.propEval v _ <;> decide) ih
  | k _ ih => exact k_congr ih
  | box _ ih => exact box_congr ih

/-- **Admissible rule $\mathsf{RKh}\to$ (L1396)**: `⊢ Kh α → Kh β` implies `⊢ Kh (α → β)`. -/
theorem rKhI {α β : IntFormula P} (h : SDELKhProves ((DELKhFormula.kh α).imp (.kh β))) :
    SDELKhProves (.kh (α.imp β)) :=
  .mp (biimp_mpr (.khImp α β)) (.necK (.necBox h))

/-- Distribution of `K` over conjunction: `⊢ K (φ ∧ ψ) ↔ K φ ∧ K ψ`. -/
theorem k_and_biimp (φ ψ : DELKhFormula P) :
    SDELKhProves ((DELKhFormula.k (φ.and ψ)).biimp ((DELKhFormula.k φ).and (.k ψ))) := by
  have hk1 : SDELKhProves ((DELKhFormula.k (φ.and ψ)).imp (.k φ)) :=
    k_mono (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide)
  have hk2 : SDELKhProves ((DELKhFormula.k (φ.and ψ)).imp (.k ψ)) :=
    k_mono (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide)
  have htaut1 : SDELKhProves
      ((((DELKhFormula.k (φ.and ψ)).imp (.k φ)).and
        ((DELKhFormula.k (φ.and ψ)).imp (.k ψ))).imp
        ((DELKhFormula.k (φ.and ψ)).imp ((DELKhFormula.k φ).and (.k ψ)))) := .taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and, DELKhFormula.propEval_k]
    cases v (.k (φ.and ψ)) <;> cases v (.k φ) <;> cases v (.k ψ) <;> decide
  refine biimp_intro (.mp htaut1 (and_intro hk1 hk2)) ?_
  have h : SDELKhProves (φ.imp (ψ.imp (φ.and ψ))) := .taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide
  have hk : SDELKhProves ((DELKhFormula.k φ).imp ((DELKhFormula.k ψ).imp (.k (φ.and ψ)))) :=
    imp_trans (k_mono h) (.distK ψ (φ.and ψ))
  have htaut2 : SDELKhProves
      (((DELKhFormula.k φ).imp ((DELKhFormula.k ψ).imp (.k (φ.and ψ)))).imp
        (((DELKhFormula.k φ).and (.k ψ)).imp (.k (φ.and ψ)))) := .taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and, DELKhFormula.propEval_k]
    cases v (.k φ) <;> cases v (.k ψ) <;> cases v (.k (φ.and ψ)) <;> decide
  exact .mp htaut2 hk

/-- Distribution of `□` over conjunction: `⊢ □ (φ ∧ ψ) ↔ □ φ ∧ □ ψ`. -/
theorem box_and_biimp (φ ψ : DELKhFormula P) :
    SDELKhProves ((DELKhFormula.box (φ.and ψ)).biimp ((DELKhFormula.box φ).and (.box ψ))) := by
  have hb1 : SDELKhProves ((DELKhFormula.box (φ.and ψ)).imp (.box φ)) :=
    box_mono (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide)
  have hb2 : SDELKhProves ((DELKhFormula.box (φ.and ψ)).imp (.box ψ)) :=
    box_mono (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide)
  have htaut1 : SDELKhProves
      ((((DELKhFormula.box (φ.and ψ)).imp (.box φ)).and
        ((DELKhFormula.box (φ.and ψ)).imp (.box ψ))).imp
        ((DELKhFormula.box (φ.and ψ)).imp ((DELKhFormula.box φ).and (.box ψ)))) := .taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and, DELKhFormula.propEval_box]
    cases v (.box (φ.and ψ)) <;> cases v (.box φ) <;> cases v (.box ψ) <;> decide
  refine biimp_intro (.mp htaut1 (and_intro hb1 hb2)) ?_
  have h : SDELKhProves (φ.imp (ψ.imp (φ.and ψ))) := .taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide
  have hb : SDELKhProves
      ((DELKhFormula.box φ).imp ((DELKhFormula.box ψ).imp (.box (φ.and ψ)))) :=
    imp_trans (box_mono h) (.distBox ψ (φ.and ψ))
  have htaut2 : SDELKhProves
      (((DELKhFormula.box φ).imp ((DELKhFormula.box ψ).imp (.box (φ.and ψ)))).imp
        (((DELKhFormula.box φ).and (.box ψ)).imp (.box (φ.and ψ)))) := .taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and, DELKhFormula.propEval_box]
    cases v (.box φ) <;> cases v (.box ψ) <;> cases v (.box (φ.and ψ)) <;> decide
  exact .mp htaut2 hb

/-- Distribution of `K` over disjunction one way: `⊢ K φ ∨ K ψ → K (φ ∨ ψ)`. -/
theorem k_or_imp (φ ψ : DELKhFormula P) :
    SDELKhProves (((DELKhFormula.k φ).or (.k ψ)).imp (.k (φ.or ψ))) :=
  or_elim
    (k_mono (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide))
    (k_mono (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide))

/-- Distribution of `□` over disjunction one way: `⊢ □ φ ∨ □ ψ → □ (φ ∨ ψ)`. -/
theorem box_or_imp (φ ψ : DELKhFormula P) :
    SDELKhProves (((DELKhFormula.box φ).or (.box ψ)).imp (.box (φ.or ψ))) :=
  or_elim
    (box_mono (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide))
    (box_mono (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ <;> decide))

/-- S5 positive/negative introspection lift: `⊢ K̂ φ → K K̂ φ` (i.e. `⊢ ¬ K ¬ φ → K ¬ K ¬ φ`). -/
theorem s5_kHat_imp_k_kHat (φ : DELKhFormula P) :
    SDELKhProves (φ.kHat.imp (.k φ.kHat)) :=
  .fiveK φ.neg

/-- S5 pull-out law (`S5_K`): `⊢ K (φ ∨ K ψ) ↔ K φ ∨ K ψ`. -/
theorem s5_k_or_k (φ ψ : DELKhFormula P) :
    SDELKhProves ((DELKhFormula.k (φ.or (.k ψ))).biimp ((DELKhFormula.k φ).or (.k ψ))) := by
  refine biimp_intro ?_ ?_
  · have h1 : SDELKhProves
        ((DELKhFormula.k (φ.or (.k ψ))).imp ((DELKhFormula.k (DELKhFormula.k ψ).neg).imp (.k φ))) :=
      imp_trans
        (k_mono (.taut fun v ↦ by
          simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or,
            DELKhFormula.propEval_neg]
          cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v (.k ψ) <;> decide))
        (.distK (DELKhFormula.k ψ).neg φ)
    have htaut : SDELKhProves
        ((((DELKhFormula.k ψ).neg.imp (.k (DELKhFormula.k ψ).neg)).and
          ((DELKhFormula.k (φ.or (.k ψ))).imp
            ((DELKhFormula.k (DELKhFormula.k ψ).neg).imp (.k φ)))).imp
          ((DELKhFormula.k (φ.or (.k ψ))).imp ((DELKhFormula.k φ).or (.k ψ)))) := .taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and, DELKhFormula.propEval_neg,
        DELKhFormula.propEval_or, DELKhFormula.propEval_k]
      cases v (.k ψ) <;> cases v (.k (DELKhFormula.k ψ).neg) <;>
        cases v (.k (φ.or (.k ψ))) <;> cases v (.k φ) <;> decide
    exact .mp htaut (and_intro (.fiveK ψ) h1)
  · exact or_elim
      (k_mono (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v (.k ψ) <;> decide))
      (imp_trans (.fourK ψ) (k_mono (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v (.k ψ) <;> decide)))

/-- S5 pull-out law for `K̂`: `⊢ K (φ ∨ K̂ ψ) ↔ K φ ∨ K̂ ψ`. -/
theorem s5_k_or_kHat (φ ψ : DELKhFormula P) :
    SDELKhProves ((DELKhFormula.k (φ.or ψ.kHat)).biimp ((DELKhFormula.k φ).or ψ.kHat)) := by
  have h1 : SDELKhProves ((DELKhFormula.k (φ.or ψ.kHat)).imp
      ((DELKhFormula.k (DELKhFormula.k ψ.neg)).imp (.k φ))) :=
    imp_trans
      (k_mono (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or, DELKhFormula.kHat_def,
          DELKhFormula.propEval_neg]
        cases DELKhFormula.propEval v φ <;>
          cases DELKhFormula.propEval v (.k ψ.neg) <;> decide))
      (.distK (.k ψ.neg) φ)
  refine biimp_intro ?_ ?_
  · have htaut : SDELKhProves
        ((((DELKhFormula.k ψ.neg).imp (.k (DELKhFormula.k ψ.neg))).and
          ((DELKhFormula.k (φ.or ψ.kHat)).imp
            ((DELKhFormula.k (DELKhFormula.k ψ.neg)).imp (.k φ)))).imp
          ((DELKhFormula.k (φ.or ψ.kHat)).imp ((DELKhFormula.k φ).or ψ.kHat))) := .taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and, DELKhFormula.propEval_or,
        DELKhFormula.kHat_def, DELKhFormula.propEval_neg, DELKhFormula.propEval_k]
      cases v (DELKhFormula.k (φ.or (DELKhFormula.k ψ.neg).neg)) <;>
        cases v (DELKhFormula.k φ) <;>
        cases v (DELKhFormula.k ψ.neg) <;>
        cases v (DELKhFormula.k (DELKhFormula.k ψ.neg)) <;> decide
    exact .mp htaut (and_intro (.fourK ψ.neg) h1)
  · exact or_elim
      (k_mono (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ.kHat <;> decide))
      (imp_trans (s5_kHat_imp_k_kHat ψ) (k_mono (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v ψ.kHat <;> decide)))

/-- S5 T-axiom lift for `K̂`: `⊢ φ → K̂ φ`. -/
theorem imp_kHat (φ : DELKhFormula P) : SDELKhProves (φ.imp φ.kHat) :=
  .mp (.taut fun v ↦ by
    simp only [DELKhFormula.propEval_imp, DELKhFormula.kHat_def, DELKhFormula.propEval_neg]
    cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v (.k φ.neg) <;> decide)
    (.tK φ.neg)

end DerivedRules

end SDELKhProves

end Papers.arxiv_2203_12253
