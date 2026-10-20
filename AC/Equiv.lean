/-
# §3 Observation, distance, and contextual equivalence

* `V` (Def 3.1) is the **verdict interface**: one port, asked with nothing, answering a `Bool`
  register. A **distinguisher** on `P` is a converter `P → V`.
* `obs W` (Def 3.1) is the probability that a closed system `W : ∅ → V` says `true`: prepare its
  state, ask its one question, discard the state, read the verdict.
* `dist D W W'` (Def 3.5) is how well the distinguisher `D` tells the resources `W` and `W'` apart.
* `α ≈ β` (Def 3.2) — **contextual equivalence** — says that no closed context can tell `α` from
  `β`: a resource underneath, a distinguisher on top, and a side interface `X` beside the hole, so
  that the context may interleave questions to `α` with questions elsewhere. Without `X`, `≈` would
  not be preserved by `‖`.

Thm 3.3 is here: `≈` is an equivalence, every simulation gives it (`Converter.Hom.equiv`), and it is
a congruence for stacking. Congruence for `‖` is in `AC/Sys.lean`, with the structure of `⊕`.
-/
import AC.Relabel
import Mathlib.Tactic.Linarith

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {P Q S : Interface C}

/-! ## Observation -/

/-- **The verdict interface** (Def 3.1): one port, asked with nothing, answering a verdict. -/
@[reducible] def Interface.verdict : Interface C where
  Port := Unit
  In _ := 𝟙_ C
  Out _ := reg C Bool

/-- The probability that a closed machine says `true`: prepare its state, ask its one question,
discard the state, read the verdict. -/
noncomputable def Resource.obs (R : Resource (Interface.verdict (C := C))) : ℝ :=
  Accept.prob ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ R.init) ≫ R.step () ≫
    (reg C Bool ◁ Affine.discard R.State) ≫ (ρ_ (reg C Bool)).hom)

/-- **Observation** (Def 3.1) of a closed system `W : ∅ → V`. -/
noncomputable def obs (W : Converter (Interface.empty (C := C)) Interface.verdict) : ℝ := W.toRes.obs

/-- **Distance** (Def 3.5): how well the distinguisher `D` tells `W` from `W'`. -/
noncomputable def dist (D : Converter P Interface.verdict) (W W' : Converter (Interface.empty (C := C)) P) : ℝ :=
  |obs (W.comp D) - obs (W'.comp D)|

theorem obs_nonneg (W : Converter (Interface.empty (C := C)) Interface.verdict) : 0 ≤ obs W :=
  Accept.prob_nonneg _

theorem obs_le_one (W : Converter (Interface.empty (C := C)) Interface.verdict) : obs W ≤ 1 :=
  Accept.prob_le_one _

/-- A distance is at most `1`: observations are probabilities. -/
theorem dist_le_one (D : Converter P Interface.verdict) (W W' : Converter (Interface.empty (C := C)) P) :
    dist D W W' ≤ 1 := by
  have := obs_nonneg (W.comp D); have := obs_le_one (W.comp D)
  have := obs_nonneg (W'.comp D); have := obs_le_one (W'.comp D)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem dist_nonneg (D : Converter P Interface.verdict) (W W' : Converter (Interface.empty (C := C)) P) :
    0 ≤ dist D W W' := abs_nonneg _

@[simp] theorem dist_self (D : Converter P Interface.verdict) (W : Converter (Interface.empty (C := C)) P) :
    dist D W W = 0 := by simp [dist]

theorem dist_comm (D : Converter P Interface.verdict) (W W' : Converter (Interface.empty (C := C)) P) :
    dist D W W' = dist D W' W := abs_sub_comm _ _

theorem dist_triangle (D : Converter P Interface.verdict) (W W' W'' : Converter (Interface.empty (C := C)) P) :
    dist D W W'' ≤ dist D W W' + dist D W' W'' := abs_sub_le _ _ _

/-- **Simulations are invisible.** -/
theorem Resource.Hom.obs_eq {R S : Resource (Interface.verdict (C := C))} (H : Resource.Hom R S) :
    R.obs = S.obs := by
  have hd : Affine.discard R.State = H.h ≫ Affine.discard S.State :=
    (Affine.discard_unique _).symm
  have hs := H.step ()
  simp only [Resource.obs, hd, MonoidalCategory.whiskerLeft_comp, ← H.init, Category.assoc]
  rw [reassoc_of% hs]

theorem Resource.Iso.obs_eq {R S : Resource (Interface.verdict (C := C))} (h : Resource.Iso R S) :
    R.obs = S.obs := h.toHom.obs_eq

/-- Observing a stack is observing the attached resource. -/
theorem obs_comp (W : Converter (Interface.empty (C := C)) P) (D : Converter P Interface.verdict) :
    obs (W.comp D) = (attach D W.toRes).obs := by
  rw [obs, toRes_comp]

/-! ## Contextual equivalence -/

/-- **Contextual equivalence** (Def 3.2): no closed context — a resource `W` underneath, a
distinguisher `D` on top, and a side interface `X` beside the hole — tells `α` from `β`. -/
def Converter.Equiv (α β : Converter P Q) : Prop :=
  ∀ (X : Interface C) (W : Converter (Interface.empty (C := C)) (P ⊕ᵢ X))
    (D : Converter (Q ⊕ᵢ X) Interface.verdict),
    obs ((W.comp (α.parL X)).comp D) = obs ((W.comp (β.parL X)).comp D)

instance Converter.setoid (P Q : Interface C) : Setoid (Converter P Q) where
  r := Converter.Equiv
  iseqv := ⟨fun _ _ _ _ => rfl, fun h X W D => (h X W D).symm,
    fun h₁ h₂ X W D => (h₁ X W D).trans (h₂ X W D)⟩

theorem Converter.equiv_def {α β : Converter P Q} : α ≈ β ↔ Converter.Equiv α β := Iff.rfl

/-- Contextual equivalence, with the context as a machine: what is needed in proofs. -/
theorem equiv_iff {α β : Converter P Q} :
    α ≈ β ↔ ∀ (X : Interface C) (R : Resource (P ⊕ᵢ X)) (D : Converter (Q ⊕ᵢ X) Interface.verdict),
      (attach D (attach (α.parL X) R)).obs = (attach D (attach (β.parL X) R)).obs := by
  constructor
  · intro h X R D
    have := h X R.toConv D
    simpa [obs, toRes_comp] using this
  · intro h X W D
    simpa [obs, toRes_comp] using h X W.toRes D

namespace Converter.Equiv

theorem refl (α : Converter P Q) : α ≈ α := fun _ _ _ => rfl

theorem symm {α β : Converter P Q} (h : α ≈ β) : β ≈ α := fun X W D => (h X W D).symm

theorem trans {α β γ : Converter P Q} (h₁ : α ≈ β) (h₂ : β ≈ γ) : α ≈ γ :=
  fun X W D => (h₁ X W D).trans (h₂ X W D)

instance : @Trans (Converter P Q) (Converter P Q) (Converter P Q) HasEquiv.Equiv HasEquiv.Equiv
    HasEquiv.Equiv := ⟨trans⟩

end Converter.Equiv

/-! ## Simulations give contextual equivalence (Thm 3.3) -/

/-- **Every simulation gives contextual equivalence.** The core's one proof principle. -/
theorem Converter.Hom.equiv {α β : Converter P Q} (H : Converter.Hom α β) : α ≈ β :=
  equiv_iff.2 fun X R D => (((H.parL X).attach R).under D).obs_eq

theorem Converter.Iso.equiv {α β : Converter P Q} (h : Converter.Iso α β) : α ≈ β :=
  h.toHom.equiv

/-! ## Congruence for stacking -/

/-- The context of `α.comp β`, at side interface `X`, seen as a context of `α`. -/
private theorem obs_comp_parL (α : Converter P Q) (β : Converter Q S) (X : Interface C)
    (R : Resource (P ⊕ᵢ X)) (D : Converter (S ⊕ᵢ X) Interface.verdict) :
    (attach D (attach ((α.comp β).parL X) R)).obs =
      (attach ((β.parL X).comp D) (attach (α.parL X) R)).obs :=
  ((((parLCompIso α β X).attach R).trans (attachCompIso _ _ R)).under D |>.trans
    (attachCompIso _ _ _).symm).obs_eq

theorem Converter.Equiv.comp_left {α α' : Converter P Q} (h : α ≈ α') (β : Converter Q S) :
    α.comp β ≈ α'.comp β := by
  rw [equiv_iff] at h ⊢
  intro X R D
  rw [obs_comp_parL, obs_comp_parL]
  exact h X R _

theorem Converter.Equiv.comp_right (α : Converter P Q) {β β' : Converter Q S} (h : β ≈ β') :
    α.comp β ≈ α.comp β' := by
  rw [equiv_iff] at h ⊢
  intro X R D
  have e : ∀ γ : Converter Q S, (attach D (attach ((α.comp γ).parL X) R)).obs =
      (attach D (attach (γ.parL X) (attach (α.parL X) R))).obs := fun γ =>
    ((((parLCompIso α γ X).attach R).trans (attachCompIso _ _ R)).under D).obs_eq
  rw [e, e]
  exact h X _ D

theorem Converter.Equiv.comp {α α' : Converter P Q} {β β' : Converter Q S} (h₁ : α ≈ α')
    (h₂ : β ≈ β') : α.comp β ≈ α'.comp β' :=
  (h₁.comp_left β).trans (Converter.Equiv.comp_right α' h₂)

/-! ## Observation respects `≈` -/

/-- The resource with no ports and no memory, on `∅ ⊕ ∅`. -/
@[reducible] def Resource.trivial₂ : Resource ((Interface.empty (C := C)) ⊕ᵢ Interface.empty) where
  State := 𝟙_ C
  init := 𝟙 _
  step i := by rcases i with i | i <;> exact i.elim

/-- Its left half is the trivial resource. -/
def Resource.trivial₂Iso : Resource.Iso (Resource.trivial₂ (C := C)).restrictL Resource.trivial where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  step i := i.elim

/-- **Equivalent closed systems are observed alike.** -/
theorem obs_congr {U U' : Converter (Interface.empty (C := C)) Interface.verdict} (h : U ≈ U') :
    obs U = obs U' := by
  have key : ∀ W : Converter (Interface.empty (C := C)) Interface.verdict,
      (attach (Converter.relay (Relabel.rightUnitor Interface.verdict))
        (attach (W.parL Interface.empty) Resource.trivial₂)).obs = obs W := by
    intro W
    refine ((attachRelayIso _ _).trans ?_).obs_eq
    refine ⟨ρ_ W.State, ?_, ?_⟩
    · simp only [Resource.restrict_init, attach, Converter.toRes]
      monoidal
    · rintro ⟨⟩
      have hr := run_iso' Resource.trivial₂Iso (W.answer ())
      simp only [Resource.trivial₂Iso, _root_.CategoryTheory.Iso.refl_hom,
        _root_.CategoryTheory.Iso.refl_inv, MonoidalCategory.whiskerLeft_id,
        Category.id_comp] at hr
      erw [Category.comp_id] at hr
      simp only [Resource.restrict_step, attach, Converter.parL, Converter.toRes, run_embedL, hr,
        eval_eq_run]
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
      monoidal
  rw [← key U, ← key U']
  exact equiv_iff.1 h Interface.empty Resource.trivial₂ _

theorem dist_congr {D : Converter P Interface.verdict} {W₁ W₁' W₂ W₂' : Converter Interface.empty P}
    (h₁ : W₁ ≈ W₁') (h₂ : W₂ ≈ W₂') : dist D W₁ W₂ = dist D W₁' W₂' := by
  simp only [dist, obs_congr (h₁.comp_left D), obs_congr (h₂.comp_left D)]

theorem dist_congrD {D D' : Converter P Interface.verdict} (h : D ≈ D')
    (W W' : Converter Interface.empty P) : dist D W W' = dist D' W W' := by
  simp only [dist, obs_congr (Converter.Equiv.comp_right W h),
    obs_congr (Converter.Equiv.comp_right W' h)]

/-- **Reindexing.** What `D` sees of `W ; α` against `W' ; α` is what `α ; D` sees of `W` against `W'`:
absorbing a converter into the distinguisher is exact. -/
theorem dist_reindex (D : Converter Q Interface.verdict) (α : Converter P Q)
    (W W' : Converter Interface.empty P) : dist D (W.comp α) (W'.comp α) = dist (α.comp D) W W' := by
  simp only [dist, obs_congr (Converter.assocIso W α D).equiv,
    obs_congr (Converter.assocIso W' α D).equiv]

end AC
