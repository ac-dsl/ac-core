/-
# §2 Simulations, and the laws of stacking

*The definitions used here are in `AC/System/Defs.lean`; this file is their theory.*

A **simulation** (Def 2.5) of one machine by another is a map of states that commutes with
preparation and with every step — two-sided, since a Mealy machine's state is both an input and an
output of each step. For resources this is `Resource.Hom`; for converters, `Converter.Hom`, which
must commute with every answer *whatever resource the answer runs against*.

Simulations are the core's one proof principle: in `AC/System/Equiv.lean` every simulation gives
observational equivalence. Every law of stacking holds up to a simulation whose state map is an
associator or a unitor, never more, and that is how the laws of the system category are proved.
Simulations of resources come in an invertible form too (`Resource.Iso`, a *state
correspondence*), which lets a run be rewritten in either direction.

The data assemble into a bicategory (interfaces, converters, simulations) in the style of
Katis–Sabadini–Walters; it is not formalised as one, and is only used through `AC/System/Equiv.lean`.
-/
import AC.System.Converter

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {P Q S U : Interface C}

/-! ## Simulations of resources -/

/-- A **simulation** of `R` by `S` (Def 2.5): a map of states that commutes with preparation and
with every step. -/
structure Resource.Hom (R S : Resource P) where
  /-- The map of states. -/
  h : R.State ⟶ S.State
  init : R.init ≫ h = S.init
  step : ∀ i, R.step i ≫ (P.Out i ◁ h) = (P.In i ◁ h) ≫ S.step i

theorem run_hom {R S : Resource P} (H : Resource.Hom R S) {A B : C} (p : Prog P A B) :
    run R p ≫ (B ◁ H.h) = (A ◁ H.h) ≫ run S p := by
  induction p with
  | ret f => simp [whisker_exchange]
  | call i X pre k ih =>
    simp only [run, Category.assoc, ih]
    rw [← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      H.step i, MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc]
  | case X L Rc f k ih =>
    simp only [run]
    rw [Register.case_comp, Register.comp_case]
    have hf : ((_ ◁ H.h) ≫ (f ▷ S.State) ≫ (α_ L (reg C X ⊗ Rc) S.State).hom ≫
        (L ◁ (α_ (reg C X) Rc S.State).hom)) =
        ((f ▷ R.State) ≫ (α_ L (reg C X ⊗ Rc) R.State).hom ≫
          (L ◁ (α_ (reg C X) Rc R.State).hom)) ≫ tensorHom (𝟙 L) (reg C X ◁ (Rc ◁ H.h)) := by
      simp only [id_tensorHom, Category.assoc]
      rw [whisker_exchange_assoc]
      monoidal
    rw [hf, Register.case_context]
    congr 1
    funext x
    simp only [id_tensorHom, Category.assoc, ih]
    rw [← associator_inv_naturality_right_assoc]

/-- Simulations compose. -/
def Resource.Hom.comp {R S T : Resource P} (H₁ : Resource.Hom R S) (H₂ : Resource.Hom S T) :
    Resource.Hom R T where
  h := H₁.h ≫ H₂.h
  init := by rw [← Category.assoc, H₁.init, H₂.init]
  step i := by
    simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, H₁.step i]
    simp only [Category.assoc, H₂.step i]

/-- A **state correspondence** between two resources: an invertible simulation. -/
structure Resource.Iso (R S : Resource P) where
  /-- The isomorphism of states. -/
  e : R.State ≅ S.State
  init : R.init ≫ e.hom = S.init
  step : ∀ i, R.step i ≫ (P.Out i ◁ e.hom) = (P.In i ◁ e.hom) ≫ S.step i

/-- A state correspondence is a simulation. -/
def Resource.Iso.toHom {R S : Resource P} (h : Resource.Iso R S) : Resource.Hom R S where
  h := h.e.hom
  init := h.init
  step := h.step

/-- A resource corresponds to itself. -/
def Resource.Iso.refl (R : Resource P) : Resource.Iso R R where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  step i := by simp

/-- A state correspondence, reversed. -/
def Resource.Iso.symm {R S : Resource P} (h : Resource.Iso R S) : Resource.Iso S R where
  e := h.e.symm
  init := by rw [← h.init]; simp
  step i := by
    rw [← cancel_epi (P.In i ◁ h.e.hom), ← reassoc_of% (h.step i)]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- State correspondences compose. -/
def Resource.Iso.trans {R S T : Resource P} (h₁ : Resource.Iso R S) (h₂ : Resource.Iso S T) :
    Resource.Iso R T where
  e := h₁.e ≪≫ h₂.e
  init := by simp [← h₂.init, reassoc_of% h₁.init]
  step i := by
    simp only [Iso.trans_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (h₁.step i), h₂.step i]

theorem run_iso {R S : Resource P} (h : Resource.Iso R S) {A B : C} (p : Prog P A B) :
    run R p ≫ (B ◁ h.e.hom) = (A ◁ h.e.hom) ≫ run S p :=
  run_hom h.toHom p

/-- `run_iso`, solved for the left-hand run. -/
theorem run_iso' {R S : Resource P} (h : Resource.Iso R S) {A B : C} (p : Prog P A B) :
    run R p = (A ◁ h.e.hom) ≫ run S p ≫ (B ◁ h.e.inv) := by
  rw [← reassoc_of% (run_iso h p)]
  simp

/-- A converter attached on top of simulating resources gives simulating resources. -/
def Resource.Hom.under (α : Converter P Q) {R S : Resource P} (H : Resource.Hom R S) :
    Resource.Hom (attach α R) (attach α S) where
  h := α.State ◁ H.h
  init := by
    simp only [attach, Category.assoc, ← H.init]
    rw [← whisker_exchange]
    simp only [MonoidalCategory.whiskerLeft_comp_assoc]
  step j := by
    simp only [attach, Category.assoc]
    rw [← associator_naturality_right, reassoc_of% (run_hom H (α.answer j)),
      associator_inv_naturality_right_assoc]

/-- A converter attached on top of corresponding resources gives corresponding resources. -/
def Resource.Iso.under (α : Converter P Q) {R S : Resource P} (h : Resource.Iso R S) :
    Resource.Iso (attach α R) (attach α S) where
  e := whiskerLeftIso α.State h.e
  init := (h.toHom.under α).init
  step := (h.toHom.under α).step

/-! ## Simulations of converters -/

/-- To check that an answer respects a correspondence, conjugate it. -/
theorem answer_of_conj {X Y S T T' : C} (e : T ≅ T') {f : (X ⊗ T) ⊗ S ⟶ (Y ⊗ T) ⊗ S}
    {g : (X ⊗ T') ⊗ S ⟶ (Y ⊗ T') ⊗ S} (h : ((X ◁ e.inv) ▷ S) ≫ f ≫ ((Y ◁ e.hom) ▷ S) = g) :
    f ≫ ((Y ◁ e.hom) ▷ S) = ((X ◁ e.hom) ▷ S) ≫ g := by
  rw [← h]; simp

/-- To check that an answer respects a correspondence, conjugate the other one. -/
theorem answer_of_conj' {X Y S T T' : C} (e : T ≅ T') {f : (X ⊗ T) ⊗ S ⟶ (Y ⊗ T) ⊗ S}
    {g : (X ⊗ T') ⊗ S ⟶ (Y ⊗ T') ⊗ S} (h : f = ((X ◁ e.hom) ▷ S) ≫ g ≫ ((Y ◁ e.inv) ▷ S)) :
    f ≫ ((Y ◁ e.hom) ▷ S) = ((X ◁ e.hom) ▷ S) ≫ g := by
  rw [h]; simp

/-- Simulating converters, attached to the same resource, give simulating resources. -/
def Converter.Hom.attach {α β : Converter P Q} (H : Converter.Hom α β) (R : Resource P) :
    Resource.Hom (AC.attach α R) (AC.attach β R) where
  h := H.h ▷ R.State
  init := by
    simp only [AC.attach, Category.assoc, ← comp_whiskerRight, H.init]
  step j := by
    simp only [AC.attach, Category.assoc]
    rw [← associator_naturality_middle, reassoc_of% (H.answer R j),
      associator_inv_naturality_middle_assoc]

/-! ## The laws of stacking, as simulations -/

/-- Attaching the identity changes nothing. -/
def attachIdIso (R : Resource P) : Resource.Iso (attach (Converter.id P) R) R where
  e := λ_ R.State
  init := by simp [attach, Converter.id]
  step i := by
    simp only [attach, Converter.id, run]
    monoidal

/-- Attaching a stack is attaching its layers. -/
def attachCompIso (α : Converter P Q) (β : Converter Q S) (R : Resource P) :
    Resource.Iso (attach (α.comp β) R) (attach β (attach α R)) where
  e := α_ β.State α.State R.State
  init := by
    simp only [attach, Converter.comp]
    monoidal
  step k := by
    simp only [attach, Converter.comp, run_comp, run_precomp, run_subst, run_ret]
    monoidal

/-- Stacking is associative. -/
def Converter.assocHom (α : Converter P Q) (β : Converter Q S) (γ : Converter S U) :
    Converter.Hom ((α.comp β).comp γ) (α.comp (β.comp γ)) where
  h := ((α_ γ.State β.State α.State).symm).hom
  init := by
    simp only [Iso.symm_hom]
    monoidal
  answer R k := by
    rw [run_comp_answer, run_comp_answer, run_comp_answer, run_iso' (attachCompIso α β R)]
    simp only [attachCompIso, Iso.symm_hom]
    monoidal

/-- The identity on top of a stack changes nothing. -/
def Converter.compIdHom (α : Converter P Q) : Converter.Hom (α.comp (Converter.id Q)) α where
  h := (λ_ α.State).hom
  init := by monoidal
  answer R k := by
    rw [run_comp_answer]
    simp only [run]
    monoidal

/-- The identity under a stack changes nothing. -/
def Converter.idCompHom (α : Converter P Q) : Converter.Hom ((Converter.id P).comp α) α where
  h := (ρ_ α.State).hom
  init := by monoidal
  answer R k := by
    rw [run_comp_answer, run_iso' (attachIdIso R)]
    simp only [attachIdIso]
    monoidal

end AC
