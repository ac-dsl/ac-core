/-
# §2 Simulations, and the laws of stacking

A **simulation** (Def 2.5) of one machine by another is a map of states that commutes with
preparation and with every step — two-sided, since a Mealy machine's state is both an input and an
output of each step. For resources this is `Resource.Hom`; for converters, `Converter.Hom`, which
must commute with every answer *whatever resource the answer runs against*.

Simulations are the core's one proof principle: in `AC/Equiv.lean` every simulation gives
observational equivalence. Every law of stacking holds up to an invertible one (a *state
correspondence*, `Converter.Iso`) — the states of the two sides differ by an associator or a unitor,
never more — and that is how the laws of the system category are proved.

The data assemble into a bicategory (interfaces, converters, simulations) in the style of
Katis–Sabadini–Walters; it is not formalised as one, and is only used through `AC/Equiv.lean`.
-/
import AC.Converter

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {P Q S U : Interface C}

/-! ## Simulations of resources -/

/-- A **simulation** of `R` by `S` (Def 2.5): a map of states that commutes with preparation and
with every step. -/
structure Resource.Hom (R S : Resource P) where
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
  e : R.State ≅ S.State
  init : R.init ≫ e.hom = S.init
  step : ∀ i, R.step i ≫ (P.Out i ◁ e.hom) = (P.In i ◁ e.hom) ≫ S.step i

/-- A state correspondence is a simulation. -/
def Resource.Iso.toHom {R S : Resource P} (h : Resource.Iso R S) : Resource.Hom R S where
  h := h.e.hom
  init := h.init
  step := h.step

def Resource.Iso.refl (R : Resource P) : Resource.Iso R R where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  step i := by simp

def Resource.Iso.symm {R S : Resource P} (h : Resource.Iso R S) : Resource.Iso S R where
  e := h.e.symm
  init := by rw [← h.init]; simp
  step i := by
    rw [← cancel_epi (P.In i ◁ h.e.hom), ← reassoc_of% (h.step i)]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp]

def Resource.Iso.trans {R S T : Resource P} (h₁ : Resource.Iso R S) (h₂ : Resource.Iso S T) :
    Resource.Iso R T where
  e := h₁.e ≪≫ h₂.e
  init := by simp [← h₂.init, reassoc_of% h₁.init]
  step i := by
    simp only [Iso.trans_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (h₁.step i), h₂.step i]

/-- Equal resources correspond. -/
def Resource.Iso.ofEq {R S : Resource P} (h : R = S) : Resource.Iso R S := h ▸ Resource.Iso.refl R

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

/-- A **simulation** of converter `α` by `β` (Def 2.5): a map of states that commutes with
preparation and with every answer, whatever resource the answer runs against. -/
structure Converter.Hom (α β : Converter P Q) where
  h : α.State ⟶ β.State
  init : α.init ≫ h = β.init
  answer : ∀ (R : Resource P) (j : Q.Port), run R (α.answer j) ≫ ((Q.Out j ◁ h) ▷ R.State) =
    ((Q.In j ◁ h) ▷ R.State) ≫ run R (β.answer j)

/-- A **state correspondence** between converters: an invertible simulation. -/
structure Converter.Iso (α β : Converter P Q) where
  e : α.State ≅ β.State
  init : α.init ≫ e.hom = β.init
  answer : ∀ (R : Resource P) (j : Q.Port), run R (α.answer j) ≫ ((Q.Out j ◁ e.hom) ▷ R.State) =
    ((Q.In j ◁ e.hom) ▷ R.State) ≫ run R (β.answer j)

/-- A state correspondence is a simulation. -/
def Converter.Iso.toHom {α β : Converter P Q} (h : Converter.Iso α β) : Converter.Hom α β where
  h := h.e.hom
  init := h.init
  answer := h.answer

/-- Cancelling a correspondence carried beside a question. -/
@[reassoc (attr := simp)]
theorem whisker_iso_hom_inv {X S T T' : C} (e : T ≅ T') :
    ((X ◁ e.hom) ▷ S) ≫ ((X ◁ e.inv) ▷ S) = 𝟙 _ := by
  rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp]; simp

@[reassoc (attr := simp)]
theorem whisker_iso_inv_hom {X S T T' : C} (e : T ≅ T') :
    ((X ◁ e.inv) ▷ S) ≫ ((X ◁ e.hom) ▷ S) = 𝟙 _ := by
  rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp]; simp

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

namespace Converter.Iso

/-- Corresponding converters, attached to the same resource, give corresponding resources. -/
def attach {α β : Converter P Q} (h : Converter.Iso α β) (R : Resource P) :
    Resource.Iso (AC.attach α R) (AC.attach β R) where
  e := whiskerRightIso h.e R.State
  init := h.toHom.attach R |>.init
  step j := h.toHom.attach R |>.step j

def refl (α : Converter P Q) : Converter.Iso α α where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R j := by simp

def symm {α β : Converter P Q} (h : Converter.Iso α β) : Converter.Iso β α where
  e := h.e.symm
  init := by rw [← h.init]; simp
  answer R j := by
    rw [← cancel_epi ((Q.In j ◁ h.e.hom) ▷ R.State), ← reassoc_of% (h.answer R j)]
    simp only [_root_.CategoryTheory.Iso.symm_hom, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight,
      ← MonoidalCategory.whiskerLeft_comp, _root_.CategoryTheory.Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]

def trans {α β γ : Converter P Q} (h₁ : Converter.Iso α β) (h₂ : Converter.Iso β γ) :
    Converter.Iso α γ where
  e := h₁.e ≪≫ h₂.e
  init := by simp [← h₂.init, reassoc_of% h₁.init]
  answer R j := by
    simp only [_root_.CategoryTheory.Iso.trans_hom, MonoidalCategory.whiskerLeft_comp,
      comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (h₁.answer R j), h₂.answer R j]

end Converter.Iso

/-! ## The laws of stacking, as state correspondences -/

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

/-- Changing the lower layer of a stack along a simulation. -/
def Converter.Hom.comp_left {α α' : Converter P Q} (H : Converter.Hom α α') (β : Converter Q S) :
    Converter.Hom (α.comp β) (α'.comp β) where
  h := β.State ◁ H.h
  init := by
    simp only [Converter.comp, Category.assoc, ← whisker_exchange, ← H.init,
      MonoidalCategory.whiskerLeft_comp_assoc]
  answer R k := by
    have h' := run_hom (H.attach R) (β.answer k)
    simp only [Converter.Hom.attach] at h'
    have hout : (α_ (S.Out k ⊗ β.State) α.State R.State).inv ≫
        ((α_ (S.Out k) β.State α.State).hom ▷ R.State) ≫
          ((S.Out k ◁ (β.State ◁ H.h)) ▷ R.State) =
        ((S.Out k ⊗ β.State) ◁ (H.h ▷ R.State)) ≫
          (α_ (S.Out k ⊗ β.State) α'.State R.State).inv ≫
            ((α_ (S.Out k) β.State α'.State).hom ▷ R.State) := by monoidal
    have hin : ((α_ (S.In k) β.State α.State).inv ▷ R.State) ≫
        (α_ (S.In k ⊗ β.State) α.State R.State).hom ≫
          ((S.In k ⊗ β.State) ◁ (H.h ▷ R.State)) =
        ((S.In k ◁ (β.State ◁ H.h)) ▷ R.State) ≫
          ((α_ (S.In k) β.State α'.State).inv ▷ R.State) ≫
            (α_ (S.In k ⊗ β.State) α'.State R.State).hom := by monoidal
    rw [run_comp_answer, run_comp_answer]
    simp only [Category.assoc]
    rw [hout, reassoc_of% h', reassoc_of% hin]

/-- Changing the upper layer of a stack along a simulation. -/
def Converter.Hom.comp_right (α : Converter P Q) {β β' : Converter Q S} (H : Converter.Hom β β') :
    Converter.Hom (α.comp β) (α.comp β') where
  h := H.h ▷ α.State
  init := by
    simp only [Converter.comp, Category.assoc, ← comp_whiskerRight, H.init]
  answer R k := by
    have h' := H.answer (AC.attach α R) k
    simp only [AC.attach] at h'
    have hout : (α_ (S.Out k ⊗ β.State) α.State R.State).inv ≫
        ((α_ (S.Out k) β.State α.State).hom ▷ R.State) ≫
          ((S.Out k ◁ (H.h ▷ α.State)) ▷ R.State) =
        ((S.Out k ◁ H.h) ▷ (α.State ⊗ R.State)) ≫
          (α_ (S.Out k ⊗ β'.State) α.State R.State).inv ≫
            ((α_ (S.Out k) β'.State α.State).hom ▷ R.State) := by monoidal
    have hin : ((α_ (S.In k) β.State α.State).inv ▷ R.State) ≫
        (α_ (S.In k ⊗ β.State) α.State R.State).hom ≫
          ((S.In k ◁ H.h) ▷ (α.State ⊗ R.State)) =
        ((S.In k ◁ (H.h ▷ α.State)) ▷ R.State) ≫
          ((α_ (S.In k) β'.State α.State).inv ▷ R.State) ≫
            (α_ (S.In k ⊗ β'.State) α.State R.State).hom := by monoidal
    rw [run_comp_answer, run_comp_answer]
    simp only [Category.assoc]
    rw [hout, reassoc_of% h', reassoc_of% hin]

/-- Changing the lower layer of a stack along a correspondence. -/
def Converter.Iso.comp_left {α α' : Converter P Q} (h : Converter.Iso α α') (β : Converter Q S) :
    Converter.Iso (α.comp β) (α'.comp β) where
  e := whiskerLeftIso β.State h.e
  init := (h.toHom.comp_left β).init
  answer := (h.toHom.comp_left β).answer

/-- Changing the upper layer of a stack along a correspondence. -/
def Converter.Iso.comp_right (α : Converter P Q) {β β' : Converter Q S} (h : Converter.Iso β β') :
    Converter.Iso (α.comp β) (α.comp β') where
  e := whiskerRightIso h.e α.State
  init := (h.toHom.comp_right α).init
  answer := (h.toHom.comp_right α).answer

/-- Changing both layers of a stack along correspondences. -/
def Converter.Iso.comp {α α' : Converter P Q} {β β' : Converter Q S} (h₁ : Converter.Iso α α')
    (h₂ : Converter.Iso β β') : Converter.Iso (α.comp β) (α'.comp β') :=
  (h₁.comp_left β).trans (Converter.Iso.comp_right α' h₂)

/-- Stacking is associative. -/
def Converter.assocIso (α : Converter P Q) (β : Converter Q S) (γ : Converter S U) :
    Converter.Iso ((α.comp β).comp γ) (α.comp (β.comp γ)) where
  e := (α_ γ.State β.State α.State).symm
  init := by
    simp only [Iso.symm_hom]
    monoidal
  answer R k := by
    rw [run_comp_answer, run_comp_answer, run_comp_answer, run_iso' (attachCompIso α β R)]
    simp only [attachCompIso, Iso.symm_hom]
    monoidal

/-- The identity on top of a stack changes nothing. -/
def Converter.compIdIso (α : Converter P Q) : Converter.Iso (α.comp (Converter.id Q)) α where
  e := λ_ α.State
  init := by monoidal
  answer R k := by
    rw [run_comp_answer]
    simp only [run]
    monoidal

/-- The identity under a stack changes nothing. -/
def Converter.idCompIso (α : Converter P Q) : Converter.Iso ((Converter.id P).comp α) α where
  e := ρ_ α.State
  init := by monoidal
  answer R k := by
    rw [run_comp_answer, run_iso' (attachIdIso R)]
    simp only [attachIdIso]
    monoidal

end AC
