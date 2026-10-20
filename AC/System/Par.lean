/-
# §2 Converters side by side

*The definitions used here are in `AC/System/Defs.lean`; this file is their theory.*

`α ‖ β` (`Converter.par`) is `α` on the left half with the right half passed through, then `β` on the
right half with the left half passed through (`parL`, `parR`). The two never talk to each other:
whatever coordination there is goes through the resource they are attached to.

## Where the braiding goes

A converter's state rides on the right of the question it answers. Side by side, answering a
question on one half must carry the other half's state along, untouched; crossing it past the
question needs the braiding — once when the question comes in, once when the answer goes out. This
is the one place the core uses the symmetry of `C`, and commutation (`commuteHom`) is the one law
that needs it to be symmetric.
-/
import AC.System.Laws
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

universe v u

namespace AC

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {P P' Q Q' M M' : Interface C}

section braided

variable [BraidedCategory C]

/-- Crossing a morphism over a bystander: `f ▷ Z` is `Z ◁ f`, conjugated by braidings. -/
theorem whiskerRight_eq_braid {X Y : C} (f : X ⟶ Y) (Z : C) :
    f ▷ Z = (β_ X Z).hom ≫ (Z ◁ f) ≫ (β_ Y Z).inv := by
  rw [← braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The one braid-coherence fact the core needs: a map `f` with a bystander `E` on the right of
its state is the same map with `E` carried on the left instead. -/
@[reassoc]
theorem bystander_conj {A B S : C} (E : C) (f : A ⊗ S ⟶ B ⊗ S) :
    (A ◁ (β_ S E).inv) ≫ (α_ A S E).inv ≫ (f ▷ E) ≫ (α_ B S E).hom ≫ (B ◁ (β_ S E).hom) =
      (α_ A E S).inv ≫ ((β_ A E).hom ▷ S) ≫ (α_ E A S).hom ≫ (E ◁ f) ≫
        (α_ E B S).inv ≫ ((β_ B E).inv ▷ S) ≫ (α_ B E S).hom := by
  rw [whiskerRight_eq_braid f E]
  have hl : (β_ (A ⊗ S) E).hom = (α_ A S E).hom ≫ A ◁ (β_ S E).hom ≫ (α_ A E S).inv ≫
      (β_ A E).hom ▷ S ≫ (α_ E A S).hom := by
    apply (cancel_epi (α_ A S E).inv).1
    apply (cancel_mono (α_ E A S).inv).1
    simp
  have hr : (β_ (B ⊗ S) E).inv = (α_ E B S).inv ≫ (β_ B E).inv ▷ S ≫ (α_ B E S).hom ≫
      B ◁ (β_ S E).inv ≫ (α_ B S E).inv := by
    apply eq_of_inv_eq_inv
    simp only [IsIso.Iso.inv_inv, IsIso.inv_comp, IsIso.Iso.inv_hom, inv_whiskerLeft,
      inv_whiskerRight, Category.assoc]
    apply (cancel_epi (α_ B S E).inv).1
    apply (cancel_mono (α_ E B S).inv).1
    simp
  rw [hl, hr]
  simp

theorem run_pass (R : Resource P) (i : P.Port) (T : C) :
    run R (Prog.pass i T) =
      ((β_ (P.In i) T).hom ▷ R.State) ≫ (α_ T (P.In i) R.State).hom ≫ (T ◁ R.step i) ≫
        (α_ T (P.Out i) R.State).inv ≫ ((β_ (P.Out i) T).inv ▷ R.State) := by
  simp [Prog.pass, run]

/-- The identity converter carrying a state `E` it never touches. -/
@[reducible] def Converter.carry (P : Interface C) (E : C) (e : 𝟙_ C ⟶ E) : Converter P P where
  State := E
  init := e
  answer i := Prog.pass i E

/-- `R`, with a bystander state `E` on the right. Running a program against it is running the
program against `R`, and leaving `E` alone. -/
@[reducible] def Resource.withRight (R : Resource P) (E : C) (e : 𝟙_ C ⟶ E) : Resource P where
  State := R.State ⊗ E
  init := (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ e) ≫ (R.init ▷ E)
  step i := (α_ (P.In i) R.State E).inv ≫ (R.step i ▷ E) ≫ (α_ (P.Out i) R.State E).hom

omit [BraidedCategory C] in
theorem run_withRight (R : Resource P) (E : C) (e : 𝟙_ C ⟶ E) {A B : C} (p : Prog P A B) :
    run (R.withRight E e) p = (α_ A R.State E).inv ≫ (run R p ▷ E) ≫ (α_ B R.State E).hom := by
  induction p with
  | ret f => dsimp only [run, Resource.withRight]; monoidal
  | call i X pre k ih =>
    simp only [run, ih]
    monoidal
  | case X L Rc f k ih =>
    simp only [run, ih]
    rw [Register.case_whiskerRight, Register.case_comp, Register.comp_case,
      Register.case_iso_right _ (α_ Rc R.State E).symm]
    simp only [Iso.symm_hom, Iso.symm_inv]
    congr 1
    · monoidal
    · funext x
      monoidal

/-- Carrying `E` on the left, past each question, is having it on the right. -/
def carryIso (R : Resource P) (E : C) (e : 𝟙_ C ⟶ E) :
    Resource.Iso (attach (Converter.carry P E e) R) (R.withRight E e) where
  e := (β_ R.State E).symm
  init := by
    simp only [attach, Converter.carry, Resource.withRight, Iso.symm_hom, Category.assoc]
    simp only [braiding_inv_naturality_left, braiding_inv_naturality_right_assoc,
      braiding_inv_tensorUnit_left]
    rw [← whisker_exchange]
    simp [← MonoidalCategory.unitors_equal]
  step i := by
    simp only [attach, Converter.carry, Resource.withRight, Iso.symm_hom, run_pass,
      Category.assoc]
    rw [← bystander_conj_assoc]
    simp

/-- Running against `R` with `E` carried on the left: `E` crosses over to the left of what the
program holds, waits while `R` runs, and crosses back. -/
theorem run_carry (R : Resource P) (E : C) (e : 𝟙_ C ⟶ E) {A B : C} (p : Prog P A B) :
    run (attach (Converter.carry P E e) R) p =
      (α_ A E R.State).inv ≫ ((β_ A E).hom ▷ R.State) ≫ (α_ E A R.State).hom ≫ (E ◁ run R p) ≫
        (α_ E B R.State).inv ≫ ((β_ B E).inv ▷ R.State) ≫ (α_ B E R.State).hom := by
  rw [run_iso' (carryIso R E e), run_withRight, ← bystander_conj]
  simp [carryIso]

end braided

/-! ## Converters side by side

`α ‖ β` is `α` on the left half with the right half passed through, then `β` on the right half with
the left half passed through. The two never talk to each other: whatever coordination there is goes
through the resource they are attached to. -/

section par

variable [BraidedCategory C]

variable (α : Converter P Q) (β : Converter P' Q')

@[simp] theorem parL_answer_inl (j : Q.Port) : (α.parL P').answer (.inl j) = (α.answer j).embedL := rfl
@[simp] theorem parL_answer_inr (i : P'.Port) :
    (α.parL P').answer (.inr i) = Prog.pass (P := P ⊕ᵢ P') (.inr i) α.State := rfl
@[simp] theorem parR_answer_inl (j : Q.Port) :
    (Converter.parR Q β).answer (.inl j) = Prog.pass (P := Q ⊕ᵢ P') (.inl j) β.State := rfl
@[simp] theorem parR_answer_inr (i : Q'.Port) :
    (Converter.parR Q β).answer (.inr i) = (β.answer i).embedR := rfl

/-- Seen from the left half, `α ‖ ·` is `α`. -/
def parLRestrictL (R : Resource (P ⊕ᵢ P')) :
    Resource.Iso (attach (α.parL P') R).restrictL (attach α R.restrictL) where
  e := Iso.refl _
  init := by simp
  step j := by simp [run_embedL]

/-- Seen from the right half, `α ‖ ·` carries `α`'s state. -/
def parLRestrictR (R : Resource (P ⊕ᵢ P')) :
    Resource.Iso (attach (α.parL P') R).restrictR
      (attach (Converter.carry P' α.State α.init) R.restrictR) where
  e := Iso.refl _
  init := by simp
  step i := by simp [run_pass]

/-- Seen from the left half, `· ‖ β` carries `β`'s state. -/
def parRRestrictL (R : Resource (Q ⊕ᵢ P')) :
    Resource.Iso (attach (Converter.parR Q β) R).restrictL
      (attach (Converter.carry Q β.State β.init) R.restrictL) where
  e := Iso.refl _
  init := by simp
  step j := by simp [run_pass]

/-- Seen from the right half, `· ‖ β` is `β`. -/
def parRRestrictR (R : Resource (Q ⊕ᵢ P')) :
    Resource.Iso (attach (Converter.parR Q β) R).restrictR (attach β R.restrictR) where
  e := Iso.refl _
  init := by simp
  step i := by simp [run_embedR]

/-! ### The laws of each half -/

/-- A pass-through respects any map of what it carries. -/
theorem run_pass_hom {P₀ : Interface C} (R : Resource P₀) (i : P₀.Port) {T T' : C}
    (e : T ⟶ T') :
    run R (Prog.pass i T) ≫ ((P₀.Out i ◁ e) ▷ R.State) =
      ((P₀.In i ◁ e) ▷ R.State) ≫ run R (Prog.pass i T') := by
  have h1 : ((β_ (P₀.Out i) T).inv ▷ R.State) ≫ ((P₀.Out i ◁ e) ▷ R.State) =
      ((e ▷ P₀.Out i) ▷ R.State) ≫ ((β_ (P₀.Out i) T').inv ▷ R.State) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, braiding_inv_naturality_left]
  have h2 : (α_ T (P₀.Out i) R.State).inv ≫ ((e ▷ P₀.Out i) ▷ R.State) =
      (e ▷ (P₀.Out i ⊗ R.State)) ≫ (α_ T' (P₀.Out i) R.State).inv := by monoidal
  have h4 : (α_ T (P₀.In i) R.State).hom ≫ (e ▷ (P₀.In i ⊗ R.State)) =
      ((e ▷ P₀.In i) ▷ R.State) ≫ (α_ T' (P₀.In i) R.State).hom := by monoidal
  have h5 : ((β_ (P₀.In i) T).hom ▷ R.State) ≫ ((e ▷ P₀.In i) ▷ R.State) =
      ((P₀.In i ◁ e) ▷ R.State) ≫ ((β_ (P₀.In i) T').hom ▷ R.State) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, braiding_naturality_right]
  simp only [run_pass, Category.assoc]
  rw [h1, reassoc_of% h2, whisker_exchange_assoc, reassoc_of% h4, reassoc_of% h5]

/-- `‖` respects simulations on the left. -/
def Converter.Hom.parL {α α' : Converter P Q} (H : Converter.Hom α α') (P' : Interface C) :
    Converter.Hom (α.parL P') (α'.parL P') where
  h := H.h
  init := H.init
  answer R j := by
    cases j with
    | inl j =>
      simp only [run_embedL]
      exact H.answer R.restrictL j
    | inr i =>
      exact run_pass_hom R (.inr i) H.h

/-- `‖` respects simulations on the right. -/
def Converter.Hom.parR {β β' : Converter P' Q'} (Q : Interface C) (H : Converter.Hom β β') :
    Converter.Hom (Converter.parR Q β) (Converter.parR Q β') where
  h := H.h
  init := H.init
  answer R j := by
    cases j with
    | inl j =>
      exact run_pass_hom R (.inl j) H.h
    | inr i =>
      simp only [run_embedR]
      exact H.answer R.restrictR i

/-- The identity beside anything, on the left, is the identity. -/
def parLIdHom (P : Interface C) (P' : Interface C) :
    Converter.Hom ((Converter.id P).parL P') (Converter.id (P ⊕ᵢ P')) where
  h := 𝟙 _
  init := by simp
  answer R j := by
    cases j with
    | inl j => simp [run_embedL, run]
    | inr i => simp [run_pass, run, braiding_tensorUnit_right, braiding_inv_tensorUnit_right]

/-- The identity beside anything, on the right, is the identity. -/
def parRIdHom (Q : Interface C) (P' : Interface C) :
    Converter.Hom (Converter.parR Q (Converter.id P')) (Converter.id (Q ⊕ᵢ P')) where
  h := 𝟙 _
  init := by simp
  answer R j := by
    cases j with
    | inl j => simp [run_pass, run, braiding_tensorUnit_right, braiding_inv_tensorUnit_right]
    | inr i => simp [run_embedR, run]

/-- Stacking on the left half is stacking. -/
def parLCompHom (α : Converter P Q) (α' : Converter Q M) (P' : Interface C) :
    Converter.Hom ((α.comp α').parL P') ((α.parL P').comp (α'.parL P')) where
  h := 𝟙 _
  init := by simp
  answer R j := by
    apply answer_of_conj (Iso.refl _)
    cases j with
    | inl j =>
      rw [run_comp_answer, parL_answer_inl, run_embedL, run_embedL, run_comp_answer,
        run_iso' (parLRestrictL α R)]
      simp [parLRestrictL]
    | inr i =>
      rw [run_comp_answer, parL_answer_inr, parL_answer_inr, run_pass, run_pass, attach_step,
        parL_answer_inr, run_pass]
      simp only [Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.id_comp, Category.comp_id, braiding_tensor_right_hom, braiding_tensor_right_inv]
      monoidal

/-- Stacking on the right half is stacking. -/
def parRCompHom (β : Converter P' M') (β' : Converter M' Q') (Q : Interface C) :
    Converter.Hom (Converter.parR Q (β.comp β'))
      ((Converter.parR Q β).comp (Converter.parR Q β')) where
  h := 𝟙 _
  init := by simp
  answer R j := by
    apply answer_of_conj (Iso.refl _)
    cases j with
    | inl j =>
      rw [run_comp_answer, parR_answer_inl, parR_answer_inl, run_pass, run_pass, attach_step,
        parR_answer_inl, run_pass]
      simp only [Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.id_comp, Category.comp_id, braiding_tensor_right_hom, braiding_tensor_right_inv]
      monoidal
    | inr i =>
      rw [run_comp_answer, parR_answer_inr, run_embedR, run_embedR, run_comp_answer,
        run_iso' (parRRestrictR β R)]
      simp [parRRestrictR]

end par

/-! ### Commutation: the one law that needs the symmetry -/

section symmetric

variable [SymmetricCategory C]

/-- **Converters at disjoint halves commute.** `α` then `β` is `β` then `α`, up to the order in which
their states are stored. -/
def commuteHom (α : Converter P Q) (β : Converter P' Q') :
    Converter.Hom ((α.parL P').comp (Converter.parR Q β))
      ((Converter.parR P β).comp (α.parL Q')) where
  h := ((β_ α.State β.State).symm).hom
  init := by
    simp only [Iso.symm_hom, Category.assoc]
    simp only [braiding_inv_naturality_left, braiding_inv_naturality_right_assoc,
      braiding_inv_tensorUnit_left]
    rw [← whisker_exchange]
    simp [← MonoidalCategory.unitors_equal]
  answer R j := by
    cases j with
    | inl j =>
      apply answer_of_conj
      rw [run_comp_answer, run_comp_answer]
      simp only [run_embedL, run_pass]
      rw [run_iso' (parRRestrictL β R), run_carry]
      simp only [parRRestrictL, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
        ← SymmetricCategory.braiding_swap_eq_inv_braiding, braiding_tensor_left_hom,
        braiding_tensor_right_hom]
      monoidal
    | inr i =>
      apply answer_of_conj'
      rw [run_comp_answer, run_comp_answer]
      simp only [run_embedR, run_pass]
      rw [run_iso' (parLRestrictR α R), run_carry]
      simp only [parLRestrictR, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
        ← SymmetricCategory.braiding_swap_eq_inv_braiding, braiding_tensor_left_hom,
        braiding_tensor_right_hom]
      monoidal

end symmetric

end AC
