/-
# Two resources side by side

`Resource.par R R'`: the two resources' states side by side, each port's step on its own resource, the other's state
a bystander. The core's pair of two closed systems is it, relabelled (`pairIso`): a proof about a pair of resources
reasons on the two resources, not on the relays and pass-throughs the core builds the pair from.
-/
import AC.Security.Defs
import AC.System.Leaves

universe v u

namespace AC

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {P P' : Interface C}

omit [SymmetricCategory C] [Model C] in
/-- A program that asks nothing, run against any resource: evaluated, the state a bystander. -/
theorem run_of_empty (R : Resource (Interface.empty (C := C))) {A B : C} (p : Prog Interface.empty A B) :
    run R p = p.eval ▷ R.State := by
  induction p with
  | ret f => rfl
  | call i X pre k ih => exact i.elim
  | case X L Rc f k ih =>
    simp only [run, Prog.eval, ih]
    rw [Register.case_whiskerRight]

/-- **Two resources side by side**: the right one's state first; at a left port the right one's state is passed
around the step, at a right port the left one's is a bystander. -/
@[reducible] def Resource.par (R : Resource P) (R' : Resource P') : Resource (P ⊕ᵢ P') where
  State := R'.State ⊗ R.State
  init := (λ_ _).inv ≫ (R'.init ⊗ₘ R.init)
  step
    | .inl i => (α_ _ _ _).inv ≫ ((β_ (P.In i) R'.State).hom ▷ R.State) ≫ (α_ _ _ _).hom ≫ (R'.State ◁ R.step i) ≫
        (α_ _ _ _).inv ≫ ((β_ (P.Out i) R'.State).inv ▷ R.State) ≫ (α_ _ _ _).hom
    | .inr j => (α_ _ _ _).inv ≫ (R'.step j ▷ R.State) ≫ (α_ _ _ _).hom

/-- A simulation of the left resource, the right one beside. -/
def Resource.Hom.parL {R S : Resource P} (H : Resource.Hom R S) (R' : Resource P') :
    Resource.Hom (Resource.par R R') (Resource.par S R') where
  h := R'.State ◁ H.h
  init := by
    simp only [Resource.par, Category.assoc, tensorHom_def']
    rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc, H.init]
  step j := by
    rcases j with j | j
    · have e := run_hom H (Prog.pass (P := P) j R'.State)
      simp only [run_pass] at e
      simp only [Resource.par, Category.assoc]
      rw [← associator_naturality_right, reassoc_of% e, associator_inv_naturality_right_assoc]
    · simp only [Resource.par, Category.assoc]
      rw [← associator_naturality_right, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

/-- A simulation of the right resource, the left one beside. -/
def Resource.Hom.parR (R : Resource P) {R' S' : Resource P'} (H' : Resource.Hom R' S') :
    Resource.Hom (Resource.par R R') (Resource.par R S') where
  h := H'.h ▷ R.State
  init := by
    simp only [Resource.par, Category.assoc, tensorHom_def]
    rw [whisker_exchange, ← comp_whiskerRight_assoc, H'.init]
  step j := by
    rcases j with j | j
    · have e := run_pass_hom R (P₀ := P) j H'.h
      simp only [Resource.par, Category.assoc]
      rw [← associator_naturality_middle]
      simp only [run_pass, Category.assoc] at e
      rw [reassoc_of% e, associator_inv_naturality_middle_assoc]
    · simp only [Resource.par, Category.assoc]
      rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, H'.step j, comp_whiskerRight_assoc,
        ← associator_inv_naturality_middle_assoc]

/-- A simulation whose map of states is invertible is a state correspondence. -/
def Resource.Hom.toIso {R S : Resource P} (H : Resource.Hom R S) (e : R.State ≅ S.State) (he : e.hom = H.h) :
    Resource.Iso R S where
  e := e
  init := he ▸ H.init
  step := he ▸ H.step

/-- A correspondence of the left resource, the right one beside. -/
def Resource.Iso.parL {R S : Resource P} (h : Resource.Iso R S) (R' : Resource P') :
    Resource.Iso (Resource.par R R') (Resource.par S R') :=
  (h.toHom.parL R').toIso (whiskerLeftIso R'.State h.e) rfl

/-- A correspondence of the right resource, the left one beside. -/
def Resource.Iso.parR (R : Resource P) {R' S' : Resource P'} (h : Resource.Iso R' S') :
    Resource.Iso (Resource.par R R') (Resource.par R S') :=
  (Resource.Hom.parR R h.toHom).toIso (whiskerRightIso h.e R.State) rfl

/-- **A closed system beside the ports a converter passes on** is the two resources side by side. -/
def parRIso (Z : Resource (P ⊕ᵢ Interface.empty)) (W' : Converter Interface.empty P') :
    Resource.Iso (attach (Converter.parR P W') Z) (Resource.par Z.restrictL W'.toRes) where
  e := Iso.refl _
  init := by
    dsimp only [attach, Converter.toRes, Converter.parR, Resource.par, Resource.restrictL]
    rw [tensorHom_def']
    monoidal
  step j := by
    rcases j with j | j
    · simp only [attach, Converter.parR, Resource.par, run_pass, Iso.refl_hom]
      monoidal
    · simp only [attach, Converter.parR, Resource.par, run_embedR, run_of_empty, Converter.toRes, Iso.refl_hom]
      monoidal

variable {H E H' E' : Interface C}

/-- The core's pair, before its last relay: the right resource passed around the left one, on the unit. -/
def pairInnerIso (W : Converter Interface.empty (H ⊕ᵢ E)) (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    Resource.Iso (attach (Converter.parR (H ⊕ᵢ E) W') (attach (W.parL Interface.empty)
      (Converter.relay (Relabel.leftUnitorInv (Interface.empty (C := C)))).toRes))
      (Resource.par W.toRes W'.toRes) where
  e := whiskerLeftIso W'.State (ρ_ W.State)
  init := by
    dsimp only [attach, Converter.toRes, Converter.relay, Converter.parL, Converter.parR, Resource.par]
    rw [tensorHom_def']
    simp only [whiskerLeftIso_hom, Category.assoc, ← whisker_exchange]
    monoidal
  step j := by
    rcases j with j | j
    · simp only [attach, Converter.parR, Converter.parL, Resource.par, run_pass, run_embedL, run_of_empty,
        Converter.toRes]
      simp only [whiskerLeftIso_hom]
      monoidal
    · simp only [attach, Converter.parR, Converter.parL, Resource.par, run_embedR, run_of_empty, Converter.toRes]
      simp only [whiskerLeftIso_hom]
      monoidal

/-- **The core's pair is the two resources side by side**, relabelled. -/
def pairIso (W : Converter Interface.empty (H ⊕ᵢ E)) (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    Resource.Iso (W.pair W').toRes ((Resource.par W.toRes W'.toRes).restrict (Relabel.mid H E H' E')) := by
  rw [Converter.pair, toRes_comp, toRes_comp, toRes_comp]
  exact (attachRelayIso _ _).trans ((pairInnerIso W W').restrict _)

omit [Model C] in
/-- **A known step of the right resource of a pair, at a question with no inputs**: the left one's state a bystander.
(The pair's step at a right port braids the left state past the question and back.) -/
theorem known_beside (RC S O : C) (w w' : 𝟙_ C ⟶ S) (step : 𝟙_ C ⊗ S ⟶ O ⊗ S) (o : 𝟙_ C ⟶ O)
    (h : (𝟙_ C ◁ w) ≫ step = (λ_ _).hom ≫ w' ≫ (λ_ _).inv ≫ (o ▷ S)) :
    (𝟙_ C ◁ ((ρ_ RC).inv ≫ (RC ◁ w))) ≫ (α_ _ _ _).inv ≫ ((β_ (𝟙_ C) RC).hom ▷ S) ≫ (α_ _ _ _).hom ≫
      (RC ◁ step) ≫ (α_ _ _ _).inv ≫ ((β_ O RC).inv ▷ S) ≫ (α_ _ _ _).hom =
    (λ_ RC).hom ≫ (ρ_ RC).inv ≫ (RC ◁ w') ≫ (λ_ _).inv ≫ (o ▷ (RC ⊗ S)) := by
  calc _ = (λ_ RC).hom ≫ (ρ_ RC).inv ≫ (RC ◁ (λ_ (𝟙_ C)).inv) ≫ (RC ◁ ((𝟙_ C ◁ w) ≫ step)) ≫
        (α_ RC O S).inv ≫ ((β_ O RC).inv ▷ S) ≫ (α_ O RC S).hom := by
          rw [braiding_tensorUnit_left]; monoidal
    _ = _ := by
      have hb : (RC ◁ o) ≫ (β_ O RC).inv = (β_ (𝟙_ C) RC).inv ≫ (o ▷ RC) := by
        rw [Iso.comp_inv_eq, Category.assoc, BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]
      rw [h]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hb,
        braiding_inv_tensorUnit_left]
      monoidal

end AC
