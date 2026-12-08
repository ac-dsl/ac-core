/-
# Reshaping worlds: converters beside passed ports

A protocol `α ‖ β` beside the adversary's ports `E` is two converters, each beside the ports it passes on: `α` beside
`P' ⊕ E` (`parLParLIso`), `β` beside `Q ⊕ E` (`parRParLIso`), relabelled; a relay beside them is a restriction
(`relayParLIso`). Each is an isomorphism of resources, port by port, so a world reshapes into the forms fusion
consumes.
-/
import AC.System.Pair

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {P Q P' Q' E : Interface C}

/-! ## Restriction towers -/

section towers

variable {P₁ P₂ P₃ : Interface C}

omit [SymmetricCategory C] [Model C] in
/-- **Restricting twice is restricting once**, along the composite relabelling. -/
def restrictRestrictIso (m : Relabel P₁ P₂) (m' : Relabel P₂ P₃) (R : Resource P₁) :
    Resource.Iso ((R.restrict m).restrict m') (R.restrict (m.comp m')) where
  e := Iso.refl _
  init := by simp
  step j := by
    dsimp only [Resource.restrict, Iso.refl_hom, Relabel.comp]
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight, eqToHom_trans]

omit [SymmetricCategory C] [Model C] in
/-- **Relabellings naming the same ports restrict alike.** -/
def restrictCongrIso (m m' : Relabel P₁ P₂) (h : ∀ j, m.f j = m'.f j) (R : Resource P₁) :
    Resource.Iso (R.restrict m) (R.restrict m') where
  e := Iso.refl _
  init := by simp
  step j := by
    obtain ⟨f, hI, hO⟩ := m
    obtain ⟨f', hI', hO'⟩ := m'
    obtain rfl : f = f' := funext h
    simp

omit [SymmetricCategory C] [Model C] in
/-- **Restricting along a relabelling naming each port itself** is the resource. -/
def restrictIdIso (m : Relabel P₁ P₁) (h : ∀ j, m.f j = j) (R : Resource P₁) : Resource.Iso (R.restrict m) R :=
  (restrictCongrIso m (Relabel.id P₁) h R).trans
    ⟨Iso.refl _, by simp, fun j => by simp [Resource.restrict_step]⟩

omit [SymmetricCategory C] [Model C] in
/-- **A resource seen on its left half** is the resource restricted to its left ports. -/
def restrictLIso (R : Resource (P₁ ⊕ᵢ P₂)) :
    Resource.Iso R.restrictL (R.restrict ⟨Sum.inl, fun _ => rfl, fun _ => rfl⟩) where
  e := Iso.refl _
  init := by simp
  step j := by simp [Resource.restrict_step]

end towers

/-! ## Tactics -/

/-- Split a port on every sum it is built from. -/
syntax "split_sums " ident : tactic
macro_rules
  | `(tactic| split_sums $j) => `(tactic| first | (rcases $j:ident with $j | $j <;> split_sums $j) | skip)

/-- Erase every identity cast (`eqToHom` between objects equal by definition) and the identities left. -/
macro "erase_casts" : tactic => `(tactic| (
  repeat erw [eqToHom_refl]
  try simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]))

/-- Ports `(Q ⊕ P') ⊕ E` as `P' ⊕ (Q ⊕ E)`. -/
@[reducible] def Relabel.midSwap (Q P' E : Interface C) : Relabel ((Q ⊕ᵢ P') ⊕ᵢ E) (P' ⊕ᵢ (Q ⊕ᵢ E)) where
  f
    | .inl p => .inl (.inr p)
    | .inr (.inl q) => .inl (.inl q)
    | .inr (.inr e) => .inr e
  hIn
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  hOut
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

/-- Ports `Q' ⊕ (Q ⊕ E)` as `(Q ⊕ Q') ⊕ E`. -/
@[reducible] def Relabel.midSwapInv (Q Q' E : Interface C) : Relabel (Q' ⊕ᵢ (Q ⊕ᵢ E)) ((Q ⊕ᵢ Q') ⊕ᵢ E) where
  f
    | .inl (.inl q) => .inr (.inl q)
    | .inl (.inr q') => .inl q'
    | .inr e => .inr (.inr e)
  hIn
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  hOut
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl

omit [SymmetricCategory C] [Model C] in
/-- A run depends on a resource's steps only. -/
theorem run_steps_congr {P : Interface C} {S : C} {i i' : 𝟙_ C ⟶ S} {s s' : ∀ j, P.In j ⊗ S ⟶ P.Out j ⊗ S}
    (h : ∀ j, s j = s' j) {A B : C} (p : Prog P A B) :
    run ⟨S, i, s⟩ p = run ⟨S, i', s'⟩ p := by
  obtain rfl := funext h
  induction p with
  | ret f => rfl
  | call j X pre k ih => simp only [run, ih]
  | case X L Rc f k ih => simp only [run, ih]

omit [Model C] in
/-- **A program for the right resource, run on two side by side**: run on the right one, the left one's state a
bystander. -/
theorem run_par_embedR (R : Resource P) (R' : Resource P') {A B : C} (p : Prog P' A B) :
    run (Resource.par R R') p.embedR = (α_ A R'.State R.State).inv ≫ (run R' p ▷ R.State) ≫
      (α_ B R'.State R.State).hom := by
  rw [run_embedR, ← run_withRight R' R.State R.init]
  exact run_steps_congr (fun j => rfl) p

/-- **A converter beside `P'`, beside `E`, is the converter beside `P' ⊕ E`**, reassociated. -/
def parLParLIso (α : Converter P Q) (P' E : Interface C) (Z : Resource ((P ⊕ᵢ P') ⊕ᵢ E)) :
    Resource.Iso (attach ((α.parL P').parL E) Z)
      ((attach (α.parL (P' ⊕ᵢ E)) (Z.restrict (Relabel.assoc P P' E))).restrict (Relabel.assocInv Q P' E)) where
  e := Iso.refl _
  init := by simp
  step j := by
    rcases j with (q | p) | e
    all_goals
      simp only [Converter.parL, Resource.restrict_step, run_embedL, run_pass, Iso.refl_hom]
      dsimp only [Resource.restrict]
      simp only [eqToHom_refl, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    congr 2
    exact run_steps_congr (fun i => by
      dsimp only
      erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]) _

/-- **A converter on the right, beside `E`, is the converter beside the left half and `E`**, the halves swapped. -/
def parRParLIso (β : Converter P' Q') (Q E : Interface C) (Z : Resource ((Q ⊕ᵢ P') ⊕ᵢ E)) :
    Resource.Iso (attach ((Converter.parR Q β).parL E) Z)
      ((attach (β.parL (Q ⊕ᵢ E)) (Z.restrict (Relabel.midSwap Q P' E))).restrict (Relabel.midSwapInv Q Q' E)) where
  e := Iso.refl _
  init := by simp
  step j := by
    rcases j with (q | q') | e
    all_goals
      simp only [Converter.parL, Converter.parR, Resource.restrict_step, run_embedL, run_embedR, run_pass,
        Iso.refl_hom]
      dsimp only [Resource.restrict]
      simp only [eqToHom_refl, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    congr 2
    exact run_steps_congr (fun i => by
      dsimp only
      erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]) _

/-- **A stack beside `E`** is each layer beside `E`, stacked. -/
def compParLIso {M : Interface C} (α : Converter P Q) (α' : Converter Q M) (E : Interface C) (Z : Resource (P ⊕ᵢ E)) :
    Resource.Iso (attach ((α.comp α').parL E) Z) (attach (α'.parL E) (attach (α.parL E) Z)) :=
  (((parLCompHom α α' E).attach Z).toIso (Iso.refl _) (by simp [Converter.Hom.attach, parLCompHom])).trans
    (attachCompIso _ _ Z)

/-- **A relay beside `E`** is a restriction, along the relabelling beside `E`. -/
def relayParLIso (m : Relabel P Q) (E : Interface C) (Z : Resource (P ⊕ᵢ E)) :
    Resource.Iso (attach ((Converter.relay m).parL E) Z) (Z.restrict (Relabel.sum m (Relabel.id E))) where
  e := λ_ Z.State
  init := by simp [attach]
  step j := by
    rcases j with q | e
    · simp only [Converter.parL, Converter.relay, Prog.embedL, run, Resource.restrict_step]
      dsimp only [Resource.restrict]
      monoidal
    · simp only [Converter.parL, Converter.relay, run_pass, Resource.restrict_step,
        braiding_tensorUnit_right, braiding_inv_tensorUnit_right]
      dsimp only [Resource.restrict]
      erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight]
      monoidal

omit [SymmetricCategory C] [Model C] in
/-- **A converter whose questions are renamed**, on a resource: the converter on the resource restricted. -/
theorem attach_relabelIn {P₀ Q₀ S : Interface C} (m : Relabel P₀ Q₀) (α : Converter Q₀ S) (Z : Resource P₀) :
    attach (α.relabelIn m) Z = attach α (Z.restrict m) := by
  simp only [attach, Converter.relabelIn, run_rename]
  rfl

omit [Model C] in
/-- **A converter whose questions are renamed, beside `E`**: the converter beside `E`, on the resource restricted along
the renaming beside `E`. -/
theorem attach_relabelIn_parL {P₀ Q₀ S : Interface C} (m : Relabel P₀ Q₀) (α : Converter Q₀ S) (E : Interface C)
    (Z : Resource (P₀ ⊕ᵢ E)) :
    attach ((α.relabelIn m).parL E) Z = attach (α.parL E) (Z.restrict (Relabel.sum m (Relabel.id E))) := by
  simp only [attach, Converter.parL, Converter.relabelIn]
  congr 1
  funext j
  rcases j with k | e
  · simp only [run_embedL, run_rename]
    congr 2
  · simp only [run_pass, Resource.restrict_step]
    dsimp only [Relabel.sum, Relabel.id]
    erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl

omit [Model C] in
/-- **A step passed around a state, framed by maps of its question and answer**: the maps outside the frame. -/
theorem pass_natural {A A' B B' T S : C} (φ : A ⟶ A') (ψ : B' ⟶ B) (g : A' ⊗ S ⟶ B' ⊗ S) :
    (α_ A T S).inv ≫ ((β_ A T).hom ▷ S) ≫ (α_ T A S).hom ≫ (T ◁ (φ ▷ S)) ≫ (T ◁ g) ≫ (T ◁ (ψ ▷ S)) ≫
        (α_ T B S).inv ≫ ((β_ B T).inv ▷ S) ≫ (α_ B T S).hom =
      (φ ▷ (T ⊗ S)) ≫ (α_ A' T S).inv ≫ ((β_ A' T).hom ▷ S) ≫ (α_ T A' S).hom ≫ (T ◁ g) ≫
        (α_ T B' S).inv ≫ ((β_ B' T).inv ▷ S) ≫ (α_ B' T S).hom ≫ (ψ ▷ (T ⊗ S)) := by
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_left,
    comp_whiskerRight_assoc, associator_inv_naturality_left_assoc]
  congr 4
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, BraidedCategory.braiding_inv_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left]

/-- **Two restricted resources side by side** are the two side by side, restricted. -/
def parRestrictIso {P₁ Q₁ P₂ Q₂ : Interface C} (m : Relabel P₁ Q₁) (m' : Relabel P₂ Q₂) (R : Resource P₁)
    (R' : Resource P₂) :
    Resource.Iso (Resource.par (R.restrict m) (R'.restrict m')) ((Resource.par R R').restrict (Relabel.sum m m')) where
  e := Iso.refl _
  init := by simp [Resource.par]
  step j := by
    rcases j with j | j
    · simp only [Resource.par, Resource.restrict_step, Iso.refl_hom]
      dsimp only [Resource.restrict, Relabel.sum, Sum.map_inl]
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      exact pass_natural _ _ _
    · simp only [Resource.par, Resource.restrict_step, Iso.refl_hom]
      dsimp only [Resource.restrict, Relabel.sum, Sum.map_inr]
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, comp_whiskerRight,
        Category.assoc]
      rw [associator_inv_naturality_left_assoc, associator_naturality_left]

/-- **A converter beside relabelled passed ports**: beside the ports they name, relabelled. -/
def parLPassIso {E₁ E₂ : Interface C} (α : Converter P Q) (n : Relabel E₁ E₂) (Z : Resource (P ⊕ᵢ E₁)) :
    Resource.Iso (attach (α.parL E₂) (Z.restrict (Relabel.sum (Relabel.id P) n)))
      ((attach (α.parL E₁) Z).restrict (Relabel.sum (Relabel.id Q) n)) where
  e := Iso.refl _
  init := by simp
  step j := by
    rcases j with q | e
    · simp only [Converter.parL, Resource.restrict_step, run_embedL, Iso.refl_hom]
      dsimp only [Resource.restrict, Relabel.sum, Relabel.id, Sum.map_inl]
      erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight]
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      congr 2
      rw [run_embedL]
      exact run_steps_congr (fun i => by
        dsimp only
        erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]
        rfl) _
    · simp only [Converter.parL, Resource.restrict_step, Iso.refl_hom]
      dsimp only [Resource.restrict, Relabel.sum, Relabel.id, Sum.map_inr]
      simp only [run_pass, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      exact pass_natural _ _ _

/-! ### The mirrors, on the right half -/

/-- **A stack on the right half** is each layer on the right half, stacked. -/
def compParRIso {M : Interface C} (β : Converter P' M) (β' : Converter M Q') (Q : Interface C)
    (Z : Resource (Q ⊕ᵢ P')) :
    Resource.Iso (attach (Converter.parR Q (β.comp β')) Z) (attach (Converter.parR Q β') (attach (Converter.parR Q β) Z)) :=
  (((parRCompHom β β' Q).attach Z).toIso (Iso.refl _) (by simp [Converter.Hom.attach, parRCompHom])).trans
    (attachCompIso _ _ Z)

/-- **A relay on the right half** is a restriction. -/
def relayParRIso (m : Relabel P' Q') (Q : Interface C) (Z : Resource (Q ⊕ᵢ P')) :
    Resource.Iso (attach (Converter.parR Q (Converter.relay m)) Z) (Z.restrict (Relabel.sum (Relabel.id Q) m)) where
  e := λ_ Z.State
  init := by simp [attach]
  step j := by
    rcases j with q | e
    · simp only [Converter.parR, Converter.relay, run_pass, Resource.restrict_step,
        braiding_tensorUnit_right, braiding_inv_tensorUnit_right]
      dsimp only [Resource.restrict]
      erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight]
      monoidal
    · simp only [Converter.parR, Converter.relay, Prog.embedR, run, Resource.restrict_step]
      dsimp only [Resource.restrict]
      monoidal

/-- **On the right of `Q`, on the right of `Q'`** is on the right of `Q ⊕ Q'`, reassociated. -/
def parRParRIso {Q'' : Interface C} (β : Converter P' Q'') (Q Q' : Interface C) (Z : Resource (Q ⊕ᵢ (Q' ⊕ᵢ P'))) :
    Resource.Iso (attach (Converter.parR Q (Converter.parR Q' β)) Z)
      ((attach (Converter.parR (Q ⊕ᵢ Q') β) (Z.restrict (Relabel.assocInv Q Q' P'))).restrict
        (Relabel.assoc Q Q' Q'')) where
  e := Iso.refl _
  init := by simp
  step j := by
    rcases j with q | q' | e
    all_goals
      simp only [Converter.parR, Resource.restrict_step, run_embedR, run_pass, Iso.refl_hom]
      dsimp only [Resource.restrict]
      simp only [eqToHom_refl, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    congr 2
    exact run_steps_congr (fun i => by
      dsimp only
      erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]) _

omit [SymmetricCategory C] [Model C] in
private theorem renamed_answer_step {P₀ : Interface C} {S : C} (Z : Resource P₀) {A A' B B' : C} (hA : A = A')
    (hB : B' = B) (p : Prog P₀ (A' ⊗ S) (B' ⊗ S)) (q : Prog P₀ (A ⊗ S) (B ⊗ S)) (h : HEq p q) :
    (eqToHom hA ▷ (S ⊗ Z.State)) ≫ (α_ A' S Z.State).inv ≫ run Z p ≫ (α_ B' S Z.State).hom ≫
      (eqToHom hB ▷ (S ⊗ Z.State)) = (α_ A S Z.State).inv ≫ run Z q ≫ (α_ B S Z.State).hom := by
  subst hA hB
  cases h
  simp

/-- **A converter on the right half, its answers renamed**: if its answers at the ports naming another's are the
other's, the two are the same, restricted. -/
def parRRenamedIso {Q₁ Q₂ : Interface C} (Q : Interface C) (S : C) (i : 𝟙_ C ⟶ S)
    (a : ∀ k : Q₁.Port, Prog P' (Q₁.In k ⊗ S) (Q₁.Out k ⊗ S)) (b : ∀ k : Q₂.Port, Prog P' (Q₂.In k ⊗ S) (Q₂.Out k ⊗ S))
    (m : Relabel Q₂ Q₁) (h : ∀ k, HEq (b (m.f k)) (a k)) (Z : Resource (Q ⊕ᵢ P')) :
    Resource.Iso ((attach (Converter.parR Q ⟨S, i, b⟩) Z).restrict ((Relabel.id Q).sum m))
      (attach (Converter.parR Q ⟨S, i, a⟩) Z) where
  e := Iso.refl _
  init := by simp
  step j := by
    rcases j with q | k
    · simp only [Converter.parR, Resource.restrict_step, Iso.refl_hom]
      dsimp only [Resource.restrict, Relabel.sum, Relabel.id, Sum.map_inl]
      erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight]
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    · simp only [Converter.parR, Resource.restrict_step, Iso.refl_hom, run_embedR]
      dsimp only [Resource.restrict, Relabel.sum, Relabel.id, Sum.map_inr]
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      rw [run_embedR]
      exact renamed_answer_step Z.restrictR _ _ _ _ (h k)

omit [Model C] in
/-- **A converter whose questions are renamed, on the right half**: the converter on the right half, on the resource
restricted along the renaming on the right half. -/
theorem attach_relabelIn_parR {P₀ Q₀ S : Interface C} (m : Relabel P₀ Q₀) (β : Converter Q₀ S) (Q : Interface C)
    (Z : Resource (Q ⊕ᵢ P₀)) :
    attach (Converter.parR Q (β.relabelIn m)) Z = attach (Converter.parR Q β) (Z.restrict (Relabel.sum (Relabel.id Q) m)) := by
  simp only [attach, Converter.parR, Converter.relabelIn]
  congr 1
  funext j
  rcases j with q | k
  · simp only [run_pass, Resource.restrict_step]
    dsimp only [Relabel.sum, Relabel.id]
    erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl
  · simp only [run_embedR, run_rename]
    congr 2

end AC
