/-
# §8′ Until a corruption: why `Respects` is HLM's until-projection

HLM state each guarantee "until `E_X ∨ E_Z`": the system is **halted** — it answers a special symbol
`⊥` — from the query that triggers the event on (Jost–Maurer's `until_P`, HLM §4.1). The core states
it against the distinguishers that never trigger the event (`Converter.Respects`). This file proves
the two readings agree, when every answer object has a default answer `⊥`.

* `runUntil` runs a program against a resource *until* a question would make the corrupted set fail
  `good`: from that question on every answer is `⊥` and the resource is frozen. This is the
  until-projection of the resource, as the distinguisher meets it; `obsUntil` and `distUntil` observe
  through it. These definitions are needed here only, to state the equivalence.
* `Converter.truncate` is the distinguisher that, instead of triggering the event, carries on with
  `⊥` answers. It respects `good`, it leaves a distinguisher that respects `good` unchanged, and
  meeting the halted world is meeting the world with the truncated distinguisher (`obsUntil_eq`).
* Hence (`respects_iff_until`): **being ε-close against the distinguishers that respect `good` is
  being ε-close until `good` fails**, the error at a distinguisher read at its truncation.
-/
import AC.Security.Adaptive

universe v u

set_option linter.unusedSectionVars false

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {ι : Type} {P : Interface C}
variable (ℓ : P.Port → Option ι) (good : Set ι → Prop) (dflt : ∀ i, 𝟙_ C ⟶ P.Out i)

/-- The answer `⊥` to a question at `i`: forget the question, answer the default. -/
def bot (i : P.Port) : P.In i ⟶ P.Out i := Affine.discard _ ≫ dflt i

/-- A halted program: every question it would ask is answered `⊥`. -/
def Prog.halted : {A B : C} → Prog P A B → Prog P A B
  | _, _, .ret f => .ret f
  | _, _, .call i X pre k => (Prog.halted k).precomp (pre ≫ X ◁ bot dflt i)
  | _, _, @Prog.case _ _ _ _ _ _ X _ L R f k => .case X L R f fun x => Prog.halted (k x)

open Classical in
/-- **The until-projection, run.** Run `p` against `R` until a question would make the corrupted set
fail `good`; from that question on every answer is `⊥`, and `R` is frozen. -/
noncomputable def runUntil (R : Resource P) : Set ι → {A B : C} → Prog P A B →
    (A ⊗ R.State ⟶ B ⊗ R.State)
  | _, _, _, .ret f => f ▷ R.State
  | s, _, _, .call i X pre k =>
      if good (s ∪ lab ℓ i) then
        (pre ▷ R.State) ≫ (α_ X (P.In i) R.State).hom ≫ (X ◁ R.step i) ≫
          (α_ X (P.Out i) R.State).inv ≫ runUntil R (s ∪ lab ℓ i) k
      else run R ((Prog.halted dflt k).precomp (pre ≫ X ◁ bot dflt i))
  | s, _, _, @Prog.case _ _ _ _ _ _ X inst L Rc f k =>
      @Register.case C _ _ X inst _ _ _ _
        ((f ▷ R.State) ≫ (α_ L (reg C X ⊗ Rc) R.State).hom ≫ (L ◁ (α_ (reg C X) Rc R.State).hom))
        (fun x => (α_ L Rc R.State).inv ≫ runUntil R s (k x))

open Classical in
/-- **Truncation**: instead of the question that would make the corrupted set fail `good`, carry on
with `⊥` answers. -/
noncomputable def Prog.truncate : Set ι → {A B : C} → Prog P A B → Prog P A B
  | _, _, _, .ret f => .ret f
  | s, _, _, .call i X pre k =>
      if good (s ∪ lab ℓ i) then .call i X pre (Prog.truncate (s ∪ lab ℓ i) k)
      else (Prog.halted dflt k).precomp (pre ≫ X ◁ bot dflt i)
  | s, _, _, @Prog.case _ _ _ _ _ _ X _ L R f k => .case X L R f fun x => Prog.truncate s (k x)

/-- The truncated distinguisher. -/
noncomputable def Converter.truncate (D : Converter P Interface.verdict) : Converter P Interface.verdict :=
  { D with answer := fun j => (D.answer j).truncate ℓ good dflt ∅ }

/-- What `D` observes of the until-projection of `W`. -/
noncomputable def obsUntil (D : Converter P Interface.verdict) (W : Converter Interface.empty P) : ℝ :=
  Resource.obs { attach D W.toRes with
    step := fun j => (α_ _ D.State W.State).inv ≫ runUntil ℓ good dflt W.toRes ∅ (D.answer j) ≫
      (α_ _ D.State W.State).hom }

/-- How well `D` tells the until-projections of `W` and `W'` apart. -/
noncomputable def distUntil (D : Converter P Interface.verdict) (W W' : Converter Interface.empty P) : ℝ :=
  |obsUntil ℓ good dflt D W - obsUntil ℓ good dflt D W'|

/-! ## The equivalence -/

variable {ℓ good dflt}

/-- A halted program asks nothing. -/
theorem Prog.within_halted {c l : Set ι → Prop} :
    ∀ {A B : C} (p : Prog P A B) (s : Set ι), l s → (p.halted dflt).Within ℓ c l s
  | _, _, .ret _, _, h => h
  | _, _, .call _ _ _ k, s, h => (Prog.within_precomp _ _ _).2 (Prog.within_halted k s h)
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s, h => fun x => Prog.within_halted (k x) s h

/-- **Truncated programs respect `good`.** -/
theorem Prog.within_truncate :
    ∀ {A B : C} (p : Prog P A B) (s : Set ι), good s →
      (p.truncate ℓ good dflt s).Within ℓ good good s
  | _, _, .ret _, _, h => h
  | _, _, .call i _ _ k, s, h => by
      unfold Prog.truncate
      split_ifs with hg
      · exact ⟨hg, Prog.within_truncate k _ hg⟩
      · exact (Prog.within_precomp _ _ _).2 (Prog.within_halted k s h)
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s, h => fun x => Prog.within_truncate (k x) s h

/-- **Truncation leaves programs that respect `good` unchanged.** -/
theorem Prog.truncate_of_within {l : Set ι → Prop} :
    ∀ {A B : C} (p : Prog P A B) (s : Set ι), p.Within ℓ good l s → p.truncate ℓ good dflt s = p
  | _, _, .ret _, _, _ => rfl
  | _, _, .call i _ _ k, s, h => by
      unfold Prog.truncate
      rw [ite_eq_left_of_eq_true _ _ (eq_true h.1), Prog.truncate_of_within k _ h.2]
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s, h => by
      unfold Prog.truncate
      congr 1; funext x; exact Prog.truncate_of_within (k x) s (h x)

/-- **Meeting the halted world is meeting the world with the truncated program.** -/
theorem runUntil_eq (R : Resource P) :
    ∀ {A B : C} (p : Prog P A B) (s : Set ι),
      runUntil ℓ good dflt R s p = run R (p.truncate ℓ good dflt s)
  | _, _, .ret _, _ => rfl
  | _, _, .call i _ _ k, s => by
      unfold runUntil Prog.truncate
      split_ifs
      · rw [runUntil_eq R k, run_call]
      · rfl
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s => by
      unfold runUntil Prog.truncate
      simp only [run, runUntil_eq R]

theorem obsUntil_eq (D : Converter P Interface.verdict) (W : Converter Interface.empty P) :
    obsUntil ℓ good dflt D W = obs (W.comp (D.truncate ℓ good dflt)) := by
  rw [obs_comp, obsUntil]
  simp only [runUntil_eq]
  rfl

theorem Converter.truncate_respects (h0 : good ∅) (D : Converter P Interface.verdict) :
    (D.truncate ℓ good dflt).Respects ℓ good :=
  Prog.within_truncate _ _ h0

theorem Converter.truncate_of_respects {D : Converter P Interface.verdict} (h : D.Respects ℓ good) :
    D.truncate ℓ good dflt = D := by
  cases D with
  | mk State init answer =>
    simp only [Converter.truncate, Converter.mk.injEq, heq_eq_eq, true_and]
    funext j
    exact Prog.truncate_of_within _ _ h

/-- **The equivalence lemma.** Being ε-close against the distinguishers that respect `good` is being
ε-close until `good` fails — HLM's until-projection — with the error at a distinguisher read at its
truncation. -/
theorem respects_iff_until (h0 : good ∅) (W W' : Converter Interface.empty P)
    (ε : Converter P Interface.verdict → ℝ) :
    (∀ D, D.Respects ℓ good → dist D W W' ≤ ε D) ↔
      ∀ D, distUntil ℓ good dflt D W W' ≤ ε (D.truncate ℓ good dflt) := by
  have e : ∀ D, distUntil ℓ good dflt D W W' = dist (D.truncate ℓ good dflt) W W' := fun D => by
    rw [distUntil, obsUntil_eq, obsUntil_eq, dist]
  refine ⟨fun h D => (e D).trans_le (h _ (Converter.truncate_respects h0 D)), fun h D hD => ?_⟩
  have := h D
  rwa [e, Converter.truncate_of_respects hD] at this

end AC
