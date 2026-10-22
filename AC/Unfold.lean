/-
# Computing a composite's step

*Tooling for concrete proofs; nothing here is a definition.*

A concrete simulation needs the step of a composite resource (a stack of `comp`, `parL`, `parR`,
`relay`, `pair`, local protocols) as a morphism of `C`. The composites are reducible and the `run`
lemmas are stated on projections, so plain `simp` reduces `(α.comp β).answer k` to its field before
`run_subst` can match, and stalls on `eval (subst …)`; unfolding everything instead exceeds the
recursion depth. `ac_unfold` keeps projections (`proj := false`) and rewrites with the projections
as equations (`comp_answer`, `relay_answer`, …), the ports of `Relabel.mid` (the relabelling of
`pair`) and the `run` lemmas. What is left is a composite of morphisms of `C`, for the model's own
normal form. Port equations for the other relabellings are left out until an example needs them:
`simp` tries each against every `m.f j`, and unused they cost the pad's simulations 7%.

The simulation is stated between the resources the two stacks are (`equiv_of_hom`), so that the
steps to compute are those of `attach`es.
-/
import AC.Security.Defs

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {Q : Interface C}

/-- A simulation between resources `R` and `R'` that are `W.toRes` and `W'.toRes` gives
`W ≈ W'`. -/
theorem equiv_of_hom {W W' : Converter Interface.empty Q} {R R' : Resource Q}
    (hW : W.toRes = R) (hW' : W'.toRes = R') (H : Resource.Hom R R') : W ≈ W' :=
  resource_equiv_iff.2 fun D => by rw [obs_comp, obs_comp, hW, hW']; exact (H.under D).obs_eq

/-- A simulation up to an invariant between resources `R` and `R'` that are `W.toRes` and
`W'.toRes` gives `W ≈ W'`. -/
theorem equiv_of_homOn {W W' : Converter Interface.empty Q} {R R' : Resource Q}
    (hW : W.toRes = R) (hW' : W'.toRes = R') (H : Resource.HomOn R R') : W ≈ W' :=
  resource_equiv_iff.2 fun D => by rw [obs_comp, obs_comp, hW, hW']; exact H.obs_eq D

/-- **Unfold a step** of a stack of converters on a resource into morphisms of the model. Extra
lemmas (the leaves' answers, as equations) go in the brackets. -/
syntax (name := acUnfold) "ac_unfold" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ac_unfold $[[$ls,*]]?) => do
    let ls := ls.map (·.getElems) |>.getD #[]
    `(tactic| simp (config := { proj := false }) only [attach_step, comp_answer, relay_answer,
      toRes_step, toConv_answer, Resource.toConv_toRes, restrictL_step, restrictR_step,
      parL_answer_inl, parL_answer_inr, parR_answer_inl, parR_answer_inr, Converter.par,
      Converter.pair, Converter.absorbR, Converter.absorbL, Parties.tensor,
      run_embedL, run_embedR, run_pass, run_call, run_ret, run_comp, run_precomp, run_subst,
      run_whiskerLeft, Prog.eval_ret, eval_comp, eval_precomp, eval_subst,
      Relabel.mid_f_ll, Relabel.mid_f_lr, Relabel.mid_f_rl, Relabel.mid_f_rr, $ls,*])

end AC
