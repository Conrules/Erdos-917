import Erdos917.OverlayRoute

/-!
# Tracing a forced color back to a vertex with a third available color
-/

namespace Erdos917.Overlay
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} {G : SimpleGraph V} {f r c g : V → C} {x y z : V}
    {d : V → C} {P : List V}

/-- A path whose nonterminal vertices use their default color on both
borders and whose terminal vertex has three distinct available colors. -/
inductive Spare (G : SimpleGraph V) (d f r c : V → C) : V → List V → Prop where
  | stop {x : V} (diff : f x ≠ d x) (other : ∃ t, (t = r x ∨ t = c x) ∧
      t ≠ f x ∧ t ≠ d x) : Spare G d f r c x []
  | next {x y : V} {P : List V} (sameR : r x = d x) (sameC : c x = d x)
      (diff : f x ≠ d x) (adj : G.Adj x y) (push : f y = d x)
      (tail : Spare G d f r c y P) : Spare G d f r c x (y :: P)

theorem Route.spare (h : Route G f r c x P) (nd : (x :: P).Nodup)
    (hd : Separates G d) (hr : Separates G r) (hc : Separates G c)
    (xd : f x ≠ d x) (xr : f x ≠ r x) (xc : f x ≠ c x) :
    ∃ Q, Spare G d f r c x Q ∧ (x :: Q).Nodup ∧ (x :: Q).Sublist (x :: P) := by
  induction h with
  | @stop x diff =>
    refine ⟨[],.stop xd ?_,nd,List.Sublist.refl _⟩
    by_cases he : r x = d x
    · exact ⟨c x,Or.inr rfl,xc.symm,fun ce => diff (he.trans ce.symm)⟩
    exact ⟨r x,Or.inl rfl,xr.symm,he⟩
  | @next x y P eq _ adj push _ ih =>
    by_cases he : r x = d x
    · have same := eq.symm.trans he
      obtain ⟨Q,qpath,qnd,inc⟩ := ih (List.nodup_cons.mp nd).2
        (fun e => hd adj ((push.trans he).symm.trans e))
        (fun e => hr adj (push.symm.trans e))
        (fun e => hc adj (eq.symm.trans (push.symm.trans e)))
      refine ⟨y :: Q,.next he same xd adj (push.trans he) qpath,?_,inc.cons_cons x⟩
      exact (inc.cons_cons x).nodup nd
    refine ⟨[],.stop xd ⟨r x,Or.inl rfl,xr.symm,he⟩,by simp,?_⟩
    exact (List.nil_sublist _).cons_cons x

theorem forced_spare (hd : Separates G d) (hf : Separates G f)
    (hr : Separates G r) (hc : Separates G c)
    (forced : ∀ g, Separates G g → Compatible f r c g → g x = f x)
    (xd : f x ≠ d x) (xr : f x ≠ r x) (xc : f x ≠ c x) :
    ∃ Q, Spare G d f r c x Q ∧ (x :: Q).Nodup := by
  have shared : Shared G r c := fun _ _ adj _ _ => hr adj
  obtain ⟨_,p,nd⟩ := ((fixed_iff hf shared).mpr forced).simple_route shared (fun _ => xr)
  obtain ⟨Q,h,nq,_⟩ := p.spare nd hd hr hc xd xr xc
  exact ⟨Q,h,nq⟩


end Erdos917.Overlay
