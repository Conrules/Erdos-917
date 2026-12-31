import Erdos917.Overlay

/-!
# Simple paths of forced color changes
-/

namespace Erdos917.Overlay
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} {G : SimpleGraph V} {f r c g : V → C} {x y z : V}
    {P : List V}

/-- The initial vertex is separate from the list of remaining vertices. -/
inductive Route (G : SimpleGraph V) (f r c : V → C) : V → List V → Prop where
  | stop {x : V} (diff : r x ≠ c x) : Route G f r c x []
  | next {x y : V} {P : List V} (agree : r x = c x) (change : f x ≠ r x)
      (adj : G.Adj x y) (push : f y = r x) (tail : Route G f r c y P) :
      Route G f r c x (y :: P)

theorem Route.fixed (h : Route G f r c x P) : Fixed G f r c x := by
  induction h with
  | stop diff => exact .disagree _ diff
  | next _ _ adj push _ ih => exact .step adj push ih

theorem Route.suffix (h : Route G f r c x P) (nd : (x :: P).Nodup)
    (mem : z ∈ x :: P) : ∃ Q, Route G f r c z Q ∧ (z :: Q).Nodup := by
  induction h with
  | @stop x diff =>
    have e : z = x := by simpa using mem
    subst z
    exact ⟨[],.stop diff,nd⟩
  | @next x y P eq ne adj push tail ih =>
    rcases List.mem_cons.mp mem with e|sub
    · subst z
      exact ⟨_,.next eq ne adj push tail,nd⟩
    exact ih (List.nodup_cons.mp nd).2 sub

theorem Route.simple (h : Route G f r c x P) :
    ∃ Q, Route G f r c x Q ∧ (x :: Q).Nodup := by
  induction h with
  | stop diff => exact ⟨[],.stop diff,by simp⟩
  | @next x y P eq ne adj push _ ih =>
    obtain ⟨Q,sub,nd⟩ := ih
    by_cases mem : x ∈ y :: Q
    · exact sub.suffix nd mem
    exact ⟨_,.next eq ne adj push sub,List.nodup_cons.mpr ⟨mem,nd⟩⟩

theorem Fixed.follow (h : Fixed G f r c x) (hc : Shared G r c)
    (move : r x = c x → f x ≠ r x) : ∃ P, Route G f r c x P := by
  induction h with
  | disagree _ diff => exact ⟨[],.stop diff⟩
  | @unchanged x eq =>
    exact ⟨[],.stop (fun same => move same eq)⟩
  | @step x y adj push _ ih =>
    by_cases same : r x = c x
    · obtain ⟨P,p⟩ := ih (fun both e => hc adj same both (push.symm.trans e))
      exact ⟨_,.next same (move same) adj push p⟩
    exact ⟨[],.stop same⟩

theorem Fixed.simple_route (h : Fixed G f r c x) (hc : Shared G r c)
    (move : r x = c x → f x ≠ r x) :
    ∃ P, Route G f r c x P ∧ (x :: P).Nodup := by
  obtain ⟨_,path⟩ := h.follow hc move
  exact path.simple

theorem Route.end_point (h : Route G f r c x P) :
    ∃ z ∈ x :: P, r z ≠ c z := by
  induction h with
  | stop diff => exact ⟨_,List.mem_cons_self,diff⟩
  | next _ _ _ _ _ ih =>
    obtain ⟨w,mem,endp⟩ := ih
    exact ⟨w,List.mem_cons_of_mem _ mem,endp⟩


end Erdos917.Overlay
