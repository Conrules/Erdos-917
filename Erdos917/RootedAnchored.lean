import Erdos917.RootedCell

/-!
# From a private set in a common neighborhood to a local induced matching
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {v a : V}

theorem from_private (crit : EdgeCritical G 5) (va : G.Adj v a)
    (seen : ∀ z ∈ S, G.Adj v z ∧ G.Adj a z)
    (sub : T ⊆ S) (priv : Private (traces G id id) T) :
    ∃ m, Anchored G S m ∧ T.card ≤ 12*m+1 := by
  rcases T.eq_empty_or_nonempty with z | ⟨x,hx⟩
  · exact ⟨0,anchored_zero G S,by simp [z]⟩
  obtain ⟨vx,ax⟩ := seen x (sub hx)
  obtain ⟨c,ok⟩ := colorable_delete_iff.mp (crit.erase vx)
  let D := T.erase x
  let f : D → V := Subtype.val
  have good (i : D) : f i ≠ x ∧ f i ∈ T := mem_erase.mp i.property
  choose g hg using fun i : D => priv (f i) (good i).2
  have obs (i : D) := seen (f i) (sub (good i).2)
  have fv (i : D) : f i ≠ v := (obs i).1.ne.symm
  have gv (i : D) : g i ≠ v := by
    intro eq
    have adj : G.Adj x (g i) := eq.symm ▸ vx.symm
    exact (good i).1 ((hg i).2 x hx adj).symm
  have cross (i j : D) : G.Adj (f i) (g j) ↔ i = j :=
    ⟨fun e => Subtype.ext ((hg j).2 _ (good i).2 e),fun e => e.symm ▸ (hg j).1⟩
  have ca : c v ≠ c a := (ok.validAt ⟨va.ne.symm,ax.ne⟩ va.symm).symm
  have avoid (i : D) : c (f i) ≠ c v ∧ c (f i) ≠ c a := by
    have valid := fun {u : V} (h : G.Adj (f i) u) => ok.validAt ⟨fv i,(good i).1⟩ h
    exact ⟨valid (obs i).1.symm,valid (obs i).2.symm⟩
  obtain ⟨m,p,b⟩ := matching_cell ok fv gv (fun i => sub (good i).2) cross ca avoid
  rw [Fintype.card_coe] at b
  unfold D at b
  rw [card_erase_of_mem hx] at b
  exact ⟨m,p,by omega⟩

theorem from_link [Fintype V] {F : SimpleGraph V} (crit : EdgeCritical G 5) (le : F ≤ G)
    (va : F.Adj v a) :
    ∃ m, Anchored G (link F v a) m ∧ width G (link F v a) ≤ 12*m+1 := by
  obtain ⟨T,sub,p,eq⟩ := width_attained G (link F v a)
  rw [← eq]
  exact from_private crit (le va)
    (fun _ hz => ⟨le (mem_link.mp hz).1,le (mem_link.mp hz).2⟩) sub p

end Erdos917.Rooted
