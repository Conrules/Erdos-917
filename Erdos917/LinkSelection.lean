import Erdos917.LinkWindow
import Erdos917.OutsideForcing

/-!
# Induced matchings avoiding every forbidden vertex, with a prescribed side in the link
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S T B : Finset V} {v a : V} {m : ℕ}

def Cap (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∀ i, Anchored G S i → i ≤ m

theorem cap_of_global (h : MatchingBound G m) (S : Finset V) : Cap G S m :=
  fun i ⟨f,g,ind,_⟩ => h i f g ind

theorem cap_positive (h : Cap G S m) {x y : V} (hx : x ∈ S) (xy : G.Adj x y) :
    1 ≤ m := by
  apply h 1
  refine ⟨fun _ => x,fun _ => y,⟨fun _ _ e => e.ne rfl,fun _ _ e => e.ne rfl,?_⟩,
    fun _ => hx⟩
  exact fun i j => ⟨fun _ => Subsingleton.elim i j,fun _ => xy⟩

theorem cap_limit (crit : EdgeCritical G 5) (va : G.Adj v a)
    (seen : ∀ z ∈ S, G.Adj v z ∧ G.Adj a z) (off : ∀ z ∈ S, z ∉ B)
    (h : Cap (without G B) S m) : Limit G B S (13*m) := by
  intro T sub priv
  rcases T.eq_empty_or_nonempty with z | ⟨x,hx⟩
  · simp [z]
  obtain ⟨q,qb,xq,_⟩ := priv x hx
  have pos := cap_positive h (sub hx) (y:=q) ⟨xq,off _ (sub hx),qb⟩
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
    exact (good i).1 ((hg i).2.2 x hx adj).symm
  have cross (i j : D) : (without G B).Adj (f i) (g j) ↔ i = j := by
    refine ⟨fun e => Subtype.ext ((hg j).2.2 _ (good i).2 e.1),?_⟩
    rintro rfl
    exact ⟨(hg i).2.1,off _ (sub (good i).2),(hg i).1⟩
  have ca : c v ≠ c a := (ok.validAt ⟨va.ne.symm,ax.ne⟩ va.symm).symm
  have avoid (i : D) : c (f i) ≠ c v ∧ c (f i) ≠ c a := by
    have valid := fun {u : V} (h : G.Adj (f i) u) => ok.validAt ⟨fv i,(good i).1⟩ h
    exact ⟨valid (obs i).1.symm,valid (obs i).2.symm⟩
  have rule : ProperOff (without G B) v x c := fun {_ _} e eq => ok e.1 eq
  obtain ⟨j,p,b⟩ := matching_cell rule fv gv (fun i => sub (good i).2) cross ca avoid
  rw [Fintype.card_coe] at b
  unfold D at b
  rw [card_erase_of_mem hx] at b
  have small := h j p
  omega

theorem cap_all (crit : EdgeCritical G 5) (va : G.Adj v a)
    (seen : ∀ z ∈ S, G.Adj v z ∧ G.Adj a z) (h : Cap G S m) :
    TraceBound G S (13*m) := by
  intro T sub priv
  rcases T.eq_empty_or_nonempty with z | ⟨x,hx⟩
  · simp [z]
  have pos := cap_positive h (sub hx) (seen x (sub hx)).1.symm
  obtain ⟨j,p,b⟩ := from_private crit va seen sub priv
  have small := h j p
  omega

end Erdos917.Avoiding
