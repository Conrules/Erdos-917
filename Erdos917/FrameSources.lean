import Erdos917.FrameUniform

/-!
# Sources of a common four-coloring inside an edge-critical graph
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

theorem ChainColor.frame_label (h : ChainColor G F v k x p i)
    (t : ChainTarget G F v k x) (all : ∀ a, Center F v a) :
    FrameLabel G F v p i := by
  have d := h.data t
  have ik : i ≠ k := by
    intro e
    subst i
    exact mem_labels.mp d.2.1 d.1
  exact ⟨h.out t all,d.2.1,Or.inl ⟨k,ik,fun _ kl _ _ m => h.color t all m kl⟩⟩

theorem frame_label_cell (hx : x ∈ cell F v i) : FrameLabel G F v x i := by
  obtain ⟨k,ki,_,_⟩ := other_center i i i
  have mem : i ∈ labels F v x := by rw [(mem_cell.mp hx).2]; simp
  exact ⟨(mem_cell.mp hx).1,mem,Or.inl ⟨k,ki.symm,fun _ kl _ _ m => m.cell_fixed kl hx⟩⟩

omit [Fintype V] in
theorem Barred.frame_label (ban : Barred G F v z j) (all : ∀ a, Center F v a)
    (ij : i ≠ j) (lab : labels F v z = {i,j}) : FrameLabel G F v z i := by
  obtain ⟨a,b,ja,ba,w⟩ := ban
  have out : z ∉ Set.range v := nonanchor_of_two all (by rw [lab,card_pair ij])
  refine ⟨out,by rw [lab]; simp,Or.inr ⟨j,a,b,ij,ja,ba,?_⟩⟩
  intro k l kl op f g m
  have view : InView F v k l z := by
    rcases op.2 with ⟨ki,kj⟩|⟨li,lj⟩
    · exact Or.inl (label_hit lab ki kj)
    exact Or.inr (label_hit lab li lj)
  obtain ⟨s,hs,col⟩ := m.list z out view
  rw [lab,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl
  · exact col
  exact (w k l kl op.1 f g m col).elim

theorem FourFrame.frame_label_of_stop (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (two : (labels F v z).card = 2) (paid : 0 < stopCount G F v z) :
    ∃ i, FrameLabel G F v z i := by
  have some : ∃ k, 0 < (stopLabels G F v z k).card := by
    by_contra! none
    have zero : stopCount G F v z = 0 :=
      sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (none k)
    omega
  obtain ⟨k,hk⟩ := some
  obtain ⟨j,hj⟩ := card_pos.mp hk
  obtain ⟨x,t,h⟩ := mem_stopLabels.mp hj
  have u := h.source t r crit pair all le
  have n := card_erase_of_mem u.miss
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((labels F v z).erase j).card by omega)
  obtain ⟨ij,mi⟩ := mem_erase.mp hi
  exact ⟨i,u.bar.frame_label all ij (other_label mi u.miss ij two)⟩


end Erdos917
