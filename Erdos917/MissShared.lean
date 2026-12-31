import Erdos917.MissLabels
import Erdos917.MissPair

/-!
# The vertices with at least ten terminal charges form an independent set
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

omit [Fintype V] in
theorem FourFrame.full_map (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hk : Center F v k) (hl : Center F v l)
    (ne : k ≠ l) : ∃ f g, ListMap G F v k l f g ∧ Representatives F v k l f g := by
  obtain ⟨f,h⟩ := colorable_delete_iff.mp (crit.erase (r.clique _ _ ne))
  obtain ⟨g,rep⟩ := r.representatives crit pair hk hl ne h
  have ok (u : V) (out : u ∉ Set.range v) (p : V) (up : G.Adj u p) : f u ≠ f p :=
    h.validAt ⟨fun e => out ⟨k,e.symm⟩,fun e => out ⟨l,e.symm⟩⟩ up
  refine ⟨f,g,⟨ok,?_⟩,rep⟩
  intro u out view
  have off : f u ≠ f (v k) := by
    rcases view with e | e
    · exact ok _ out _ (le e.symm)
    rw [h.conflict crit.obstructed]
    exact ok _ out _ (le e.symm)
  obtain ⟨a,eq⟩ := rep.all _ off
  refine ⟨a,mem_labels.mpr (fun e => ?_),eq.symm⟩
  by_cases ak : a = k
  · subst a
    exact rep.left.2 _ e (fun z => out ⟨l,z.symm⟩) eq.symm
  by_cases al : a = l
  · subst a
    exact rep.right.2 _ e (fun z => out ⟨k,z.symm⟩) eq.symm
  exact ok _ out _ (le e.symm) (eq.symm.trans (rep.other _ ak al))

omit [Fintype V] in
theorem ListMap.reverse (m : ListMap G F v k l f g) : ListMap G F v l k f g :=
  ⟨m.proper,fun x u h => m.list x u (Or.symm h)⟩

theorem FourFrame.forced_fifth (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (kl : k ≠ l) (m : ListMap G F v k l f g) (rep : Representatives F v k l f g)
    (h : Terminal.Covers (missedCenters G F v z) k l) : f z = f (v k) := by
  by_contra ne
  obtain ⟨j,eq⟩ := rep.all _ ne
  by_cases first : j ∈ stopLabels G F v z k
  · obtain ⟨x,t,hit⟩ := mem_stopLabels.mp first
    exact (hit.source t r crit pair all le).avoid l kl f g m eq.symm
  have second : j ∈ stopLabels G F v z l :=
    by_contra fun out => h j (mem_missedCenters.mpr first) (mem_missedCenters.mpr out)
  obtain ⟨x,t,hit⟩ := mem_stopLabels.mp second
  exact (hit.source t r crit pair all le).avoid k kl.symm f g m.reverse eq.symm

omit [Fintype V] in
theorem out_of_full (all : ∀ a, Center F v a) (u : labels F v z = univ) :
    z ∉ Set.range v := by
  rintro ⟨i,rfl⟩
  obtain ⟨j,ji,_,_⟩ := other_center i i i
  exact mem_labels.mp (show j ∈ labels F v (v i) by rw [u]; exact mem_univ _) (all j i ji)

theorem FourFrame.heavy_independent (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (hz : 10 ≤ stopCount G F v z) (hy : 10 ≤ stopCount G F v y) : ¬G.Adj z y := by
  obtain ⟨k,l,kl,h,w⟩ := Terminal.common_pair
    (r.missed_small crit pair le all hz) (r.missed_small crit pair le all hy)
  obtain ⟨f,g,m,rep⟩ := r.full_map crit pair le (all k) (all l) kl
  have eq := (r.forced_fifth crit pair le all kl m rep h).trans
    (r.forced_fifth crit pair le all kl m rep w).symm
  intro adj
  exact m.proper z (out_of_full all (r.hidden_all crit pair le all hz)) y adj eq

end Erdos917
