import Erdos917.OreAttach
import Erdos917.ArcCount

/-!
# Counting the edges of the five-vertex extension
-/

namespace Erdos917.Construction
open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {x y : V}

theorem arcs_ncard (G : SimpleGraph V) : (arcs G).card = 2 * G.edgeSet.ncard := by
  rw [arcs_edges,edgeFinset_card,Set.fintypeCard_eq_ncard]

theorem attach_count (xy : G.Adj x y) :
    (arcs (attach G x y)).card = (arcs G).card + 28 := by
  let H := G.deleteEdges {s(x,y)}
  have old : (arcs H).card + 2 = (arcs G).card := by
    rw [arcs_ncard,arcs_ncard]
    unfold H
    rw [edgeSet_deleteEdges]
    have h := Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr xy)
    omega
  have links (i : Fin 5) : (∑ v : V, if v = port x y i then 1 else 0) = 1 :=
    Fintype.sum_ite_eq' (port x y i) (fun _ => 1)
  have clique (i : Fin 5) : (∑ j : Fin 5, if i ≠ j then 1 else 0) = 4 := by
    have t : (∑ j : Fin 5, if i = j then 1 else 0) = 1 :=
      Fintype.sum_ite_eq i (fun _ => 1)
    have e : (∑ j : Fin 5, if i ≠ j then 1 else 0) +
        (∑ j : Fin 5, if i = j then 1 else 0) = 5 := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _j : Fin 5, 1 := sum_congr rfl fun j _ => by by_cases ij : i = j <;> simp [ij]
        _ = 5 := by simp
    omega
  have clique_total : (∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then 1 else 0) = 20 := by
    simp only [clique,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have new_count : (∑ i : Fin 5, ∑ j : Fin 5,
      if (attach G x y).Adj (.inr i) (.inr j) then 1 else 0) = 20 := by
    refine Eq.trans ?_ clique_total
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [attach,h]
  have count_links : (∑ i : Fin 5, ∑ v : V, if v = port x y i then 1 else 0) = 5 := by
    simp only [links,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have left_count : (∑ v : V, ∑ i : Fin 5,
      if (attach G x y).Adj (.inl v) (.inr i) then 1 else 0) = 5 := by
    rw [sum_comm]
    refine Eq.trans ?_ count_links
    refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
    by_cases h : v = port x y i <;> simp [attach,h]
  have right_count : (∑ i : Fin 5, ∑ v : V,
      if (attach G x y).Adj (.inr i) (.inl v) then 1 else 0) = 5 := by
    refine Eq.trans ?_ count_links
    refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
    by_cases h : v = port x y i <;> simp [attach,h]
  rw [← old]
  simp only [arcs_count,outNbr,card_filter,Fintype.sum_sum_type,sum_add_distrib,
    new_count,left_count,right_count]
  unfold H
  ring!

theorem relabel_arcs (e : W ≃ V) (G : SimpleGraph V) :
    (arcs (G.comap e)).card = (arcs G).card := by
  simp only [arcs_count,outNbr,card_filter]
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
  by_cases adj : G.Adj (e x) (e y) <;> simp [comap_adj,adj]

omit [Fintype V] [Fintype W] in
theorem relabel_strict (e : W ≃ V) (g : EdgeCritical G 5) (live : ∀ v, ∃ w, G.Adj v w) :
    StrictCritical (G.comap e) 6 := by
  have h : EdgeCritical (G.comap e) 5 := by
    obtain ⟨c⟩ := g.colorable
    refine ⟨⟨Coloring.mk (c ∘ e) (fun a => c.valid a)⟩,?_,?_⟩
    · rintro ⟨d⟩
      apply g.obstructed
      refine ⟨Coloring.mk (d ∘ e.symm) ?_⟩
      intro a b ab
      apply d.valid
      simpa using ab
    intro a b adj
    obtain ⟨f,hf⟩ := colorable_delete_iff.mp (g.erase (comap_adj.mp adj))
    exact colorable_delete_iff.mpr ⟨_,hf.pull e.toEmbedding (fun _ _ z => z) rfl rfl⟩
  apply h.strict
  intro v
  obtain ⟨u,adj⟩ := live (e v)
  exact ⟨e.symm u,by simpa using adj⟩

theorem realize {n m : ℕ} (size : Fintype.card V = n) (g : EdgeCritical G 5)
    (live : ∀ v, ∃ w, G.Adj v w) (count : (arcs G).card = 2*m) :
    ∃ K : SimpleGraph (Fin n), StrictCritical K 6 ∧ K.edgeSet.ncard = m := by
  let e := (Fintype.equivFinOfCardEq size).symm
  refine ⟨G.comap e,relabel_strict e g live,?_⟩
  have h := relabel_arcs e G
  rw [arcs_ncard,count] at h
  omega

end Erdos917.Construction