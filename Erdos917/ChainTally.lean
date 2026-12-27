import Erdos917.ChainSource

/-!
# The number of obstruction labels

A target is charged once at each center where it is visible. A source
is paid for by its center, its vertex and its label.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x z : V} {i j k : Fin 4}

noncomputable def targetCenters (G F : SimpleGraph V) (v : Fin 4 → V) (x : V) :=
  univ.filter fun k => ChainTarget G F v k x

noncomputable def sourceLabels (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) (k : Fin 4) :=
  univ.filter fun j => ChainSource G F v k z j

omit [Fintype V] in
@[simp] theorem mem_sourceLabels : j ∈ sourceLabels G F v z k ↔ ChainSource G F v k z j := by
  simp [sourceLabels]

noncomputable def sourceCount (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) :=
  ∑ k, (sourceLabels G F v z k).card

theorem FourFrame.center_tally (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) (k : Fin 4) :
    (univ.filter fun x => k ∈ targetCenters G F v x).card ≤
    ∑ z, (sourceLabels G F v z k).card := by
  let S := univ.filter fun x => k ∈ targetCenters G F v x
  have root (x : S) : ChainTarget G F v k x.val :=
    (mem_filter.mp (mem_filter.mp x.property).2).2
  choose z j hit using fun x : S => r.chain_hit crit pair le all (root x)
  let f (x : S) := (z x,j x)
  have inj : Function.Injective f := by
    intro x y e
    have same := (show (z x,j x) = (z y,j y) from e)
    have a := hit x
    rw [(Prod.mk.inj same).1,(Prod.mk.inj same).2] at a
    rcases le_total (labels F v x.val).card (labels F v y.val).card with ord|ord
    · exact Subtype.ext (a.incompatible (hit y) r pair.narrow le (all k) (root x) (root y) ord)
    exact Subtype.ext ((hit y).incompatible a r pair.narrow le (all k) (root y) (root x) ord).symm
  have sub : univ.image f ⊆ univ.filter (fun p : V × Fin 4 => p.2 ∈ sourceLabels G F v p.1 k) := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,mem_sourceLabels.mpr ((hit x).source (root x) r all le)⟩
  have pay := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at pay
  conv_rhs at pay => rw [card_filter,Fintype.sum_prod_type]
  change S.card ≤ _
  simpa [sourceLabels] using pay

theorem FourFrame.source_total (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) :
    (∑ x, (targetCenters G F v x).card) ≤ ∑ z, sourceCount G F v z := by
  have pay := sum_le_sum (s := univ) fun k _ => r.center_tally crit pair le all k
  rw [double_incidences _ (targetCenters G F v),sum_comm (s:=univ) (t:=univ)
    (f:=fun k z => (sourceLabels G F v z k).card)] at pay
  exact pay

theorem target_full (out : x ∉ Set.range v) (w : (labels F v x).card = 1 ∨
    (labels F v x).card = 3) (n : (serves G F v x).card + 1 = (labels F v x).card) :
    (targetCenters G F v x).card + (labels F v x).card = 4 := by
  have size := card_sdiff_add_card_eq_card (serves_subset G F v x)
  have free := card_eq_one.mp (show (labels F v x \ serves G F v x).card = 1 by omega)
  have eq : targetCenters G F v x = visible F v x := by
    ext k
    simp only [targetCenters,mem_filter,mem_univ,true_and,mem_visible]
    exact ⟨fun h => h.seen,fun e => ⟨out,e,w,free⟩⟩
  rw [eq,visible_sum]

end Erdos917