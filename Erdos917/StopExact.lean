import Erdos917.StopUnique

/-!
# Counting actual boundary hits of the shortened recolorings
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l a b : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}


noncomputable def stopLabels (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) (k : Fin 4) :=
  univ.filter fun j => ∃ x, ChainTarget G F v k x ∧ QuickHit G F v k x z j

@[simp] theorem mem_stopLabels : j ∈ stopLabels G F v z k ↔
    ∃ x, ChainTarget G F v k x ∧ QuickHit G F v k x z j := by
  simp [stopLabels]

noncomputable def stopCount (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) :=
  ∑ k, (stopLabels G F v z k).card

theorem FourFrame.stop_le_quick (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) (z : V) :
    stopCount G F v z ≤ quickCount G F v z := by
  apply sum_le_sum
  intro k _
  apply card_le_card
  intro j m
  obtain ⟨x,tx,h⟩ := mem_stopLabels.mp m
  exact mem_quickLabels.mpr (h.source tx r crit pair all le)

theorem FourFrame.binary_stop_one (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (two : (labels F v z).card = 2) : stopCount G F v z ≤ 1 := by
  let S := univ.filter fun p : Fin 4 × Fin 4 => p.2 ∈ stopLabels G F v z p.1
  have cnt : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu w hw
    obtain ⟨x,tx,h⟩ := mem_stopLabels.mp (mem_filter.mp hu).2
    obtain ⟨y,ty,g⟩ := mem_stopLabels.mp (mem_filter.mp hw).2
    have eq := h.unique_binary g tx ty r crit pair le all two
    exact Prod.ext eq.1 eq.2
  unfold S at cnt
  rw [card_filter,Fintype.sum_prod_type] at cnt
  simpa [stopCount,stopLabels] using cnt

theorem FourFrame.stop_tally (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) (k : Fin 4) :
    (univ.filter fun x => k ∈ quickCenters G F v x).card ≤
    ∑ z, (stopLabels G F v z k).card := by
  let S := univ.filter fun x => k ∈ quickCenters G F v x
  have root (x : S) : ChainTarget G F v k x.val :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp x.property).2).1).2
  have one (x : S) : (labels F v x.val).card = 1 :=
    (mem_filter.mp (mem_filter.mp x.property).2).2
  choose z j hit using fun x : S => r.quick_hit crit pair le all (root x) (one x)
  let f (x : S) := (z x,j x)
  have inj : Function.Injective f := by
    intro x y e
    have same := (show (z x,j x) = (z y,j y) from e)
    have a := hit x
    rw [(Prod.mk.inj same).1,(Prod.mk.inj same).2] at a
    rcases le_total (labels F v x.val).card (labels F v y.val).card with ord|ord
    · exact Subtype.ext (a.incompatible (hit y) r pair.narrow le (all k) (root x) (root y) ord)
    exact Subtype.ext ((hit y).incompatible a r pair.narrow le (all k) (root y) (root x) ord).symm
  have sub : univ.image f ⊆ univ.filter (fun p : V × Fin 4 => p.2 ∈ stopLabels G F v p.1 k) := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,mem_stopLabels.mpr ⟨x.val,root x,hit x⟩⟩
  have pay := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at pay
  conv_rhs at pay => rw [card_filter,Fintype.sum_prod_type]
  change S.card ≤ _
  simpa [stopLabels] using pay

theorem FourFrame.stop_total (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) :
    (∑ x, (quickCenters G F v x).card) ≤ ∑ z, stopCount G F v z := by
  have pay := sum_le_sum (s := univ) fun k _ => r.stop_tally crit pair le all k
  rw [double_incidences _ (quickCenters G F v),sum_comm (s:=univ) (t:=univ)
    (f:=fun k z => (stopLabels G F v z k).card)] at pay
  exact pay

end Erdos917
