import Erdos917.StopSource

/-!
# Injective charging for shortened recolorings
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l a b : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}


noncomputable def quickCenters (G F : SimpleGraph V) (v : Fin 4 → V) (x : V) :=
  (targetCenters G F v x).filter fun _ => (labels F v x).card = 1

theorem quickCenters_of_one (G : SimpleGraph V) (one : (labels F v x).card = 1) :
    quickCenters G F v x = targetCenters G F v x := by
  simp [quickCenters,one]

noncomputable def quickLabels (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) (k : Fin 4) :=
  univ.filter fun j => QuickSource G F v k z j

@[simp] theorem mem_quickLabels : j ∈ quickLabels G F v z k ↔ QuickSource G F v k z j := by
  simp [quickLabels]

noncomputable def quickCount (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) :=
  ∑ k, (quickLabels G F v z k).card

theorem FourFrame.quick_tally (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) (k : Fin 4) :
    (univ.filter fun x => k ∈ quickCenters G F v x).card ≤
    ∑ z, (quickLabels G F v z k).card := by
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
  have sub : univ.image f ⊆ univ.filter (fun p : V × Fin 4 => p.2 ∈ quickLabels G F v p.1 k) := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,mem_quickLabels.mpr ((hit x).source (root x) r crit pair all le)⟩
  have pay := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at pay
  conv_rhs at pay => rw [card_filter,Fintype.sum_prod_type]
  change S.card ≤ _
  simpa [quickLabels] using pay

theorem FourFrame.quick_total (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) :
    (∑ x, (quickCenters G F v x).card) ≤ ∑ z, quickCount G F v z := by
  have pay := sum_le_sum (s := univ) fun k _ => r.quick_tally crit pair le all k
  rw [double_incidences _ (quickCenters G F v),sum_comm (s:=univ) (t:=univ)
    (f:=fun k z => (quickLabels G F v z k).card)] at pay
  exact pay

end Erdos917
