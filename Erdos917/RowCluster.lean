import Erdos917.PeakPair

/-!
# Simultaneous costs of private pairs in a neighborhood

Let I be stable, U a subset of I and B another set of vertices.
The selected targets E lie in U with witnesses in B. Move their
costs to the witnesses before applying the maximum clique estimate.
-/

namespace Erdos917.Demand
open SimpleGraph Finset Concentration
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b : V}
    {I U A T X E B D : Finset V} {p : V → V}
    {c d h r k y : ℝ}

theorem cluster (w : PrivateBatch G F a A T X p)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (sub : E ⊆ X)
    (targets : E ⊆ U) (dest : ∀ x ∈ E, p x ∈ B) (small : U ⊆ I)
    (sep : Disjoint I B) (out : Disjoint (I ∪ B) D)
    (center : ∀ z ∈ I ∪ B, F.Adj b z) (see : ∀ z ∈ D, F.Adj b z)
    (floor : ∀ z ∈ D, d ≤ cost F 4 z)
    (val : Prices F (fun x => cost F 4 x-c) (U ∪ B) r r)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (top : k ≤ 3)
    (fit : 3*r ≤ k*(3*(2*(Fintype.card V+2 : ℝ)-2*cost F 4 b-2*c-d)-2*r))
    (size : h ≤ E.card)
    (lo : y ≤ (D.card : ℝ)+I.card+U.card+B.card-2*c) :
    4*r*h ≤ 4*(extraCost F U c+extraCost F B c+k*extraCost F D d)+3*(r-y)^2 := by
  let W := U \ E ∪ B
  let H := E.image p
  let e := fun z => cost F 4 z-c
  let f := moved e E p
  let t := (D.card : ℝ)+I.card+E.card+U.card+B.card-2*c
  have inj : Set.InjOn p E := w.inj.mono sub
  have inc : W ⊆ U ∪ B := union_subset_union sdiff_subset (Subset.refl _)
  have non (x : V) (hx : x ∈ E) : 0 ≤ e x :=
    val.non x (mem_union_left _ (targets hx))
  have new : Prices F e W r r := by
    refine ⟨fun x hx => val.non x (inc hx),?_,?_,?_⟩
    · exact fun x hx y hy => val.edge x (inc hx) y (inc hy)
    · exact fun x hx y hy z hz => val.triple x (inc hx) y (inc hy) z (inc hz)
    exact fun x hx y hy z hz u hu => val.forbid x (inc hx) y (inc hy) z (inc hz) u (inc hu)
  have prices : Prices F f W r r := new.raise (fun z _ => moved_ge non p z)
  have bill : ∑ z ∈ W, f z = extraCost F U c+extraCost F B c :=
    moved_sum targets (sep.mono_left small) dest e
  have hs : H ⊆ W := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_union_right _ (dest _ hx)
  have keep : h ≤ H.card := by unfold H; rwa [card_image_iff.mpr inj]
  have pos : 0 ≤ extraCost F D d := sum_nonneg fun z hz => sub_nonneg.mpr (floor z hz)
  rw [← bill]
  refine pooled_demand prices hr hs keep (show h+y ≤ t by unfold t; linarith only [lo,size])
    pos hk top fit ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  refine ⟨(shared F D x (p x)).card,Nat.cast_nonneg _,?_,
    moved_budget w le ind sub targets dest small sep out hx c⟩
  have bx := center x (mem_union_left _ (small (targets hx)))
  have bp := center (p x) (mem_union_right _ (dest x hx))
  have pr := marked_reserve crit pair le floor see bx bp (w.edge x (sub hx))
  unfold f
  rw [moved_at inj e hx]
  unfold e
  convert pr using 2
  ring

end Erdos917.Demand