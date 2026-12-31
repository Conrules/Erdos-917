import Erdos917.ChargeLoss
import Erdos917.ChargePenalty

/-!
# Testing the maximum of the potential by one random batch
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

open Draw

theorem Best.compare (s : Best F d a U w) (c : Control F d w) (h : Trial w g)
    (lo : 0 < τ) (hi : τ ≤ 1/256) (X : Finset V) (r : V → Prop) :
    let p := pulse τ g
    let z := F.renew X p r w
    100*avg p (fun f => ((F.winners X f).card:ℝ)) ≤
      (∑ x, (utility a d.b (w x)-avg p (fun f => utility a d.b (z f x)))) +
      (avg p (fun f => F.penalty d (z f))-F.penalty d w) := by
  intro p z
  have point (f : V → Bool) (pos : 0 < law p f) :
      100*((F.winners X f).card:ℝ)+(∑ x, utility a d.b (z f x))-F.penalty d (z f) ≤
      (∑ x, utility a d.b (w x))-F.penalty d w := by
    have bound := s.top _ _ (h.update s.toState c.toBounded lo hi pos X r)
    unfold Network.score at bound
    rw [card_union_of_disjoint (h.disjoint s.toState pos X),Nat.cast_add] at bound
    unfold z p
    linarith only [bound]
  have av := (h.legal lo hi).on_support point
  rw [avg_const,avg_sub,avg_add,avg_smul,avg_sum] at av
  rw [sum_sub_distrib]
  change 100*avg p (fun f => ((F.winners X f).card:ℝ)) +
      (∑ x, avg p (fun f => utility a d.b (z f x))) - avg p (fun f => F.penalty d (z f)) ≤ _
      at av
  linarith only [av]

theorem Best.raw (s : Best F d a U w) (c : Control F d w) (h : Trial w g) (ha : 0 < a)
    (lo : 0 < τ) (hi : τ ≤ 1/256) (i : I) (r : V → Prop) :
    let X := F.part i
    let Y := F.away i
    100*(τ*(∑ v ∈ X, g v)-τ^2*F.pairs X g) ≤
      2*τ*(∑ v ∈ X, g v)+
      (tossed Y w r+F.over X Y w (pulse τ g)+2/d.b*(τ*F.hits X Y g w))+
      4*(τ*F.triples X Y g w (gate r)) := by
  intro X Y
  have check := s.compare c h lo hi X r
  dsimp only at check
  rw [split_sum F i (fun x => utility a d.b (w x)-
    avg (pulse τ g) (fun f => utility a d.b (F.renew X (pulse τ g) r w f x)))] at check
  refine (mul_le_mul_of_nonneg_left (h.gain lo hi F X) (by norm_num : (0:ℝ) ≤ 100)).trans
    (check.trans (add_le_add (add_le_add (h.income c ha lo hi i r) ?_) ?_))
  · rw [← hits_scale]
    exact loss_sum ha d (h.legal lo hi) c.non F i r
  rw [← triples_scale]
  exact penalty_loss (h.legal lo hi) c.non F d i r

end

end Erdos917.Charge
