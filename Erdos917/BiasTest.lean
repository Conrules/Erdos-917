import Erdos917.BiasBounds

/-!
# Testing the same potential with the new vertex cutoff
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

theorem updated (h : Trial w g) (s : State F U w) (low : Light d w)
    (lo : 0 < τ) (hi : τ ≤ 1/256) (pos : 0 < law (pulse τ g) f)
    (X : Finset V) (r : V → Prop) :
    State F (U ∪ F.winners X f) (F.renew X (pulse τ g) r w f) := by
  have b (v : V) := renew_range (h.legal lo hi) (s.non v) F X r f
  refine ⟨h.extend s pos X,fun v => (b v).1,fun v =>
    (b v).2.trans (by linarith only [low.half v]),?_⟩
  intro x hx y hy
  rcases mem_union.mp hy with u|win
  · exact s.room x (by linarith only [hx,(b x).2]) y u
  exact renew_room hx y win

theorem hits_own (h : Trial w g) (c : Bounds F d w) (i : I) :
    F.hits (F.part i) (F.part i) g w ≤ ∑ x ∈ F.part i, g x := by
  rw [flip_hits]
  refine sum_le_sum fun x hx => ?_
  by_cases z : g x = 0
  · simp [z]
  exact mul_le_of_le_one_right (h.non x) (c.near_own hx (h.supp x z))

theorem hits_far (h : Trial w g) (c : Bounds F d w) (i : I) :
    F.hits (F.part i) (F.away i) g w ≤ d.t*∑ x ∈ F.part i, g x := by
  rw [flip_hits,mul_sum]
  refine sum_le_sum fun x hx => ?_
  by_cases z : g x = 0
  · simp [z]
  rw [mul_comm (g x)]
  exact mul_le_mul_of_nonneg_right (c.near_away hx (h.supp x z)) (h.non x)

theorem income (h : Trial w g) (c : Bounds F d w) (ha : 0 < a)
    (lo : 0 < τ) (hi : τ ≤ 1/256) (i : I) (r : V → Prop) :
    let p := pulse τ g
    let X := F.part i
    ∑ x ∈ X, (utility a d.b (w x)-avg p (fun f => utility a d.b (F.renew X p r w f x))) ≤
      2*τ*∑ x ∈ X, g x := by
  intro p X
  have b := sum_le_sum (s:=X) fun x hx => own_loss ha d (h.legal lo hi) (c.non x) hx F r
  apply b.trans
  rw [sum_add_distrib]
  have one : ∑ x ∈ X, w x*p x ≤ τ*∑ x ∈ X, g x := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => mul_le_of_le_one_left ((h.legal lo hi) x).1
      ((c.half x).trans (by norm_num))
  have two : ∑ x ∈ X, w x * F.expose X p x ≤ τ*∑ x ∈ X, g x := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hits_own h c i) lo.le)
    unfold p X Network.hits
    simp only [exposure_scale,mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (by ring)
  change (∑ x ∈ X, w x * p x) + (∑ x ∈ X, w x * F.expose X p x) ≤ _
  linarith only [one,two]

theorem compare (s : Best F d a U w) (c : Bounds F d w) (h : Trial w g)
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
    have bound := s.top _ _ (updated h s.toState c.toLight lo hi pos X r)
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

theorem raw (s : Best F d a U w) (c : Bounds F d w) (h : Trial w g) (ha : 0 < a)
    (lo : 0 < τ) (hi : τ ≤ 1/256) (i : I) (r : V → Prop) :
    let X := F.part i
    let Y := F.away i
    100*(τ*(∑ v ∈ X, g v)-τ^2*F.pairs X g) ≤
      2*τ*(∑ v ∈ X, g v)+
      (tossed Y w r+F.over X Y w (pulse τ g)+2/d.b*(τ*F.hits X Y g w))+
      4*(τ*F.triples X Y g w (gate r)) := by
  intro X Y
  have check := compare s c h lo hi X r
  dsimp only at check
  rw [split_sum F i (fun x => utility a d.b (w x)-
    avg (pulse τ g) (fun f => utility a d.b (F.renew X (pulse τ g) r w f x)))] at check
  refine (mul_le_mul_of_nonneg_left (h.gain lo hi F X) (by norm_num : (0:ℝ) ≤ 100)).trans
    (check.trans (add_le_add (add_le_add (income h c ha lo hi i r) ?_) ?_))
  · rw [← hits_scale]
    exact loss_sum ha d (h.legal lo hi) c.non F i r
  rw [← triples_scale]
  exact penalty_loss (h.legal lo hi) c.non F d i r

theorem test (s : Best F d a U w) (c : Bounds F d w) (h : Trial w g)
    (ha : 0 < a) (i : I) (r : V → Prop) :
    let X := F.part i
    let Y := F.away i
    97*(∑ v ∈ X, g v) ≤ F.pairs X g + Real.exp (2*d.b)*tossed Y w r +
      4*F.triples X Y g w (gate r) := by
  intro X Y
  obtain ⟨τ,lo,hi,rate,cut⟩ := h.scale c.non F X Y d
  have z : 0 ≤ tossed Y w r := by
    apply sum_nonneg
    intro v _
    split
    · exact le_rfl
    exact c.non v
  exact reduce_test lo hi (sum_nonneg fun v _ => h.non v) (pairs_nonneg F X h.non)
    z (hits_far h c i) rate cut (raw s c h ha lo hi i r)

end

end Erdos917.Bias
