import Erdos917.RegionTrim
import Erdos917.RegionThree

/-!
# A finite deletion theorem in terms of the ordered exceptional pair count
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {F : V → V → V → Fin 5} {R : V → V → Prop} {n e μ : ℕ}

theorem Scale.mono (s : Scale n b c d) (sm : e ≤ n) : Scale e b c d :=
  ⟨s.pos,s.first,s.second,(Nat.mul_le_mul_right _ (Nat.mul_le_mul sm sm)).trans s.total,
   (Nat.mul_le_mul_right _ sm).trans s.budget,(Nat.mul_le_mul_right _ sm).trans s.room⟩

theorem Deep.weaken (h : Deep G S (2*d)) : Deep G S d := by
  intro x m
  have := h x m
  omega

theorem Deep.trim (h : Deep G S (2*d)) (sub : U ⊆ S)
    (small : S.card ≤ U.card + d) : Deep G U d := by
  intro x m
  have := h x (sub m)
  have := trim_nbr G x sub
  have := card_le_card sub
  omega

theorem make_zone (depth : Deep G S (2*d))
    (pos : 0 < b) (bd : 1000*b ≤ d) (rare : r ≤ b)
    (pay : 2*volume G S r F ≤ b*b*b) :
    ∃ U ⊆ S, S.card ≤ U.card+b ∧ Zone G U (Related G S r b F) r b d := by
  let L := Related G S r b F
  let U := goodRows S L b
  have sub : U ⊆ S := goodRows_sub _ _ _
  have loss : S.card ≤ U.card+b := related_loss pos pay
  have deep := depth.trim sub (by omega)
  have self (x : V) (m : x ∈ U) : L x x := by
    have := depth.many (sub m)
    have := nbr_le G S x
    obtain ⟨z,_,ok⟩ := select ((mem_goodRows.mp m).2.trans_lt (show b < S.card by omega))
    exact related_self z (not_not.mp ok)
  refine ⟨U,sub,loss,deep,pos,bd,rare,self,fun _ _ a => ⟨a.2,a.1⟩,?_,?_⟩
  · intro x m
    exact (tally_mono sub (fun _ _ a => a)).trans (mem_goodRows.mp m).2
  · intro x m W _ ok
    exact related_access sub (self x m) ok

theorem trim_finite [Fintype V] (crit : EdgeCritical G 5)
    (depth : Deep G S (2*d)) (s : Scale (Fintype.card V) b c d)
    (dn : d ≤ Fintype.card V) (bd : 1000*b ≤ d) (rb : r ≤ b) (lower : 5*k+1 ≤ r)
    (pay : 6*(Fintype.card V)^4*r + 4*(exceptions G G.Adj k).card*(Fintype.card V)^3 ≤
      b*b*b*(d*d)) :
    ∃ W ⊆ S, S.card ≤ W.card+b+c ∧ Three G W := by
  obtain ⟨F,book⟩ := choose_book G r
  have le := book.volume_bound crit depth.weaken s.dp (by omega) lower (card_le_univ S) dn
  have small : 2*volume G S r F ≤ b*b*b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos s.dp s.dp)
    linarith only [le,pay]
  obtain ⟨U,sub,loss,zone⟩ := make_zone depth s.pos bd rb small
  obtain ⟨W,wu,cost,three⟩ := zone.trim (s.mono (card_le_univ U))
  exact ⟨W,wu.trans sub,by omega,three⟩

end Erdos917.Region
