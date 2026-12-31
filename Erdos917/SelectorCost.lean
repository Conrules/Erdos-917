import Erdos917.SelectorGraph
import Erdos917.ChargeChoice

/-!
# Paying for both endpoint choices in the graph of copies
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Draw Charge

variable {V I : Type*} [Fintype V] [LinearOrder I] {A N : V → Finset V}
  {R : V → V → Finset V} {f : I → V} {W : Finset V} {m : ℝ}
  [Fintype I] {d : Rates}

def bill (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (d : Rates) (p q : Spot I (core A f)) : ℝ :=
  ((if p.1 = q.1 then 1 else 0) + 1/d.t) *
    if row q ∈ insert (row p) (tests A R f (row p) p.1) then 1 else 0

theorem bill_nonneg (R : V → V → Finset V) (d : Rates) (p q : Spot I (core A f)) :
    0 ≤ bill A R f d p q := by
  have := d.pos
  unfold bill
  split_ifs <;> positivity

theorem bill_paid (d : Rates) {p q : Spot I (core A f)}
    (h : flags A R f p q p.1) :
    (if p.1 = q.1 then 1 else 1/d.t) ≤ bill A R f d p q := by
  have mem : row q ∈ insert (row p) (tests A R f (row p) p.1) := by
    rw [mem_insert]
    exact (mem_link.mp h).2.2.imp Eq.symm fun c => mem_filter.mpr ⟨q.2.property,c⟩
  rw [bill,if_pos mem,mul_one]
  have := d.pos
  split <;> simp
  positivity

theorem pay_both (sym : ∀ x z, R x z = R z x) (d : Rates) (p q : Spot I (core A f)) :
    (copies A sym f (core A f)).unitCost d p q ≤ bill A R f d p q + bill A R f d q p := by
  have u := bill_nonneg R d p q
  have v := bill_nonneg R d q p
  rw [Network.unitCost]
  split
  next h =>
    refine le_trans (b:=if p.1 = q.1 then 1 else 1/d.t) ?_ ?_
    · by_cases e : p.1 = q.1 <;> simp [copies,e]
    rcases h.2 with e|e
    · exact le_add_of_le_of_nonneg (bill_paid d e) v
    simp only [eq_comm (a:=p.1) (b:=q.1)]
    exact le_add_of_nonneg_of_le u (bill_paid d (p:=q) (q:=p) (link_sym sym e))
  exact add_nonneg u v

theorem index_cost (eq : (Fintype.card I:ℝ) = d.t) (i : I) :
    (∑ j, ((if i = j then 1 else 0) + 1/d.t)) = 2 := by
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,nsmul_eq_mul,card_univ,eq]
  rw [mul_one_div,div_self d.pos.ne']
  norm_num

theorem bill_row (R : V → V → Finset V) (eq : (Fintype.card I:ℝ) = d.t)
    (p : Spot I (core A f)) :
    (∑ q, bill A R f d p q) ≤ 2*(1+((tests A R f (row p) p.1).card:ℝ)) := by
  let T := tests A R f (row p) p.1
  let W := core A f
  have e : (∑ x : ↥W, if x.val ∈ insert (row p) T then (1:ℝ) else 0) =
      ((W.filter (fun x => x ∈ insert (row p) T)).card:ℝ) := by
    rw [sum_coe_sort W (fun x => if x ∈ insert (row p) T then (1:ℝ) else 0),sum_boole]
  have bound : ((W.filter (fun x => x ∈ insert (row p) T)).card:ℝ) ≤ 1+T.card := by
    have u : W.filter (fun x => x ∈ insert (row p) T) ⊆ insert (row p) T :=
      fun _ h => (mem_filter.mp h).2
    have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card u).trans (card_insert_le _ _))
    push_cast at h
    linarith only [h]
  rw [Fintype.sum_prod_type]
  change (∑ j : I, ∑ x : ↥W, ((if p.1 = j then 1 else 0)+1/d.t) *
    if x.val ∈ insert (row p) T then (1:ℝ) else 0) ≤ _
  simp_rw [← mul_sum,e]
  rw [← sum_mul,index_cost eq]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

def edges (A : V → Finset V) (R : V → V → Finset V) (f : I → V) : ℝ :=
  ∑ x ∈ core A f, degree (tests A R f x)

theorem cost_bound (A : V → Finset V) (sym : ∀ x z, R x z = R z x)
    (eq : (Fintype.card I:ℝ) = d.t) (f : I → V) :
    (copies A sym f (core A f)).total d ≤
      4*(d.t*(core A f).card+edges A R f) := by
  have total := sum_le_sum (s:=univ) fun (p : Spot I (core A f)) _ =>
    sum_le_sum (s:=univ) fun q _ => pay_both sym d p q
  have one := sum_le_sum (s:=univ) fun (p : Spot I (core A f)) _ => bill_row R eq p
  have mass : (∑ p : Spot I (core A f), ((tests A R f (row p) p.1).card:ℝ)) =
      edges A R f := by
    rw [Fintype.sum_prod_type_right]
    exact sum_coe_sort (core A f) (fun x => degree (tests A R f x))
  rw [← mul_sum,sum_add_distrib,mass,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,eq] at one
  simp only [sum_add_distrib] at total
  rw [sum_comm (f:=fun p q => bill A R f d q p)] at total
  unfold Network.total
  linarith only [total,one]

end

end Erdos917.Selector
