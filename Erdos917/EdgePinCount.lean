import Erdos917.EdgePins

/-!
# Counting the private incidences of the edge family

Each failed deletion sees many ordered edges in its common
neighborhood. For fixed deletion point and fixed ordered edge,
the packing bound applies to all the indices at once.
-/

namespace Erdos917.EdgeRows
open Finset SimpleGraph
open scoped Classical

variable {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} {I : Finset V}
    {p : V → V} {D : V → V → Prop}

noncomputable def link (G : SimpleGraph V) (x y : V) : Finset V :=
  univ.filter fun u => G.Adj x u ∧ G.Adj y u

@[simp] theorem mem_link {x y u : V} : u ∈ link G x y ↔ G.Adj x u ∧ G.Adj y u := by
  simp [link]

noncomputable def inside (G : SimpleGraph V) (A : Finset V) :=
  (A ×ˢ A).filter fun e => G.Adj e.1 e.2

def Rich (k : ℕ) (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ z : V, Fintype.card V ^ 2 ≤ k * (inside G ((link G x y).erase z)).card

noncomputable def failures (G : SimpleGraph V) (p : V → V) (D : V → V → Prop) (x : V) :=
  (link G x (p x)).filter fun z => ¬ fits G D x z

noncomputable def pinsAt (G : SimpleGraph V) (I : Finset V) (p : V → V)
    (D : V → V → Prop) (x z : V) := univ.filter (pinned G I p D x z)

theorem Family.many (h : Family G I p) (crit : EdgeCritical G 5)
    (sub : ∀ i u, D i u → both G p i u) {x : V} (hx : x ∈ I)
    (r : Rich k G x (p x)) {z : V} (hz : z ∈ failures G p D x) :
    Fintype.card V ^ 2 ≤ k * (pinsAt G I p D x z).card := by
  obtain ⟨mem,bad⟩ := mem_filter.mp hz
  apply (r z).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  rintro ⟨u,v⟩ hu
  obtain ⟨pair,uv⟩ := mem_filter.mp hu
  obtain ⟨um,vm⟩ := mem_product.mp pair
  obtain ⟨uz,gu⟩ := mem_erase.mp um
  obtain ⟨vz,gv⟩ := mem_erase.mp vm
  exact mem_filter.mpr ⟨mem_univ _,h.pins crit sub hx (mem_link.mp mem) bad
    (mem_link.mp gu) (mem_link.mp gv) uz vz uv⟩

theorem pin_budget {b : ℕ}
    (budget : ∀ S, PrivateIn (both G p) D S → Fintype.card V * S.card ≤ b)
    (I : Finset V) (z : V) :
    Fintype.card V * ∑ x ∈ I, (pinsAt G I p D x z).card ≤ Fintype.card V ^ 2 * b := by
  let U := fun e => I.filter fun x => pinned G I p D x z e
  have bound (e : V × V) : Fintype.card V * (U e).card ≤ b := by
    apply budget
    intro x hx
    obtain ⟨_,w,hit,only⟩ := (mem_filter.mp hx).2
    exact ⟨w,hit,fun y hy => only y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1⟩
  have eq : (∑ x ∈ I, (pinsAt G I p D x z).card) = ∑ e, (U e).card := by
    simp only [U,pinsAt,card_filter]
    rw [sum_comm]
  rw [eq,mul_sum]
  exact (sum_le_sum fun e _ => bound e).trans_eq (by
    simp only [sum_const,card_univ,Fintype.card_prod,smul_eq_mul,sq])

theorem Family.failure_budget (h : Family G I p) (crit : EdgeCritical G 5)
    (n : 0 < Fintype.card V) (sub : ∀ i u, D i u → both G p i u)
    (rich : ∀ x ∈ I, Rich k G x (p x)) {b : ℕ}
    (budget : ∀ S, PrivateIn (both G p) D S → Fintype.card V * S.card ≤ b) :
    ∑ x ∈ I, (failures G p D x).card ≤ k * b := by
  have each (x : V) (hx : x ∈ I) :
      Fintype.card V ^ 2 * (failures G p D x).card ≤
        k * ∑ z, (pinsAt G I p D x z).card := by
    rw [mul_sum]
    calc
      _ = ∑ _z ∈ failures G p D x, Fintype.card V ^ 2 := by
        rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ _ := (sum_le_sum fun _ hz => h.many crit sub hx (rich x hx) hz).trans
        (sum_le_sum_of_subset (subset_univ _))
  have all := sum_le_sum each
  rw [← mul_sum,← mul_sum,sum_comm (s := I) (t := univ)] at all
  have lim := sum_le_sum (s := (univ : Finset V)) fun z _ => pin_budget budget I z
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at lim
  apply le_of_mul_le_mul_left _ (show 0 < Fintype.card V * Fintype.card V ^ 2 by positivity)
  calc
    _ = Fintype.card V * (Fintype.card V ^ 2 * ∑ x ∈ I, (failures G p D x).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ all
    _ = k * (Fintype.card V * ∑ z, ∑ x ∈ I, (pinsAt G I p D x z).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lim
    _ = _ := by ring

end Erdos917.EdgeRows
