import Erdos917.RayClosure

/-!
# A maximal set of forced vertices and two remaining color choices
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}

variable [Fintype V]

/-- A certificate for the lower bound on the number of occupied slots. -/
structure Paid (G : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (f : V → Fin 5) (X D : Finset V) : Prop where
  sub : D ⊆ X
  pin : Pinned G v k f X D
  size : D.card ≤ ∑ p, (occupied G v k f D p).card

theorem paid_empty (G : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (f : V → Fin 5) (X : Finset V) : Paid G v k f X ∅ :=
  ⟨empty_subset _,fun _ _ _ _ _ z => (notMem_empty _ z).elim,Nat.zero_le _⟩

theorem Paid.extend (h : Paid G v k f X D)
    (s : Star G F v k) (use : Usable F v k X)
    (xm : x ∈ X \ D) (ne : i ≠ k) (eq : f x = i.castSucc)
    (forced : ∀ j ∈ available G v k x \ occupied G v k f D x, f x = j.castSucc) :
    Paid G v k f X (insert x D) := by
  obtain ⟨xx,xd⟩ := mem_sdiff.mp xm
  refine ⟨insert_subset xx h.sub,h.pin.extend s use h.sub xx forced,?_⟩
  obtain ⟨p,strict⟩ := h.pin.new_slot s use h.sub xm ne eq
  have lt : (∑ z, (occupied G v k f D z).card) <
      ∑ z, (occupied G v k f (insert x D) z).card := by
    refine sum_lt_sum (fun z _ => card_le_card (occupied_mono (subset_insert _ _))) ?_
    exact ⟨p,mem_univ _,card_lt_card strict⟩
  rw [card_insert_of_notMem xd]
  exact h.size.trans_lt lt

theorem Star.stop (s : Star G F v k) (use : Usable F v k X)
    (colors : ∀ z ∈ X, ∃ i : Fin 4, i ≠ k ∧ f z = i.castSucc) :
    ∃ D, Paid G v k f X D ∧
      ∀ x ∈ X \ D, ∃ j ∈ available G v k x \ occupied G v k f D x, f x ≠ j.castSucc := by
  let A := X.powerset.filter (Paid G v k f X)
  have m : ∅ ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),paid_empty _ _ _ _ _⟩
  obtain ⟨D,dm,top⟩ := A.exists_max_image card ⟨∅,m⟩
  have h := (mem_filter.mp dm).2
  refine ⟨D,h,?_⟩
  intro x xm
  by_contra! forced
  obtain ⟨i,ne,eq⟩ := colors _ (mem_sdiff.mp xm).1
  have big := h.extend s use xm ne eq forced
  have bad := top _ (mem_filter.mpr ⟨mem_powerset.mpr big.sub,big⟩)
  rw [card_insert_of_notMem (mem_sdiff.mp xm).2] at bad
  exact Nat.not_succ_le_self _ bad

end Erdos917.Ray
