import Erdos917.ColumnLift

/-!
# A rank bound on one shore and only private sets on the other
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {b r m k t : ℕ} {x y p q : V}
  {U : Fin r → V × Fin b → ℚ}

/-- Copy precisely the positions that have certificates. -/
noncomputable def marked (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop)
    (b : ℕ) (y : V) : Finset (V × Fin b) :=
  if y ∈ Y then (X.filter fun x => Covered G X Y P Q x y) ×ˢ univ else ∅

theorem mark_spec {j : Fin b} (h : (x,j) ∈ marked G X Y P Q b y) :
    x ∈ X ∧ Covered G X Y P Q x y := by
  unfold marked at h
  split at h
  · exact mem_filter.mp (mem_product.mp h).1
  · simp at h

variable [Fintype V]

theorem mark_total (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop) (b : ℕ) :
    (∑ y, (marked G X Y P Q b y).card) = (pairs G X Y P Q).card * b := by
  have e : (pairs G X Y P Q).card =
      ∑ y ∈ Y, (X.filter fun x => Covered G X Y P Q x y).card := by
    unfold pairs
    have count (f : V × V → Prop) [DecidablePred f] :
        ((X ×ˢ Y).filter f).card = ∑ e ∈ X ×ˢ Y, if f e then 1 else 0 := by simp
    rw [count, sum_product, sum_comm]
    simp
  rw [e, Finset.sum_mul]
  simp only [marked, apply_ite Finset.card, card_empty, card_product, card_univ, Fintype.card_fin]
  simp

theorem raw_count (rep : Represents G X P U) (right : TraceBound G Y m)
    (Q : V → V → Prop) (k : ℕ) :
    k * ((pairs G X Y P Q).card * b) ≤
      k * ((k+1) * (Fintype.card V * r) + (Fintype.card V * b) * m) +
        2 * (Fintype.card V * (Fintype.card V * b)) := by
  have sub (y : V) : marked G X Y P Q b y ⊆ copies G X b y := by
    rintro ⟨x,j⟩ hx
    obtain ⟨mem,_,_,_,_,⟨_,_,_,_,xy⟩,_⟩ := mark_spec hx
    exact mem_product.mpr ⟨mem_within.mpr ⟨mem,xy.symm⟩,mem_univ _⟩
  have cert : ∀ y, ∀ v ∈ marked G X Y P Q b y,
      ∃ q, y ∈ within G Y q ∧ Isolate (within G Y q) (copies G X b)
        (profile U) (fun _ _ => (0 : ℚ)) y v := by
    rintro y ⟨x,j⟩ hx
    obtain ⟨_,p,q,px,_,e⟩ := mark_spec hx
    exact ⟨q,mem_within.mpr ⟨e.1.2.2.1,e.1.2.2.2.1⟩,isolate_copy rep px e j⟩
  have raw := scalar_count (b := fun (_ : V) _ _ => (0 : ℚ)) sub cert
    (right_private right) k
  have bd : (∑ y, finrank ℚ (rows (profile U y) (copies G X b y))) ≤
      Fintype.card V * r := by
    calc
      _ ≤ ∑ _ : V, r := sum_le_sum fun y _ => by
        have h := (rows (profile U y) (copies G X b y)).finrank_le
        rwa [finrank_pi, Fintype.card_fin] at h
      _ = _ := by simp
  simp only [zero_cost, sum_const_zero, mul_zero, zero_add, mark_total, Fintype.card_prod,
    Fintype.card_fin] at raw
  exact raw.trans (by gcongr)

theorem pairs_one_shore (left : Fits G X P t) (right : TraceBound G Y m)
    (Q : V → V → Prop) (k : ℕ) :
    k * (pairs G X Y P Q).card ≤
      k * ((k+1)*t + m) * Fintype.card V + 2 * (Fintype.card V)^2 := by
  obtain ⟨b,r,hb,hr,U,rep⟩ := left
  apply le_of_mul_le_mul_right _ hb
  calc
    _ = k * ((pairs G X Y P Q).card * b) := by ring
    _ ≤ _ := raw_count rep right Q k
    _ ≤ k * ((k+1) * (Fintype.card V * (b*t)) + (Fintype.card V * b) * m) +
        2 * (Fintype.card V * (Fintype.card V * b)) := by gcongr
    _ = _ := by ring

end Erdos917.ColumnElim
