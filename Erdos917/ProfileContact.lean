import Erdos917.ProfilePriced
import Erdos917.TollSum

/-!
# Charging only witnesses with a contact on the appropriate shore
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V}
  {r μ k h l α β σ H H₁ K D : ℕ} {a : A} {b : B}
  {M : B → Finset A} {u : B → ℕ} {v w : B → A → ℕ} {p : A → ℕ}

/-- Left or right payment, including the contact requirement. -/
noncomputable def contact (G : SimpleGraph V) (A : Finset V) (α : ℕ) (z : V) :=
  if 0 < (near G A z).card then α - (near G A z).card else 0

/-- Guaranteed payment at a vertex of the opposite shore. -/
noncomputable def request (G : SimpleGraph V) (A : Finset V) (α r : ℕ) (y : V) :=
  α - (A.card + r - (near G A y).card)

noncomputable def fund (G : SimpleGraph V) (A O : Finset V) (α : ℕ) :=
  ∑ z : O, contact G A α z.val

theorem contact_le (G : SimpleGraph V) (A : Finset V) (α : ℕ) (z : V) :
    contact G A α z ≤ α := by
  unfold contact
  split
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem request_le (G : SimpleGraph V) (A : Finset V) (α r : ℕ) (z : V) :
    request G A α r z ≤ α := Nat.sub_le _ _

theorem request_paid {x y : V} (α : ℕ)
    (cost : (near G A x).card + (near G A y).card ≤ A.card + r)
    (hit : a ∈ near G A x) :
    request G A α r y ≤ contact G A α x := by
  rw [contact,if_pos (card_pos.mpr ⟨a,hit⟩)]
  exact Nat.sub_le_sub_left (Nat.le_sub_of_add_le cost) _

theorem Priced.charges (c : Priced G A B O r b a) (α β σ : ℕ)
    (paid : (v b a)^2 ≤ σ * request G B β r a.val) :
    ∃ i j : O, ∃ L Z,
      request G A α r b.val ≤ contact G A α i.val ∧
      (v b a)^2 ≤ σ * contact G B β j.val ∧
      Cut (adjCols G A B) (adjCols G A O i) (adjCols G B O j) b a L Z := by
  obtain ⟨i,j,L,Z,di,dj,cut⟩ := c
  exact ⟨i,j,L,Z,request_paid α di cut.left,
    paid.trans (Nat.mul_le_mul_left σ (request_paid β dj cut.right)),cut⟩

theorem fund_clip (G : SimpleGraph V) (A O : Finset V) (α D : ℕ) :
    (∑ i : O, min α (contact G A α i.val) * D) = fund G A O α * D := by
  rw [fund,Finset.sum_mul]
  exact sum_congr rfl (fun i _ => by rw [min_eq_right (contact_le G A α i.val)])

end Erdos917.Profile
