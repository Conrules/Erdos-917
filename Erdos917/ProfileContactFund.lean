import Erdos917.ProfileContactPlan
import Erdos917.ProfileColumnFund

/-!
# One right charge compatible with every row of every contacted column
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

noncomputable def planCharge (G : SimpleGraph V) (A D U W R : Finset V)
    (ν : ℕ) (p : V) :=
  if (hits G W p).Nonempty then
    if p ∈ R then
      min (ν-(hits G (D \ U) p).card)
        (ν + A.card - ((hits G A p).card+(hits G D p).card))
    else ν
  else 0

noncomputable def planFund (G : SimpleGraph V) (A D U W R O : Finset V) (ν : ℕ) :=
  ∑ p : O, planCharge G A D U W R ν p.val

theorem planCharge_le (G : SimpleGraph V) (A D U W R : Finset V)
    (ν : ℕ) (p : V) : planCharge G A D U W R ν p ≤ ν := by
  unfold planCharge
  split
  · split
    · exact (min_le_left _ _).trans (Nat.sub_le _ _)
    exact le_rfl
  exact Nat.zero_le _

theorem ContactPlan.pays (c : ContactPlan G A U R Z)
    (e : V × V) (wm : e.2 ∈ hits G W p) (D : Finset V) (ν : ℕ) :
    contact G (D \ leaveOut G A U R Z e) (ν-discount G A U R Z e) p ≤
      planCharge G A D U W R ν p := by
  rw [planCharge,if_pos (show (hits G W p).Nonempty from ⟨_,wm⟩)]
  split
  · rename_i pr
    have hi := c.restore e pr (hits_iff.mp wm).2.symm D
    have inc := card_le_card (hits_mono (G := G) (v := p)
      (sdiff_subset_sdiff (Subset.refl D) (leaveOut_sub (G := G) (A := A)
        (U := U) (R := R) (Z := Z) e)))
    rw [contact,near_hits]
    split <;> omega
  exact (contact_le _ _ _ _).trans (Nat.sub_le _ _)

end Erdos917.Profile
