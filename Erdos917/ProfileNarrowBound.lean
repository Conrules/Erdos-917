import Erdos917.ProfileNarrowList

/-!
# The two-price inequality with a degree test on the accepted part
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B O U W D R J : Finset V}
  {r s μ k h l α β σ H H₁ K N : ℕ} {a : A} {b : W}
  {M : W → Finset A} {u : W → ℕ} {v w : W → A → ℕ} {p : A → ℕ}
  {Z : V → Finset V} {F : V → V → V → Fin 5}
  {g ρ ξ t ε : ℝ}

theorem narrow_bound (plan : ScaledPlan G A U R Z t) (ht : 1 < t) (ub : U ⊆ B)
    (good : ∀ y, ∀ x ∈ M y, Useful G A U R F Z ε (x.val,y.val))
    (room : ∀ y, ∀ x ∈ M y, (B.card:ℝ)+ε ≤ g+(hits G B x.val).card)
    (gap : t*r+ρ ≤ (t-1)*ξ) (list : CoversNarrow G A B U O W R J (g+r) g ρ ξ)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (cert : ∀ y, ∀ x ∈ M y,
      Subrect G A (B \ leaveOut G A U R Z (x.val,y.val)) A W O r
        (r+(reversedSet G F (U \ leaveOut G A U R Z (x.val,y.val)) (x.val,y.val)).card) y x)
    (lim : ∀ x, p x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ K)
    (row : ∀ x, p x * missedWeight (adjCols G A W) u x ≤ N)
    (paid : ∀ y, ∀ x ∈ M y, (v y x)^2 ≤ σ)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l) (α : ℕ) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ M y, request G A α r y.val * (p x * w y x))) ≤
      α*((h-1) * (H*(W.card*((k-1)*(2*k*(30*μ))*H₁)))) +
      k * ((h-1) * l * (selectedFund G A A O α * N) +
        α*(tollRow l h (30*μ) K (J.card * σ) * (∑ x, p x))) := by
  have t := two_prices (N := adjCols G A W) (M := M) (a := fun y _ => request G A α r y.val)
    (d := fun i : O => selected G A A α i.val) (z := fun _ : J => σ)
    (D := fun _ : O => N) lim maxw cap (fun _ x _ => row x)
    (fun y x hx => by
      obtain ⟨i,j,L,Q,left,cut⟩ := (cert y x hx).narrow_witness
        plan ht ub (good y x hx) (room y x hx) gap list α
      exact ⟨i,j,L,Q,left,paid y x hx,cut⟩)
    (adj_private crit low A O) (adj_private crit low W J) hh hl k slope α
  have pay (y : W) : min α (request G A α r y.val) = request G A α r y.val :=
    min_eq_right (request_le G A α r y.val)
  simpa only [pay,Fintype.card_coe,selected_product,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using t

end Erdos917.Profile
