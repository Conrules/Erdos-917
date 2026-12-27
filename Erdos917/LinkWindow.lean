import Erdos917.OutsideMoment
import Erdos917.RootedTrim

/-!
# Independent deletions from the two links and from their sets of witnesses
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S T X Y B C : Finset V}
  {m k r s t : ℕ} {δ : ℝ} {v : V}

/-- Remove at most t candidates and forbid at most t witnesses. Both choices
are local to the link. The unrestricted bound is on the surviving candidates. -/
def Window (G : SimpleGraph V) (S : Finset V) (t m k : ℕ) : Prop :=
  ∃ T B : Finset V, Trimmed S T t ∧ B.card ≤ t ∧ Profile G B T m k

theorem Limit.enlarge (h : Limit G B S m) (sub : B ⊆ C) : Limit G C S m := by
  intro T inc sel
  apply h T inc
  intro x hx
  obtain ⟨p,out,rest⟩ := sel x hx
  exact ⟨p,fun hb => out (sub hb),rest⟩

theorem Profile.enlarge (h : Profile G B S m k) (sub : B ⊆ C) : Profile G C S m k :=
  ⟨h.off.enlarge sub,h.all⟩

/-- Each link has two bounds. Pair the restricted bound on either side
with the unrestricted bound on the opposite side. -/
def LightPair (G : SimpleGraph V) (X Y : Finset V) (t : ℕ) (w : ℝ) : Prop :=
  ∃ m k r s, Window G X t m k ∧ Window G Y t r s ∧
    (m:ℝ)*(1+s) ≤ w ∧ (r:ℝ)*(1+k) ≤ w

theorem LightPair.flip (h : LightPair G X Y t δ) : LightPair G Y X t δ := by
  obtain ⟨m,k,r,s,l,u,fit,ok⟩ := h
  exact ⟨r,s,m,k,u,l,ok,fit⟩

theorem mixed_rectangle [Fintype V] (vx : v ∉ X) (vy : v ∉ Y)
    (left : Profile G B X m k) (right : Profile G C Y r s)
    (bl : B.card ≤ t) (br : C.card ≤ t)
    (pos : 0 < δ) (fit : (m:ℝ)*(1+s) ≤ δ^2*Fintype.card V)
    (other : (r:ℝ)*(1+k) ≤ δ^2*Fintype.card V)
    (cover : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ p q, Cert G X Y p q x y) :
    count X Y G.Adj ≤ 2*δ*(Fintype.card V:ℝ)^2 + 6*t*(Fintype.card V:ℝ) := by
  let : Nonempty V := ⟨v⟩
  have np : 0 < Fintype.card V := Fintype.card_pos
  have size : ((B ∪ C).card:ℝ) ≤ 2*t := by
    have u := card_union_le B C
    exact_mod_cast (show (B ∪ C).card ≤ 2*t by omega)
  have all := account G X Y (B ∪ C) cover
  rw [count_left,count_left] at all
  have b : ((internalTargets G X Y (B ∪ C)).card : ℝ) ≤
      3*(B ∪ C).card*(Fintype.card V:ℝ) := by
    exact_mod_cast both_count vx vy G (B ∪ C)
  have l := left.off.enlarge (subset_union_left (s₂:=C))
  have u := right.off.enlarge (subset_union_right (s₁:=B))
  linarith only [all,b,left_count l right.all pos np fit,
    left_count u left.all pos np other,
    mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

end Erdos917.Avoiding
