import Erdos917.DrawResidual
import Erdos917.FitSplit

/-!
# Substituting the sampling test into the local rank budget
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

open Avoiding EdgeRows Rooted TraceFit

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {t m k r s : ℕ} {δ : ℝ}


def Pass (n d : ℝ) (m k : ℕ) : Prop :=
  (m:ℝ)*(1+k) ≤ d^2*n ∨ ∃ C t, Draw.Window n d m k C t

def Light (G : SimpleGraph V) (X Y : Finset V) (t : ℕ) (d : ℝ) : Prop :=
  ∃ m k r s, Budget G X t m k ∧ Budget G Y t r s ∧
    Pass (Fintype.card V) d m s ∧ Pass (Fintype.card V) d r k

theorem Light.flip (h : Light G X Y t δ) : Light G Y X t δ := by
  obtain ⟨m,k,r,s,l,u,fit,ok⟩ := h
  exact ⟨r,s,m,k,u,l,ok,fit⟩

theorem light_of_cheap (h : Cheap G X Y t (δ^2*Fintype.card V)) :
    Light G X Y t δ := by
  obtain ⟨m,k,r,s,l,u,fit,ok⟩ := h
  exact ⟨m,k,r,s,l,u,.inl fit,.inl ok⟩

theorem remainder (l : Residual G X P m) (r : TraceBound G Y k)
    (pos : 0 < δ) (size : 0 < Fintype.card V) (h : Pass (Fintype.card V) δ m k) :
    Avoiding.count X Y (Remaining G X Y P) ≤ δ*(Fintype.card V:ℝ)^2 := by
  rcases h with fit|⟨C,u,w⟩
  · exact TraceFit.residual_count l r pos size fit
  exact (residual l r size w).le

theorem rectangle (size : 0 < Fintype.card V)
    (l : Fits G X P t) (u : Fits G Y Q t)
    (a : Residual G X P m) (b : Residual G Y Q r)
    (c : TraceBound G X k) (d : TraceBound G Y s)
    (pos : 0 < δ) (fit : Pass (Fintype.card V) δ m s)
    (other : Pass (Fintype.card V) δ r k)
    (cover : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ p q, Cert G X Y p q x y) :
    Avoiding.count X Y G.Adj ≤ 2*δ*(Fintype.card V:ℝ)^2 + 2*t*(Fintype.card V:ℝ) := by
  have bound : ((pairs G X Y P Q).card : ℝ) ≤ ((t:ℝ)+t)*Fintype.card V := by
    exact_mod_cast pairs_bound l u
  linarith only [bound,split_cost G X Y P Q cover,remainder a d pos size fit,
    remainder b c pos size other]

end Erdos917.Draw
