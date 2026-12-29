import Erdos917.FitGenerators
import Erdos917.OutsidePins

/-!
# Block representations of selected neighbor incidences
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

open Avoiding

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {k l r s : ℕ}


/-- A row can be chosen separately for each incidence and each copy.
It is the identity on the designated vertex and vanishes on non-neighbors
of the witness in the whole test set. -/
def Represents (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop)
    (U : Fin r → V × Fin k → ℚ) : Prop :=
  ∀ p x, x ∈ X → G.Adj p x → P p x → ∀ i : Fin k,
    ∃ a : Fin r → ℚ, value U a (x,i) = 1 ∧
      ∀ z ∈ X, ∀ j, value U a (z,j) ≠ 0 → G.Adj p z ∧ (z = x → j = i)

/-- The bound is measured per copy. -/
def Fits (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop) (t : ℕ) : Prop :=
  ∃ k r : ℕ, 0 < k ∧ r ≤ k*t ∧
    ∃ U : Fin r → V × Fin k → ℚ, Represents G X P U

theorem Represents.mono {U : Fin r → V × Fin k → ℚ}
    (h : Represents G X P U) (sub : Y ⊆ X) : Represents G Y P U := by
  intro p x hx px ok i
  obtain ⟨a,one,off⟩ := h p x (sub hx) px ok i
  exact ⟨a,one,fun z hz => off z (sub hz)⟩

theorem Fits.mono {t : ℕ} (h : Fits G X P t) (sub : Y ⊆ X) : Fits G Y P t := by
  obtain ⟨k,r,pos,le,U,rep⟩ := h
  exact ⟨k,r,pos,le,U,rep.mono sub⟩

def Covered (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop) (x y : V) : Prop :=
  ∃ p q, P p x ∧ Q q y ∧ Cert G X Y p q x y

noncomputable def pairs (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop) :=
  (X ×ˢ Y).filter fun e => Covered G X Y P Q e.1 e.2

theorem lifted {U : Fin r → V × Fin k → ℚ} {W : Fin s → V × Fin l → ℚ}
    (h : Represents G X P U) (g : Represents G Y Q W)
    (e : (pairs G X Y P Q) × Fin k × Fin l) :
    Separated (fun z : (pairs G X Y P Q) × Fin k × Fin l => (z.1.val.1,z.2.1))
      (fun z => (z.1.val.2,z.2.2)) U W e := by
  obtain ⟨_,p,q,px,qy,⟨hx,xp,hy,yq,_⟩,L,R,hL,hR,cut⟩ := mem_filter.mp e.1.property
  obtain ⟨a,ax,ha⟩ := h p _ hx xp px e.2.1
  obtain ⟨b,by',hb⟩ := g q _ hy yq qy e.2.2
  refine ⟨a,b,fun u => L u.1,fun v => R v.1,ax,by',hL,hR,?_⟩
  intro z ne ua wb
  obtain ⟨_,_,_,_,_,⟨hu,_,hv,_,uv⟩,_⟩ := mem_filter.mp z.1.property
  obtain ⟨pu,iu⟩ := ha _ hu z.2.1 ua
  obtain ⟨qv,jv⟩ := hb _ hv z.2.2 wb
  refine cut (u := z.1.val.1) (v := z.1.val.2) ⟨hu,pu,hv,qv,uv⟩ ?_
  by_contra! eq
  exact ne (Prod.ext (Subtype.ext (Prod.ext eq.1 eq.2)) (Prod.ext (iu eq.1) (jv eq.2)))

end Erdos917.TraceFit
