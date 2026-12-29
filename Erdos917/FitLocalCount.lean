import Erdos917.FitRepeat

/-!
# The two dimensions are multiplied by the sizes of the opposite test sets
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

variable {V C R : Type*} [Fintype C] [Fintype R] {G : SimpleGraph V}
  {X : Finset V} {P : V → V → Prop} {k t : ℕ}
  {z : C → V} {U : R → C → ℚ} {x p : V} {c : C}

variable {B S : Type*} [Fintype B] [Fintype S] {Y : Finset V}
  {Q : V → V → Prop} {w : B → V} {W : S → B → ℚ} {l : ℕ}

/-- The product lies in the two test sets by the definition of pairs. -/
def toSides (e : ↥(pairs G X Y P Q)) : ↥X × ↥Y :=
  (⟨e.val.1,(mem_product.mp (mem_filter.mp e.property).1).1⟩,
    ⟨e.val.2,(mem_product.mp (mem_filter.mp e.property).1).2⟩)

noncomputable def sideRows (X : Finset V) (k : ℕ) (z : C → V) (U : R → C → ℚ) :
    R → ↥X × Fin k → ℚ :=
  fun r q => combine k z U r (q.1.val,q.2)

theorem Repeated.separate (h : Repeated G X P z U k) (g : Repeated G Y Q w W l)
    (e : (pairs G X Y P Q) × Fin k × Fin l) :
    Separated (fun v : (pairs G X Y P Q) × Fin k × Fin l => ((toSides v.1).1,v.2.1))
      (fun v => ((toSides v.1).2,v.2.2)) (sideRows X k z U) (sideRows Y l w W) e := by
  obtain ⟨_,p,q,px,qy,⟨hx,xp,hy,yq,_⟩,L,D,hL,hD,cut⟩ := mem_filter.mp e.1.property
  obtain ⟨a,ax,ha⟩ := h.unit hx xp px e.2.1
  obtain ⟨b,by',hb⟩ := g.unit hy yq qy e.2.2
  refine ⟨a,b,fun u => L u.1.val,fun v => D v.1.val,ax,by',hL,hD,?_⟩
  intro f ne ua wb
  obtain ⟨_,_,_,_,_,⟨hu,_,hv,_,uv⟩,_⟩ := mem_filter.mp f.1.property
  obtain ⟨pu,iu⟩ := ha _ hu f.2.1 ua
  obtain ⟨qv,jv⟩ := hb _ hv f.2.2 wb
  refine cut (u := f.1.val.1) (v := f.1.val.2) ⟨hu,pu,hv,qv,uv⟩ ?_
  by_contra! eq
  exact ne (Prod.ext (Subtype.ext (Prod.ext eq.1 eq.2)) (Prod.ext (iu eq.1) (jv eq.2)))

theorem Repeated.count (h : Repeated G X P z U k) (g : Repeated G Y Q w W l) :
    (pairs G X Y P Q).card * (k*l) ≤
      X.card * k * Fintype.card S + Y.card * l * Fintype.card R := by
  have raw := TraceFit.count _ _ _ _ (h.separate g)
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using raw

theorem Repeated.same (h : Repeated G X P z U k) (g : Repeated G Y Q w W k)
    (hk : 0 < k) (same : Fintype.card R = Fintype.card S) :
    (pairs G X Y P Q).card * k ≤ (X.card + Y.card) * Fintype.card R := by
  have raw := h.count g
  rw [← same] at raw
  apply le_of_mul_le_mul_right _ hk
  linarith only [raw]

end Erdos917.TraceFit
