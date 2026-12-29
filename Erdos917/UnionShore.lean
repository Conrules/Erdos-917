import Erdos917.UnionClass
import Erdos917.UnionSelect

/-!
# A common-neighborhood cap and a private matching on the same shore

The price w may use either of the two opposite anchors. The bound
for triangles through b can come from any uniform triangle estimate.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Accounts

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {w P r L H : ℝ}

theorem ShoreData.union_price (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (cap : CenterLimit G F P) (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (allow : w = pairPrice F a b c ∨ w = pairPrice F a c b)
    (other : ∀ x ∈ singleView F b c a, L ≤ cost F 4 x) (ord : L ≤ cost F 4 a)
    (budget : extraCost F (singleView F b c a) L ≤ H)
    (price : ∀ x y, AnchorTriple F b x y → r+cost F 4 a+L ≤ cost F 4 x+cost F 4 y) :
    let h := ((shore F a b c).card : ℝ)-q-m-(overlap F a b+5 : ℝ)
    let D := 0.2*(Fintype.card V+2 : ℝ)+P+(shore F a b c).card+
      (singleView F b c a).card-2*m-cost F 4 a-L
    let R := extraCost F (shore F a b c) (cost F 4 a)-m*w+H
    ∀ d k j l : ℝ, d ≤ D → 0 ≤ k → 0 ≤ j → 0 ≤ l →
      0 ≤ j*(4*k*(1+k)*R+(h+k*(r-d))^2-4*k*h*r)+k*(l-j*r-h)^2 := by
  intro h D R d k j l hd hk hj hl
  obtain ⟨Z,subZ,_,payZ⟩ := s.rest_price t crit pair le floor allow
  have pos : 0 ≤ R := add_nonneg
    ((sum_nonneg fun z hz => sub_nonneg.mpr (floor _ (subZ hz))).trans payZ)
    ((sum_nonneg fun z hz => sub_nonneg.mpr (other z hz)).trans budget)
  refine union_tangent pos ?_ hk hj hl
  intro big hr
  obtain ⟨I,U,T,X,E,p,stable,small,batch,sub,targets,dest,keep,_,nU,costU⟩ :=
    s.select_price t crit pair le floor allow big
  let B := singleView F b c a
  have inc := small.trans stable.sub
  have sep : Disjoint (shore F a b c) B := by
    simp only [B,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have see (z : V) (hz : z ∈ U ∪ B) : F.Adj b z := by
    rcases mem_union.mp hz with hu | hb
    · exact ((mem_shore F).mp (inc hu)).2.2.1
    exact (mem_singleView.mp hb).1
  refine pair_union_pay cap targets dest (batch.inj.mono sub) (fun x hx => batch.edge x (sub hx))
    (sep.mono_left inc) (fun x hx y hy xy => stable.ind x (small hx) y (small hy) (le xy))
    (fun z hz => floor z (inc hz)) other ord (add_le_add costU budget) keep ?_ ?_ big hr
  · unfold D at hd
    linarith only [hd,nU]
  intro x hx y hy xy
  exact price x y ⟨see x hx,see y hy,xy⟩

end Erdos917
