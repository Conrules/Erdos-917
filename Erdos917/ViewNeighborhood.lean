import Erdos917.ViewFloor
import Erdos917.RestShore
import Erdos917.Cheapest

/-!
# Applying a minimum-sum triangle in a whole neighborhood

The two other shores may first pay for both endpoints of their
internal matchings. The same reference price is then used on
the entire class seeing only the chosen center.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V}
    {m i q l j r : ℕ} {d p k w v : ℝ}

theorem AnchorTriple.view_count (t : AnchorTriple F a b c) :
    ((singleView F a b c).card : ℝ)+(Erdos917.shore F b c a).card+(Erdos917.shore F c a b).card =
      (Fintype.card V+2 : ℝ)-cost F 4 a-(common3 F a b c).card := by
  rw [singleView_count,t.rotate.shore_size,t.rotate.rotate.shore_size,overlap_symm F c a,
    common3_rotate F b c a,common3_rotate F a b c]
  linarith only [t.overlap_count]

theorem Cheapest.view_price (h : Cheapest F a b c)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (s : ShoreData G F b (Erdos917.shore F b c a) m i q)
    (z : ShoreData G F c (Erdos917.shore F c a b) l j r)
    (db : d ≤ cost F 4 b) (dc : d ≤ cost F 4 c)
    (wb : w = pairPrice F b c a ∨ w = pairPrice F b a c)
    (vc : v = pairPrice F c a b ∨ v = pairPrice F c b a)
    (p : ℝ) (hk : 0 ≤ k) (top : k ≤ 2) :
    let X := singleView F a b c
    let E := extraCost F (Erdos917.shore F b c a) (cost F 4 b) - m*w
    let R := extraCost F (Erdos917.shore F c a b) (cost F 4 c) - l*v
    let A := (Fintype.card V+2 : ℝ)-cost F 4 a-(common3 F a b c).card-2*m-2*l-d
    ∀ y : ℝ, y ≤ A → 0 ≤ 4*k*(extraCost F X p+k*(E+R)-X.card*(d-p))+
      ((X.card : ℝ)-k*y)^2 := by
  intro X E R A y hy
  have bmin := h.rotate.shore t.rotate
  have cmin := h.rotate.rotate.shore t.rotate.rotate
  obtain ⟨I,si,ci,ei⟩ := s.rest_price t.rotate crit pair le bmin wb
  obtain ⟨J,sj,cj,ej⟩ := z.rest_price t.rotate.rotate crit pair le cmin vc
  have both : Disjoint (Erdos917.shore F b c a) (Erdos917.shore F c a b) := by
    simp only [Finset.disjoint_left,mem_shore]
    tauto
  have ex : Disjoint X (Erdos917.shore F b c a ∪ Erdos917.shore F c a b) := by
    simp only [X,Finset.disjoint_left,mem_union,mem_singleView,mem_shore]
    tauto
  have see (z : V) (hz : z ∈ X ∪ (I ∪ J)) : F.Adj a z := by
    rcases mem_union.mp hz with hx | rest
    · exact (mem_singleView.mp hx).1
    rcases mem_union.mp rest with hi | hj
    · exact ((mem_shore F).mp (si hi)).2.2.2
    exact ((mem_shore F).mp (sj hj)).2.2.1
  have adj (x : V) (hx : x ∈ X) (u : V) (hu : u ∈ X ∪ (I ∪ J)) (xu : F.Adj x u) :
      cost F 4 b+cost F 4 c ≤ cost F 4 x+cost F 4 u := by
    have tri : AnchorTriple F a x u := ⟨(mem_singleView.mp hx).1,see u hu,xu⟩
    linarith only [h a x u tri]
  have fits : y ≤ (X.card : ℝ)+I.card+J.card-d := by
    unfold A at hy
    unfold X
    linarith only [hy,t.view_count,ci,cj]
  have bound := Cheap.reserve F X I J (p := p) (fun _ hx => bmin _ (si hx))
    (fun _ hz => cmin _ (sj hz)) (both.mono si sj) (ex.mono_right
      (union_subset_union si sj)) adj db dc hk top fits
  have bill : extraCost F I (cost F 4 b)+extraCost F J (cost F 4 c) ≤ E+R := add_le_add ei ej
  linarith only [bound,mul_le_mul_of_nonneg_left bill (sq_nonneg k)]

end Erdos917