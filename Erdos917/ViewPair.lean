import Erdos917.ViewMarked
import Erdos917.ViewNeighborhood
import Erdos917.RestShore
import Erdos917.Cheapest

/-!
# A one-position discount in both other shores of a cheapest triangle
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V}
    {m i q l j r : ℕ} {d p k w v : ℝ}

theorem Cheapest.discounted_price (h : Cheapest F a b c)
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
    let A := (Fintype.card V+2 : ℝ)-cost F 4 a-(common3 F a b c).card-m-l-d
    ∀ y : ℝ, y ≤ A → 0 ≤ 4*k*(extraCost F X p+k*(E+R)-X.card*(d-p))+
      ((X.card : ℝ)-k*y)^2 := by
  intro X E R A y hy
  have bmin := h.rotate.shore t.rotate
  have cmin := h.rotate.rotate.shore t.rotate.rotate
  obtain ⟨I',si,_,ei⟩ := s.rest_price t.rotate crit pair le bmin wb
  obtain ⟨J',sj,_,ej⟩ := z.rest_price t.rotate.rotate crit pair le cmin vc
  let I := Erdos917.shore F b c a
  let J := Erdos917.shore F c a b
  have non : 0 ≤ E+R := add_nonneg
    (le_trans (sum_nonneg fun z hz => sub_nonneg.mpr (bmin z (si hz))) ei)
    (le_trans (sum_nonneg fun z hz => sub_nonneg.mpr (cmin z (sj hz))) ej)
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
    · exact ((mem_shore F).mp hi).2.2.2
    exact ((mem_shore F).mp hj).2.2.1
  have adj (x : V) (hx : x ∈ X) (u : V) (hu : u ∈ X ∪ (I ∪ J)) (xu : F.Adj x u) :
      cost F 4 b+cost F 4 c ≤ cost F 4 x+cost F 4 u := by
    have tri : AnchorTriple F a x u := ⟨(mem_singleView.mp hx).1,see u hu,xu⟩
    linarith only [h a x u tri]
  have first (x) (hx : x ∈ X) (r : ℝ) (hr : 0 ≤ r) (eq : r+cost F 4 x = d) :
      (((I.filter (F.Adj x)).card:ℝ)-m)*r ≤ E := by
    have view : AnchorTriple F b a c := ⟨t.ab.symm,t.bc,t.ac⟩
    have one (z) (hz : z ∈ I) (xz : F.Adj x z) : r ≤ cost F 4 z-cost F 4 b := by
      linarith only [adj x hx z (mem_union_right _ (mem_union_left _ hz)) xz,dc,eq]
    change _ ≤ extraCost F (Erdos917.shore F b c a) (cost F 4 b) - m*w
    unfold I at one ⊢
    rw [shore_swap F b c a] at s bmin one ⊢
    exact s.discounted view crit pair le bmin (mem_singleView.mp hx).1 hr (eq.le.trans dc) one wb.symm
  have second (x) (hx : x ∈ X) (r : ℝ) (hr : 0 ≤ r) (eq : r+cost F 4 x = d) :
      (((J.filter (F.Adj x)).card:ℝ)-l)*r ≤ R := by
    refine z.discounted t.rotate.rotate crit pair le cmin (mem_singleView.mp hx).1 hr
      (eq.le.trans db) ?_ vc
    intro y hy xy
    linarith only [adj x hx y (mem_union_right _ (mem_union_right _ hy)) xy,db,eq]
  have fits : y ≤ (X.card : ℝ)+I.card+J.card-m-l-d := by
    unfold A at hy
    unfold X I J
    linarith only [hy,t.view_count]
  exact Cheap.discounted_reserve F X I J non first second both ex adj db dc hk top fits

end Erdos917
