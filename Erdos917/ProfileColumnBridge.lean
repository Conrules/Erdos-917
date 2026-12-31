import Erdos917.ProfileColumnCut

/-!
# External witnesses after conditioning on the target column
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

open ColumnElim

theorem Ballots.column_bridge (ballots : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (sub : W ⊆ B) (wx : W ⊆ X) (wr : W ⊆ R) (cr : C ⊆ R)
    (bd : B ⊆ D) (cover : D ⊆ X ∪ U)
    (hp : 0 < η) (cut : ColumnCuts G A U F T ω η (2*δ/η) Z)
    {a : A} {b : W} (target : (a.val,b.val) ∈ T)
    (adj : G.Adj a.val b.val)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (room : ((D \ (Z b.val)).card:ℝ)+(reversedSet G F (U \ (Z b.val)) (a.val,b.val)).card ≤
      A.card*q+(near G (D \ (Z b.val)) a.val).card) :
    Subrect G A (D \ (Z b.val)) A W O r (r+(reversedSet G F (U \ (Z b.val)) (a.val,b.val)).card) b a := by
  let f := F a.val b.val
  have color : Dye G a.val b.val r f := ballots.color _ target
  have c := p.in_view crit a.property (sub b.property) color
  let b' : B := ⟨b.val,sub b.property⟩
  have s := p.layout (seen := bright G A B q θ) left right (fun _ hb => hb)
  have seen := c.avoids_zero (b := b') s vis
  have cols (v : V) (hv : v ∈ (W : Set V)) : f v ≠ 0 ∧ f v ≠ 2 :=
    ⟨seen v (mem_union_left _ (sub hv)),(e.first a.property (wx b.property) color).1 v (wx hv)⟩
  obtain ⟨u,v,hu,hv,edge,L,H',yes,no,agree⟩ :=
    c.proper.bridge crit.obstructed adj (U := (A : Set V)) a.property
      (W := (W : Set V)) b.property (s.separate b')
      (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) c.row cols
  have du := c.blocked_degree A b.val (i := 0) (by decide) c.first hu
  have dv := e.loss_degree a.property (wx b.property) color cover (Z b.val) hv
  obtain ⟨_,ua,_,vb,_⟩ := edge
  have outU : u ∈ O := by
    rcases p.cover u with h|h|h|h
    · exact False.elim (p.left u h a.val a.property ua)
    · exact False.elim (seen u (mem_union_left _ h) hu)
    · exact False.elim (seen u (mem_union_right _ h) hu)
    · exact h
  have outV : v ∈ O := by
    rcases p.cover v with h|h|h|h
    · exact False.elim ((c.row v h).1 hv)
    · exact False.elim (p.middle v h b.val (sub b.property) vb)
    · have low := ballots.column_internal e p wx wr cr hp cut bd h
        (hits_iff.mpr ⟨b.property,vb.symm⟩)
      have d' := Nat.cast_le (α := ℝ) |>.mpr dv
      simp only [Nat.cast_add] at d'
      exact False.elim (by linarith only [low,room,d'])
    · exact h
  refine ⟨⟨u,outU⟩,⟨v,outV⟩,fun w => L w.val,fun w => H' w.val,du,dv,
    near_iff.mpr ua.symm,near_iff.mpr vb.symm,near_iff.mpr adj,yes,no,?_⟩
  intro l hl w hw e ne
  have lu : G.Adj l.val u := near_iff.mp hl
  have wv : G.Adj w.val v := near_iff.mp hw
  apply agree (u := l.val) (v := w.val)
    ⟨l.property,lu.symm,w.property,wv.symm,near_iff.mp e⟩
  exact ne.imp (fun bad eq => bad (Subtype.ext eq)) (fun bad eq => bad (Subtype.ext eq))

theorem Ballots.column_mark (ballots : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (sub : W ⊆ B) (wx : W ⊆ X) (wr : W ⊆ R) (cr : C ⊆ R)
    (bd : B ⊆ D) (cover : D ⊆ X ∪ U)
    (hp : 0 < η) (cut : ColumnCuts G A U F T ω η (2*δ/η) Z)
    {a : A} {b : W} (target : (a.val,b.val) ∈ T)
    (adj : G.Adj a.val b.val)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (cap : (ν:ℝ) ≤ A.card*q+r)
    (high : 0 < targetRequest G F D U (Z b.val) ν r (a.val,b.val)) :
    Subrect G A (D \ (Z b.val)) A W O r (r+(reversedSet G F (U \ (Z b.val)) (a.val,b.val)).card) b a :=
  ballots.column_bridge e p crit sub wx wr cr bd cover hp cut target adj left right vis
    (positive_room high cap)

end Erdos917.Profile
