import Erdos917.ProfileContactPlan
import Erdos917.ProfileColumnBridge

/-!
# The discount on exceptional rows preserves the external bridge certificate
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

open ColumnElim

noncomputable def planRequest (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (A D U R : Finset V) (Z : V → Finset V) (ν r : ℕ) (e : V × V) :=
  targetRequest G F D U (leaveOut G A U R Z e) (ν-discount G A U R Z e) r e

theorem plan_room {e : V × V} (high : 0 < planRequest G F A D U R Z ν r e)
    (cap : (ν:ℝ) ≤ A.card*q+r) :
    ((D \ leaveOut G A U R Z e).card:ℝ) +
      (reversedSet G F (U \ leaveOut G A U R Z e) e).card + discount G A U R Z e ≤
      A.card*q+(near G (D \ leaveOut G A U R Z e) e.1).card := by
  unfold planRequest targetRequest request at high
  have u : (D \ leaveOut G A U R Z e).card +
      (reversedSet G F (U \ leaveOut G A U R Z e) e).card + discount G A U R Z e + r ≤
      ν+(near G (D \ leaveOut G A U R Z e) e.1).card := by omega
  have d := Nat.cast_le (α := ℝ) |>.mpr u
  simp only [Nat.cast_add] at d
  linarith only [d,cap]

theorem Ballots.plan_mark (ballots : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (sub : W ⊆ B) (wx : W ⊆ X) (cr : C ⊆ R)
    (bd : B ⊆ D) (cover : D ⊆ X ∪ U)
    (cut : ContactPlan G A U R Z)
    {a : A} {b : W} (target : (a.val,b.val) ∈ T)
    (adj : G.Adj a.val b.val)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (cap : (ν:ℝ) ≤ A.card*q+r)
    (high : 0 < planRequest G F A D U R Z ν r (a.val,b.val)) :
    Subrect G A (D \ (leaveOut G A U R Z (a.val,b.val))) A W O r (r+(reversedSet G F (U \ (leaveOut G A U R Z (a.val,b.val))) (a.val,b.val)).card) b a := by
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
  have dv := e.loss_degree a.property (wx b.property) color cover (leaveOut G A U R Z (a.val,b.val)) hv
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
    · have low := cut.internal p cr bd h (a.val,b.val) vb
      have room := plan_room high cap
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

end Erdos917.Profile
