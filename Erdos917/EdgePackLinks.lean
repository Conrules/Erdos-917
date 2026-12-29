import Erdos917.EdgePackFees

/-!
# The packing condition in each robust pair of links
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


def Active (G : SimpleGraph V) (X Y : Finset V) (x p : V) : Prop :=
  x ∈ X ∧ ∃ y ∈ Y, ∃ q, Cert G X Y p q x y

theorem active_offers (ok : Crossing.Available G X Y) :
    Offers G X Y (Active G X Y) := by
  intro x hx y hy e
  obtain ⟨p,q,b⟩ := ok x hx y hy e
  exact ⟨p,q,⟨hx,y,hy,q,b⟩,b⟩

theorem Packed.mono {l : ℕ} {B : V → V → Prop} (p : Packed G A m l Z)
    (sub : ∀ x y, A x y → B x y) : Packed G B m l Z := by
  induction p with
  | empty => exact .empty
  | add _ mat ok ih => exact .add ih mat (fun i => ⟨sub _ _ (ok i).1,(ok i).2⟩)

variable [Fintype V] {F : SimpleGraph V} {δ u : ℝ} {h : ℕ}

structure Scale (n δ u : ℝ) (m k t : ℕ) : Prop where
  npos : 0 < n
  density : 0 < δ
  test : Draw.Pass n δ (30*m) (30*k)
  pos : 0 < u
  first : 4*(30*(k:ℝ))*u^t ≤ δ*n
  second : 4*(30*(k:ℝ))^(t+1)*u^t ≤ δ*n^t

/-- With a robust pair the same disjoint rectangle works for both shores,
and each side may prescribe its own set of admissible witnesses. -/
theorem both {S T : Finset V} (crit : EdgeCritical G 5) (le : F ≤ G)
    (mb : MatchingBound G k) (sc : Scale (Fintype.card V) δ u m k t)
    (large : ¬ Crossing.Small G F S T h δ)
    (xs : Trimmed S X h) (yt : Trimmed T Y h) :
    ∃ U ⊆ X, ∃ W ⊆ Y, Disjoint U W ∧ Crossing.Available G U W ∧
      (∀ A, Offers G U W A → ∃ l Z, Packed G A m l Z ∧
        δ*Fintype.card V*u < 4*((m:ℝ)+1)*l) ∧
      (∀ B, Offers G W U B → ∃ l Z, Packed G B m l Z ∧
        δ*Fintype.card V*u < 4*((m:ℝ)+1)*l) := by
  obtain ⟨U,ux,W,wy,dis,ok,d⟩ := Crossing.find_rectangle large xs yt
  have n : 0 < Fintype.card V := Nat.cast_pos.mp sc.npos
  have dense := d.trans_le (count_subgraph le U W)
  refine ⟨U,ux,W,wy,dis,ok,fun _ a => ?_,fun _ b => ?_⟩
  · exact many crit mb a sc.density dense n sc.test sc.pos sc.first sc.second
  rw [count_symm] at dense
  exact many crit mb b sc.density dense n sc.test sc.pos sc.first sc.second

def Strong (G : SimpleGraph V) (S : Finset V) (m h : ℕ) (δ u : ℝ) : Prop :=
  ∀ X, Trimmed S X h → ∃ l Z, Packed G (fun x _ => x ∈ X) m l Z ∧
    δ*Fintype.card V*u < 4*((m:ℝ)+1)*l

theorem strong_left {S T : Finset V} (crit : EdgeCritical G 5) (le : F ≤ G)
    (mb : MatchingBound G k) (sc : Scale (Fintype.card V) δ u m k t)
    (large : ¬ Crossing.Small G F S T h δ) : Strong G S m h δ u := by
  intro X xs
  obtain ⟨_,sub,_,_,_,ok,a,_⟩ := both crit le mb sc large xs ⟨Subset.refl _,by simp⟩
  obtain ⟨l,Z,pack,high⟩ := a _ (active_offers ok)
  exact ⟨l,Z,pack.mono fun _ _ e => sub e.1,high⟩

theorem all_three {v a b : V} (crit : EdgeCritical G 5) (le : F ≤ G)
    (mb : MatchingBound G k) (sc : Scale (Fintype.card V) δ u m k t)
    (r : Crossing.Resistant G F h δ v a b) :
    Strong G (link F v b) m h δ u ∧ Strong G (link F a v) m h δ u ∧
      Strong G (link F b a) m h δ u :=
  ⟨strong_left crit le mb sc r.1,strong_left crit le mb sc r.2.1,
    strong_left crit le mb sc r.2.2⟩

end Erdos917.EdgePack
