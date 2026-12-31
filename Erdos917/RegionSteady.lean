import Erdos917.RegionThin

/-!
# A uniform two-way estimate after a second small deletion
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

structure Scale (n b c d : ℕ) : Prop where
  pos : 0 < b
  first : b ≤ c
  second : c ≤ d
  total : n*n*(3*b) ≤ c*c*c
  budget : n*b ≤ c*c
  room : n*c ≤ d*d

variable {n : ℕ}

theorem Scale.cp (s : Scale n b c d) : 0 < c := s.pos.trans_le s.first

theorem Scale.dp (s : Scale n b c d) : 0 < d := s.cp.trans_le s.second

theorem Scale.trim (s : Scale n b c d) (G : SimpleGraph V) (size : T.card ≤ n) :
    T.card ≤ (steady G T b c).card + c := by
  have le := (steady_loss G T b c).trans
    ((Nat.mul_le_mul_right (3*b) (Nat.mul_le_mul size size)).trans s.total)
  have a := Nat.le_of_mul_le_mul_right le s.cp
  have z := Nat.le_of_mul_le_mul_right a s.cp
  omega

theorem Scale.error (s : Scale n b c d) (G : SimpleGraph V) (size : T.card ≤ n)
    (x : V) : tally T (ThickError G T b c x) ≤ 3*c := by
  apply Nat.le_of_mul_le_mul_right _ s.cp
  refine (error_row G T b c x).trans ((Nat.mul_le_mul_right _ size).trans ?_)
  linarith only [s.budget]

def Smooth (G : SimpleGraph V) (T : Finset V) (L : V → V → Prop)
    (b c : ℕ) (x y : V) : Prop :=
  L x y ∧ ¬ThickError G T b c x y ∧ ¬ThickError G T b c y x

theorem Smooth.flip (p : Smooth G T L b c x y) (h : Zone G U L r b d) :
    Smooth G T L b c y x :=
  ⟨h.symm _ _ p.1,p.2.2,p.2.1⟩

theorem Smooth.bound (p : Smooth G T L b c x y) (e : G.Adj x y) :
    (light G T b x ∩ nbr G T y).card ≤ c :=
  le_of_not_gt fun he => p.2.1 ⟨e,he⟩

theorem Cut.regular (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (m : x ∈ steady G T b c) :
    tally T (fun z => ¬Smooth G T L b c x z) ≤ 5*c := by
  obtain ⟨xt,few⟩ := mem_steady.mp m
  have bad : tally T (fun z => ¬L x z) ≤ b :=
    (tally_mono h.rest (fun _ _ a => a)).trans (h.zone.few x (h.rest xt))
  have le := tally_or T (ThickError G T b c x) (fun z => ThickError G T b c z x)
  apply le_trans _ (show b + (3*c+c) ≤ 5*c by have := s.first; omega)
  apply le_trans _ (Nat.add_le_add bad (le.trans (Nat.add_le_add
    (s.error G (card_le_card h.rest) x) few)))
  apply tally_cover
  intro z _ hz
  by_contra! v
  exact hz v

end Erdos917.Region
