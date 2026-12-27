import Erdos917.LinkCaps
import Erdos917.LinkAbundance

/-!
# Two of the three links force large induced matchings outside any forbidden set
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {m k t : ℕ}

def Secure (G : SimpleGraph V) (S : Finset V) (t m : ℕ) : Prop :=
  ∀ B : Finset V, B.card ≤ t → ∃ i, m < i ∧ Anchored (without G B) S i

theorem blocked_of_not_secure (h : ¬ Secure G S t m) (bound : Cap G S k) :
    Blocked G S t m k := by
  unfold Secure at h
  push Not at h
  obtain ⟨B,few,small⟩ := h
  exact ⟨B,few,fun i p => le_of_not_gt fun gt => small i gt p,bound.mono sdiff_subset⟩

theorem Secure.mono (h : Secure G S t m) (sub : S ⊆ T) : Secure G T t m := by
  intro B hb
  obtain ⟨i,big,f,g,ind,mem⟩ := h B hb
  exact ⟨i,big,f,g,ind,fun j => sub (mem j)⟩

theorem Secure.matching (h : Secure G S t m) {B : Finset V} (few : B.card ≤ t) :
    ∃ i, m < i ∧ ∃ f g : Fin i → V, InducedMatching G f g ∧
      (∀ j, f j ∈ S) ∧ ∀ j, f j ∉ B ∧ g j ∉ B := by
  obtain ⟨i,large,f,g,p,mem⟩ := h B few
  obtain ⟨ind,off⟩ := matching_restrict.mp p
  exact ⟨i,large,f,g,ind,mem,off⟩

variable [Fintype V] {F : SimpleGraph V} {v a b : V} {w : ℝ}

theorem secure_or (crit : EdgeCritical G 5) (le : F ≤ G) (va : F.Adj v a) (vb : F.Adj v b)
    (big : ¬ LightPair G (link F v a) (link F v b) t w)
    (bound : MatchingBound G k) (fit : 169*(m:ℝ)*(1+k) ≤ w) :
    Secure G (link F v a) t m ∨ Secure G (link F v b) t m := by
  by_contra! bad
  have h := mixed_large crit le va vb big
    (blocked_of_not_secure bad.1 (cap_of_global bound _))
    (blocked_of_not_secure bad.2 (cap_of_global bound _))
  exact not_lt.mpr fit (h.elim id id)

def Two {D : Type*} (P : D → Prop) (x y z : D) : Prop :=
  P x ∧ P y ∨ P y ∧ P z ∨ P z ∧ P x

theorem two_secure (crit : EdgeCritical G 5) (le : F ≤ G)
    (va : F.Adj v a) (ab : F.Adj a b) (bv : F.Adj b v)
    (h : Resistant G F t w v a b)
    (bound : MatchingBound G k) (fit : 169*(m:ℝ)*(1+k) ≤ w) :
    Two (fun S => Secure G S t m) (link F v a) (link F a b) (link F b v) := by
  have ha := secure_or crit le va.symm ab h.2.1 bound fit
  have hb := secure_or crit le ab.symm bv h.2.2 bound fit
  have hv := secure_or crit le bv.symm va h.1 bound fit
  rw [link_symm F a v] at ha
  rw [link_symm F b a] at hb
  rw [link_symm F v b] at hv
  unfold Two
  tauto

end Erdos917.Avoiding
