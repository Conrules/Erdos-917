import Erdos917.LinkRobust

/-!
# An upper bound criterion allowing exceptional triangles and independent witness sets
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v a b : V}
  {t : ℕ} {w ε δ : ℝ}

def Affordable (G : SimpleGraph V) (X Y : Finset V) (t : ℕ) (w : ℝ) : Prop :=
  ∃ m k r s, Blocked G X t m k ∧ Blocked G Y t r s ∧
    (m:ℝ)*(1+s) ≤ w ∧ (r:ℝ)*(1+k) ≤ w

theorem Affordable.light (crit : EdgeCritical G 5) (le : F ≤ G)
    (va : F.Adj v a) (vb : F.Adj v b)
    (h : Affordable G (link F v a) (link F v b) t (w/169)) :
    LightPair G (link F v a) (link F v b) t w := by
  obtain ⟨m,k,r,s,l,u,c,d⟩ := h
  by_contra bad
  rcases mixed_large crit le va vb bad l u with e | e <;> linarith only [c,d,e]

def Exceptional (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a b : V) : Prop :=
  ¬ Affordable G (link F v b) (link F v a) t w ∧
  ¬ Affordable G (link F a v) (link F a b) t w ∧
  ¬ Affordable G (link F b a) (link F b v) t w

noncomputable def exceptions (G F : SimpleGraph V) (t : ℕ) (w : ℝ) : ℝ :=
  triangleSum F (fun v a b => if Exceptional G F t w v a b then 1 else 0)

theorem exception_bound (crit : EdgeCritical G 5) (le : F ≤ G) (t : ℕ) (w : ℝ) :
    triangleSum F (survivors G F t w) ≤ exceptions G F t (w/169) := by
  refine sum_le_sum fun v _ => sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  have va := (mem_outNbr F).mp ha
  obtain ⟨vb,ab⟩ := mem_link.mp hb
  dsimp only [survivors]
  split
  · next h =>
    have ex : Exceptional G F t (w/169) v a b :=
      ⟨fun l => h.1 (l.light crit le vb va),fun l => h.2.1 (l.light crit le va.symm ab),
        fun l => h.2.2 (l.light crit le ab.symm vb.symm)⟩
    rw [if_pos ex]
  split <;> norm_num

theorem sparse_exceptions [DecidableRel F.Adj]
    (crit : EdgeCritical G 5) (le : F ≤ G)
    (he : 0 < ε) (eq : δ = (ε/18)^3/12)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V)
    (few : exceptions G F t (δ^2*Fintype.card V/169) < ε*(Fintype.card V:ℝ)^3) :
    (F.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  by_contra! dense
  exact not_le.mpr few ((surviving_many crit le he eq size budget dense).trans
    (exception_bound crit le _ _))

end Erdos917.Avoiding
