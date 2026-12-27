import Erdos917.UniformEdgeCost
import Erdos917.CoupledTrim

/-!
# A simultaneous approximation for original and retained edges

Removing all incidences of the exceptional set preserves the
two omitted colors on the remaining edges. Every original edge
with at least one retained common neighbor now satisfies the
common-neighborhood estimate.
-/

namespace Erdos917
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G F H : SimpleGraph V}

theorem Coupled.restrict (h : Coupled G F) (sub : H ≤ F) : Coupled G H := by
  have low (x : V) (l : TwoOn G (F.neighborSet x)) : TwoOn G (H.neighborSet x) :=
    l.mono fun _ e => sub e
  constructor
  · intro x
    rcases h.narrow x with l | high
    · exact Or.inl (low x l)
    right
    intro y e f hf full
    apply high y (sub e) f hf
    intro d hd
    obtain ⟨p,hp,r⟩ := full d hd
    exact ⟨p,sub hp,r⟩
  intro x y e hx hy f hf
  obtain ⟨i,j,ne,hi,hj⟩ := h.different x y (sub e)
    (fun l => hx (low x l)) (fun l => hy (low y l)) f hf
  exact ⟨i,j,ne,⟨hi.1,fun p hp => hi.2 p (sub hp)⟩,hj.1,fun p hp => hj.2 p (sub hp)⟩

variable [Fintype V]

structure Screened (G F : SimpleGraph V) : Prop extends Coupled G F where
  le : F ≤ G
  safe : ∀ x y, G.Adj x y → (link F x y).Nonempty → ¬ Deficit 10000 G x y

theorem screenedApproximation {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V}, EdgeCritical G 5 →
        ∃ F : SimpleGraph V, Screened G F ∧
          ((arcs G).card : ℝ) ≤ (arcs F).card + ε * Fintype.card V ^ 2 := by
  obtain ⟨N,keep⟩ := coupledApproximation (half_pos he)
  obtain ⟨M,few⟩ := few_incident 10000 (show 0 < ε/4 by positivity)
  refine ⟨max N M,?_⟩
  intro V _ big G crit
  obtain ⟨F,le,pair,cnt⟩ := keep ((le_max_left _ _).trans big) crit
  have size := few ((le_max_right _ _).trans big) crit
  let R := incident G 10000 ×ˢ (univ : Finset V)
  let H := suppress F R
  have sub : H ≤ F := suppress_le F R
  refine ⟨H,⟨pair.restrict sub,sub.trans le,?_⟩,?_⟩
  · intro x y e hit bad
    obtain ⟨z,hz⟩ := hit
    have adj : H.Adj x z := (mem_link.mp hz).1
    have mem : x ∈ incident G 10000 := mem_filter.mpr ⟨mem_univ _,y,e,bad⟩
    exact adj.2.1 (mem_product.mpr ⟨mem,mem_univ _⟩)
  have raw := arcs_suppress F R
  rw [show R.card = (incident G 10000).card * Fintype.card V by
    simp only [R,card_product,card_univ]] at raw
  have loss : ((arcs F).card : ℝ) ≤ (arcs H).card +
      2 * ((incident G 10000).card * (Fintype.card V : ℝ)) := by exact_mod_cast raw
  linarith only [loss,cnt,mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (Fintype.card V))]

end Erdos917
