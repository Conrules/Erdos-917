import Erdos917.RootedMutual
import Erdos917.BridgeCount

/-!
# Private neighbors outside a fixed exceptional set
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X S B : Finset V} {m : ℕ}

def Outside (G : SimpleGraph V) (B S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ p ∉ B, G.Adj x p ∧ ∀ z ∈ S, G.Adj z p → z = x

def Limit (G : SimpleGraph V) (B X : Finset V) (m : ℕ) : Prop :=
  ∀ S ⊆ X, Outside G B S → S.card ≤ m

theorem Limit.mono (h : Limit G B X m) (sub : S ⊆ X) : Limit G B S m :=
  fun _ s => h _ (s.trans sub)

theorem Limit.full (h : Limit G B X m) : TraceBound G X (m+B.card) := by
  intro T sub priv
  choose! f hf using priv
  let U := T.filter fun x => f x ∉ B
  have st : U ⊆ T := filter_subset _ _
  have ok : Outside G B U := by
    intro x hx
    obtain ⟨mem,off⟩ := mem_filter.mp hx
    exact ⟨f x,off,(hf x mem).1,fun _ hz => (hf x mem).2 _ (st hz)⟩
  have lo := h U (st.trans sub) ok
  have rest : (T \ U).card ≤ B.card := by
    have image : Set.MapsTo f (↑(T \ U)) B := by
      intro x hx
      obtain ⟨xt,xu⟩ := mem_sdiff.mp hx
      exact of_not_not fun out => xu (mem_filter.mpr ⟨xt,out⟩)
    have inj : Set.InjOn f (↑(T \ U)) := by
      intro x hx y hy eq
      have xt := (mem_sdiff.mp hx).1
      have yt := (mem_sdiff.mp hy).1
      apply (hf y yt).2 x xt
      rw [← eq]
      exact (hf x xt).1
    exact card_le_card_of_injOn f image inj
  have sz := card_sdiff_add_card_eq_card st
  omega

/-- Delete every incidence with B, retaining its vertices as isolates. -/
def without (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ B ∧ y ∉ B
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem of_matching (crit : EdgeCritical G 5) (h : MatchingBound (without G B) m)
    (off : ∀ x ∈ X, x ∉ B) : Limit G B X (30*m) := by
  have col : (without G B).Colorable 6 := by
    obtain ⟨c⟩ := crit.colorable
    exact ⟨Coloring.mk c (fun e => c.valid e.1)⟩
  intro T sub p
  apply h.privateBound col id id T
  intro x hx
  obtain ⟨q,b,xq,only⟩ := p x hx
  exact ⟨q,⟨xq,off _ (sub hx),b⟩,fun _ hz zq => only _ hz zq.1⟩

end Erdos917.Avoiding
