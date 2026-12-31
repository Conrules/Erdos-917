import Erdos917.BudgetShore

/-!
# Testing degrees only at vertices of the two independent sets
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}

/-- The degree threshold for the other end of a cut. The vertices in
the cover pay at rate one, even at lower rates on the free rows. -/
def Window (G : SimpleGraph V) (A U W : Finset V) (d r i : ℕ) : Prop :=
  Light G A W d 1 (allowanceAt d r (A \ U).card i)

theorem window_value {k : ℕ} (rate : r ≤ d) (hk : k ≤ i) :
    allowanceAt d r k i = d*k + r*(i-k) := by
  have add : d*k = r*k + (d-r)*k := by rw [← Nat.add_mul,Nat.add_sub_of_le rate]
  have eq : r*(i-k)+r*k = r*i := by rw [← Nat.mul_add,Nat.sub_add_cancel hk]
  unfold allowanceAt
  omega

theorem window_peak {k t e : ℕ} (rate : r ≤ d) (half : d ≤ 2*r)
    (hd : 0 < d) (hk : k < i) (small : d*t < 1*allowanceAt d r k i)
    (upper : e ≤ t+k+1) :
    d*e + 2 ≤ 2*1*allowanceAt d r k i + d := by
  have pos : 0 < r*(i-k) := Nat.mul_pos (by omega) (by omega)
  have big := Nat.mul_le_mul_left d upper
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at big
  rw [window_value rate hk.le] at small ⊢
  omega

theorem Guard.restrict (h : Guard G A B p q x y) (sub : W ⊆ B) :
    Guard G A W p q x y :=
  fun u hu up ux v hv => h u hu up ux v (sub hv)

theorem almost_unique (only : ∀ v ∈ W, G.Adj v q → v ≠ y → ¬G.Adj x v) :
    degreeOn G B q ≤ lackIn G B x + (B \ W).card + 1 := by
  let M := B.filter fun t => ¬G.Adj x t
  have sub : (B.filter fun z => G.Adj z q) ⊆ M ∪ (B \ W) ∪ {y} := by
    intro z hz
    obtain ⟨zb,zq⟩ := mem_filter.mp hz
    by_cases eq : z = y
    · exact mem_union_right _ (mem_singleton.mpr eq)
    apply mem_union_left
    by_cases zw : z ∈ W
    · exact mem_union_left _ (mem_filter.mpr ⟨zb,only z zw zq eq⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨zb,zw⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [card_singleton]
  exact Nat.add_le_add_right (card_union_le _ _) _

theorem window_low
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r) (more : (A \ U).card < i)
    (la : Window G A U W d r i) (hy : y ∈ W)
    (only : ∀ u ∈ U, G.Adj u p → u ≠ x → ¬G.Adj y u) :
    Low G A p d 1 (allowanceAt d r (A \ U).card i) :=
  window_peak rate half hd more (la _ hy) (almost_unique only)

end Erdos917.Budget
