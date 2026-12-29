import Erdos917.ChainCost

/-!
# The anchor edges that still enforce a short implication
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l a b : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}


/-- A two-step implication ending in j can be interrupted only at the
two pairs {a,j} and {a,b}. -/
def ClearPair (a b j k l : Fin 4) : Prop :=
  k ≠ a ∧ l ≠ a ∨ (k ≠ j ∧ l ≠ j) ∧ (k ≠ b ∧ l ≠ b)

instance (a b j k l : Fin 4) : Decidable (ClearPair a b j k l) := by
  unfold ClearPair
  infer_instance

set_option maxHeartbeats 800000 in
/-- Among the six pairs at least one sees the binary vertex and
interrupts neither implication. -/
theorem clear_pair_exists : ∀ i j a b c d : Fin 4, i ≠ j → j ≠ a → b ≠ a → i ≠ c → d ≠ c →
    ∃ k l : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ ClearPair a b j k l ∧ ClearPair c d i k l := by
  decide +kernel

/-- A color is excluded at a vertex in all but two anchor deletions
with the indicated incidence pattern. -/
def Barred (G F : SimpleGraph V) (v : Fin 4 → V) (z : V) (j : Fin 4) : Prop :=
  ∃ a b, j ≠ a ∧ b ≠ a ∧ ∀ k l, k ≠ l → ClearPair a b j k l →
    ∀ f g, ListMap G F v k l f g → f z ≠ g j

omit [Fintype V] in
theorem FourFrame.barred_unique (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ k, Center F v k)
    (two : (labels F v z).card = 2) (hi : i ∈ labels F v z) (hj : j ∈ labels F v z)
    (u : Barred G F v z i) (w : Barred G F v z j) : i = j := by
  by_contra ne
  obtain ⟨a,b,ja,ba,ban⟩ := w
  obtain ⟨c,d,ic,dc,other⟩ := u
  obtain ⟨k,l,kl,ki,kj,one,more⟩ := clear_pair_exists i j a b c d ne ja ba ic dc
  obtain ⟨f,g,M⟩ := r.list_map crit pair le (all k) (all l) kl
  have lab := other_label hi hj ne two
  obtain ⟨h,mem,col⟩ := M.list z (nonanchor_of_two all two.ge) (Or.inl (label_hit lab ki kj))
  rw [lab,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact other _ _ kl more _ _ M col
  exact ban _ _ kl one _ _ M col
end Erdos917
