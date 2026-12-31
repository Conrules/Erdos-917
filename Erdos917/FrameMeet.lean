import Erdos917.MissShared

/-!
# A common anchor edge for two supported copies of a label
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

def OpenPair (i j a b k l : Fin 4) : Prop :=
  ClearPair a b j k l ∧ (k ≠ i ∧ k ≠ j ∨ l ≠ i ∧ l ≠ j)

instance (i j a b k l : Fin 4) : Decidable (OpenPair i j a b k l) := by
  unfold OpenPair
  infer_instance

set_option maxHeartbeats 800000 in
theorem open_pair_star : ∀ i j a b k : Fin 4, i ≠ j → j ≠ a → b ≠ a →
    ∃ l, k ≠ l ∧ OpenPair i j a b k l := by
  decide +kernel

set_option maxHeartbeats 3200000 in
theorem open_pair_meet : ∀ i j a b s c d : Fin 4,
    i ≠ j → j ≠ a → b ≠ a → i ≠ s → s ≠ c → d ≠ c →
    ∃ k l, k ≠ l ∧ OpenPair i j a b k l ∧ OpenPair i s c d k l := by
  decide +kernel


end Erdos917
