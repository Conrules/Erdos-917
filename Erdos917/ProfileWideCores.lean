import Erdos917.ProfileWider

/-!
# A single retained set for all suitable cores and their long paths
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

variable [Fintype V] {η : ℝ} {μ : ℕ}

structure WideCores (G : SimpleGraph V) (R : Finset V) (η : ℝ) (d ℓ : ℕ) : Prop where
  cores : AllCores G R η d
  wide : ∀ {A B C O : Finset V} {q β : ℝ} {r : ℕ},
    Parts G A B C O q β r → η * Fintype.card V ≤ r → WideReady G A (B ∪ C) R r ℓ

theorem PathScale.wide_cores (a : PathScale η (Fintype.card V) k t)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (small : 30*(μ:ℝ) ≤ (η^4/1024)^4 * Fintype.card V)
    (num : (ℓ:ℝ)*η ≤ 1) :
    ∃ R : Finset V, WideCores G R η (2*(exceptions G G.Adj k).card+4*t) ℓ := by
  obtain ⟨F,book⟩ := choose_book G (5*k+1)
  obtain ⟨R,keep,loss⟩ := stable_exists G (5*k+1) t F
  have p := a.pos
  have few := matching_exceptions crit low (by positivity) a.kl small
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · have le := a.loss loss
    rw [Nat.cast_sub (card_le_univ R)] at le
    exact le
  · intro A B C O q β r parts half ra rt room
    have m := a.first_margin room
    obtain ⟨smallD,budget⟩ := a.errors room few
    have cost : B.card+C.card ≤ Fintype.card V := by
      rw [← card_union_of_disjoint parts.shore_disjoint]
      exact card_le_univ _
    exact ⟨parts,crit,half,ra,rt,((parts.weaken_margin m).ready crit le_rfl book keep).enlarge m,
      smallD,lt_of_lt_of_le (Nat.succ_pos _) m,(Nat.mul_le_mul_left _ cost).trans budget⟩
  · intro A B C O q β r parts room
    have m := a.first_margin room
    exact (parts.weaken_margin m).wider crit le_rfl book keep m (a.wider_errors room few num)

theorem wide_cores (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (pos : 0 < η) (small : η ≤ 1) (many : 1024 ≤ η^4*Fintype.card V)
    (matchCost : 30*(μ:ℝ) ≤ (η^4/1024)^4 * Fintype.card V) (num : (ℓ:ℝ)*η ≤ 1) :
    ∃ R : Finset V, ∃ d : ℕ, WideCores G R η d ℓ := by
  obtain ⟨k,t,a⟩ := path_scale pos small many
  obtain ⟨R,s⟩ := a.wide_cores crit low matchCost num
  exact ⟨R,_,s⟩

end Erdos917.Profile
