import Erdos917.ProfileSumExpense
import Erdos917.ProfilePathScale

/-!
# One set of fixed vertices for every eligible core
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem Parts.weaken_margin (p : Parts G A B C O q θ r) (le : h ≤ r) :
    Parts G A B C O q θ h := by
  have cmp : A.card*(1+q)+(h:ℝ) ≤ A.card*(1+q)+r :=
    add_le_add_right (Nat.cast_le.mpr le) _
  exact ⟨p.pos,p.q0,p.le,p.far,p.side,p.other,p.distinct,p.left,p.middle,p.right,p.cover,
    fun a => cmp.trans_lt (p.rows a),fun b => cmp.trans_lt (p.columns b),
    fun c => cmp.trans_lt (p.centers c)⟩

variable [Fintype V]

/-- The exceptional set and the error budget are chosen before
the independent sets or the degree margin are specified. -/
structure AllCores (G : SimpleGraph V) (R : Finset V) (η : ℝ) (d : ℕ) : Prop where
  cost : (Fintype.card V:ℝ) - R.card ≤ η * Fintype.card V
  test : ∀ {A B C O : Finset V} {q θ : ℝ} {r : ℕ},
    Parts G A B C O q θ r → θ ≤ 1-θ → A ⊆ R → B ∪ C ⊆ R →
    η * Fintype.card V ≤ r → Tested G A B C O R q θ r d

theorem PathScale.every_core (h : PathScale η (Fintype.card V) k s)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (small : 30*(μ:ℝ) ≤ (η^4/1024)^4 * Fintype.card V) :
    ∃ R : Finset V, AllCores G R η (2*(exceptions G G.Adj k).card+4*s) := by
  obtain ⟨F,book⟩ := choose_book G (5*k+1)
  obtain ⟨R,keep,loss⟩ := stable_exists G (5*k+1) s F
  have p := h.pos
  have few := matching_exceptions crit low (by positivity) h.kl small
  refine ⟨R,?_,?_⟩
  · have le := h.loss loss
    rw [Nat.cast_sub (card_le_univ R)] at le
    exact le
  intro A B C O q θ r parts half ra rt room
  have m := h.first_margin room
  obtain ⟨smallD,budget⟩ := h.errors room few
  have cost : B.card+C.card ≤ Fintype.card V := by
    rw [← card_union_of_disjoint parts.shore_disjoint]
    exact card_le_univ _
  exact ⟨parts,crit,half,ra,rt,((parts.weaken_margin m).ready crit le_rfl book keep).enlarge m,
    smallD,lt_of_lt_of_le (Nat.succ_pos _) m,(Nat.mul_le_mul_left _ cost).trans budget⟩

theorem all_cores (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (pos : 0 < η) (small : η ≤ 1) (many : 1024 ≤ η^4*Fintype.card V)
    (matchCost : 30*(μ:ℝ) ≤ (η^4/1024)^4 * Fintype.card V) :
    ∃ R : Finset V, ∃ d : ℕ, AllCores G R η d := by
  obtain ⟨k,s,h⟩ := path_scale pos small many
  obtain ⟨R,t⟩ := h.every_core crit low matchCost
  exact ⟨R,_,t⟩

theorem AllCores.total (t : AllCores G R η d)
    (parts : Parts G A B C O q θ r) (half : θ ≤ 1-θ)
    (ra : A ⊆ R) (rt : B ∪ C ⊆ R) (room : η * Fintype.card V ≤ r)
    (ok : Affordable G A B C q θ r α) :
    (fund G A O α:ℝ) ≤ (∑ p ∈ O, expense G A B C q p) + η*Fintype.card V*α := by
  have sub : O \ R ⊆ (univ : Finset V) \ R := by
    intro p hp
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hp).2⟩
  have le : ((O \ R).card:ℝ) ≤ (univ \ R).card := Nat.cast_le.mpr (card_le_card sub)
  rw [card_remove (subset_univ R),card_univ] at le
  exact ((t.test parts half ra rt room).fund_le ok).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le.trans t.cost) (Nat.cast_nonneg _)) _)

theorem AllCores.total_full (t : AllCores G R η d)
    (parts : Parts G A B C O q θ r) (half : θ ≤ 1-θ)
    (ra : A ⊆ R) (rt : B ∪ C ⊆ R) (room : η * Fintype.card V ≤ r)
    (low : vacancies G B C + 2*r*((B.card:ℝ)+C.card) ≤ (A.card:ℝ)^2*q)
    (cap : (α:ℝ) ≤ A.card*θ) :
    (fund G A O α:ℝ) ≤ (∑ p ∈ O, expense G A B C q p) + η*Fintype.card V*α :=
  t.total parts half ra rt room (affordable_full low cap parts.far)

end Erdos917.Profile
