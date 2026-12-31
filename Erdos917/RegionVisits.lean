import Erdos917.RegionCircuit
import Erdos917.RegionSteady

/-!
# Bounding the number of positions in an odd circuit
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {l : ℕ} {p : ℕ → V}

noncomputable def traces (G : SimpleGraph V) (l : ℕ) (p : ℕ → V) (x : V) :=
  tally (range l) (fun i => G.Adj x (p i))

theorem sum_visits (G : SimpleGraph V) (l : ℕ) (p : ℕ → V) (S : Finset V) :
    (∑ x ∈ S, traces G l p x) = ∑ i ∈ range l, (nbr G S (p i)).card := by
  unfold traces
  rw [tally_flip S (range l) (fun x i => G.Adj x (p i))]
  apply sum_congr rfl
  intro i _
  exact tally_filter S (fun x => G.Adj x (p i))

theorem Circuit.sum_le (a : Circuit G S l p) (long : 5 ≤ l) :
    (∑ i ∈ range l, (nbr G S (p i)).card) ≤ S.card*2 := by
  rw [← sum_visits]
  apply le_trans _ (show (∑ _ ∈ S, 2:ℕ) ≤ S.card*2 by simp)
  apply sum_le_sum
  intro x xm
  unfold traces
  rw [tally_filter]
  exact a.visits long x xm

theorem Circuit.one_missed (a : Circuit G S l p) (high : l ≤ traces G l p x + 1) :
    ∃ z ∈ points l p, ∀ u ∈ points l p, u ≠ z → G.Adj x u := by
  let F := (range l).filter fun i => ¬ G.Adj x (p i)
  have one : F.card ≤ 1 := by
    have cnt := tally_split (range l) (fun i => G.Adj x (p i))
    rw [card_range,tally_filter (range l) (fun i => ¬ G.Adj x (p i))] at cnt
    change traces G l p x + F.card = l at cnt
    omega
  by_cases h : F.Nonempty
  · obtain ⟨i,m⟩ := h
    refine ⟨p i,mem_image_of_mem _ (mem_filter.mp m).1,?_⟩
    intro u um ne
    by_contra no
    obtain ⟨j,jl,rfl⟩ := mem_image.mp um
    have jm : j ∈ F := mem_filter.mpr ⟨jl,no⟩
    exact ne (congrArg p (card_le_one.mp one j jm i m))
  · refine ⟨p 0,a.on (Nat.zero_le _),?_⟩
    intro u um _
    obtain ⟨i,m,rfl⟩ := mem_image.mp um
    by_contra no
    exact h ⟨i,mem_filter.mpr ⟨m,no⟩⟩

theorem Cut.steady_degree (h : Cut G U A T L r b d)
    (s : Scale U.card b c d) (xm : x ∈ steady G T b c) :
    17*d ≤ (nbr G (steady G T b c) x).card := by
  have := h.rest_degree (mem_steady.mp xm).1
  have := trim_nbr G x (steady_sub G T b c)
  have := s.trim G (card_le_card h.rest)
  have := s.second
  omega

theorem Cut.circuit_bound (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (a : Circuit G (steady G T b c) l p) : l*d ≤ U.card := by
  by_cases long : 5 ≤ l
  · have eq := (sum_le_sum (s := range l)
      (fun i _ => h.steady_degree s (a.member i))).trans (a.sum_le long)
    rw [sum_const,card_range,smul_eq_mul] at eq
    linarith only [eq,card_le_card ((steady_sub G T b c).trans h.rest)]
  · have lt : l ≤ 4 := by omega
    obtain ⟨x,m⟩ := h.live
    have := h.zone.deep.many m
    have := nbr_le G U x
    have := Nat.mul_le_mul_right d lt
    omega

theorem Cut.circuit_cost (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (a : Circuit G (steady G T b c) l p) : l*c ≤ d := by
  apply Nat.le_of_mul_le_mul_right _ s.dp
  linarith only [Nat.mul_le_mul_right c (h.circuit_bound s a),s.room]

end Erdos917.Region
