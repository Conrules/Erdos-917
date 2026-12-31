import Erdos917.MissSeven

/-!
# A lower bound on the number and the missing degrees of terminal vertices
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

theorem FourFrame.terminal_floors (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) :
    Fintype.card V + 2 * (missesThreeOfFour F v).card + 3 * (terminals G F v).card ≤
        (∑ i, lack F (v i)) ∧
    2 * Fintype.card V + (missesThreeOfFour F v).card + 2 * (terminals G F v).card ≤
        (∑ i, lack F (v i)) + (univ.filter fun p => (labels F v p).card = 1).card := by
  have h (p : V) :
      1 + 2 * (if (labels F v p).card = 3 then 1 else 0 : ℕ) +
          3 * (if 10 ≤ stopCount G F v p then 1 else 0) ≤ (labels F v p).card ∧
      2 + (if (labels F v p).card = 3 then 1 else 0 : ℕ) +
          2 * (if 10 ≤ stopCount G F v p then 1 else 0) ≤
          (labels F v p).card + (if (labels F v p).card = 1 then 1 else 0) := by
    by_cases u : 10 ≤ stopCount G F v p
    · simp [r.hidden_all crit pair le all u,u]
    rw [if_neg u]
    have := card_pos.mpr (r.no_blank crit pair le all p)
    split_ifs <;> omega
  have one := sum_le_sum (s:=univ) fun p _ => (h p).1
  have two := sum_le_sum (s:=univ) fun p _ => (h p).2
  unfold missesThreeOfFour terminals
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,
    label_total,← card_filter] at one two
  constructor <;> omega

theorem terminal_mass (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) :
    5 * Fintype.card V ≤ 3 * (∑ i, lack F (v i)) + (terminals G F v).card + 16 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have lo := (r.terminal_floors crit pair le all).1
  have hi := terminal_seven_cost crit pair le clique
  omega

theorem terminal_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (clique : ∀ a b, a ≠ b → F.Adj (v a) (v b)) (hz : z ∈ terminals G F v) :
    9 * Fintype.card V ≤ 5 * (∑ i, lack F (v i)) + lack F z + 28 := by
  have all (k) : Center F v k := clique k
  have r := frame_of_two (fun a b h => le (clique a b h)) (all 0) (all 1) (by decide)
  have lo := (r.terminal_floors crit pair le all).2
  have h := r.terminal_missing crit pair le all (mem_terminals.mp hz)
  have hi := terminal_seven_cost crit pair le clique
  omega

end Erdos917
