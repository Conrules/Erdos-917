import Erdos917.ProfilePaths

/-!
# A choice of the first vertex with few edges to a specified neighborhood
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d : ℕ} {q θ β δ E : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

/-- A single contact suffices for membership. -/
noncomputable def reach (G : SimpleGraph V) (B Q : Finset V) :=
  B.filter fun u => ∃ z ∈ Q, G.Adj u z

theorem reach_iff : u ∈ reach G B Q ↔ u ∈ B ∧ ∃ z ∈ Q, G.Adj u z := mem_filter

theorem reach_sub : reach G B Q ⊆ B := filter_subset _ _

theorem reach_hits (h : y ∈ Q) : hits G B y ⊆ reach G B Q :=
  fun _ m => reach_iff.mpr ⟨hits_sub m,y,h,(hits_iff.mp m).2⟩

theorem Guard.reach_excludes (g : Guard G A B C O R q β r d p a) :
    reach G B (hits G C p) ⊆ B \ hits G B p := by
  intro u m
  obtain ⟨ub,z,zm,uz⟩ := reach_iff.mp m
  exact mem_sdiff.mpr ⟨ub,fun up => g.no_pair up zm uz⟩

theorem Guard.path_sum (g : Guard G A B C O R q β r d p a)
    (budget : d*C.card ≤ r*r*r) (um : u ∈ reach G B (hits G C p)) :
    (∑ y ∈ starts G B p a, (hits G (hits G C y) u).card) ≤ (starts G B p a).card*(2*r) := by
  obtain ⟨ub,z,zm,uz⟩ := reach_iff.mp um
  let D := longStarts G B C r p a u
  let S := starts G B p a
  have a₁ : D.card * C.card ≤ r*r := by
    apply Nat.le_of_mul_le_mul_right _ g.pos
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (g.long_starts zm ub uz)).trans budget
  have step (y : V) (_ : y ∈ S) :
      (hits G (hits G C y) u).card ≤ r + if Linked G C r y u then C.card else 0 := by
    split
    · have sub : hits G (hits G C y) u ⊆ C := hits_sub.trans hits_sub
      exact (card_le_card sub).trans (Nat.le_add_left _ _)
    · next bad =>
      rw [add_zero,← hits_pair]
      exact le_of_not_gt bad
  apply le_trans (sum_le_sum step)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul]
  change S.card*r+D.card*C.card ≤ S.card*(2*r)
  have h : r ≤ S.card := g.start_count.le
  rw [two_mul,mul_add]
  exact Nat.add_le_add_left (a₁.trans (Nat.mul_le_mul_right _ h)) _

theorem Guard.sparse_start (g : Guard G A B C O R q β r d p a)
    (budget : d*C.card ≤ r*r*r) :
    ∃ y ∈ hits G B p, between G (reach G B (hits G C p)) (hits G C y) ≤
      ((reach G B (hits G C p)).card:ℝ) * (2*r) := by
  let S := starts G B p a
  let X := reach G B (hits G C p)
  have total : (∑ y ∈ S, ∑ u ∈ X, (hits G (hits G C y) u).card) ≤
      ∑ _ ∈ S, X.card * (2*r) := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun u hu => g.path_sum budget hu) ?_
    rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have sn : S.Nonempty := card_pos.mp (g.pos.trans g.start_count)
  by_contra! no
  apply not_lt_of_ge total
  apply sum_lt_sum_of_nonempty sn
  intro y ym
  have t := no y (mem_inter.mp ym).1
  unfold between at t
  exact_mod_cast t

end Erdos917.Profile
