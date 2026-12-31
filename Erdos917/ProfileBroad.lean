import Erdos917.ProfileDensePaths

/-!
# Large intersections at either endpoint force few paths
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem Probe.linked_bound (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p)
    (link : ∀ b ∈ B, Linked G C r b y) : (hits G A p ∩ hits G A y).card ≤ r := by
  by_contra! many
  have sub : ({p,y,z,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.in_B (hits_sub ym),s.swap.in_B (hits_sub zm)]
  obtain ⟨x,xm,u,um,_,test⟩ := s.many_columns sub (four_size _ _ _ _)
    (inter_subset_left.trans hits_sub) many hits_sub
    (lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg r))
      (s.parts.flip.BC_degree (hits_sub zm)))
  exact s.no_linked_test ym zm um (link u (hits_sub um))
    (mem_inter.mp xm).1 (mem_inter.mp xm).2 test

theorem Probe.direct (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p) (e : Numerous G B C r y z) :
    ((hits G A p ∩ hits G A y).card:ℝ) ≤ A.card*β := by
  by_contra! high
  have sub : ({p,y,z,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.in_B (hits_sub ym),s.swap.in_B (hits_sub zm)]
  let H := hits G A p ∩ hits G A y
  obtain ⟨u,um,x,xm,test⟩ := s.test_B.sample_col sub (four_size _ _ _ _) s.small
    ((filter_subset _ _).trans hits_sub) e.many
    (fun b => H ∩ hits G A b) (fun b bm => by
      refine ⟨inter_subset_right,?_⟩
      have a := meet_size (U := H) (W := hits G A b)
        (inter_subset_left.trans hits_sub) hits_sub
      have low : (r:ℝ) < (H ∩ hits G A b).card := by
        change A.card*β < (H.card:ℝ) at high
        linarith only [high,a,s.parts.BA_degree (hits_sub (mem_filter.mp bm).1)]
      exact_mod_cast low)
  obtain ⟨xp,xy⟩ := mem_inter.mp (mem_inter.mp xm).1
  exact s.no_linked_test ym zm (mem_filter.mp um).1 (mem_filter.mp um).2 xp xy test

theorem Parts.join_three (s : Parts G A B C O q β r) (yb : y ∈ B) (ub : u ∈ B)
    (sparse : ((hits G C y ∩ hits G C u).card:ℝ) ≤ A.card*q)
    (h : U ⊆ A) (high : A.card*β < (U.card:ℝ)) :
    r < ((U ∩ hits G A y) ∩ hits G A u).card := by
  have a := meet_size (U := hits G C y) (W := hits G C u) hits_sub hits_sub
  have b := meet_size (U := U) (W := hits G A y) h hits_sub
  have c := meet_size (U := U ∩ hits G A y) (W := hits G A u)
    (inter_subset_left.trans h) hits_sub
  have low : (r:ℝ) < ((U ∩ hits G A y) ∩ hits G A u).card := by
    linarith only [sparse,high,a,b,c,s.deg_B yb,s.deg_B ub,s.other,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast low

/-- The same bound uses the parameter β of B even though the intersection
being estimated is at the C endpoint. -/
theorem Probe.opposite (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p) (e : Numerous G B C r y z) :
    ((hits G A p ∩ hits G A z).card:ℝ) ≤ A.card*β := by
  by_contra! high
  have sub : ({p,y,z,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.in_B (hits_sub ym),s.swap.in_B (hits_sub zm)]
  let H := hits G A p ∩ hits G A z
  have many : r < H.card := by
    have low : (r:ℝ) < (hits G A p ∩ hits G A z).card := by
      linarith only [s.parts.BA_degree (hits_sub ym),high,hits_le G A y]
    exact_mod_cast low
  obtain ⟨u,um,x,xm,test⟩ := s.test_B.sample_col sub (four_size _ _ _ _) s.small
    ((filter_subset _ _).trans hits_sub) e.many
    (fun b => (H ∩ hits G A y) ∩ hits G A b) (fun b bm => by
      obtain ⟨ub,bz⟩ := hits_iff.mp (mem_filter.mp bm).1
      exact ⟨inter_subset_right,s.parts.join_three (hits_sub ym) ub
        (s.pair_columns pr ym zm ub bz many) (inter_subset_left.trans hits_sub) high⟩)
  obtain ⟨xh,xy⟩ := mem_inter.mp (mem_inter.mp xm).1
  exact s.no_linked_test ym zm (mem_filter.mp um).1 (mem_filter.mp um).2 (mem_inter.mp xh).1 xy test

end Erdos917.Profile
