import Erdos917.RegionLight

/-!
# Bounding edges on which many triangles use a light second edge
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

noncomputable def overlap (G : SimpleGraph V) (T : Finset V) (b : ℕ) (x y : V) :=
  (light G T b x ∩ nbr G T y).card

theorem tally_overlap (G : SimpleGraph V) (T : Finset V) (b : ℕ) (x y : V) :
    overlap G T b x y = tally (light G T b x) (fun z => G.Adj y z) := by
  unfold overlap tally
  congr 1
  ext z
  have a : z ∈ light G T b x → z ∈ T :=
    fun m => (mem_nbr.mp (mem_light.mp m).1).1
  rw [mem_inter,mem_nbr,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2.symm⟩,fun h => ⟨h.1,a h.1,h.2.symm⟩⟩

theorem sum_overlap (G : SimpleGraph V) (T : Finset V) (b : ℕ) (x : V) :
    (∑ y ∈ nbr G T x, overlap G T b x y) ≤ T.card * (3*b) := by
  let R (y z : V) := G.Adj y z
  have count (z : V) (zm : z ∈ light G T b x) :
      tally (nbr G T x) (fun y => R y z) ≤ 3*b := by
    apply le_trans _ (mem_light.mp zm).2
    apply card_le_card
    intro y m
    obtain ⟨ym,adj⟩ := mem_filter.mp m
    exact mem_meet.mpr ⟨(mem_nbr.mp ym).1,(mem_nbr.mp ym).2,adj⟩
  calc
    _ = ∑ y ∈ nbr G T x, tally (light G T b x) (R y) :=
      sum_congr rfl fun _ _ => tally_overlap _ _ _ _ _
    _ = _ := tally_flip _ _ _
    _ ≤ ∑ _ ∈ light G T b x, 3*b := sum_le_sum count
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card ((light_sub _ _ _ _).trans (nbr_sub _ _ _)))

def ThickError (G : SimpleGraph V) (T : Finset V) (b c : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ c < overlap G T b x y

theorem error_row (G : SimpleGraph V) (T : Finset V) (b c : ℕ) (x : V) :
    tally T (ThickError G T b c x) * c ≤ T.card * (3*b) := by
  apply le_trans _ (sum_overlap G T b x)
  apply le_trans _ (tally_mark _ _ c)
  apply Nat.mul_le_mul_right
  rw [tally_filter,tally_filter]
  apply card_le_card
  intro y m
  obtain ⟨yt,adj,bad⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_nbr.mpr ⟨yt,adj.symm⟩,bad⟩

noncomputable def steady (G : SimpleGraph V) (T : Finset V) (b c : ℕ) :=
  T.filter fun y => tally T (fun x => ThickError G T b c x y) ≤ c

theorem mem_steady : y ∈ steady G T b c ↔
    y ∈ T ∧ tally T (fun x => ThickError G T b c x y) ≤ c := mem_filter

theorem steady_sub (G : SimpleGraph V) (T : Finset V) (b c : ℕ) :
    steady G T b c ⊆ T := filter_subset _ _

theorem steady_loss (G : SimpleGraph V) (T : Finset V) (b c : ℕ) :
    (T.card - (steady G T b c).card)*c*c ≤ T.card*T.card*(3*b) := by
  let f := fun y => tally T (fun x => ThickError G T b c x y)
  have le : T.card - (steady G T b c).card ≤ tally T (fun y => c < f y) := by
    have e := tally_split T (fun y => c < f y)
    have eq : tally T (fun y => ¬c < f y) = (steady G T b c).card := by
      unfold tally steady
      congr 1
      ext y
      simp [f]
    omega
  apply (Nat.mul_le_mul_right c ((Nat.mul_le_mul_right c le).trans (tally_mark T f c))).trans
  unfold f
  rw [← tally_flip T T (ThickError G T b c),sum_mul]
  have h := sum_le_sum (s := T) (fun x _ => error_row G T b c x)
  simpa only [sum_const,smul_eq_mul,mul_assoc] using h

end Erdos917.Region
