import Erdos917.ReuseBound

/-!
# An edge filter for induced matchings in the original graph
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


/-- The filter only restricts which edges can be chosen. All other
adjacencies are still tested in G when checking inducedness. -/
def Cap (G : SimpleGraph V) (A : V → V → Prop) (m : ℕ) : Prop :=
  ∀ i : ℕ, ∀ f g : Fin i → V, InducedMatching G f g → (∀ j, A (f j) (g j)) → i ≤ m

theorem Cap.card {D : Type*} [Fintype D] {f g : D → V} (cap : Cap G A m)
    (mat : InducedMatching G f g) (ok : ∀ j, A (f j) (g j)) :
    Fintype.card D ≤ m := by
  let e := (Fintype.equivFin D).symm
  exact cap _ (f ∘ e) (g ∘ e)
    ⟨fun i j => mat.left _ _,fun i j => mat.right _ _,
      fun i j => (mat.cross _ _).trans e.injective.eq_iff⟩ (fun i => ok (e i))

theorem Cap.residual (crit : EdgeCritical G 5) (cap : Cap G A m) (X : Finset V) :
    Residual G X (fun p x => ¬ A x p) (30*m) := by
  obtain ⟨c⟩ := crit.colorable
  intro S _ priv
  choose g hg using fun u : S => priv u.val u.property
  let f (u : S) := u.val
  have cross (u v : S) : G.Adj (f u) (g v) ↔ u = v :=
    ⟨fun e => Subtype.ext ((hg v).2.2 u.val u.property e),
      fun h => h.symm ▸ (hg v).2.1⟩
  let T (i j : Fin 6) := univ.filter fun u : S => c (f u) = i ∧ c (g u) = j
  have cell (i j : Fin 6) : (T i j).card ≤ if i = j then 0 else m := by
    have same (u : T i j) : c (f u.val) = i ∧ c (g u.val) = j :=
      (mem_filter.mp u.property).2
    split
    · next h =>
      apply Nat.le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨a,b⟩ := same ⟨u,hu⟩
      exact c.valid ((cross u u).mpr rfl) (a.trans (h.trans b.symm))
    · rw [← Fintype.card_coe]
      apply cap.card (f:=fun u : T i j => f u.val) (g:=fun u => g u.val)
      · exact ⟨fun u v adj => c.valid adj ((same u).1.trans (same v).1.symm),
          fun u v adj => c.valid adj ((same u).2.trans (same v).2.symm),
          fun u v => (cross _ _).trans Subtype.val_injective.eq_iff⟩
      exact fun u => not_not.mp (hg u.val).1
  have all : ∑ i, ∑ j, (T i j).card = S.card := by
    have hx (i j : Fin 6) : (T i j).card =
        ∑ u : S, if c (f u) = i then (if c (g u) = j then 1 else 0) else 0 := by
      simp only [T,← ite_and,sum_boole,Nat.cast_id]
    simp_rw [hx]
    conv_lhs =>
      enter [2,i]
      rw [sum_comm]
    rw [sum_comm]
    simp
  rw [← all]
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => cell i j).trans
  have row (i : Fin 6) : (∑ j : Fin 6, if i = j then 0 else m) = 5*m := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have e (j : Fin 6) (hj : j ∈ univ.erase i) :
        (if i = j then 0 else m) = m := if_neg (mem_erase.mp hj).1.symm
    rw [sum_congr rfl e,sum_const,card_erase_of_mem (mem_univ i)]
    simp
  simp only [row,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

end Erdos917.EdgePack
