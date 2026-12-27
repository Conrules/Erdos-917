import Erdos917.CliqueReduction
import Erdos917.ChargedNeighbors

/-!
# A clique of maximum total weight among vertices with a degree requirement

A vertex may replace every nonneighbor in the clique at once.
The same calculation outside the designated set uses an upper
bound on the weight of every clique in the ambient set.
-/

namespace Erdos917.Demand
open Finset SimpleGraph Concentration
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {W H K : Finset V} {w : V → ℝ} {r : ℝ}

structure Peak (F : SimpleGraph V) (w : V → ℝ) (H K : Finset V) : Prop where
  sub : K ⊆ H
  clique : Complete F K
  best : ∀ T ⊆ H, Complete F T → ∑ z ∈ T, w z ≤ ∑ z ∈ K, w z

theorem peak_exists (F : SimpleGraph V) (w : V → ℝ) (H : Finset V) :
    ∃ K, Peak F w H K := by
  let sets := H.powerset.filter (Complete F)
  have ok (T : Finset V) : T ∈ sets ↔ T ⊆ H ∧ Complete F T := by
    simp only [sets,mem_filter,mem_powerset]
  have someSet : sets.Nonempty :=
    ⟨∅,(ok _).mpr ⟨empty_subset _,by simp [Complete]⟩⟩
  obtain ⟨K,hK,top⟩ := exists_max_image sets (fun T => ∑ z ∈ T, w z) someSet
  have hx := (ok K).mp hK
  exact ⟨K,hx.1,hx.2,fun T sub cl => top T ((ok T).mpr ⟨sub,cl⟩)⟩

theorem Peak.non (a : Peak F w H K) (x : V) (hx : x ∈ K) : 0 ≤ w x := by
  have sub : K.erase x ⊆ K := erase_subset x K
  have le := a.best (K.erase x) (sub.trans a.sub)
    (fun p hp q hq => a.clique p (sub hp) q (sub hq))
  linarith only [le,add_sum_erase K w hx]

theorem replace_bound (cl : Complete F K) (sub : K ⊆ W)
    (cap : ∀ T ⊆ W, Complete F T → ∑ p ∈ T, w p ≤ r)
    (z : V) (hz : z ∈ W) :
    w z + (∑ p ∈ K, if F.Adj p z then w p else 0) ≤ r := by
  let T := K.filter (fun p => F.Adj p z)
  have inc : T ⊆ K := filter_subset _ _
  have hit (p : V) (hp : p ∈ T) : F.Adj p z := (mem_filter.mp hp).2
  have fresh : z ∉ T := fun h => F.irrefl (hit z h)
  have clique : Complete F (insert z T) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | sx <;> rcases mem_insert.mp hy with rfl | sy
    · exact False.elim (ne rfl)
    · exact (hit _ sy).symm
    · exact hit _ sx
    · exact cl _ (inc sx) _ (inc sy) ne
  have h := cap _ (insert_subset hz (inc.trans sub)) clique
  rw [sum_insert fresh] at h
  rw [← sum_filter]
  exact h

theorem Peak.charge (a : Peak F w H K) (sub : H ⊆ W)
    (cap : ∀ T ⊆ W, Complete F T → ∑ p ∈ T, w p ≤ r)
    (z : V) (hz : z ∈ W) :
    (if z ∈ H then r - ∑ p ∈ K, w p else 0) +
      (∑ p ∈ K, if F.Adj p z then w p else 0) ≤ r - w z := by
  by_cases h : z ∈ H
  · rw [if_pos h]
    linarith only [replace_bound a.clique a.sub a.best z h]
  rw [if_neg h]
  linarith only [replace_bound a.clique (a.sub.trans sub) cap z hz]

theorem Peak.total (a : Peak F w H K) (sub : H ⊆ W)
    (cap : ∀ T ⊆ W, Complete F T → ∑ p ∈ T, w p ≤ r) :
    (H.card : ℝ)*(r - ∑ p ∈ K, w p) +
      (∑ p ∈ K, ((W.filter (F.Adj p)).card : ℝ)*w p) ≤
      ∑ z ∈ W, (r-w z) := by
  have h := sum_le_sum (a.charge sub cap)
  rw [sum_add_distrib,sum_members sub,sum_comm] at h
  simpa only [sum_flag] using h

end Erdos917.Demand
