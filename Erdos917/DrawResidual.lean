import Erdos917.DrawThreshold

/-!
# Conflict sets from private witnesses on the opposite shore
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {C d : ℝ}


noncomputable def eligible (G : SimpleGraph V) (X Y : Finset V)
    (P : V → V → Prop) (x : V) : Finset V :=
  if x ∈ X then Y.filter (Remaining G X Y P x) else ∅

noncomputable def clashes (G : SimpleGraph V) (Y : Finset V) (x z : V) : Finset V :=
  if x = z then ∅ else Y.filter (SolePair G Y x z)

omit [Fintype V] in
theorem clash_limit (right : TraceBound G Y k) (x z : V) :
    ((clashes G Y x z).card:ℝ) ≤ k := by
  unfold clashes
  split
  · simp
  exact Nat.cast_le.mpr (sole_pair_bound right x z)

omit [Fintype V] in
theorem eligible_mem {x y : V} (h : y ∈ eligible G X Y P x) :
    x ∈ X ∧ y ∈ Y ∧ Remaining G X Y P x y := by
  unfold eligible at h
  split at h
  · exact ⟨by assumption,mem_filter.mp h⟩
  simp at h

theorem residual_length (G : SimpleGraph V) (X Y : Finset V) (P : V → V → Prop) :
    length (eligible G X Y P) = Avoiding.count X Y (Remaining G X Y P) := by
  unfold length Avoiding.count
  simp_rw [sum_boole]
  have eq : ∀ x, ((eligible G X Y P x).card:ℝ) =
      if x ∈ X then ((Y.filter (Remaining G X Y P x)).card:ℝ) else 0 := by
    intro x
    by_cases h : x ∈ X <;> simp [eligible,h]
  simp_rw [eq]
  rw [← sum_filter]
  simp

theorem private_samples {I : Type*} [Fintype I] (left : Residual G X P m) (Y : Finset V) (i₀ : I) :
    Capacity (eligible G X Y P) (clashes G Y) I m := by
  intro f b
  let N := eligible G X Y P
  let A := tests N (clashes G Y) f
  let T := chosen (core N f) A b
  have valid (x : V) (hx : x ∈ T) (i : I) :
      x ∈ X ∧ f i ∈ Y ∧ Remaining G X Y P x (f i) := by
    obtain ⟨mem,_⟩ := mem_filter.mp hx
    exact eligible_mem ((mem_filter.mp mem).2 i)
  apply Nat.cast_le.mpr
  refine left T (fun x hx => (valid x hx i₀).1) ?_
  intro x hx
  obtain ⟨_,_,i,none⟩ := mem_filter.mp hx
  obtain ⟨_,_,p,off,q,cert⟩ := valid x hx i
  refine ⟨p,off,cert.1.2.1.symm,?_⟩
  intro z hz zp
  obtain ⟨sub,keep,_⟩ := mem_filter.mp hz
  obtain ⟨mem,y,_,_,_,h⟩ := valid z hz i
  rcases no_rectangle cert mem h.1.2.2.2.2 zp with eq|only
  · exact eq.symm
  by_contra ne
  have c : f i ∈ clashes G Y x z := by
    rw [clashes,if_neg (Ne.symm ne)]
    exact mem_filter.mpr ⟨y,only⟩
  have u := none z (mem_filter.mpr ⟨sub,c⟩)
  simp [keep] at u

theorem residual (left : Residual G X P m) (right : TraceBound G Y k)
    (n : 0 < Fintype.card V) (w : Window (Fintype.card V) d m k C t) :
    Avoiding.count X Y (Remaining G X Y P) < d*(Fintype.card V:ℝ)^2 := by
  have ht := window_time w
  rw [← residual_length]
  exact obstruction n w (fun x => by simp [clashes]) (clash_limit right)
    (private_samples left Y (⟨0,by omega⟩ : Fin t))

end Erdos917.Draw
