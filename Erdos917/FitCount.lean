import Erdos917.FitRows

/-!
# The cost of block representations counts dimensions per copy
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

open Avoiding

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {t u : ℕ}


theorem pairs_bound (h : Fits G X P t) (g : Fits G Y Q u) :
    (pairs G X Y P Q).card ≤ (t+u)*Fintype.card V := by
  obtain ⟨k,r,hk,hr,U,l⟩ := h
  obtain ⟨j,s,hj,hs,W,w⟩ := g
  have raw := TraceFit.count _ _ U W (lifted l w)
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at raw
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hk hj)
  calc
    _ ≤ _ := raw
    _ ≤ Fintype.card V * k * (j*u) + Fintype.card V * j * (k*t) := by gcongr
    _ = _ := by ring

omit [Fintype V] in
/-- Scalar representations give block size one. -/
theorem of_vectors (U : Fin t → V → ℚ)
    (rows : ∀ p x, x ∈ X → G.Adj p x → P p x →
      ∃ c, value U c x = 1 ∧ ∀ z ∈ X, value U c z ≠ 0 → G.Adj p z) :
    Fits G X P t := by
  refine ⟨1,t,by decide,by simp,fun j z => U j z.1,?_⟩
  intro p x hx px ok i
  obtain ⟨c,one,off⟩ := rows p x hx px ok
  exact ⟨c,one,fun z hz j v => ⟨off z hz v,fun _ => Subsingleton.elim _ _⟩⟩

omit [Fintype V] in
theorem of_list (B X : Finset V) (G : SimpleGraph V) (small : B.card ≤ t) :
    Fits G X (fun p _ => p ∈ B) t := by
  let e : B ↪ Fin t := (Fintype.equivFin B).toEmbedding.trans
    (Fin.castLEEmb (by rwa [Fintype.card_coe]))
  let U (j : Fin t) (x : V) : ℚ := if ∃ p : B, e p = j ∧ G.Adj p.val x then 1 else 0
  apply of_vectors U
  intro p x _ px pb
  let q : B := ⟨p,pb⟩
  have unit (u : V) : value U (fun i => if i = e q then 1 else 0) u = U (e q) u := by
    simp only [value,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq']
  refine ⟨fun i => if i = e q then 1 else 0,?_,?_⟩
  · have h : ∃ z : B, e z = e q ∧ G.Adj z.val x := ⟨q,rfl,px⟩
    rw [unit]
    exact if_pos h
  · intro z _ nz
    by_contra bad
    have h : ¬ ∃ w : B, e w = e q ∧ G.Adj w.val z := by
      rintro ⟨w,eq,adj⟩
      rw [e.injective eq] at adj
      exact bad adj
    exact nz ((unit z).trans (if_neg h))

end Erdos917.TraceFit
