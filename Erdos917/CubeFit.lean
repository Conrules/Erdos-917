import Erdos917.CubeKernel

/-!
# A block representation from sign labels with a band of omitted levels
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X : Finset V} {P : V → V → Prop}
  {A : Finset ℕ} {b t : ℕ}

theorem fit_of_rows {I : Type*} (S : Finset I)
    (U : I → V × Fin b → ℚ) (pos : 0 < b) (size : S.card ≤ b*t)
    (cert : ∀ p x, x ∈ X → G.Adj p x → P p x → ∀ i : Fin b,
      ∃ a : I → ℚ, (∑ s ∈ S, a s * U s (x,i)) ≠ 0 ∧
      ∀ z ∈ X, ∀ j, (∑ s ∈ S, a s * U s (z,j)) ≠ 0 →
        G.Adj p z ∧ (z = x → j = i)) :
    Fits G X P t := by
  let e := (Fintype.equivFin ↥S).symm
  refine ⟨b,Fintype.card ↥S,pos,by simpa using size,fun n => U (e n).val,?_⟩
  intro p x hx px ok i
  obtain ⟨a,ne,supp⟩ := cert p x hx px ok i
  let r (v : V × Fin b) := ∑ s ∈ S, a s * U s v
  have ev (v : V × Fin b) :
      value (fun n => U (e n).val) (fun n => a (e n).val / r (x,i)) v =
        r v / r (x,i) := by
    let f (s : I) := a s * U s v
    unfold value
    simp only [div_mul_eq_mul_div,← sum_div]
    congr 1
    exact (e.sum_comp (fun n => f n.val)).trans (sum_attach S f)
  refine ⟨fun n => a (e n).val / r (x,i), (ev _).trans (div_self ne),?_⟩
  intro z hz j hn
  apply supp z hz j
  intro h
  exact hn ((ev _).trans (by rw [show r (z,j) = 0 from h,zero_div]))

def Labels (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop)
    (σ : V × Fin b → D → ℚ) (k : ℕ) : Prop :=
  ∀ p x, x ∈ X → G.Adj p x → P p x → ∀ i : Fin b, Signs (σ (x,i)) ∧
    ∀ z ∈ X, ∀ j, ¬ (G.Adj p z ∧ (z = x → j = i)) → Away k (σ (x,i)) (σ (z,j))

theorem fit (σ : V × Fin b → D → ℚ) (pos : 0 < b) (levels : A.card < Fintype.card D)
    (size : (tail D A).card ≤ b*t) (h : Labels G X P σ A.card) :
    Fits G X P t := by
  obtain ⟨f,hf,hit⟩ := interpolate (A:=A) (D:=D) (fun n => (-1:ℚ)^n)
  refine fit_of_rows (tail D A) (fun s v => char (σ v) s) pos size ?_
  intro p x hx px ok i
  obtain ⟨hu,hv⟩ := h p x hx px ok i
  refine ⟨row f (σ (x,i)),?_,?_⟩
  · rw [diagonal hit hf levels hu]
    positivity
  intro z hz j hn
  by_contra bad
  exact hn (off hit hf (hv z hz j bad))


end Erdos917.TraceFit.Cube
