import Erdos917.ProfileOverlap
import Erdos917.ProfileNames

/-!
# Orienting a common color and the two remaining principal colors
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ q θ β w : ℝ}
  {P Q : Finset (Fin 5)} {k : ℕ} {i j d l : Fin 5}

theorem pair_other (hi : i ∈ P) (size : P.card = 2) :
    ∃ j, j ≠ i ∧ P = {j,i} := by
  obtain ⟨v,vp,vi⟩ := exists_mem_notMem_of_card_lt_card (s := {i}) (t := P)
    (by rw [size,card_singleton]; decide)
  have ne : v ≠ i := fun he => vi (mem_singleton.mpr he)
  exact ⟨v,ne,pair_of_two vp hi ne size.le⟩

theorem Tints.rename (t : Tints G x f r {i,l}) {π : Fin 5 → Fin 5}
    (inj : Function.Injective π) : Tints G x (π ∘ f) r {π i,π l} := by
  refine ⟨(card_insert_le _ _).trans (by simp),?_,?_⟩
  · simpa only [Function.comp_apply,mem_insert,mem_singleton,inj.eq_iff] using t.avoid
  · intro T
    simpa only [Function.comp_apply,mem_insert,mem_singleton,inj.eq_iff] using t.rare T

theorem Parts.orient (p : Parts G A B C O q β r)
    (t : Tints G a.val f r P) (s : Tints G b.val f r Q)
    (h : ProperOff G a.val b.val f) (same : f b.val = f a.val) :
    ∃ F : V → Fin 5, ProperOff G a.val b.val F ∧ F a.val = 4 ∧
      Tints G a.val F r {1,2} ∧ Tints G b.val F r {0,2} := by
  obtain ⟨l,lp,lq⟩ := p.overlap t s
  obtain ⟨i,iq,ip⟩ := p.fresh s (fun v => (p.all_avoid t h same v).2)
  obtain ⟨j,jl,hp⟩ := pair_other lp (p.all_avoid t h same a).1
  have jp : j ∈ P := by rw [hp]; simp
  have il : i ≠ l := fun e => ip (e.symm ▸ lp)
  have ij : i ≠ j := fun e => ip (e.symm ▸ jp)
  have hq := pair_of_two iq lq il s.size
  have dl : f a.val ≠ l := fun e => t.avoid (e.symm ▸ lp)
  have dj : f a.val ≠ j := fun e => t.avoid (e.symm ▸ jp)
  have di : f a.val ≠ i := fun e => s.avoid ((same.trans e).symm ▸ iq)
  obtain ⟨π,inj,d4,i0,j1,l2⟩ := four_names di dj dl ij il jl
  rw [hp] at t
  rw [hq] at s
  refine ⟨π ∘ f,fun _ _ e a => h e (inj a),d4,?_,?_⟩
  · simpa only [j1,l2] using t.rename inj
  · simpa only [i0,l2] using s.rename inj

end Erdos917.Profile
