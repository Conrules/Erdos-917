import Erdos917.RegionTwin

/-!
# Normalizing every regular edge with two different principal pairs
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

variable {P Q : Finset (Fin 5)}

theorem rename_dye (p : Tints G x f r P) (q : Tints G y f r Q)
    (proper : ProperOff G x y f) (same : f y = f x)
    (size : P.card = 2) (other : Q.card = 2)
    (share : ∃ i, i ∈ P ∧ i ∈ Q) (dist : P ≠ Q) :
    ∃ F, Dye G x y r F := by
  obtain ⟨l,lp,lq⟩ := share
  obtain ⟨j,jl,hp⟩ := pair_other lp size
  obtain ⟨i,il,hq⟩ := pair_other lq other
  have ij : i ≠ j := by
    rintro rfl
    exact dist (hp.trans hq.symm)
  have dj : f x ≠ j := fun e => p.avoid (by rw [hp,e]; simp)
  have di : f x ≠ i := fun e => q.avoid (by rw [hq,same,e]; simp)
  have dl : f x ≠ l := fun e => p.avoid (e.symm ▸ lp)
  obtain ⟨π,inj,d4,i0,j1,l2⟩ := four_names di dj dl ij il jl
  rw [hp] at p
  rw [hq] at q
  refine ⟨π ∘ f,fun _ _ e a => proper e (inj a),d4,
    (congrArg π same).trans d4,?_,?_⟩
  · simpa only [j1,l2] using p.rename inj
  · simpa only [i0,l2] using q.rename inj

theorem Deep.normalize [Fintype V] (h : Deep G S d)
    (crit : EdgeCritical G 5) (xm : x ∈ S) (ym : y ∈ S)
    (xy : G.Adj x y) (dp : 0 < d) (small : r ≤ d) (cut : 5*k+1 ≤ r)
    (a : ¬Exceptional G G.Adj k x y) (e : ¬Exceptional G G.Adj k y x)
    (diff : ¬Twin G r x y) : ∃ f, Dye G x y r f := by
  obtain ⟨f,proper⟩ := colorable_delete_iff.mp (crit.erase xy)
  have same := (proper.conflict crit.obstructed).symm
  have p := regular_tints crit xy proper a cut
  have q := regular_tints crit xy.symm proper.flip e cut
  apply rename_dye p q proper same (h.two_colors p xm small dp proper same)
    (h.two_colors q ym small dp proper.flip same.symm) (h.overlap p q xm ym small dp)
  intro eq
  exact diff ⟨xy,f,_,proper,same,p,eq.symm ▸ q⟩

theorem Dye.few (p : Dye G x y r f) (S : Finset V) :
    tally S (fun z => ¬Test G x y f z) ≤ 2*r := by
  let A := (nbr G S x).filter fun z => f z ∉ ({1,2}:Finset (Fin 5))
  let B := (nbr G S y).filter fun z => f z ∉ ({0,2}:Finset (Fin 5))
  have a := tint_loss p.left (U := S) (Subset.refl _)
  have e := tint_loss p.right (U := S) (Subset.refl _)
  rw [tally_filter] at a e
  rw [two_mul,tally_filter]
  apply le_trans _ ((card_union_le A B).trans (Nat.add_le_add a e))
  apply card_le_card
  intro z zm
  obtain ⟨zs,miss⟩ := mem_filter.mp zm
  by_contra no
  refine miss fun _ _ => ⟨fun zx => ?_,fun zy => ?_⟩
  · by_contra ne
    exact no (mem_union_left _ (mem_filter.mpr
      ⟨mem_nbr.mpr ⟨zs,zx⟩,by simpa only [mem_insert,mem_singleton] using ne⟩))
  · by_contra ne
    exact no (mem_union_right _ (mem_filter.mpr
      ⟨mem_nbr.mpr ⟨zs,zy⟩,by simpa only [mem_insert,mem_singleton] using ne⟩))

end Erdos917.Region
