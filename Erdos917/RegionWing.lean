import Erdos917.RegionUnion

/-!
# The two diamonds of a spindle in a union of neighborhoods
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {a a' e e' t : V} {g : V → Fin 3}

def Local (G : SimpleGraph V) (W : Finset V) (t : V) : Prop :=
  ∀ x ∈ W, LocalThree G W x t

structure Wing (G : SimpleGraph V) (W : Finset V) (x u a a' : V) : Prop where
  xm : x ∈ W
  um : u ∈ W
  am : a ∈ W
  bm : a' ∈ W
  xa : G.Adj x a
  xb : G.Adj x a'
  ua : G.Adj u a
  ub : G.Adj u a'
  ab : G.Adj a a'

theorem Wing.turn (p : Wing G W x u a a') : Wing G W x u a' a :=
  ⟨p.xm,p.um,p.bm,p.am,p.xb,p.xa,p.ub,p.ua,p.ab.symm⟩

theorem three_force {i j k l : Fin 3} (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) : i = j := by omega

theorem Local.no_triangle (h : Local G W t) (xm : x ∈ W) (am : a ∈ W) (bm : a' ∈ W)
    (xa : G.Adj x a) (xb : G.Adj x a') (ab : G.Adj a a')
    (xt : G.Adj x t) (at' : G.Adj a t) (bt : G.Adj a' t) : False := by
  obtain ⟨g,ok⟩ := h x xm xt
  have xx := ok x (mem_insert_of_mem xm) (.inr xt)
  have tt := ok t (mem_insert_self _ _) (.inl xt.symm)
  have aa := ok a (mem_insert_of_mem am) (.inl xa.symm)
  have eq := three_force
    (xx _ (mem_insert_of_mem am) (.inl xa.symm) xa)
    (xx _ (mem_insert_of_mem bm) (.inl xb.symm) xb)
    (tt _ (mem_insert_of_mem am) (.inl xa.symm) at'.symm)
    (tt _ (mem_insert_of_mem bm) (.inl xb.symm) bt.symm)
    (aa _ (mem_insert_of_mem bm) (.inl xb.symm) ab)
  exact xx _ (mem_insert_self _ _) (.inl xt.symm) xt eq

theorem Wing.force (p : Wing G W x u a a') {z : V}
    (ok : ∀ i ∈ insert t W, G.Adj i z ∨ G.Adj i t →
      ∀ j ∈ insert t W, G.Adj j z ∨ G.Adj j t → G.Adj i j → g i ≠ g j)
    (nx : G.Adj x z ∨ G.Adj x t) (nu : G.Adj u z ∨ G.Adj u t)
    (na : G.Adj a z ∨ G.Adj a t) (nb : G.Adj a' z ∨ G.Adj a' t) :
    g x = g u := by
  have xx := ok _ (mem_insert_of_mem p.xm) nx
  have uu := ok _ (mem_insert_of_mem p.um) nu
  exact three_force (xx _ (mem_insert_of_mem p.am) na p.xa)
    (xx _ (mem_insert_of_mem p.bm) nb p.xb)
    (uu _ (mem_insert_of_mem p.am) na p.ua)
    (uu _ (mem_insert_of_mem p.bm) nb p.ub)
    (ok _ (mem_insert_of_mem p.am) na _ (mem_insert_of_mem p.bm) nb p.ab)

theorem Local.no_tips (h : Local G W t) (p : Wing G W x u a a')
    (q : Wing G W x v e e') (uv : G.Adj u v)
    (xt : G.Adj x t) (ut : G.Adj u t) (vt : G.Adj v t) : False := by
  obtain ⟨g,ok⟩ := h x p.xm xt
  have xu := p.force ok (.inr xt) (.inr ut) (.inl p.xa.symm) (.inl p.xb.symm)
  have xv := q.force ok (.inr xt) (.inr vt) (.inl q.xa.symm) (.inl q.xb.symm)
  exact ok _ (mem_insert_of_mem p.um) (.inr ut) _ (mem_insert_of_mem q.um)
    (.inr vt) uv (xu.symm.trans xv)

theorem Local.no_mixed (h : Local G W t) (p : Wing G W x u a a')
    (q : Wing G W x v e e') (uv : G.Adj u v)
    (xt : G.Adj x t) (ut : G.Adj u t) (at' : G.Adj a t) (et : G.Adj e t) : False := by
  obtain ⟨g,ok⟩ := h e q.am et
  have xv := q.force ok (.inl q.xa) (.inl q.ua) (.inr et) (.inl q.ab.symm)
  have xx := ok _ (mem_insert_of_mem p.xm) (.inr xt)
  have uu := ok _ (mem_insert_of_mem p.um) (.inr ut)
  have xt' := xx _ (mem_insert_self _ _) (.inl et.symm) xt
  have ut' := uu _ (mem_insert_self _ _) (.inl et.symm) ut
  have xu := three_force (xx _ (mem_insert_of_mem p.am) (.inr at') p.xa) xt'
    (uu _ (mem_insert_of_mem p.am) (.inr at') p.ua) ut'
    (ok _ (mem_insert_of_mem p.am) (.inr at') _ (mem_insert_self _ _) (.inl et.symm) at')
  exact uu _ (mem_insert_of_mem q.um) (.inl q.ua) uv (xu.symm.trans xv)

end Erdos917.Region
