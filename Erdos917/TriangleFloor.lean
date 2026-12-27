import Erdos917.AccountEntries

/-!
# Testing an arbitrary retained triangle against a common cost floor

The cost at an anchor need not be a lower bound on its opposite
shore. Instead we subtract the same lower bound from every vertex,
including the vertices in the triple intersection.
-/

namespace Erdos917.Accounts
open Slots

noncomputable def thresholdCost (n S : ℝ) := S - 0.711*n

structure UniformSide (s : Side) (n S u z next prev other : ℝ) : Prop where
  count : s.y = s.c - (S+u-n) + s.o
  over : z ≤ s.o
  positive : 0 < s.c
  nonneg : 0 ≤ s.m
  cover : s.m ≤ s.b
  rank : s.b ≤ s.q
  fit : s.q+s.m ≤ s.y
  lower : 2*s.y ≤ s.m+s.b+s.c
  extra : 0 ≤ s.D
  cap : s.D ≤ n*n
  common : u+s.y+thresholdCost n S ≤ 0.8*n
  mark : s.m*(2*n-S+s.c-2*thresholdCost n S-other) ≤ s.D
  privateBound : next+prev+u*s.q+s.y*(s.y-thresholdCost n S)+(s.y-s.q)*(s.y-s.q) ≤
    s.D + s.m*(2*s.y-s.m)

structure Uniform (t : Data) : Prop where
  u0 : 0 ≤ t.u
  un : t.u ≤ t.n
  z0 : 0 ≤ t.z
  ab : t.a.c ≤ t.b.c
  bd : t.b.c ≤ t.d.c
  dn : t.d.c ≤ t.n
  floor : thresholdCost t.n t.sum ≤ t.a.c
  overlap : t.a.o+t.b.o+t.d.o+t.n = t.sum+t.u+t.z
  a : UniformSide t.a t.n t.sum t.u t.z t.ab t.da t.b.c
  b : UniformSide t.b t.n t.sum t.u t.z t.bd t.ab t.a.c
  d : UniformSide t.d t.n t.sum t.u t.z t.da t.bd t.a.c
  abPair : Cross t.a t.b t.n t.ab
  bdPair : Cross t.b t.d t.n t.bd
  daPair : Cross t.d t.a t.n t.da
  non : 0 ≤ t.C
  upper : t.C ≤ t.n*t.n
  service : t.u*(t.n-2*(t.sum+t.u-t.n)-(t.a.m+t.b.m+t.d.m)+t.u-thresholdCost t.n t.sum) ≤
    t.C-t.n*thresholdCost t.n t.sum-(t.a.D+t.b.D+t.d.D)
  inactive : t.u*(2*t.u+(t.a.q+t.b.q+t.d.q)-thresholdCost t.n t.sum) ≤
    t.C-t.n*thresholdCost t.n t.sum-(t.a.D+t.b.D+t.d.D)

theorem UniformSide.ranges {s : Side} {n S u z p q y : ℝ} (h : UniformSide s n S u z p q y) (cap : s.c ≤ n) :
    (0 ≤ s.m ∧ s.m ≤ n) ∧ (0 ≤ s.b ∧ s.b ≤ n) ∧ (0 ≤ s.q ∧ s.q ≤ n) := by
  have up : s.q ≤ n := by linarith only [h.nonneg,h.fit,h.lower,h.rank,cap]
  exact ⟨⟨h.nonneg,h.cover.trans (h.rank.trans up)⟩,
    ⟨h.nonneg.trans h.cover,h.rank.trans up⟩,⟨h.nonneg.trans (h.cover.trans h.rank),up⟩⟩

variable {t : Data}

theorem Uniform.inputs (h : Uniform t) : ∀ x ∈ t.inputs, 0 ≤ x ∧ x ≤ t.n := by
  have A := h.ab.trans (h.bd.trans h.dn)
  have B := h.bd.trans h.dn
  have an := h.a.ranges A
  have bn := h.b.ranges B
  have dn := h.d.ranges h.dn
  have ao : t.a.o ≤ t.n := by
    linarith only [h.overlap,h.d.over,h.b.count,h.b.fit,bn.1.1,bn.2.2.1,B]
  have bo : t.b.o ≤ t.n := by
    linarith only [h.overlap,h.d.over,h.a.count,h.a.fit,an.1.1,an.2.2.1,A]
  simp only [Data.inputs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  exact ⟨⟨h.u0.trans h.un,le_rfl⟩,⟨h.a.positive.le,A⟩,⟨h.b.positive.le,B⟩,
    ⟨h.d.positive.le,h.dn⟩,⟨h.u0,h.un⟩,⟨h.z0,h.a.over.trans ao⟩,
    ⟨sub_nonneg.mpr h.a.over,(sub_le_self _ h.z0).trans ao⟩,
    ⟨sub_nonneg.mpr h.b.over,(sub_le_self _ h.z0).trans bo⟩,
    an.1,bn.1,dn.1,an.2.1,bn.2.1,dn.2.1,an.2.2,bn.2.2,dn.2.2⟩

theorem Uniform.auxiliary (h : Uniform t) : ∀ x ∈ t.auxiliary, 0 ≤ x ∧ x ≤ t.n*t.n := by
  simp only [Data.auxiliary,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  exact ⟨⟨h.non,h.upper⟩,⟨h.a.extra,h.a.cap⟩,⟨h.b.extra,h.b.cap⟩,⟨h.d.extra,h.d.cap⟩,
    ⟨h.abPair.non,h.abPair.cap⟩,⟨h.bdPair.non,h.bdPair.cap⟩,⟨h.daPair.non,h.daPair.cap⟩⟩

theorem Uniform.bounded (h : Uniform t) : t.values.Bounded := by
  exact ⟨get_range (h.u0.trans h.un) h.inputs,fun i _ =>
    get_range (mul_self_nonneg _) h.auxiliary i⟩

end Erdos917.Accounts
