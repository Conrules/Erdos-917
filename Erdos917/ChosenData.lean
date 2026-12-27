import Erdos917.Cheapest
import Erdos917.FloorBudget
import Erdos917.LossBounds

/-!
# Accounts for a minimum-sum triangle

We keep the three anchor prices on their own shores. Only the
unassigned vertices are priced at the global floor P.
-/

namespace Erdos917.Accounts
open Slots

noncomputable def Data.spare (t : Data) (P : ℝ) :=
  t.C - (t.a.D+t.b.D+t.d.D) - t.n*P -
    (t.a.y*(t.a.c-P) + t.b.y*(t.b.c-P) + t.d.y*(t.d.c-P)) - t.u*(t.d.c-P)

structure ChosenSide (s : Side) (n S u z p q other P : ℝ) : Prop extends Good s n S u z p q where
  cap : s.D ≤ n*n
  common : u+s.y+P ≤ 0.8*n
  mark : 0 ≤ s.D-s.m*(2*n-S-s.c-other)
  joint : s.demand u p q ≤ s.D+s.m*(s.y+s.q-s.m)
  upper : s.demand u p q ≤ 2*s.D+s.m*s.c
  unmatched : ∀ r : ℝ, 0 ≤ r →
    0 ≤ 2*r*(s.m*(2*s.m+(s.c-s.y))+s.D-s.demand u p q) +
      r^2*s.m^2 + (s.c-s.y)^2 + 4*(s.D-s.m*(2*n-S-s.c-other))

structure Chosen (t : Data) (P : ℝ) : Prop where
  u0 : 0 ≤ t.u
  un : t.u ≤ t.n
  z0 : 0 ≤ t.z
  ab : t.a.c ≤ t.b.c
  bd : t.b.c ≤ t.d.c
  dn : t.d.c ≤ t.n
  floor : P ≤ t.a.c
  overlap : t.a.o+t.b.o+t.d.o+t.n = t.sum+t.u+t.z
  a : ChosenSide t.a t.n t.sum t.u t.z t.ab t.da t.b.c P
  b : ChosenSide t.b t.n t.sum t.u t.z t.bd t.ab t.a.c P
  d : ChosenSide t.d t.n t.sum t.u t.z t.da t.bd t.a.c P
  abPair : Cross t.a t.b t.n t.ab
  bdPair : Cross t.b t.d t.n t.bd
  daPair : Cross t.d t.a t.n t.da
  non : 0 ≤ t.C
  upper : t.C ≤ t.n*t.n
  available : 0 ≤ t.spare P
  chain : t.u*(12*t.n-7*t.sum-4*t.z-7*t.d.c) ≤ 7*t.spare P
  inactive : t.u*(2*t.u+(t.a.q+t.b.q+t.d.q)-t.d.c) ≤ t.spare P
  service : t.u*(t.n-2*(t.sum+t.u-t.n)-(t.a.m+t.b.m+t.d.m)+t.u-t.d.c) ≤ t.spare P

variable {t : Data} {P : ℝ}

theorem Chosen.inputs (h : Chosen t P) : ∀ x ∈ t.inputs, 0 ≤ x ∧ x ≤ t.n := by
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

theorem Chosen.auxiliary (h : Chosen t P) : ∀ x ∈ t.auxiliary, 0 ≤ x ∧ x ≤ t.n*t.n := by
  simp only [Data.auxiliary,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  exact ⟨⟨h.non,h.upper⟩,⟨h.a.extra,h.a.cap⟩,⟨h.b.extra,h.b.cap⟩,⟨h.d.extra,h.d.cap⟩,
    ⟨h.abPair.non,h.abPair.cap⟩,⟨h.bdPair.non,h.bdPair.cap⟩,⟨h.daPair.non,h.daPair.cap⟩⟩

theorem Chosen.bounded (h : Chosen t P) : t.values.Bounded := by
  exact ⟨get_range (h.u0.trans h.un) h.inputs,fun i _ =>
    get_range (mul_self_nonneg _) h.auxiliary i⟩

end Erdos917.Accounts
