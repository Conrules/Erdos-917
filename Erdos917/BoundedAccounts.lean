import Erdos917.RealAccounts
import Erdos917.ShoreProgram

/-!
# Bounded coordinates for a three-shore account

All seventeen first-degree variables lie between 0 and N.
The seven auxiliary quantities lie between 0 and N squared.
These are precisely the bounds required by the integer check.
-/

namespace Erdos917.Accounts
open Slots

noncomputable def Data.inputs (t : Data) : List ℝ :=
  [t.n,t.a.c,t.b.c,t.d.c,t.u,t.z,t.a.o-t.z,t.b.o-t.z,
   t.a.m,t.b.m,t.d.m,t.a.b,t.b.b,t.d.b,t.a.q,t.b.q,t.d.q]

noncomputable def Data.auxiliary (t : Data) : List ℝ :=
  [t.C,t.a.D,t.b.D,t.d.D,t.ab,t.bd,t.da]

noncomputable def Data.values (t : Data) : Values :=
  ⟨fun i => t.inputs.getD i 0,fun i => t.auxiliary.getD i 0⟩

theorem get_range {B : ℝ} (nb : 0 ≤ B) {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ B)
    (i : ℕ) : 0 ≤ l.getD i 0 ∧ l.getD i 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases eq : l[i]? with
  | none => exact ⟨le_rfl,nb⟩
  | some x => exact h x (List.mem_of_getElem? eq)

theorem Good.ranges {s : Side} {n S u z p q : ℝ} (h : Good s n S u z p q) (cap : s.c ≤ n) :
    (0 ≤ s.m ∧ s.m ≤ n) ∧ (0 ≤ s.b ∧ s.b ≤ n) ∧ (0 ≤ s.q ∧ s.q ≤ n) := by
  have up : s.q ≤ n := by linarith only [h.nonneg,h.fit,h.lower,h.rank,cap]
  exact ⟨⟨h.nonneg,h.cover.trans (h.rank.trans up)⟩,
    ⟨h.nonneg.trans h.cover,h.rank.trans up⟩,⟨h.nonneg.trans (h.cover.trans h.rank),up⟩⟩

variable {t : Data}

theorem Sound.inputs (h : Sound t) : ∀ x ∈ t.inputs, 0 ≤ x ∧ x ≤ t.n := by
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

theorem Sound.auxiliary (h : Sound t) : ∀ x ∈ t.auxiliary, 0 ≤ x ∧ x ≤ t.n*t.n := by
  have x := h.a.extra
  have y := h.b.extra
  have z := h.d.extra
  have up := h.extra_bound
  have lim := up.trans h.upper
  simp only [Data.auxiliary,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  exact ⟨⟨(add_nonneg (add_nonneg x y) z).trans up,h.upper⟩,
    ⟨x,by linarith only [y,z,lim]⟩,⟨y,by linarith only [x,z,lim]⟩,
    ⟨z,by linarith only [x,y,lim]⟩,⟨h.abPair.non,h.abPair.cap⟩,⟨h.bdPair.non,h.bdPair.cap⟩,
    ⟨h.daPair.non,h.daPair.cap⟩⟩

theorem Sound.bounded (h : Sound t) : t.values.Bounded := by
  exact ⟨get_range (h.u0.trans h.un) h.inputs,fun i _ =>
    get_range (mul_self_nonneg _) h.auxiliary i⟩

end Erdos917.Accounts
