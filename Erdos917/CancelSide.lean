import Erdos917.IncidentSide
import Erdos917.LossBounds

/-!
# Cancelling the internal arc count

At slope 7/2 the correction term from missing pairs and the
negative arc term cancel exactly. This gives an inequality in
the original shore coordinates, with no extra variables.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def CancelSide (s : Side) (n S z u p q other : ℝ) : Prop :=
  let L := s.D-s.m*(2*n-S-s.c-other)
  let A := 7*other-2*n-4*z
  ∀ r v : ℝ, 0 ≤ r → 0 ≤ v →
    0 ≤ 8*r*v*(2*(s.m^2+s.D-s.demand u p q)+7*L) +
      (1+v)*(v*(2*((r+2)*s.m+s.gap)-A)^2+4*(s.gap^2+4*L))

theorem IncidentSide.cancel {s : Side} {l : Loss} {n S z u p q other : ℝ}
    (h : IncidentSide s l n S z u p q other) (hf : 0 ≤ l.f) :
    CancelSide s n S z u p q other := by
  intro r v hr hv
  have bd := h (7/2) r v (by norm_num) hr hv
  linarith only [bd,mul_nonneg (mul_nonneg hr hv) hf]

structure CancelSet (t : Data) : Prop where
  first : CancelSide t.a t.n t.sum t.z t.u t.ab t.da t.b.c
  second : CancelSide t.b t.n t.sum t.z t.u t.bd t.ab t.a.c
  third : CancelSide t.d t.n t.sum t.z t.u t.da t.bd t.a.c

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c j : V}
    {m i q : ℕ} {S : ℝ}

theorem cancel_side (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (s : ShoreData G F a (shore F a b c) m i q)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (adj : j = b ∨ j = c) (total : S = cost F 4 a+cost F 4 b+cost F 4 c) :
    CancelSide (side F a b c m i q)
      (Fintype.card V+2 : ℝ) S ((missesThree F a b c).card+5)
      (common3 F a b c).card (between F a b c) (between F c a b) (cost F 4 j) := by
  have pay := loss_side s p crit pair le minimum total (Or.inl rfl)
  exact (incident_side p crit pair le s minimum adj total).cancel pay.f0

end Erdos917.Accounts