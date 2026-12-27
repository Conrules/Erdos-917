import Erdos917.IncidentPrice

/-!
# Incidence bounds in cyclic coordinates

The second shore uses the first anchor as its cheaper partner.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def IncidentBound (m J P L M d : ℝ) : Prop :=
  ∀ t r v : ℝ, 0 ≤ t → 0 ≤ r → 0 ≤ v →
  0 ≤ 4*r*v*(m^2+t*(L+2/7*M)-J)+(1+v)*(v*(r*m+2*m+P-t*d)^2+(P^2+4*L))

theorem IncidentBound.mono {m J P L M M' d : ℝ}
    (h : IncidentBound m J P L M d) (le : M ≤ M') :
    IncidentBound m J P L M' d := by
  intro t r v ht hr hv
  linarith only [h t r v ht hr hv,mul_nonneg (mul_nonneg hr (mul_nonneg hv ht)) (sub_nonneg.mpr le)]

def IncidentSide (s : Side) (l : Loss) (n S z u p q other : ℝ) : Prop :=
  IncidentBound s.m l.J s.gap (s.D-s.m*(2*n-S-s.c-other))
    (s.D+l.J-s.demand u p q-l.f) (other-(2*n+4*z)/7)

structure IncidentSet (t : Data) (x y z : Loss) : Prop where
  first : IncidentSide t.a x t.n t.sum t.z t.u t.ab t.da t.b.c
  second : IncidentSide t.b y t.n t.sum t.z t.u t.bd t.ab t.a.c
  third : IncidentSide t.d z t.n t.sum t.z t.u t.da t.bd t.a.c

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c j : V}
    {m i q : ℕ} {S : ℝ}

theorem incident_side (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (s : ShoreData G F a (shore F a b c) m i q)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (adj : j = b ∨ j = c) (total : S = cost F 4 a+cost F 4 b+cost F 4 c) :
    IncidentSide (side F a b c m i q) (losses G F a b c m q)
      (Fintype.card V+2 : ℝ) S ((missesThree F a b c).card+5)
      (common3 F a b c).card (between F a b c) (between F c a b) (cost F 4 j) := by
  apply IncidentBound.mono _ (local_holes s le)
  intro t r v ht hr hv
  rcases adj with eq | eq
  · rw [eq,total]
    exact s.incident_price p crit pair le minimum ht hr hv
  have rev : AnchorTriple F a c b := ⟨p.ac,p.ab,p.bc.symm⟩
  have bill : S = cost F 4 a+cost F 4 c+cost F 4 b := by rw [total]; ring
  have swap : singleView F a b c = singleView F a c b := by
    ext x
    simp only [mem_singleView]
    tauto
  have miss : missesThree F a b c = missesThree F a c b := by
    ext x
    simp only [mem_missesThree]
    tauto
  simp only [side,Side.gap,losses,bill,eq,swap,miss]
  rw [shore_swap F a b c] at s minimum ⊢
  exact s.incident_price rev crit pair le minimum ht hr hv

theorem incident_set (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    IncidentSet (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃) := by
  have p := h.toAnchorTriple
  constructor
  · exact incident_side p crit pair le u₁ h.chargeA.inside (Or.inl rfl) rfl
  · have price := incident_side p.rotate crit pair le u₂ h.chargeB.inside (j := a) (Or.inr rfl)
      (S := cost F 4 a+cost F 4 b+cost F 4 c) (by ring)
    rw [common3_rotate F a b c,miss_rotate F a b c] at price
    exact price
  have price := incident_side p.rotate.rotate crit pair le u₃ h.chargeD.inside (j := a) (Or.inl rfl)
    (S := cost F 4 a+cost F 4 b+cost F 4 c) (by ring)
  rw [common3_rotate F b c a,common3_rotate F a b c,miss_rotate F b c a,miss_rotate F a b c] at price
  exact price

end Erdos917.Accounts