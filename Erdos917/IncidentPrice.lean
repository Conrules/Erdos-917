import Erdos917.DegreeRemainder
import Erdos917.LocalHoles

/-!
# A quadratic matching bound with a local correction

The first term charges the actual missing incidences to the
single-anchor class. The last four units of surplus, in the
bound on the degree, use the original unadjusted vertex weights.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {t r v : ℝ}

theorem ShoreData.incident_price (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    let A := shore F a b c
    let P := cost F 4 a - A.card
    let L := extraCost F A (cost F 4 a)-m*pairPrice F a b c
    let M := (holes F A (singleView F a b c) : ℝ)
    0 ≤ 4*r*v*((m : ℝ)^2+t*(L+2/7*M)-shoreArcs F A) +
      (1+v)*(v*(r*m+2*m+P-t*localGain F a b c)^2+(P^2+4*L)) := by
  intro A P L M
  have hl : 0 ≤ L := s.remaining p crit pair le minimum
  have hp : 0 ≤ P := by unfold P A; linarith only [shore_margin F a b c]
  by_cases big : 3 ≤ A.card
  case neg =>
    have zero : shoreArcs F A = 0 := if_neg big
    rw [zero,sub_zero]
    have hm : 0 ≤ M := Nat.cast_nonneg _
    positivity
  obtain ⟨I,hi,size⟩ := s.exactCover big
  obtain ⟨_,col⟩ := (shore_anchors p.ab p.ac p.bc).binary crit le pair.narrow
  obtain ⟨_,mat⟩ := hi.matching col
  obtain ⟨R,hR,bd,deg⟩ := mat.degree_remainder p crit pair le minimum s size big
  have fit : 2*((A \ I).card : ℝ) ≤ 2*(m : ℝ)+P+R := by
    unfold A
    rw [size]
    linarith only [hp,hR]
  have use := (p.local_weights crit pair le minimum).incident_tangent mat le col deg fit ht hr
  dsimp only at use
  rw [size,local_total] at use
  have price : 0 ≤ 4*r*((m : ℝ)^2+t*(L+2/7*M)-shoreArcs F A) +
      (r*m+2*m+P-t*localGain F a b c+R)^2 := by
    rw [show shoreArcs F A = internalArcs F A from if_pos big]
    unfold L M P A
    linarith only [use]
  change R^2 ≤ P^2+4*L at bd
  have sq := spread_square (X := r*m+2*m+P-t*localGain F a b c) bd hv
  linarith only [mul_nonneg hv price,sq]

end Erdos917
